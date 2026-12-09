/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostWBounds -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.SizeWSimp -- proof-setup: allow-public-import

/-!
# Shared Weighted Step-Cost (`compCostW`) and AST-Size (`compSizeW`) SM Engine Bounds

Provides reusable weighted step-cost and AST-size bounds for the SM Construction engine helpers
(`cInTransitE`, `cEpMgmtE`, `cRecordE`, `cAcceptE`, `cMustBeCorrectE`, `cChallContainsE`,
`cTrivialE`, `cCorrAllowedE`, `cAfterCorrE`, `cAuthOKE`, `vSendC`, `vRecvC`, `commitEC`,
`deliverEC`, `injectEC`) shared across `BucketFSAuthCostA`, `BucketFSAuthCostB`,
`BucketPRNGProgBounds`, and other Stage-2 reduction bound files.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.SessionCostedFig8.CostWEngine

open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp bits)
open _root_.CryptoGames.SM.Construction (Header healEpoch)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (exprCostW compCostW)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_succ_le)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW ckaOpS)
open Computational.Proofs.SessionCostedFig8.ProgSizeBounds (HooksSizeBounded optNatLit_sizeW
  cInTransitE_sizeW_le vRecvC_sizeW_le commitEC_sizeW_le)

/-! ## Generic `bits` / `Option` / `compCostW` combinators -/

theorem healEpoch_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : healEpoch tL ≤ qep + 6 := by
  cases tL with
  | none => simp [healEpoch]
  | some x => have hx := htL x rfl; simp [healEpoch]; omega

theorem optGetD_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : tL.getD 0 ≤ qep + 3 := by
  cases tL with
  | none => simp
  | some x => exact htL x rfl

theorem bits_healEpoch_le_getD (tL : Option ℕ) :
    bits (healEpoch tL) ≤ bits (tL.getD 0) + 2 := by
  cases tL with
  | none => simp [healEpoch]
  | some l =>
    have h1 := bits_succ_le (l + 1)
    have h2 := bits_succ_le l
    simpa [healEpoch, Option.getD, Nat.add_assoc] using le_trans h1 (Nat.add_le_add_right h2 1)

theorem bits_le_bits_add {x y d : ℕ} (h : x ≤ y + d) :
    bits x ≤ bits y + d := by
  induction d generalizing x with
  | zero => exact bits_mono (by omega)
  | succ d ih =>
    by_cases hle : x ≤ y + d
    · have := ih hle; omega
    · have hx : x = (y + d) + 1 := by omega
      rw [hx]; have := bits_succ_le (y + d); have := ih (Nat.le_refl (y + d)); omega

structure BoxEq (a b : ℕ) : Prop where
  eq : a = b

theorem box_le {x y : ℕ} (h : x ≤ y) : ∃ n : ℕ, BoxEq x n ∧ n ≤ y :=
  ⟨x, ⟨rfl⟩, h⟩

theorem optNatLit_costW_le {S' : Sig} {O' : Ops S'} (opC : O'.Op → ℕ)
    {Γ' : List (Ty S')} (o : Option ℕ) :
    exprCostW opC (_root_.CryptoGames.SM.Engine.optNatLit (O' := O') (Γ' := Γ') o) ≤
      bits (o.getD 0) + 2 := by
  cases o <;> simp [_root_.CryptoGames.SM.Engine.optNatLit, Option.getD, rdsl_costW]

theorem compCostW_bind_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ : Ty S'}
    (c1 : Comp O' I' Γ' τ₁) (c2 : Comp O' I' (τ₁ :: Γ') τ₂) (k1 k2 : ℕ)
    (h1 : compCostW opC sC qC c1 ≤ k1) (h2 : compCostW opC sC qC c2 ≤ k2) :
    compCostW opC sC qC (.bind c1 c2) ≤ k1 + k2 + 1 := by
  rdsl_costW_le

theorem compCostW_ite_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ : Ty S'}
    (b : Expr O' Γ' .bool) (c1 c2 : Comp O' I' Γ' τ) (kb kc : ℕ)
    (hb : exprCostW opC b ≤ kb)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.ite b c1 c2) ≤ kb + kc + 1 := by
  rdsl_costW_le

theorem compCostW_caseOpt_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ : Ty S'}
    (e : Expr O' Γ' (.opt τ₁)) (c1 : Comp O' I' Γ' τ₂) (c2 : Comp O' I' (τ₁ :: Γ') τ₂)
    (ke kc : ℕ) (he : exprCostW opC e ≤ ke)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.caseOpt e c1 c2) ≤ ke + kc + 1 := by
  rdsl_costW_le

theorem compCostW_caseSum_le {S' : Sig} {O' : Ops S'} {ι : Type} {E_sp : OracleSpec.{0, 0} ι}
    {I' : Iface S' E_sp} {opC : O'.Op → ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {Γ' : List (Ty S')} {τ₁ τ₂ τ₃ : Ty S'}
    (e : Expr O' Γ' (.sum τ₁ τ₂)) (c1 : Comp O' I' (τ₁ :: Γ') τ₃)
    (c2 : Comp O' I' (τ₂ :: Γ') τ₃) (ke kc : ℕ) (he : exprCostW opC e ≤ ke)
    (h1 : compCostW opC sC qC c1 ≤ kc) (h2 : compCostW opC sC qC c2 ≤ kc) :
    compCostW opC sC qC (.caseSum e c1 c2) ≤ ke + kc + 1 := by
  rdsl_costW_le

/-! ## Shared SM Engine `costW` & `sizeW` bounds -/

section GenericEngine

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ}
  {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => _root_.CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  _root_.CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

structure HooksCostWBounded {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} (B0 : ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (W_o W_s W_r W_cm W_rv : ℕ) : Prop where
  startSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (r : Expr OO_cka Γ' (.opt (.base .ccoins))),
      compCostW (ckaOpC B0) sC qC (hk.startSend h ctx p t γv σ r) ≤
        exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) t + exprCostW (ckaOpC B0) γv + exprCostW (ckaOpC B0) σ +
          exprCostW (ckaOpC B0) r + W_o
  startRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (tn : Expr OO_cka Γ' (.base .t)),
      compCostW (ckaOpC B0) sC qC (hk.startRecv h ctx p t γv σ tn) ≤
        2 * exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) t + exprCostW (ckaOpC B0) γv + exprCostW (ckaOpC B0) σ +
          exprCostW (ckaOpC B0) tn + W_o
  fsSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (ss : Expr OO_cka Γ' ssvT)
      (hdr : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E))
      (m : Expr OO_cka Γ' (.base .msg)) (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))),
      compCostW (ckaOpC B0) sC qC (hk.fsSend h ctx p t ss hdr m pair) ≤
        exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) t + exprCostW (ckaOpC B0) ss + exprCostW (ckaOpC B0) hdr +
          exprCostW (ckaOpC B0) m + exprCostW (ckaOpC B0) pair + W_s
  fsRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (rs : Expr OO_cka Γ' rsvT)
      (hdr : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E))
      (e : Expr OO_cka Γ' (.base .ct)) (rec_ : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)),
      compCostW (ckaOpC B0) sC qC (hk.fsRecv h ctx p t rs hdr e rec_) ≤
        exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) t + exprCostW (ckaOpC B0) rs + exprCostW (ckaOpC B0) hdr +
          exprCostW (ckaOpC B0) e + exprCostW (ckaOpC B0) rec_ + W_r
  commit_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool)
      (old new : Expr OO_cka Γ' (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)),
      compCostW (ckaOpC B0) sC qC (hk.commit h ctx p old new) ≤
        exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) old + exprCostW (ckaOpC B0) new + W_cm
  reveal_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool)
      (vp : Expr OO_cka Γ' (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)),
      compCostW (ckaOpC B0) sC qC (hk.reveal h ctx p vp) ≤
        exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
          exprCostW (ckaOpC B0) vp + W_rv

theorem validGuessE3_costW_le (B0 : ℕ) (tL : Option ℕ) {Γ'} (tE : Expr OO_cka Γ' .nat) :
    exprCostW (ckaOpC B0)
      (_root_.CryptoGames.SM.validGuessE 3 (_root_.CryptoGames.SM.Engine.optNatLit tL) tE) ≤
      4 * exprCostW (ckaOpC B0) tE + 2 * bits (tL.getD 0) + 60 := by
  cases tL <;> rdsl_costW_le [_root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    _root_.CryptoGames.SM.Engine.optNatLit, Option.getD]

theorem cInTransitE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (qParty : Expr OO_cka Γ' .bool)
    (c : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E)) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cInTransitE L s qParty c) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) qParty +
        exprCostW (ckaOpC B0) c + 250 * L + 60 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cInTransitE, _root_.CryptoGames.SM.Engine.cGsTrans,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cRecCt,
    _root_.CryptoGames.SM.Engine.hdrCtEqE, _root_.CryptoGames.SM.Engine.optTEqE,
    _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.boolEq, ckaOpC,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cEpMgmtE3_costW_le {vpT : Ty S_cka} (B0 qep : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p bad : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cEpMgmtE (2 + 1) qep s p bad) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + exprCostW (ckaOpC B0) bad +
        2 * bits qep + 600 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cEpMgmtE, _root_.CryptoGames.SM.Engine.cSafeChE,
    _root_.CryptoGames.SM.Engine.cLeakE, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.sendsInE, _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxOptE, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.boolEq]

theorem cRecordE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (p : Expr OO_cka Γ' .bool) (st' : Expr OO_cka Γ' vpT)
    (r : Expr OO_cka Γ' _root_.CryptoGames.SM.Engine.cRecTy) (isChall : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cRecordE L (2 + 1) s p st' r isChall) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + exprCostW (ckaOpC B0) st' +
        exprCostW (ckaOpC B0) r + exprCostW (ckaOpC B0) isChall + 800 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cRecordE, _root_.CryptoGames.SM.Engine.cSafeChE,
    _root_.CryptoGames.SM.Engine.cCompInsertE, _root_.CryptoGames.SM.Engine.cCompSetE,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch,
    _root_.CryptoGames.SM.posIdx]

theorem cAcceptE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (p : Expr OO_cka Γ' .bool) (st' : Expr OO_cka Γ' vpT)
    (pos : Expr OO_cka Γ' _root_.CryptoGames.SM.posTy) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cAcceptE L s p st' pos) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + exprCostW (ckaOpC B0) st' +
        2 * exprCostW (ckaOpC B0) pos + 160 * L + 1200 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cAcceptE, _root_.CryptoGames.SM.Engine.cDeleteE,
    _root_.CryptoGames.SM.Engine.cCompDeleteE, _root_.CryptoGames.SM.Engine.cCompSetE,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.maxAccSet, _root_.CryptoGames.SM.maxAccGet, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.pSet,
    _root_.CryptoGames.SM.posEq, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cMustBeCorrectE_costW_le {vpT : Ty S_cka} (B0 L maxSkip : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr OO_cka Γ' .bool)
    (r : Expr OO_cka Γ' _root_.CryptoGames.SM.Engine.cRecTy) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cMustBeCorrectE L maxSkip s p r) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + exprCostW (ckaOpC B0) r +
        bits maxSkip + 400 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cMustBeCorrectE,
    _root_.CryptoGames.SM.Engine.cCompContainsE, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cGsMaxAcc, _root_.CryptoGames.SM.Engine.cRecPos,
    _root_.CryptoGames.SM.maxAccGet, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cChallContainsE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (pos : Expr OO_cka Γ' _root_.CryptoGames.SM.posTy) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cChallContainsE L s pos) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) pos + 50 * L + 40 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cChallContainsE, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.posEq, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cTrivialE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (pos : Expr OO_cka Γ' _root_.CryptoGames.SM.posTy) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cTrivialE L (2 + 1) s pos) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) pos + 60 * L + 350 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cTrivialE,
    _root_.CryptoGames.SM.Engine.cCompContainsE, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.posEq, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cCorrAllowedE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cCorrAllowedE L s p) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + 250 * L + 60 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cCorrAllowedE,
    _root_.CryptoGames.SM.Engine.cCompContainsE, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.otherE, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cAfterCorrE_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cAfterCorrE L s p) ≤
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) p + 6000 * L + 5000 := by
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cAfterCorrE, _root_.CryptoGames.SM.Engine.cLeakE,
    _root_.CryptoGames.SM.Engine.cCompInsertE, _root_.CryptoGames.SM.Engine.cCompSetE,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.maxOptE, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.boolEq,
    _root_.CryptoGames.SM.otherE, _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch,
    _root_.CryptoGames.SM.posIdx, Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem cAuthOKE3_costW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (tLStar : Expr OO_cka Γ' (.opt .nat)) (tStar : Expr OO_cka Γ' .nat)
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cAuthOKE L (2 + 1) tLStar tStar s) ≤
      exprCostW (ckaOpC B0) tLStar + exprCostW (ckaOpC B0) tStar + exprCostW (ckaOpC B0) s +
        160 * L + 250 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.cAuthOKE, _root_.CryptoGames.SM.Engine.cCanonE,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem vSendC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    compCostW (ckaOpC B0) sC qC (_root_.CryptoGames.SM.Engine.vSendC hk h ctx p s m pair r) ≤
      exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
        exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) m + exprCostW (ckaOpC B0) pair +
        exprCostW (ckaOpC B0) r + W_o + W_s + 400 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let Γ0 : List (Ty S_cka) :=
    .prod hsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT) (.prod .bool (.prod vpT (.opt (.base .ccoins))))) ::
      .prod hsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT) (.prod .bool (.prod vpT (.prod (.base .msg)
        (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins))))))) :: Γ'
  let Γ1 : List (Ty S_cka) := ssvT :: vpT :: .prod (.opt vpT) hsT ::
      .prod hsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT) (.prod .bool (.prod vpT (.prod (.base .msg)
        (.prod (.opt (.prod (.base .msg) (.base .msg))) (.opt (.base .ccoins))))))) :: Γ'
  have hss := hhk.startSend_le (Γ' := Γ0) (.fst .v0) (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.add (_root_.CryptoGames.SM.Engine.vpTcurNat (.fst (.snd (.snd (.snd .v0))))) (.nat 1))
    (_root_.CryptoGames.SM.Engine.vpΓ (.fst (.snd (.snd (.snd .v0)))))
    (_root_.CryptoGames.SM.Engine.vpRoot (.fst (.snd (.snd (.snd .v0)))))
    (.snd (.snd (.snd (.snd .v0))))
  have hfs := hhk.fsSend_le (Γ' := Γ1) (.snd .v2) (.fst (.snd .v3)) (.fst (.snd (.snd .v3)))
    (_root_.CryptoGames.SM.Engine.vpTcurNat .v1) .v0
    (.pair (_root_.CryptoGames.SM.Engine.vpTcurNat .v1) (_root_.CryptoGames.SM.Engine.vpTcur .v1))
    (.fst (.snd (.snd (.snd (.snd .v3))))) (.fst (.snd (.snd (.snd (.snd (.snd .v3))))))
  simp only [_root_.CryptoGames.SM.Engine.vpTcurNat, _root_.CryptoGames.SM.Engine.vpTcur,
    _root_.CryptoGames.SM.Engine.vpΓ, _root_.CryptoGames.SM.Engine.vpRoot,
    rdsl_costW, Nat.reduceAdd] at hss hfs
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.vSendC, _root_.CryptoGames.SM.Engine.vSendStep1C,
    _root_.CryptoGames.SM.sendsInE, _root_.CryptoGames.SM.boolEq,
    _root_.CryptoGames.SM.Engine.vpMk, _root_.CryptoGames.SM.Engine.vpId,
    _root_.CryptoGames.SM.Engine.vpVS, _root_.CryptoGames.SM.Engine.vpVR,
    _root_.CryptoGames.SM.Engine.vpTcur, _root_.CryptoGames.SM.Engine.vpTcurNat,
    _root_.CryptoGames.SM.Engine.vpSetVS, _root_.CryptoGames.SM.Engine.vpΓ,
    _root_.CryptoGames.SM.Engine.vpRoot, ckaOpC]

theorem vRecvC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (c : Expr OO_cka Γ' (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))
    (rec_ : Expr OO_cka Γ' (.opt _root_.CryptoGames.SM.Engine.cRecTy)) :
    compCostW (ckaOpC B0) sC qC (_root_.CryptoGames.SM.Engine.vRecvC hk h ctx p s c rec_) ≤
      exprCostW (ckaOpC B0) h + exprCostW (ckaOpC B0) ctx + exprCostW (ckaOpC B0) p +
        exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) c + exprCostW (ckaOpC B0) rec_ +
        W_o + W_r + 1500 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let Γ_outer : List (Ty S_cka) :=
    .prod hsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT) (.prod .bool (.prod vpT
      (.prod hdrCtT (.opt _root_.CryptoGames.SM.Engine.cRecTy))))) :: Γ'
  let Γ0 : List (Ty S_cka) :=
    .base .t :: .prod hsT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT) (.prod .bool
      (.prod vpT hdrCtT))) :: Γ_outer
  let Γ1 : List (Ty S_cka) := rsvT :: vpT :: .opt vpT :: .prod (.opt (.opt vpT)) hsT :: Γ_outer
  have hsr := hhk.startRecv_le (Γ' := Γ0) (.fst .v1) (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))
    (.fst (.fst (.snd (.snd (.snd (.snd .v1))))))
    (_root_.CryptoGames.SM.Engine.vpΓ (.fst (.snd (.snd (.snd .v1)))))
    (_root_.CryptoGames.SM.Engine.vpRoot (.fst (.snd (.snd (.snd .v1))))) .v0
  have hfr := hhk.fsRecv_le (Γ' := Γ1) (.snd .v3) (.fst (.snd .v4)) (.fst (.snd (.snd .v4)))
    (.fst (.fst (.fst (.snd (.snd (.snd (.snd .v4))))))) .v0
    (.fst (.fst (.snd (.snd (.snd (.snd .v4)))))) (.snd (.fst (.snd (.snd (.snd (.snd .v4))))))
    (.snd (.snd (.snd (.snd (.snd .v4)))))
  simp only [_root_.CryptoGames.SM.Engine.vpΓ, _root_.CryptoGames.SM.Engine.vpRoot,
    rdsl_costW, Nat.reduceAdd] at hsr hfr
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.vRecvC, _root_.CryptoGames.SM.Engine.vRecvStep1C,
    _root_.CryptoGames.SM.sendsInE, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.boolEq,
    _root_.CryptoGames.SM.Engine.vpMk, _root_.CryptoGames.SM.Engine.vpId,
    _root_.CryptoGames.SM.Engine.vpVS, _root_.CryptoGames.SM.Engine.vpVR,
    _root_.CryptoGames.SM.Engine.vpTcur, _root_.CryptoGames.SM.Engine.vpTcurNat,
    _root_.CryptoGames.SM.Engine.vpSetVR, _root_.CryptoGames.SM.Engine.vpΓ,
    _root_.CryptoGames.SM.Engine.vpRoot, ckaOpC]

theorem commitEC_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (L : ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool)
    (old new : Expr OO_cka Γ' (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))
    (pos : Expr OO_cka Γ' _root_.CryptoGames.SM.posTy) :
    compCostW (ckaOpC B0) sC qC (_root_.CryptoGames.SM.Engine.commitEC hk L es s p old new pos) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) s + 2 * exprCostW (ckaOpC B0) p +
        exprCostW (ckaOpC B0) old + 2 * exprCostW (ckaOpC B0) new +
        2 * exprCostW (ckaOpC B0) pos + W_cm + 200 * L + 1800 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  let Γ0 : List (Ty S_cka) := .prod esT (.prod (_root_.CryptoGames.SM.Engine.cGsTy vpT)
      (.prod .bool (.prod vpT vpT))) :: Γ'
  have hcm := hhk.commit_le (Γ' := Γ0) (_root_.CryptoGames.SM.Engine.esH (.fst .v0))
    (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
    (.fst (.snd (.snd (.snd .v0)))) (.snd (.snd (.snd (.snd .v0))))
  simp only [_root_.CryptoGames.SM.Engine.esH, rdsl_costW, Nat.reduceAdd] at hcm
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.commitEC, _root_.CryptoGames.SM.Engine.cAcceptE,
    _root_.CryptoGames.SM.Engine.cDeleteE, _root_.CryptoGames.SM.Engine.cCompDeleteE,
    _root_.CryptoGames.SM.Engine.cCompSetE, _root_.CryptoGames.SM.Engine.cRecPos,
    _root_.CryptoGames.SM.Engine.cGsSetStP, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.maxAccSet, _root_.CryptoGames.SM.maxAccGet, _root_.CryptoGames.SM.maxN,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.pSet,
    _root_.CryptoGames.SM.posEq, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    Nat.max_def, Nat.reduceLeDiff, ↓reduceIte]

theorem esSetG_costW {vpT hsT : Ty S_cka} (B0 : ℕ) {Γ'}
    (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy vpT hsT))
    (g : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.esSetG es g) =
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) g + 14 := by
  simp only [_root_.CryptoGames.SM.Engine.esSetG, _root_.CryptoGames.SM.Engine.esMk,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    rdsl_costW, Nat.reduceAdd]

theorem esSetH_costW {vpT hsT : Ty S_cka} (B0 : ℕ) {Γ'}
    (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy vpT hsT))
    (h : Expr OO_cka Γ' hsT) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.esSetH es h) =
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) h + 13 := by
  simp only [_root_.CryptoGames.SM.Engine.esSetH, _root_.CryptoGames.SM.Engine.esMk,
    _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esAbort,
    rdsl_costW, Nat.reduceAdd]

theorem cGsSetWin_costW {vpT : Ty S_cka} (B0 : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (b : Expr OO_cka Γ' .bool) :
    exprCostW (ckaOpC B0) (_root_.CryptoGames.SM.Engine.cGsSetWin s b) =
      exprCostW (ckaOpC B0) s + exprCostW (ckaOpC B0) b + 111 := by
  simp only [_root_.CryptoGames.SM.Engine.cGsSetWin, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.Engine.cGsIdx,
    _root_.CryptoGames.SM.Engine.cGsTL, _root_.CryptoGames.SM.Engine.cGsTrans,
    _root_.CryptoGames.SM.Engine.cGsChall, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cGsMaxAcc, _root_.CryptoGames.SM.Engine.cGsLeaks,
    _root_.CryptoGames.SM.Engine.cGsCorrs, rdsl_costW, Nat.reduceAdd]

theorem deliverEC_bucket_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L maxSkip : ℕ) (tL : Option ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))) :
    compCostW (ckaOpC B0) sC qC (_root_.CryptoGames.SM.Engine.deliverEC hk L maxSkip
        (_root_.CryptoGames.SM.Construction.bucketAuthCfgEC 1 tL) es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits maxSkip + 40000 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ_dl0 : List (Ty S_cka) := .prod esT dlQ :: Γ'
  let Γ_dl1 : List (Ty S_cka) := _root_.CryptoGames.SM.Engine.cRecTy :: Γ_dl0
  let Γ_dl2 : List (Ty S_cka) := .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ_dl1
  let Γ_dl3 : List (Ty S_cka) := decT :: Γ_dl2
  let Γ_dl4 : List (Ty S_cka) := _root_.CryptoGames.SM.Engine.cGsTy vpT :: .prod (.opt (_root_.CryptoGames.SM.Engine.cGsTy vpT)) esT :: Γ_dl3
  have hit := cInTransitE_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_dl0)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v0)) (_root_.CryptoGames.SM.otherE (.fst (.snd .v0)))
    (.snd (.snd .v0))
  have hvr := vRecvC_costW_le hk hhk (Γ' := Γ_dl1)
    (_root_.CryptoGames.SM.Engine.esH (.fst .v1)) (_root_.CryptoGames.SM.Engine.esG (.fst .v1))
    (.fst (.snd .v1))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd .v1)))
    (.snd (.snd .v1)) (.some .v0)
  have hmbc0 := cMustBeCorrectE_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L maxSkip (Γ' := Γ_dl2)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v3)) (.fst (.snd .v3)) .v2
  have hcm := commitEC_costW_le hk L hhk (Γ' := Γ_dl3)
    (_root_.CryptoGames.SM.Engine.esSetH (.fst .v4) (.snd .v2))
    (_root_.CryptoGames.SM.Engine.esG (.fst .v4)) (.fst (.snd .v4))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v4))) (.fst (.snd .v4)))
    (.fst .v0) (_root_.CryptoGames.SM.Engine.cRecPos .v3)
  have hmbc1 := cMustBeCorrectE_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L maxSkip (Γ' := Γ_dl4)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v6)) (.fst (.snd .v6)) .v5
  have hch := cChallContainsE_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_dl4)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v6)) (_root_.CryptoGames.SM.Engine.cRecPos .v5)
  simp only [esSetH_costW, _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cRecPos,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.otherE,
    rdsl_costW, Nat.reduceAdd] at hit hvr hmbc0 hcm hmbc1 hch
  rcases box_le hit with ⟨cit, hit_eq, hit⟩
  rcases box_le hvr with ⟨cvr, hvr_eq, hvr⟩
  rcases box_le hmbc0 with ⟨cm0, hm0_eq, hmbc0⟩
  rcases box_le hcm with ⟨ccm, hcm_eq, hcm⟩
  rcases box_le hmbc1 with ⟨cm1, hm1_eq, hmbc1⟩
  rcases box_le hch with ⟨cch, hch_eq, hch⟩
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.deliverEC,
    _root_.CryptoGames.SM.Construction.bucketAuthCfgEC,
    esSetG_costW, esSetH_costW, cGsSetWin_costW,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsSt,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cRecMsg,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.otherE,
    ckaOpC, hit_eq.eq, hvr_eq.eq, hm0_eq.eq, hcm_eq.eq, hm1_eq.eq, hch_eq.eq]

theorem injectEC_bucket_costW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (L qep : ℕ) (tL : Option ℕ)
    {W_o W_s W_r W_cm W_rv : ℕ} (hhk : HooksCostWBounded B0 sC qC hk W_o W_s W_r W_cm W_rv)
    {Γ'} (es : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.esTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))) :
    compCostW (ckaOpC B0) sC qC (_root_.CryptoGames.SM.Engine.injectEC hk L (2 + 1) qep
        (_root_.CryptoGames.SM.Construction.bucketAuthCfgEC 1 tL) es arg) ≤
      exprCostW (ckaOpC B0) es + exprCostW (ckaOpC B0) arg +
        W_o + W_r + W_cm + 700 * L + bits qep + 2 * bits (tL.getD 0) + 8000 := by
  have hbq1 := bits_succ_le qep
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ_ij0 : List (Ty S_cka) := .prod esT dlQ :: Γ'
  let Γ_ij1 : List (Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ_ij0
  have hit := cInTransitE_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_ij0)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v0)) (_root_.CryptoGames.SM.otherE (.fst (.snd .v0)))
    (.snd (.snd .v0))
  have hvr := vRecvC_costW_le hk hhk (Γ' := Γ_ij0)
    (_root_.CryptoGames.SM.Engine.esH (.fst .v0)) (_root_.CryptoGames.SM.Engine.esG (.fst .v0))
    (.fst (.snd .v0))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v0))) (.fst (.snd .v0)))
    (.snd (.snd .v0)) .none
  have htrv := cTrivialE3_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_ij1)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v3))
    (.pair (_root_.CryptoGames.SM.otherE (.fst (.snd .v3)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hcm := commitEC_costW_le hk L hhk (Γ' := Γ_ij1)
    (_root_.CryptoGames.SM.Engine.esSetH (.fst .v3) (.snd .v2))
    (_root_.CryptoGames.SM.Engine.esG (.fst .v3)) (.fst (.snd .v3))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v3))) (.fst (.snd .v3)))
    (.fst .v0) (.pair (_root_.CryptoGames.SM.otherE (.fst (.snd .v3)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hvg := validGuessE3_costW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 tL (Γ' := Γ_ij1) (.fst (.snd .v0))
  simp only [esSetH_costW, _root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.otherE,
    rdsl_costW, Nat.reduceAdd] at hit hvr htrv hcm hvg
  rcases box_le hit with ⟨cit, hit_eq, hit⟩
  rcases box_le hvr with ⟨cvr, hvr_eq, hvr⟩
  rcases box_le htrv with ⟨ctrv, htrv_eq, htrv⟩
  rcases box_le hcm with ⟨ccm, hcm_eq, hcm⟩
  rcases box_le hvg with ⟨cvg, hvg_eq, hvg⟩
  rdsl_costW_le [_root_.CryptoGames.SM.Engine.injectEC,
    _root_.CryptoGames.SM.Construction.bucketAuthCfgEC,
    _root_.CryptoGames.SM.Engine.cSafeInjE, _root_.CryptoGames.SM.healedByE,
    esSetG_costW, esSetH_costW, cGsSetWin_costW,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsSt,
    _root_.CryptoGames.SM.Engine.cGsEpoch, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.isSomeE, _root_.CryptoGames.SM.otherE,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.minN,
    hit_eq.eq, hvr_eq.eq, htrv_eq.eq, hcm_eq.eq, hvg_eq.eq]

/-! ### Shared SM Engine `sizeW` bounds -/

theorem validGuessE3_sizeW_le (B0 : ℕ) (tL : Option ℕ) {Γ'} (tE : Expr OO_cka Γ' .nat) :
    exprSizeW (ckaOpS B0)
      (_root_.CryptoGames.SM.validGuessE 3 (_root_.CryptoGames.SM.Engine.optNatLit tL) tE) ≤
      8 * exprSizeW (ckaOpS B0) tE + 4 * bits (tL.getD 0) + 100 := by
  cases tL <;> rdsl_sizeW_le [_root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE,
    _root_.CryptoGames.SM.Engine.optNatLit, Option.getD]

theorem cEpMgmtE3_sizeW_le {vpT : Ty S_cka} (B0 qep : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (p bad : Expr OO_cka Γ' .bool) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cEpMgmtE (2 + 1) qep s p bad) ≤
      20 * (exprSizeW (ckaOpS B0) s + exprSizeW (ckaOpS B0) p + exprSizeW (ckaOpS B0) bad) +
        4 * bits qep + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cEpMgmtE, _root_.CryptoGames.SM.Engine.cSafeChE,
    _root_.CryptoGames.SM.Engine.cLeakE, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.sendsInE, _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxOptE, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.boolEq]

theorem cRecordE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (p : Expr OO_cka Γ' .bool) (st' : Expr OO_cka Γ' vpT)
    (r : Expr OO_cka Γ' _root_.CryptoGames.SM.Engine.cRecTy) (isChall : Expr OO_cka Γ' .bool) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cRecordE L (2 + 1) s p st' r isChall) ≤
      20 * (exprSizeW (ckaOpS B0) s + exprSizeW (ckaOpS B0) p + exprSizeW (ckaOpS B0) st' +
        exprSizeW (ckaOpS B0) r + exprSizeW (ckaOpS B0) isChall) + 4 * bits L + 1000 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cRecordE, _root_.CryptoGames.SM.Engine.cSafeChE,
    _root_.CryptoGames.SM.Engine.cCompInsertE, _root_.CryptoGames.SM.Engine.cCompSetE,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.healedByE, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch,
    _root_.CryptoGames.SM.posIdx]

theorem cTrivialE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT))
    (pos : Expr OO_cka Γ' _root_.CryptoGames.SM.posTy) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cTrivialE L (2 + 1) s pos) ≤
      8 * (exprSizeW (ckaOpS B0) s + exprSizeW (ckaOpS B0) pos) + 4 * bits L + 500 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cTrivialE,
    _root_.CryptoGames.SM.Engine.cCompContainsE, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.posEq, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx]

theorem cCorrAllowedE_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cCorrAllowedE L s p) ≤
      8 * (exprSizeW (ckaOpS B0) s + exprSizeW (ckaOpS B0) p) + 4 * bits L + 500 := by
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cCorrAllowedE,
    _root_.CryptoGames.SM.Engine.cCompContainsE, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsComp,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.otherE, _root_.CryptoGames.SM.posSender,
    _root_.CryptoGames.SM.posEpoch, _root_.CryptoGames.SM.posIdx]

theorem cAfterCorrE_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) (p : Expr OO_cka Γ' .bool) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cAfterCorrE L s p) ≤
      40 * (exprSizeW (ckaOpS B0) s + exprSizeW (ckaOpS B0) p) + 20 * bits L + 8000 := by
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cAfterCorrE, _root_.CryptoGames.SM.Engine.cLeakE,
    _root_.CryptoGames.SM.Engine.cCompInsertE, _root_.CryptoGames.SM.Engine.cCompSetE,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cGsMk,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.maxOptE, _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.pSet, _root_.CryptoGames.SM.boolEq,
    _root_.CryptoGames.SM.otherE, _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch,
    _root_.CryptoGames.SM.posIdx]

theorem cAuthOKE3_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (tLStar : Expr OO_cka Γ' (.opt .nat)) (tStar : Expr OO_cka Γ' .nat)
    (s : Expr OO_cka Γ' (_root_.CryptoGames.SM.Engine.cGsTy vpT)) :
    exprSizeW (ckaOpS B0) (_root_.CryptoGames.SM.Engine.cAuthOKE L (2 + 1) tLStar tStar s) ≤
      8 * (exprSizeW (ckaOpS B0) tLStar + exprSizeW (ckaOpS B0) tStar + exprSizeW (ckaOpS B0) s) +
        10 * bits L + 500 := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.cAuthOKE, _root_.CryptoGames.SM.Engine.cCanonE,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.validGuessE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.optNatEqE, _root_.CryptoGames.SM.ltOptE, _root_.CryptoGames.SM.leN,
    _root_.CryptoGames.SM.maxN, _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.receiverOfE]

theorem deliverEC_bucket_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho_sr Ho_cm Hs Hr L maxSkip : ℕ) (tL : Option ℕ)
    (hhk_sr : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_sr Hs Hr)
    (hhk_cm : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (_root_.CryptoGames.SM.Engine.esTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))) :
    compSizeW (ckaOpS B0) sS qS
      (_root_.CryptoGames.SM.Engine.deliverEC hk L maxSkip
        (_root_.CryptoGames.SM.Construction.bucketAuthCfgEC 1 tL) es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        Ho_sr + Ho_cm + Hr + 9 * bits L + 5 * bits maxSkip + 6000 := by
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ_dl0 : List (Ty S_cka) := .prod esT dlQ :: Γ'
  have hit := cInTransitE_sizeW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_dl0)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v0)) (_root_.CryptoGames.SM.otherE (.fst (.snd .v0)))
    (.snd (.snd .v0))
  have hvr := vRecvC_sizeW_le _ Ho_sr Hs Hr hhk_sr (Γ' := _root_.CryptoGames.SM.Engine.cRecTy :: Γ_dl0)
    (_root_.CryptoGames.SM.Engine.esH (.fst .v1)) (_root_.CryptoGames.SM.Engine.esG (.fst .v1))
    (.fst (.snd .v1))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v1))) (.fst (.snd .v1)))
    (.snd (.snd .v1)) (.some .v0)
  have hcm := commitEC_sizeW_le _ Ho_cm Hs Hr L hhk_cm
    (Γ' := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: _root_.CryptoGames.SM.Engine.cRecTy :: Γ_dl0)
    (_root_.CryptoGames.SM.Engine.esSetH (.fst .v4) (.snd .v2))
    (_root_.CryptoGames.SM.Engine.esG (.fst .v4)) (.fst (.snd .v4))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v4))) (.fst (.snd .v4)))
    (.fst .v0) (_root_.CryptoGames.SM.Engine.cRecPos .v3)
  change compSizeW (ckaOpS B0) sS qS (_root_.CryptoGames.SM.Engine.vRecvC hk _ _ _ _ _ _) ≤ _ at hvr
  change compSizeW (ckaOpS B0) sS qS (_root_.CryptoGames.SM.Engine.commitEC hk L _ _ _ _ _ _) ≤ _ at hcm
  simp only [_root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
    _root_.CryptoGames.SM.Engine.esSetH, _root_.CryptoGames.SM.Engine.esMk,
    _root_.CryptoGames.SM.Engine.esAbort, _root_.CryptoGames.SM.Engine.cGsSt,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.pGet,
    _root_.CryptoGames.SM.otherE, rdsl_sizeW, Nat.reduceAdd] at hit hvr hcm
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.deliverEC, _root_.CryptoGames.SM.Engine.cCompContainsE,
    _root_.CryptoGames.SM.Engine.cChallContainsE, _root_.CryptoGames.SM.Engine.cMustBeCorrectE,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.Engine.esSetG, _root_.CryptoGames.SM.Engine.esSetH,
    _root_.CryptoGames.SM.Engine.cGsMk, _root_.CryptoGames.SM.Engine.cGsSetWin,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.Engine.cRecPos, _root_.CryptoGames.SM.Engine.cRecMsg,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.otherE,
    _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.maxAccGet, _root_.CryptoGames.SM.posEq,
    _root_.CryptoGames.SM.boolEq, _root_.CryptoGames.SM.posSender, _root_.CryptoGames.SM.posEpoch,
    _root_.CryptoGames.SM.posIdx, ckaOpS, Bool.false_eq_true, ↓reduceIte]

theorem injectEC_bucket_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho_sr Ho_cm Hs Hr L qep : ℕ) (tL : Option ℕ)
    (hhk_sr : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_sr Hs Hr)
    (hhk_cm : HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho_cm Hs Hr)
    {Γ'} (es : Expr OO_cka Γ'
      (_root_.CryptoGames.SM.Engine.esTy (@_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (_root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E))) :
    compSizeW (ckaOpS B0) sS qS
      (_root_.CryptoGames.SM.Engine.injectEC hk L (2 + 1) qep
        (_root_.CryptoGames.SM.Construction.bucketAuthCfgEC 1 tL) es arg) ≤
      6 * (exprSizeW (ckaOpS B0) es + exprSizeW (ckaOpS B0) arg) +
        Ho_sr + Ho_cm + Hr + 10 * bits L + 4 * bits qep + 6 * bits (tL.getD 0) + 6000 := by
  have hbq1 := bits_succ_le qep
  let vpT := @_root_.CryptoGames.SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
  let esT := _root_.CryptoGames.SM.Engine.esTy vpT hsT
  let hdrCtT := _root_.CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
  let dlQ : Ty S_cka := .prod .bool hdrCtT
  let decT : Ty S_cka := .prod vpT (.prod .nat (.prod .nat (.base .msg)))
  let Γ_ij0 : List (Ty S_cka) := .prod esT dlQ :: Γ'
  let Γ_ij1 : List (Ty S_cka) := decT :: .opt decT :: .prod (.opt (.opt decT)) hsT :: Γ_ij0
  have hit := cInTransitE_sizeW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_ij0)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v0)) (_root_.CryptoGames.SM.otherE (.fst (.snd .v0)))
    (.snd (.snd .v0))
  have hvr := vRecvC_sizeW_le _ Ho_sr Hs Hr hhk_sr (Γ' := Γ_ij0)
    (_root_.CryptoGames.SM.Engine.esH (.fst .v0)) (_root_.CryptoGames.SM.Engine.esG (.fst .v0))
    (.fst (.snd .v0))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v0))) (.fst (.snd .v0)))
    (.snd (.snd .v0)) .none
  have htrv := cTrivialE3_sizeW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) (vpT := vpT) B0 L (Γ' := Γ_ij1)
    (_root_.CryptoGames.SM.Engine.esG (.fst .v3))
    (.pair (_root_.CryptoGames.SM.otherE (.fst (.snd .v3)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  have hcm := commitEC_sizeW_le _ Ho_cm Hs Hr L hhk_cm (Γ' := Γ_ij1)
    (_root_.CryptoGames.SM.Engine.esSetH (.fst .v3) (.snd .v2))
    (_root_.CryptoGames.SM.Engine.esG (.fst .v3)) (.fst (.snd .v3))
    (_root_.CryptoGames.SM.pGet (_root_.CryptoGames.SM.Engine.cGsSt (_root_.CryptoGames.SM.Engine.esG (.fst .v3))) (.fst (.snd .v3)))
    (.fst .v0) (.pair (_root_.CryptoGames.SM.otherE (.fst (.snd .v3)))
      (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
  change compSizeW (ckaOpS B0) sS qS (_root_.CryptoGames.SM.Engine.vRecvC hk _ _ _ _ _ _) ≤ _ at hvr
  change compSizeW (ckaOpS B0) sS qS (_root_.CryptoGames.SM.Engine.commitEC hk L _ _ _ _ _ _) ≤ _ at hcm
  have hvg := validGuessE3_sizeW_le (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
    (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
    (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
    (lam := lam) (defaultE := defaultE) B0 tL (Γ' := Γ_ij1) (.fst (.snd .v0))
  simp only [_root_.CryptoGames.SM.Engine.esG, _root_.CryptoGames.SM.Engine.esH,
    _root_.CryptoGames.SM.Engine.esSetH, _root_.CryptoGames.SM.Engine.esMk,
    _root_.CryptoGames.SM.Engine.esAbort, _root_.CryptoGames.SM.Engine.cGsSt,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.otherE,
    rdsl_sizeW, Nat.reduceAdd] at hit hvr htrv hcm hvg
  rdsl_sizeW_le [_root_.CryptoGames.SM.Engine.injectEC,
    _root_.CryptoGames.SM.Construction.bucketAuthCfgEC,
    _root_.CryptoGames.SM.Engine.cSafeInjE, _root_.CryptoGames.SM.healedByE,
    _root_.CryptoGames.SM.Engine.esMk, _root_.CryptoGames.SM.Engine.esG,
    _root_.CryptoGames.SM.Engine.esH, _root_.CryptoGames.SM.Engine.esAbort,
    _root_.CryptoGames.SM.Engine.esSetG, _root_.CryptoGames.SM.Engine.esSetH,
    _root_.CryptoGames.SM.Engine.cGsMk, _root_.CryptoGames.SM.Engine.cGsSetWin,
    _root_.CryptoGames.SM.Engine.cGsSt, _root_.CryptoGames.SM.Engine.cGsB,
    _root_.CryptoGames.SM.Engine.cGsWin, _root_.CryptoGames.SM.Engine.cGsEpoch,
    _root_.CryptoGames.SM.Engine.cGsIdx, _root_.CryptoGames.SM.Engine.cGsTL,
    _root_.CryptoGames.SM.Engine.cGsTrans, _root_.CryptoGames.SM.Engine.cGsChall,
    _root_.CryptoGames.SM.Engine.cGsComp, _root_.CryptoGames.SM.Engine.cGsMaxAcc,
    _root_.CryptoGames.SM.Engine.cGsLeaks, _root_.CryptoGames.SM.Engine.cGsCorrs,
    _root_.CryptoGames.SM.orE, _root_.CryptoGames.SM.isSomeE, _root_.CryptoGames.SM.otherE,
    _root_.CryptoGames.SM.pGet, _root_.CryptoGames.SM.leN, _root_.CryptoGames.SM.minN]

theorem HooksSizeBounded.strip_sr {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT} {Ho Hs Hr : ℕ}
    (h : HooksSizeBounded B0 sS qS hk Ho Hs Hr) (hHo : 4 ≤ Ho) :
    HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho Hs Hr :=
  ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, h.startRecv_le, h.fsSend_le, h.fsRecv_le, h.commit_le,
    fun _ _ _ _ => by rdsl_sizeW_le⟩

theorem HooksSizeBounded.strip_cm {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : _root_.CryptoGames.SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT} {Ho Hs Hr : ℕ}
    (h : HooksSizeBounded B0 sS qS hk Ho Hs Hr) (hHo : 4 ≤ Ho) :
    HooksSizeBounded B0 sS qS { hk with
      startSend := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      startRecv := fun h _ _ _ _ _ _ => .ret (.pair .none h),
      reveal := fun h _ _ _ => .ret (.pair .none h) } Ho Hs Hr :=
  ⟨fun _ _ _ _ _ _ _ => by rdsl_sizeW_le, fun _ _ _ _ _ _ _ => by rdsl_sizeW_le,
    h.fsSend_le, h.fsRecv_le, h.commit_le, fun _ _ _ _ => by rdsl_sizeW_le⟩

end GenericEngine

end Computational.Proofs.SessionCostedFig8.CostWEngine
