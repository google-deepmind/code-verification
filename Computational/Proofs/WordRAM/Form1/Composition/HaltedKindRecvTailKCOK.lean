/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `compKindQueryCode17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`ArmShpIn`, `ArmShpPost` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp
-- proof-setup: allow-public-import (`GsTransWF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef
-- proof-setup: allow-public-import (`DlArmKCOK`, `IjArmKCOK`, `CrArmKCOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK
-- proof-setup: allow-public-import (`DrReceiveKCOK`, `drReceiveBudget17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK
-- proof-setup: allow-public-import (`SpqrRecvKCOKStmt` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK
-- proof-setup: allow-public-import (`dlCB` in exported `ijArmBudget17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK
-- proof-setup: allow-public-import (`KESuppNF` in exported `recvTailKCOK_armShpPost`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`hwFour` in exported `compKindQueryCode17` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`X25519Pt` in exported Regime A/B witnesses)
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Receive-Tail `KCOK` Glue (`HaltedKindRecvTailKCOK`, `#67`)

Untrusted, proofs only. Defines `RecvTailCtLe` and `RecvTailKCOK` (verbatim match for H-B's
`HaltedKindH7AsmStep`), proves the generic 3-arm max-glue `recvTailKCOK_of_arms` from `DlArmKCOK` +
`IjArmKCOK` + `CrArmKCOK`, upgrades the postcondition to `ArmShpPost ℓ k` via
`HaltedKindStepShpRecvTail.recvTailShp_full`, and provides the `compKindQueryCode17` specialization
(`ijArmKCOK_xq17`, `recvTailKCOK_xq17_of_dl`, and `kindXS` numeric closers) plus Regime A / Regime B
witnesses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrRecvTailC
  smRecvTailTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK (crArmKCOK_of_hPt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveKCOK (drReceiveBudget17
  drReceiveKCOK_xq17 drReceive_hPt_x25519_witness)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsTransWFDef (GsTransWF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK (ijArmKCOK_of rk_isSome)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindInTransitKCOK (dlCB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrRecvKCOKStmt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (CrArmKCOK DlArmKCOK
  IjArmKCOK gsTransWF_cost_regimeA)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShp (ArmShpIn ArmShpPost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepShpRecvTail (recvTailShp_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp (xq17_io_op_cap_le
  xqOpK_checkRatchetKeyOnCurve)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy
  sessDom_noTbl sessOpTagBits)

/-! ## §1. `RecvTailCtLe` and `RecvTailKCOK` Statements (Verbatim Match for `HaltedKindH7AsmStep`) -/

/-- Ciphertext bound of a receive-tail argument: the `B 32` ciphertext of the deliver / inject
payload has `aEnc` length `≤ Wc` (no constraint on the corr payload). -/
@[expose] def RecvTailCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (smRecvTailTy ℓ Pt).denote → Prop
  | .inl x => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inl x) => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inr _) => True

section Stmts

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)

set_option hygiene false in
local notation "KO" => _root_.ReductionDsl.atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- **Receive-tail** `KCOK` (`recvTailC` of the step ops is `haltedDrRecvTailC … q qep`). -/
@[expose] def RecvTailKCOK (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt))
    (tailE : Expr KO Γ (smRecvTailTy ℓ Pt)) (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (Bin + BRt ℓ q qep Wc)

end Stmts

/-! ## §2. Max-Glue `recvTailKCOK_of_arms` & `ArmShpPost` Upgrade -/

/-- Max budget of the three receive-tail arms (`Dl`, `Ij`, `Cr`). -/
@[expose] def recvTailBudget (BDl : ℕ → ℕ → ℕ → ℕ) (BIj : ℕ → ℕ → ℕ → ℕ → ℕ)
    (BCr : ℕ → ℕ → ℕ) (ℓ q qep Wc : ℕ) : ℕ :=
  max (BDl ℓ q Wc) (max (BIj ℓ q qep Wc) (BCr ℓ q))

section Glue

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w : ℕ}
  {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

/-- **`RecvTailKCOK` from `DlArmKCOK`, `IjArmKCOK`, and `CrArmKCOK`.** -/
theorem recvTailKCOK_of_arms
    {BDl : ℕ → ℕ → ℕ → ℕ} {BIj : ℕ → ℕ → ℕ → ℕ → ℕ} {BCr : ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BDl)
    (hIj : IjArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BIj)
    (hCr : CrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BCr) :
    RecvTailKCOK S ℓ Pt MP w hWin cap qc Q_dom (recvTailBudget BDl BIj BCr) := by
  intro k q qep Wc hcap hk hFq hFc Γ P gsE shE tailE Bin hin
  have hFq_dl : Fits w (q + k + 2 ^ 33) := by
    simp only [Fits] at hFq ⊢; omega
  let BR := recvTailBudget BDl BIj BCr ℓ q qep Wc
  have hDlLe : 0 + BDl ℓ q Wc ≤ BR := by
    dsimp only [BR]; unfold recvTailBudget; omega
  have hIjLe : 0 + BIj ℓ q qep Wc ≤ BR := by
    dsimp only [BR]; unfold recvTailBudget; omega
  have hCrLe : 0 + BCr ℓ q ≤ BR := by
    dsimp only [BR]; unfold recvTailBudget; omega
  unfold haltedDrRecvTailC
  refine KCOK.conseq
    (KCOK.bind
      (Qa := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
        (smRecvTailTy ℓ Pt)).denote) =>
        ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2)
      (Qb := fun _ _ => True)
      (Bc := Bin) (Bk := 0 + BR)
      (KCOK.ret hin)
      ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [BR]; omega)
  have hp1 : ExprOps IsPureE2EOp
      (Expr.snd .v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
        (smRecvTailTy ℓ Pt)) := by
    simp [ExprOps, Expr.v0]
  refine KCOK.caseSum_pure hp1
    (Qe := fun _ (s1 : (smRecvTailTy ℓ Pt).denote) => RecvTailCtLe ℓ Pt Wc s1)
    (Q := fun _ _ => True)
    (Be := 0) (Bbody := BR)
    (KEOK.struct (B := 0) _ rfl fun ρ1 h => by
      rcases ρ1 with _ | ⟨x0, _⟩
      dsimp only [Expr.v0, Expr.eval, Env.get]
      exact h.2.2.2)
    ?_ ?_
  · refine KCOK.conseq
      (hDl k q Wc hcap hk hFq_dl hFc _ _ (.fst (.fst .v1)) (.snd (.fst .v1)) .v0 0
        (KEOK.struct _ rfl fun ρ2 h => by
          rcases ρ2 with _ | ⟨dl, _ | ⟨x0, _⟩⟩
          dsimp only [Expr.v0, Expr.v1, Expr.eval, Env.get]
          exact ⟨h.1.2.1, h.2, h.1.2.2.1⟩))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hDlLe
  · have hp2 : ExprOps IsPureE2EOp
        (Expr.v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Ty.sum (.prod .bool (B 32)) .bool ::
            Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
          (Ty.sum (.prod .bool (B 32)) .bool)) := by
      simp [ExprOps, Expr.v0]
    refine KCOK.conseq
      (KCOK.caseSum_pure hp2
        (Qe := fun _ (s2 : (Ty.sum (.prod .bool (B (ℓ := ℓ) (Pt := Pt) 32)) .bool).denote) =>
          RecvTailCtLe ℓ Pt Wc (.inr s2))
        (Q := fun _ _ => True)
        (Be := 0) (Bbody := BR)
        (KEOK.struct (B := 0) _ rfl fun ρ2 h => by
          rcases ρ2 with _ | ⟨s2, _⟩
          dsimp only [Expr.v0, Expr.eval, Env.get]
          exact h.2)
        ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
    · refine KCOK.conseq
        (hIj k q qep Wc hcap hk hFq hFc _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
          (KEOK.struct _ rfl fun ρ3 h => by
            rcases ρ3 with _ | ⟨ij, _ | ⟨_, _ | ⟨x0, _⟩⟩⟩
            dsimp only [Expr.v0, Expr.v2, Expr.eval, Env.get]
            exact ⟨h.1.1.2.1, h.2, h.1.1.2.2.1⟩))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hIjLe
    · refine KCOK.conseq
        (hCr k q hcap hk hFq_dl _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
          (KEOK.struct _ rfl fun ρ3 h => by
            rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨x0, _⟩⟩⟩
            dsimp only [Expr.v0, Expr.v2, Expr.eval, Env.get]
            exact h.1.1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) hCrLe

/-- **Postcondition upgrade to `ArmShpPost ℓ k`**: combines `RecvTailKCOK` with
`HaltedKindStepShpRecvTail.recvTailShp_full`. -/
theorem recvTailKCOK_armShpPost
    {BRt : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hRt : RecvTailKCOK S ℓ Pt MP w hWin cap qc Q_dom BRt)
    (k q qep Wc : ℕ) (hcap : cap ≤ 2 ^ 17) (hk : k + 1 ≤ 2 ^ 144)
    (hFq : Fits w (q + qep + k + 2 ^ 33)) (hFc : Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (tailE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smRecvTailTy ℓ Pt))
    {Bin : ℕ}
    (hShpIn : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ)
      (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2))
    (hin : KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) Bin) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ y => ArmShpPost ℓ k y) (Bin + BRt ℓ q qep Wc) := by
  have h1 := hRt k q qep Wc hcap hk hFq hFc Γ P gsE shE tailE Bin hin
  have h2 := recvTailShp_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hWin := hWin)
    (cap := cap) k q qep hcap hk Γ
    (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ)
    gsE shE tailE hShpIn
  unfold KCOK at h1 ⊢
  exact {
    sok := {
      fits := h1.sok.fits
      post := fun ρ hP hρ y hy => h2 ρ ⟨hP, hρ⟩ y hy
      dyn := h1.sok.dyn
    }
    qfit := h1.qfit
  }

end Glue

/-! ## §3. Closed `compKindQueryCode17` Specializations & Handle-Fuel Closers -/

/-- Closed `checkRatchetKeyOnCurve` query budget at `compKindQueryCode17` for ciphertext length `≤ Wc`. -/
@[expose] def BqRk17 (ℓ Wc : ℕ) : ℕ :=
  54 * Wc + 3400 * ℓ + 12355729

/-- Closed `IjArmKCOK` budget at `compKindQueryCode17`. -/
@[expose] def ijArmBudget17 (ℓ q _qep Wc : ℕ) : ℕ :=
  q * dlCB (2 * ℓ + 130000) + BqRk17 ℓ Wc + 6 + drReceiveBudget17 ℓ Wc

/-- Closed `CrArmKCOK` budget. -/
@[expose] def crArmBudget17 (_ℓ q : ℕ) : ℕ :=
  27200 * (75 * q + 1000)

theorem ijArmBudget17_eq (ℓ q qep Wc : ℕ) :
    ijArmBudget17 ℓ q qep Wc =
      q * dlCB (2 * ℓ + 130000) + 255 * Wc + 13664 * ℓ + 136181521059 := by
  unfold ijArmBudget17 BqRk17 drReceiveBudget17
  omega

/-- Closed `Ij` arm closer against P7's `51000 * (346 * q + 4275000)` + `255 * Wc` (`≤ 285 * Wc`). -/
theorem ijArmBudget17_close_le {ℓ q qep Wc : ℕ} (hℓ : ℓ ≤ 999999) :
    ijArmBudget17 ℓ q qep Wc ≤ 51000 * (346 * q + 4275000) + 255 * Wc := by
  rw [ijArmBudget17_eq]
  have hcb : dlCB (2 * ℓ + 130000) ≤ 51000 * 82 :=
    gsTransWF_cost_regimeA ℓ (by omega)
  have hq : q * dlCB (2 * ℓ + 130000) ≤ q * (51000 * 82) :=
    Nat.mul_le_mul_left q hcb
  omega

/-- Closed `Cr` arm closer against P7's `51000 * (346 * q + 4275000)`. -/
theorem crArmBudget17_close_le {ℓ q : ℕ} :
    crArmBudget17 ℓ q ≤ 51000 * (346 * q + 4275000) := by
  unfold crArmBudget17
  omega

/-- **Combined receive-tail closer against `51000 * h + 285 * (Wc + 1)` (`kindXS h Wc`)**:
when `BDl ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc` (P4b's `dlArmB_close_le`) and
`346 * q + 4275000 ≤ h`, `recvTailBudget BDl ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤
51000 * (346 * q + 4275000) + 255 * Wc` (leaving `30 * Wc` + glue constant room). -/
theorem recvTailBudget17_close_le {BDl : ℕ → ℕ → ℕ → ℕ} {ℓ q qep Wc : ℕ}
    (hℓ : ℓ ≤ 999999)
    (hDl : BDl ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc) :
    recvTailBudget BDl ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤
      51000 * (346 * q + 4275000) + 255 * Wc := by
  have hIj := ijArmBudget17_close_le (q := q) (qep := qep) (Wc := Wc) hℓ
  have hCr := crArmBudget17_close_le (ℓ := ℓ) (q := q)
  unfold recvTailBudget
  omega

private abbrev rkAOp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :
    (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
  Sum.inl (Sum.inr _root_.ReductionDsl.AtomicCurveCheckOp.checkRatchetKeyOnCurve)

private abbrev rkKTag (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) :
    (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag :=
  .inl (.inl ⟨rkAOp ℓ MP, rk_isSome (S := S) MP⟩)

private theorem toQ_checkRatchetKeyOnCurve_le (S : Setup) (ℓ w Wc : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : (B (ℓ := ℓ) (Pt := Pt) 32).denote)
    (hx : (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (rkKTag S ℓ Pt MP w hWin) x)).length ≤ Wc + 64 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (rkAOp ℓ MP)
    (rk_isSome (S := S) MP) rfl x)
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
    (rkKTag S ℓ Pt MP w hWin) x)).length ≤ Wc + 64
  refine (le_of_eq hb.symm).trans ?_
  refine (le_of_eq (congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve))
    (sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)) rfl x))).trans ?_
  rw [List.length_append]
  have hpre : (([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve))).length ≤ 22 := by
    have ht := sessOpTagBits_len_le (.curve .checkRatchetKeyOnCurve) rfl
    rw [List.length_append]; show 2 + _ ≤ 22; omega
  have hdom : (((sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)).bitCodec
      (sessDom_noTbl (.curve .checkRatchetKeyOnCurve))).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x).length := rfl
  rw [hdom]
  omega

/-- Closed `IjArmKCOK` at `compKindQueryCode17` from `SpqrRecvKCOKStmt`. -/
theorem ijArmKCOK_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)) :
    IjArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      ijArmBudget17 := by
  intro k q qep Wc hcap hk hFq hFc Γ P gsE shE argE Bin hin
  have hcap30 : cap ≤ 2 ^ 30 := hcap.trans (by decide)
  have hℓ6 : ℓ < 10 ^ 6 := by omega
  have hDr := drReceiveKCOK_xq17 S ℓ w cap Pt MP hWin hℓ hcap30 hPt hSpqr
  have hqRk : ∀ Wc' (x : (B (ℓ := ℓ) (Pt := Pt) 32).denote),
      (aEnc ℓ Pt (.bytes 32) x).length ≤ Wc' →
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (rkKTag S ℓ Pt MP w hWin) x + 6 ≤ BqRk17 ℓ Wc' ∧
        (fun _ _ => True) (rkKTag S ℓ Pt MP w hWin) x := by
    intro Wc' x hx
    refine ⟨?_, trivial⟩
    have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin (rkAOp ℓ MP)
      (rk_isSome (S := S) MP) rfl x
    rw [xqOpK_checkRatchetKeyOnCurve] at h1
    have hlen := toQ_checkRatchetKeyOnCurve_le S ℓ w Wc' Pt MP hWin x hx
    dsimp only [rkKTag] at hlen ⊢
    have hm := Nat.mul_le_mul_left 54 hlen
    unfold BqRk17; omega
  exact ijArmKCOK_of (drReceiveBudget17 ℓ) (BqRk17 ℓ) hℓ6 hqRk hPt hDr
    k q qep Wc hcap hk hFq hFc Γ P gsE shE argE Bin hin

/-- Closed `RecvTailKCOK` at `compKindQueryCode17` from `DlArmKCOK` and `SpqrRecvKCOKStmt`. -/
theorem recvTailKCOK_xq17_of_dl (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {BDl : ℕ → ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) BDl)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)) :
    RecvTailKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True)
      (recvTailBudget BDl ijArmBudget17 crArmBudget17) :=
  recvTailKCOK_of_arms hDl (ijArmKCOK_xq17 S ℓ Pt MP w hWin cap hℓ hPt hSpqr)
    (crArmKCOK_of_hPt hPt)

/-! ## §4. Regime A (`w = 64`, `n = 2 ^ 20`, `ℓ ≤ 999999`) & Regime B (`w = 192`, `n = 2 ^ 130`, `ℓ = 999999`) Witnesses -/

/-- **Parametric Regime A witness** (`w = 64`, `n = 2 ^ 20`, `ℓ ≤ 999999`, incl. `ℓ = 999999`). -/
theorem recvTail_regimeA_witness_of_le (ℓ : ℕ) (hℓ : ℓ ≤ 999999) :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 20 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 33) ∧
    Fits 64 (16 * 64 * ((2 ^ 20 + 18 * ℓ + 2 ^ 28 + 2 ^ 23) + 4 * ℓ + 2 ^ 23)) ∧
    ijArmBudget17 ℓ (2 ^ 20) (2 ^ 20) 18875319 ≤
      51000 * (346 * 2 ^ 20 + 4275000) + 255 * 18875319 ∧
    crArmBudget17 ℓ (2 ^ 20) = 2139122240000 := by
  refine ⟨drReceive_hPt_x25519_witness, le_rfl, by decide, by unfold Fits; decide, ?_,
    ijArmBudget17_close_le hℓ, by unfold crArmBudget17; decide⟩
  unfold Fits; omega

/-- **Closed `0`-binder Regime A witness** (`w = 64`, `n = 2 ^ 20`, `ℓ = 999999`). -/
theorem recvTail_regimeA_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 20 + 1 : ℕ) ≤ 2 ^ 144 ∧
    Fits 64 (2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 33) ∧
    Fits 64 (16 * 64 * ((2 ^ 20 + 18 * 999999 + 2 ^ 28 + 2 ^ 23) + 4 * 999999 + 2 ^ 23)) ∧
    ijArmBudget17 999999 (2 ^ 20) (2 ^ 20) 18875319 ≤
      51000 * (346 * 2 ^ 20 + 4275000) + 255 * 18875319 ∧
    crArmBudget17 999999 (2 ^ 20) = 2139122240000 :=
  recvTail_regimeA_witness_of_le 999999 le_rfl

/-- **Closed `0`-binder Regime B witness** (`w = 192`, `n = 2 ^ 130`, `k + 1 ≤ 2 ^ 144`,
`ℓ = 999999`). -/
theorem recvTail_regimeB_witness :
    (∀ p : CryptoGames.RFC7748.X25519Pt, (BitCodec.encode p).length ≤ 768) ∧
    (2 ^ 17 : ℕ) ≤ 2 ^ 17 ∧
    (2 ^ 144 : ℕ) ≤ 2 ^ 144 ∧
    Fits 192 (2 ^ 130 + 2 ^ 130 + (2 ^ 144 - 1) + 2 ^ 33) ∧
    Fits 192 (16 * 192 * ((2 ^ 130 + 18 * 999999 + 2 ^ 28 + 2 ^ 23) + 4 * 999999 + 2 ^ 23)) ∧
    ijArmBudget17 999999 (2 ^ 130) (2 ^ 130) (2 ^ 130) ≤
      51000 * (346 * 2 ^ 130 + 4275000) + 255 * 2 ^ 130 :=
  ⟨drReceive_hPt_x25519_witness, le_rfl, le_rfl, by unfold Fits; decide,
    by unfold Fits; decide, ijArmBudget17_close_le (by decide)⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
