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
-- proof-setup: allow-public-import (`KESuppNF` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`hwFour` in exported `compKindQueryCode17` signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`ShortAnsWitness` re-export)
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCrArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindIjArmKCOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindXQSharp
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Receive-Tail `KCOK` Glue (`HaltedKindRecvTailKCOK`, `#67`)

Untrusted, proofs only. Defines `RecvTailCtLe`, `RecvTailKCOK`, `recvTailBudget`, `BqRk17`,
`ijArmBudget17`, `crArmBudget17`, and proves `recvTailBudget17_close_le` and
`recvTailKCOK_xq17_of_dl`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface)
open E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy haltedDrRecvTailC smRecvTailTy)
open E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open WordRAM.Compile.CodeSizeDepth (ExprOps)
open WordRAM.Compile.ExtAssembleC (QueryCode)
open WordRAM.Native.PqLay (aEnc)
open WordRAM.Native.SessQuerySer (prefixedFlatSer_bits regQ_ge13 sessDomTy sessDom_noTbl
  sessOpTagBits)
open CompQuerySer (e2eOpSer_bits sessOpTagBits_len_le)
open HaltedKindCrArmKCOK (crArmKCOK_of_hPt)
open HaltedKindDrReceiveKCOK (drReceiveBudget17 drReceiveKCOK_xq17)
open HaltedKindDrSimSOKD (KCOK.bind KCOK.caseSum_pure KCOK.conseq KCOK.ret KEOK.caseSum
  KEOK.conseq)
open HaltedKindGsTransWFDef (GsTransWF)
open HaltedKindIjArmKCOK (ijArmKCOK_of rk_isSome)
open HaltedKindInTransitKCOK (dlCB)
open HaltedKindKiQueryOkKEOKRo (KEOK.struct)
open HaltedKindSimExpr (KCOK KEOK KEOK.pair compKindQueryCode17)
open HaltedKindSpqrRecvKCOK (SpqrRecvKCOKStmt)
open HaltedKindStepKCOK (CrArmKCOK DlArmKCOK IjArmKCOK gsTransWF_cost_regimeA)
open HaltedKindStepShp (ArmShpIn ArmShpPost)
open HaltedKindXQSharp (xq17_io_op_cap_le xqOpK_checkRatchetKeyOnCurve)
open HaltedQueryCodecInst (hwFour)
open Inst1 (compKindBij compKindIface e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open PureifyOps (IsPureE2EOp)

/-- Ciphertext bound of a receive-tail argument (`aEnc` length `≤ Wc` on deliver/inject). -/
@[expose] def RecvTailCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (smRecvTailTy ℓ Pt).denote → Prop
  | .inl x => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inl x) => (aEnc ℓ Pt (.bytes 32) x.2).length ≤ Wc
  | .inr (.inr _) => True

/-- **Receive-tail** `KCOK` (`haltedDrRecvTailC … q qep`). -/
@[expose] def RecvTailKCOK (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop)
    (BRt : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (k q qep Wc : ℕ), cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 → Fits w (q + qep + k + 2 ^ 33) →
  Fits w (16 * w * (Wc + 4 * ℓ + 2 ^ 23)) →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (gsAtomicTy ℓ Pt))
    (shE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (sessHTy ℓ Pt))
    (tailE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smRecvTailTy ℓ Pt))
    (Bin : ℕ),
    KEOK S ℓ w cap MP hWin qc Q_dom P (.pair (.pair gsE shE) tailE)
      (fun _ x => ArmShpIn ℓ k x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧ RecvTailCtLe ℓ Pt Wc x.2) Bin →
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)
      (fun _ _ => True) (Bin + BRt ℓ q qep Wc)

/-- Max budget of the three receive-tail arms (`Dl`, `Ij`, `Cr`). -/
@[expose] def recvTailBudget (BDl : ℕ → ℕ → ℕ → ℕ) (BIj : ℕ → ℕ → ℕ → ℕ → ℕ)
    (BCr : ℕ → ℕ → ℕ) (ℓ q qep Wc : ℕ) : ℕ :=
  max (BDl ℓ q Wc) (max (BIj ℓ q qep Wc) (BCr ℓ q))

/-- Closed `checkRatchetKeyOnCurve` query budget at `compKindQueryCode17`. -/
@[expose] def BqRk17 (ℓ Wc : ℕ) : ℕ := 54 * Wc + 3400 * ℓ + 12355729

/-- Closed `IjArmKCOK` budget at `compKindQueryCode17`. -/
@[expose] def ijArmBudget17 (ℓ q _qep Wc : ℕ) : ℕ :=
  q * dlCB (2 * ℓ + 130000) + BqRk17 ℓ Wc + 6 + drReceiveBudget17 ℓ Wc

/-- Closed `CrArmKCOK` budget. -/
@[expose] def crArmBudget17 (_ℓ q : ℕ) : ℕ := 27200 * (75 * q + 1000)

theorem ijArmBudget17_eq (ℓ q qep Wc : ℕ) :
    ijArmBudget17 ℓ q qep Wc =
      q * dlCB (2 * ℓ + 130000) + 255 * Wc + 13664 * ℓ + 136181521059 := by
  unfold ijArmBudget17 BqRk17 drReceiveBudget17; omega

/-- **Combined receive-tail closer against `51000 * h + 285 * (Wc + 1)` (`kindXS h Wc`).** -/
theorem recvTailBudget17_close_le {BDl : ℕ → ℕ → ℕ → ℕ} {ℓ q qep Wc : ℕ} (hℓ : ℓ ≤ 999999)
    (hDl : BDl ℓ q Wc ≤ 51000 * (346 * q + 4275000) + 201 * Wc) :
    recvTailBudget BDl ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤
      51000 * (346 * q + 4275000) + 255 * Wc := by
  have hq : q * dlCB (2 * ℓ + 130000) ≤ q * (51000 * 82) :=
    Nat.mul_le_mul_left q (gsTransWF_cost_regimeA ℓ (by omega))
  have hIj := ijArmBudget17_eq ℓ q qep Wc
  unfold recvTailBudget crArmBudget17; omega

private theorem recvTailKCOK_of_arms {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {BDl : ℕ → ℕ → ℕ → ℕ} {BIj : ℕ → ℕ → ℕ → ℕ → ℕ} {BCr : ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BDl)
    (hIj : IjArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BIj)
    (hCr : CrArmKCOK S ℓ Pt MP w hWin cap qc Q_dom BCr) :
    RecvTailKCOK S ℓ Pt MP w hWin cap qc Q_dom (recvTailBudget BDl BIj BCr) := by
  intro k q qep Wc hcap hk hFq hFc Γ P gsE shE tailE Bin hin
  have hFq_dl : Fits w (q + k + 2 ^ 33) := by simp only [Fits] at hFq ⊢; omega
  let BR := recvTailBudget BDl BIj BCr ℓ q qep Wc
  unfold haltedDrRecvTailC
  refine KCOK.conseq (KCOK.bind (Bc := Bin) (Bk := 0 + BR) (KCOK.ret hin) ?_)
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by dsimp only [BR]; omega)
  have hp1 : ExprOps IsPureE2EOp
      (Expr.snd .v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
        (smRecvTailTy ℓ Pt)) := by simp [ExprOps, Expr.v0]
  refine KCOK.caseSum_pure hp1 (Qe := fun _ s1 => RecvTailCtLe ℓ Pt Wc s1) (Q := fun _ _ => True)
    (Be := 0) (Bbody := BR)
    (KEOK.struct (B := 0) _ rfl fun ρ1 h => by rcases ρ1 with _ | ⟨_, _⟩; exact h.2.2.2) ?_ ?_
  · refine KCOK.conseq (hDl k q Wc hcap hk hFq_dl hFc _ _ (.fst (.fst .v1)) (.snd (.fst .v1)) .v0 0
      (KEOK.struct _ rfl fun ρ2 h => by
        rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.2.1, h.2, h.1.2.2.1⟩))
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by simp only [BR, recvTailBudget]; omega)
  · have hp2 : ExprOps IsPureE2EOp
        (Expr.v0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (Ty.sum (.prod .bool (B 32)) .bool ::
            Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ)
          (Ty.sum (.prod .bool (B 32)) .bool)) := by simp [ExprOps, Expr.v0]
    refine KCOK.conseq (KCOK.caseSum_pure hp2 (Qe := fun _ s2 => RecvTailCtLe ℓ Pt Wc (.inr s2))
        (Q := fun _ _ => True) (Be := 0) (Bbody := BR)
        (KEOK.struct (B := 0) _ rfl fun ρ2 h => by rcases ρ2 with _ | ⟨_, _⟩; exact h.2) ?_ ?_)
      (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)
    · refine KCOK.conseq (hIj k q qep Wc hcap hk hFq hFc _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
        (KEOK.struct _ rfl fun ρ3 h => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨h.1.1.2.1, h.2, h.1.1.2.2.1⟩))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by simp only [BR, recvTailBudget]; omega)
    · refine KCOK.conseq (hCr k q hcap hk hFq_dl _ _ (.fst (.fst .v2)) (.snd (.fst .v2)) .v0 0
        (KEOK.struct _ rfl fun ρ3 h => by
          rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h.1.1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by simp only [BR, recvTailBudget]; omega)

/-- Closed `RecvTailKCOK` at `compKindQueryCode17` from `DlArmKCOK` and `SpqrRecvKCOKStmt`. -/
theorem recvTailKCOK_xq17_of_dl (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {BDl : ℕ → ℕ → ℕ → ℕ}
    (hDl : DlArmKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True) BDl)
    (hSpqr : SpqrRecvKCOKStmt S ℓ w cap Pt MP hWin
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)) :
    RecvTailKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin))
      (fun _ _ => True) (recvTailBudget BDl ijArmBudget17 crArmBudget17) := by
  refine recvTailKCOK_of_arms hDl ?_ (crArmKCOK_of_hPt hPt)
  intro k q qep Wc hcap hk hFq hFc Γ P gsE shE argE Bin hin
  have hDr := drReceiveKCOK_xq17 S ℓ w cap Pt MP hWin hℓ (hcap.trans (by decide)) hPt hSpqr
  refine ijArmKCOK_of (drReceiveBudget17 ℓ) (BqRk17 ℓ) (by omega) (fun Wc' x hx => ⟨?_, trivial⟩)
    hPt hDr k q qep Wc hcap hk hFq hFc Γ P gsE shE argE Bin hin
  let opRk : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op :=
    .inl (.inr .checkRatchetKeyOnCurve)
  have h1 := xq17_io_op_cap_le S ℓ w Pt MP hWin opRk (rk_isSome (S := S) MP) rfl x
  rw [xqOpK_checkRatchetKeyOnCurve] at h1
  have hb := congrArg List.length (e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
    (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w opRk (rk_isSome (S := S) MP) rfl x)
  have hp := congrArg List.length (prefixedFlatSer_bits (w := w) regQ_ge13
    ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve))
    (sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)) rfl x)
  have ht := sessOpTagBits_len_le (.curve .checkRatchetKeyOnCurve) rfl
  have hdom : (((sessDomTy ℓ Pt (.curve .checkRatchetKeyOnCurve)).bitCodec
      (sessDom_noTbl (.curve .checkRatchetKeyOnCurve))).encode x).length =
      (aEnc ℓ Pt (.bytes 32) x).length := rfl
  have hlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨opRk, rk_isSome (S := S) MP⟩)) x)).length ≤ Wc' + 64 := by
    have hpre : ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve)).length ≤ 22 := by
      rw [List.length_append]
      exact Nat.add_le_add_left ht 2
    have hq : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (.inl (.inl ⟨opRk, rk_isSome (S := S) MP⟩)) x)).length =
        ([false, true] ++ sessOpTagBits (.curve .checkRatchetKeyOnCurve)).length +
        (aEnc ℓ Pt (.bytes 32) x).length :=
      hb.symm.trans (hp.trans (by rw [List.length_append, hdom]))
    omega
  have hm := Nat.mul_le_mul_left 54 hlen
  dsimp only [opRk] at h1 hm
  unfold BqRk17
  omega

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK
