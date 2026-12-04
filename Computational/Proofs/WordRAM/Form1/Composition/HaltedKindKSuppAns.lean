/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `kOpTag` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`compKindAnsPred`, `e2eOpGuardCap`, `e2eOpCod_adm` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
-- proof-setup: allow-public-import (`isNonHmacE2EOp` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2
-- proof-setup: allow-public-import (`hwPos`, `compKindIface` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
-- proof-setup: allow-public-import (`layEnc` in exported statements)
public import Computational.Proofs.WordRAM.Native.Layout
-- proof-setup: allow-public-import (`adm_noTbl` in exported statements)
public import Computational.Proofs.WordRAM.Native.SessAnsBridge
-- proof-setup: allow-public-import (`sLay` in exported statements)
public import Computational.Proofs.WordRAM.Native.SessLay
-- proof-setup: allow-public-import (`ofCapAndNat` in exported statements)
public import Computational.Proofs.WordRAM.Session.SessLiftSOK
-- proof-setup: allow-public-import (`Sat` in exported statements)
public import Computational.Proofs.WordRAM.Compile.NatRange

/-!
# `KESuppNF.tabledOp` at `compKindAnsPred` (`HaltedKindKSuppAns`, #66 Track B)

Untrusted, proofs only. `KESuppNF.tabledOp` specialised to `A := compKindAnsPred … cap` and
`hw := hwPos hWin`. The continuation premise receives, for every guarded answer `y` of a tabled
op `o` with `isNonHmacE2EOp o = true`, the layout bound `|layEnc y| ≤ e2eOpGuardCap ℓ o` and the
matching `Sat` fact. Both come from `compKindAnsPred_sat_op`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface
  keyIndRdec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpCod_adm
  e2eOpGuardCap shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compKindAnsPred_sat_op)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KESuppNF KESuppNF.tabledOp
  KSuppNF KSuppNF.query_pure kOpTag)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

/-- **`KESuppNF.tabledOp_ans`**: `KESuppNF.tabledOp` at `A := compKindAnsPred … cap`. The
continuation gets the guarded answer `y` together with
`isNonHmacE2EOp o = true → |layEnc y| ≤ e2eOpGuardCap ℓ o ∧ Sat … y`. -/
theorem KESuppNF.tabledOp_ans (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y,
      (isNonHmacE2EOp o = true →
        (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
              (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o ∧
        Sat (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
          (ofCapAndNat (e2eOpGuardCap ℓ o) 0
            ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))) y) →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval
        (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P (.op o a) R :=
  KESuppNF.tabledOp (hw := hwPos hWin) o ho a hpost ha fun ρ x hP hRa y hA =>
    h ρ x hP hRa y fun hnh => compKindAnsPred_sat_op MP hWin o ho hnh x y hA

/-- **`KESuppNF.tabledOp_len`**: the length-only form of `KESuppNF.tabledOp_ans`. -/
theorem KESuppNF.tabledOp_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (o : (KO).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (a : Expr KO Γ ((KO).dom o))
    (hpost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ))
    {Ra : Env Γ → ((KO).dom o).denote → Prop} {R : Env Γ → ((KO).cod o).denote → Prop}
    (ha : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P a Ra)
    (h : ∀ ρ x, P ρ → Ra ρ x → ∀ y,
      (isNonHmacE2EOp o = true →
        (layEnc (aEnc ℓ Pt)
            (sLay ℓ Pt ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩)))
              (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o) →
      R ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval
        (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P (.op o a) R :=
  KESuppNF.tabledOp_ans hWin o ho a hpost ha fun ρ x hP hRa y hy =>
    h ρ x hP hRa y fun hnh => (hy hnh).1

set_option hygiene false in
/-- Local abbreviation for the source interface (section-variable capture). -/
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

omit [Inhabited Pt] [Zero Pt] in
/-- **`KSuppNF.query_keyInd`**: a pure-argument `.keyInd` query under
`A := compKindAnsPred … cap`. The continuation gets `|encode (keyIndRdec y)| ≤ cap`
(`= |layEnc (keyIndRespLay) y|`, by `keyIndRespLay_layEnc`). Any `hw` works. -/
theorem KSuppNF.query_keyInd {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (e : Expr KO Γ ((KI).dom .keyInd)) (he : ExprOps IsPureE2EOp e)
    {R : Env Γ → ((KI).cod .keyInd).denote → Prop}
    (h : ∀ ρ, P ρ → ∀ y, (BitCodec.encode (keyIndRdec y)).length ≤ cap → R ρ y) :
    KSuppNF S ℓ MP w hw (compKindAnsPred S ℓ Pt MP w hw cap) P
      (Comp.query (I := KI) .keyInd e) R :=
  KSuppNF.query_pure .keyInd e he fun ρ hp y hA => by
    dsimp only [compKindAnsPred] at hA
    exact h ρ hp y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
