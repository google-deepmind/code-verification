/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `PureBnd`, `isZeroWork`, `staticPureBound`, `SpqrQryOK`, `liftLet1E`, `snocAtomicE` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKProj
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKEOKSome
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Generic `KEOK` / `PureBnd` / Zero-Work / Tabled-Op Engine (`AutoCompHaltedKindKOK`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Provides reusable proof-producing
combinators used across `HaltedKind*`:

1. **§1. Extended Zero-Work Checker (`isZeroWork`, `KEOK.zeroWork`)**: covers all op-free
   expressions built from `.var`, `.unit`, `.bool`, `.none`, `.nil`, `.nat 0`, `.not`, `.fst`,
   `.snd`, `.inl`, `.inr`, `.some`, `.len`, `.tconst`, `.and`, `.eqN`, `.pair`, `.letE`, `.ite`,
   `.caseOpt`, `.caseSum` (`0` dynamic work, needs only `RAMWordWindow w`).
2. **§2. Compositional `PureBnd` Algebra**: `PureBnd` combinators for every pure expression
   constructor plus a universal `PureBnd.atomicOp` rule and ready-made leaves (`u32Lit`, `u8Lit`,
   `pbytesLen32`, `pbytesToBv256`, `idKeyOfPbytes`, `bv256ToBytes32`, `appendL_zeroWork`,
   `snocAtomic`).
3. **§3. Universal Tabled-Op & `liftLet1E` `KEOK` Rules**: `KEOK.tabledSimple` (1-shot rule for
   any non-HMAC tabled op with `postE = .var .zero`) and `KEOK.liftLet1`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp B BV128 BV256 BV512 Comp Env Expr IdKey Ops PB PK PU32 Sig Ty U8 U32 U64 Var
  atomicE2EOps atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr liftLet1E snocAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX foldrX_le_mul loopX loopX_le_mul)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.InlineGhostState (encode_identityKey_len)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (idk_len pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (bits_le_of_le_pow
  compUnInl_renameM fits_of_lt64 fits_opFitsK_of_le40 inlR_renameM kindOK_ret_unpack)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpGuardCap)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq KEOK.renExpr
  lowerKindE_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.query
  KindOK.ret compKindAnsPred_sat_op compKindAnsPred_valFitsW compOps_isPure_liftE_kind lowerKindE
  lowerKindE_pure lowerKindE_tabledOp pureifyComp pureifyExpr pureifyExpr_eval rkPureOpW
  rkPureOpW_le_1600 rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.letE KEOK.pure
  KEOK.tabledOp isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrRecvKCOK (SpqrQryOK spqrAOp
  spqrAOp_tabled spqrKTag)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  ofCapAndNat)

/-! ## §1. Extended Zero-Work Structural Checker (`isZeroWork`, `KEOK.zeroWork`) -/

section ZeroWork

variable {S₀ : Sig} {O : Ops S₀}

/-- Op-free structural expressions whose only nat literal is `0` (so `exprFitsW` holds from
`Fits w 0` alone and `exprWork = 0`). -/
@[expose] def isZeroWork : {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .nat 0 => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isZeroWork a
  | _, _, .and a b | _, _, .eqN a b | _, _, .pair a b | _, _, .letE a b =>
      isZeroWork a && isZeroWork b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c =>
      isZeroWork a && isZeroWork b && isZeroWork c
  | _, _, _ => false

theorem isZeroWork_noOps : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
    isZeroWork e = true → ExprOps (fun _ => False) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _; trivial
  | nat n =>
      cases n with
      | zero => intro _; trivial
      | succ _ => intro h; exact Bool.noConfusion h
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha => intro h; exact iha h
  | and a b iha ihb | eqN a b iha ihb | pair a b iha ihb | letE a b iha ihb =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc =>
      intro h; simp only [isZeroWork, Bool.and_eq_true] at h
      exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩
  | _ => intro h; simp [isZeroWork] at h

theorem isZeroWork_fits (w : ℕ) (h0 : Fits w 0)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      isZeroWork e = true → exprFitsW w enc e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | none | nil => intro _ _; trivial
  | nat n =>
      cases n with
      | zero => intro _ _; exact h0
      | succ _ => intro _ h; exact Bool.noConfusion h
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha | len a iha
  | tconst a iha => intro ρ h; exact iha ρ h
  | and a b iha ihb | eqN a b iha ihb | pair a b iha ihb =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb ρ h.2⟩
  | letE a b iha ihb =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h; exact ⟨iha ρ h.1, ihb _ h.2⟩
  | ite a b c iha ihb ihc =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩; split; exact ihb ρ h.1.2; exact ihc ρ h.2
  | caseOpt a b c iha ihb ihc =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩; split; exact ihb ρ h.1.2; exact ihc _ h.2
  | caseSum a b c iha ihb ihc =>
      intro ρ h; simp only [isZeroWork, Bool.and_eq_true] at h
      refine ⟨iha ρ h.1.1, ?_⟩; split; exact ihb _ h.1.2; exact ihc _ h.2
  | _ => intro _ h; simp [isZeroWork] at h

end ZeroWork

section ZeroWorkKEOK

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- Any `isZeroWork` expression is `KEOK` at any budget `B` (zero dynamic work). -/
theorem KEOK.zeroWork {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have h0 := isZeroWork_noOps e h
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ _ _ => ?_) (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]
    exact isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ e ρ h
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]
    exact Nat.zero_le B

theorem KEOK.zeroWork_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true) {B : ℕ} :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B :=
  KEOK.zeroWork e h (fun _ _ => rfl)

end ZeroWorkKEOK

/-! ## §2. Compositional `PureBnd` Algebra & Atomic Pure-Op Leaves -/

section PureBndSec

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- Pure expression fit-and-work certificate on precondition `P` at budget `B`. -/
@[expose] def PureBnd (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (P : Env Γ → Prop) (B : ℕ) : Prop :=
  ∃ hp : ExprOps IsPureE2EOp e, ∀ ρ, P ρ →
    exprFitsW w (aEnc ℓ Pt) (pureifyExpr e hp) ρ ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr e hp) ρ ≤ B

theorem PureBnd.toKEOK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {B : ℕ}
    (h : PureBnd ℓ w Pt MP e P B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B := by
  obtain ⟨hp, hb⟩ := h
  exact KEOK.pure e hp (fun ρ hP _ => (hb ρ hP).1) (fun _ _ _ => rfl) (fun ρ hP _ => (hb ρ hP).2)

theorem PureBnd.toKEOK_post {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : PureBnd ℓ w Pt MP e P B) (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  KEOK.conseq h.toKEOK (fun _ hp _ => hp) (fun ρ _ hp _ hy => hy ▸ hq ρ hp) le_rfl

theorem PureBnd.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P₁ P₂ : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PureBnd ℓ w Pt MP e P₁ B₁) (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hB : B₁ ≤ B₂) :
    PureBnd ℓ w Pt MP e P₂ B₂ := by
  obtain ⟨hp, hb⟩ := h
  exact ⟨hp, fun ρ h2 => ⟨(hb ρ (hP ρ h2)).1, (hb ρ (hP ρ h2)).2.trans hB⟩⟩

theorem PureBnd.mono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : AE Γ t} {P : Env Γ → Prop} {B₁ B₂ : ℕ}
    (h : PureBnd ℓ w Pt MP e P B₁) (hB : B₁ ≤ B₂) :
    PureBnd ℓ w Pt MP e P B₂ :=
  h.conseq (fun _ hp => hp) hB

theorem PureBnd.ofEq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e₁ e₂ : AE Γ t} {P : Env Γ → Prop} {B : ℕ}
    (heq : e₁ = e₂) (h : PureBnd ℓ w Pt MP e₂ P B) :
    PureBnd ℓ w Pt MP e₁ P B :=
  heq ▸ h

theorem PureBnd.zeroWork (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop} (e : AE Γ t) (h : isZeroWork e = true) :
    PureBnd ℓ w Pt MP e P 0 := by
  have h0 := isZeroWork_noOps e h
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine ⟨hpure, fun ρ _ => ⟨?_, ?_⟩⟩
  · rw [exprFitsW_pureifyExpr]
    exact isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ e ρ h
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]

theorem PureBnd.nat {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (n : ℕ)
    (hn : Fits w n) : PureBnd ℓ w Pt MP (.nat n : AE Γ .nat) P 0 :=
  ⟨trivial, fun _ _ => ⟨hn, le_rfl⟩⟩

theorem PureBnd.fst {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {e : AE Γ (.prod a b)} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.fst e) P B := by
  obtain ⟨hp, hb⟩ := h; exact ⟨hp, hb⟩

theorem PureBnd.snd {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {e : AE Γ (.prod a b)} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.snd e) P B := by
  obtain ⟨hp, hb⟩ := h; exact ⟨hp, hb⟩

theorem PureBnd.some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {e : AE Γ a} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.some e) P B := by
  obtain ⟨hp, hb⟩ := h; exact ⟨hp, hb⟩

theorem PureBnd.not {Γ : List (Ty (atomicSig ℓ Pt))}
    {e : AE Γ .bool} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.not e) P B := by
  obtain ⟨hp, hb⟩ := h; exact ⟨hp, hb⟩

theorem PureBnd.len {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {e : AE Γ (.list a)} {P : Env Γ → Prop} {B : ℕ} (h : PureBnd ℓ w Pt MP e P B) :
    PureBnd ℓ w Pt MP (.len e) P B := by
  obtain ⟨hp, hb⟩ := h; exact ⟨hp, hb⟩

theorem PureBnd.pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {eb : AE Γ b} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.pair ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, ?_⟩⟩
  exact Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2

theorem PureBnd.eqN {Γ : List (Ty (atomicSig ℓ Pt))}
    {ea eb : AE Γ .nat} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.eqN ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, ?_⟩⟩
  exact Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2

theorem PureBnd.and {Γ : List (Ty (atomicSig ℓ Pt))}
    {ea eb : AE Γ .bool} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.and ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, ?_⟩⟩
  exact Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2

omit [BitCodec Pt] in
private theorem pureify_eval_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : AE Γ t) (h : ExprOps IsPureE2EOp e) (ρ : Env Γ) :
    (pureifyExpr e h).eval ρ = e.eval ρ := pureifyExpr_eval e h ρ

theorem PureBnd.cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ex : AE Γ a} {el : AE Γ (.list a)} {P : Env Γ → Prop} {Bx Bl : ℕ}
    (hx : PureBnd ℓ w Pt MP ex P Bx) (hl : PureBnd ℓ w Pt MP el P Bl)
    (hfit : ∀ ρ, P ρ → Fits w ((el.eval ρ).length + 1)) :
    PureBnd ℓ w Pt MP (.cons ex el) P (Bx + Bl) := by
  obtain ⟨hpx, hbx⟩ := hx; obtain ⟨hpl, hbl⟩ := hl
  refine ⟨⟨hpx, hpl⟩, fun ρ hP => ⟨⟨(hbx ρ hP).1, (hbl ρ hP).1, ?_⟩, ?_⟩⟩
  · change Fits w (((pureifyExpr el hpl).eval ρ).length + 1)
    rw [pureify_eval_eq]; exact hfit ρ hP
  · exact Nat.add_le_add (hbx ρ hP).2 (hbl ρ hP).2

theorem PureBnd.appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) {ea eb : AE Γ (.list a)} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (hK : Fits w K) (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.appendL K ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨hK, (hba ρ hP).1, (hbb ρ hP).1⟩, ?_⟩⟩
  exact Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2

theorem PureBnd.letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {eb : AE (a :: Γ) b} {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hb : PureBnd ℓ w Pt MP eb (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) Bb) :
    PureBnd ℓ w Pt MP (.letE ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ?_⟩
  have h1 := hba ρ hP
  have h2 := hbb (.cons (ea.eval ρ) ρ) ⟨hP, rfl⟩
  have hev := pureify_eval_eq ea hpa ρ
  refine ⟨⟨h1.1, ?_⟩, ?_⟩
  · change exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) (.cons ((pureifyExpr ea hpa).eval ρ) ρ)
    rw [hev]; exact h2.1
  · change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ +
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) (.cons ((pureifyExpr ea hpa).eval ρ) ρ) ≤
      Ba + Bb
    rw [hev]; exact Nat.add_le_add h1.2 h2.2

theorem PureBnd.ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {ec : AE Γ .bool} {ea eb : AE Γ t} {P : Env Γ → Prop} {Bc Ba Bb : ℕ}
    (hc : PureBnd ℓ w Pt MP ec P Bc)
    (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.ite ec ea eb) P (Bc + max Ba Bb) := by
  obtain ⟨hpc, hbc⟩ := hc; obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpc, hpa, hpb⟩, fun ρ hP => ?_⟩
  have h1 := hbc ρ hP
  have h2a := hba ρ hP
  have h2b := hbb ρ hP
  have hev := pureify_eval_eq ec hpc ρ
  change (exprFitsW w (aEnc ℓ Pt) (pureifyExpr ec hpc) ρ ∧
      if (pureifyExpr ec hpc).eval ρ = true then exprFitsW w (aEnc ℓ Pt) (pureifyExpr ea hpa) ρ
      else exprFitsW w (aEnc ℓ Pt) (pureifyExpr eb hpb) ρ) ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ec hpc) ρ +
      max (exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ)
        (exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) ρ) ≤ Bc + max Ba Bb
  rw [hev]
  refine ⟨⟨h1.1, ?_⟩, by have := h1.2; have := h2a.2; have := h2b.2; omega⟩
  split; exact h2a.1; exact h2b.1

theorem PureBnd.caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {P : Env Γ → Prop} {Be Bn Bs : ℕ}
    (he : PureBnd ℓ w Pt MP ee P Be)
    (hn : PureBnd ℓ w Pt MP en (fun ρ => P ρ ∧ ee.eval ρ = Option.none) Bn)
    (hs : PureBnd ℓ w Pt MP es
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Option.some (envHd ρ')) Bs) :
    PureBnd ℓ w Pt MP (.caseOpt ee en es) P (Be + max Bn Bs) := by
  obtain ⟨hpe, hbe⟩ := he; obtain ⟨hpn, hbn⟩ := hn; obtain ⟨hps, hbs⟩ := hs
  refine ⟨⟨hpe, hpn, hps⟩, fun ρ hP => ?_⟩
  have h1 := hbe ρ hP
  have hev : (pureifyExpr ee hpe).eval ρ = ee.eval ρ := pureify_eval_eq ee hpe ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢
  dsimp only [pureifyExpr, exprUnInl] at hev
  rw [hev]
  cases hev0 : ee.eval ρ with
  | none =>
      have h2 := hbn ρ ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Option.elim]; omega⟩
  | some x =>
      have h2 := hbs (.cons x ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Option.elim]; omega⟩

theorem PureBnd.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {ee : AE Γ (.sum a b)} {el : AE (a :: Γ) t} {er : AE (b :: Γ) t}
    {P : Env Γ → Prop} {Be Bl Br : ℕ}
    (he : PureBnd ℓ w Pt MP ee P Be)
    (hl : PureBnd ℓ w Pt MP el
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Sum.inl (envHd ρ')) Bl)
    (hr : PureBnd ℓ w Pt MP er
      (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = Sum.inr (envHd ρ')) Br) :
    PureBnd ℓ w Pt MP (.caseSum ee el er) P (Be + max Bl Br) := by
  obtain ⟨hpe, hbe⟩ := he; obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpr, hbr⟩ := hr
  refine ⟨⟨hpe, hpl, hpr⟩, fun ρ hP => ?_⟩
  have h1 := hbe ρ hP
  have hev : (pureifyExpr ee hpe).eval ρ = ee.eval ρ := pureify_eval_eq ee hpe ρ
  dsimp only [pureifyExpr, exprUnInl, exprFitsW, exprWork] at h1 ⊢
  dsimp only [pureifyExpr, exprUnInl] at hev
  rw [hev]
  cases hev0 : ee.eval ρ with
  | inl x =>
      have h2 := hbl (.cons x ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Sum.elim]; omega⟩
  | inr y =>
      have h2 := hbr (.cons y ρ) ⟨hP, hev0⟩
      dsimp only [pureifyExpr, exprUnInl] at h2
      exact ⟨⟨h1.1, h2.1⟩, by have := h1.2; have := h2.2; dsimp only [Sum.elim]; omega⟩

/-- Universal `PureBnd` rule for any `AtomicPureOp` call `.op (.inl (.inl o)) a`. -/
theorem PureBnd.atomicOp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (a : AE Γ ((atomicPureOps ℓ Pt).dom o))
    {P : Env Γ → Prop} {Ba Bo : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hvf : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
      ((atomicPureOps ℓ Pt).eval o (a.eval ρ)))
    (hio : ∀ ρ, P ρ → (atomicPureOps ℓ Pt).ioW o (a.eval ρ) ≤ 2 ^ 40)
    (hwork : ∀ ρ, P ρ → rkPureOpW ℓ Pt w o (a.eval ρ) ≤ Bo) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.inl (.inl o)) a)
      P (Ba + Bo) := by
  obtain ⟨hpa, hba⟩ := ha
  refine ⟨⟨trivial, hpa⟩, fun ρ hP => ?_⟩
  have h1 := hba ρ hP
  have hev := pureify_eval_eq a hpa ρ
  change (exprFitsW w (aEnc ℓ Pt) (pureifyExpr a hpa) ρ ∧
      ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
        ((atomicPureOps ℓ Pt).eval o ((pureifyExpr a hpa).eval ρ)) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o ((pureifyExpr a hpa).eval ρ) + 1))) ∧
    exprWork (rkPureOpW ℓ Pt w) (pureifyExpr a hpa) ρ +
      rkPureOpW ℓ Pt w o ((pureifyExpr a hpa).eval ρ) ≤ Ba + Bo
  rw [hev]
  exact ⟨⟨h1.1, hvf ρ hP, fits_opFitsK_of_le40 hWin (hio ρ hP)⟩,
    Nat.add_le_add h1.2 (hwork ρ hP)⟩

/-- Ready-made `PureBnd` leaf for `.u32Lit v`. -/
theorem PureBnd.u32Lit (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (v : BitVec 32) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.u32Lit v))) .unit : AE Γ U32) P (2 ^ 16) := by
  refine (PureBnd.atomicOp hWin (Bo := 2 ^ 16) (.u32Lit v) .unit (PureBnd.zeroWork hWin .unit rfl)
    (fun _ _ => fits_of_lt64 hWin (by
      change (BitCodec.encode v).length < 2 ^ 64
      rw [encode_bv_length]; norm_num))
    (fun _ _ => by
      change (atomicPureOps ℓ Pt).ioW (.u32Lit v) () ≤ 2 ^ 40
      simp [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io])
    (fun _ _ => by
      refine (rkPureOpW_le_1600 ℓ Pt w (.u32Lit v) ()).trans ?_
      simp [compSz, Ops.ioW, Ty.io, AtomicPureOp.cost, _root_.ReductionDsl.AtomicSort.io])).mono
      (by norm_num)

/-- Ready-made `PureBnd` leaf for `.pbytesLen 32 a` when `x.length ≤ 2 ^ 17`. -/
theorem PureBnd.pbytesLen32 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ (PB 32)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 17) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.pbytesLen 32))) a) P (Ba + 2 ^ 24) := by
  refine PureBnd.atomicOp hWin (Bo := 2 ^ 24) (.pbytesLen 32) a ha
    (fun ρ hP => fits_of_lt64 hWin (by
      have hl := hlen ρ hP
      change (a.eval ρ).length < 2 ^ 64; omega))
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow hl
      change (atomicPureOps ℓ Pt).ioW (.pbytesLen 32) (a.eval ρ) ≤ 2 ^ 40
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.eval]
      omega)
    (fun ρ hP => by
      have hl := hlen ρ hP
      have hb := bits_le_of_le_pow hl
      have h32 : _root_.ReductionDsl.bits 32 ≤ 6 := bits_le_of_le_pow (by decide : 32 ≤ 2 ^ 5)
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io,
        AtomicPureOp.cost, AtomicPureOp.eval, PNat.val_ofNat]
      omega)

/-- Ready-made `PureBnd` leaf for `.pbytesToBv256 a` when `x.length ≤ 2 ^ 17`. -/
theorem PureBnd.pbytesToBv256 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ (PB 32)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 17) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .pbytesToBv256)) a) P (Ba + 2 ^ 24) := by
  refine PureBnd.atomicOp hWin (Bo := 2 ^ 24) .pbytesToBv256 a ha
    (fun ρ _ => fits_of_lt64 hWin (by
      change (BitCodec.encode ((atomicPureOps ℓ Pt).eval .pbytesToBv256 (a.eval ρ))).length < 2 ^ 64
      rw [encode_bv_length]; norm_num))
    (fun ρ hP => by
      have hl := hlen ρ hP
      change (atomicPureOps ℓ Pt).ioW .pbytesToBv256 (a.eval ρ) ≤ 2 ^ 40
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io]
      omega)
    (fun ρ hP => by
      have hl := hlen ρ hP
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost]
      omega)

/-- Ready-made `PureBnd` leaf for `.idKeyOfPbytes a` when `x.length ≤ 2 ^ 17`. -/
theorem PureBnd.idKeyOfPbytes (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ (PB 32)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba)
    (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 17) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .idKeyOfPbytes)) a) P (Ba + 2 ^ 24) := by
  refine PureBnd.atomicOp hWin (Bo := 2 ^ 24) .idKeyOfPbytes a ha
    (fun ρ _ => fits_of_lt64 hWin (by
      change (BitCodec.encode ((atomicPureOps ℓ Pt).eval .idKeyOfPbytes (a.eval ρ))).length < 2 ^ 64
      rw [encode_identityKey_len]; norm_num))
    (fun ρ hP => by
      have hl := hlen ρ hP
      change (atomicPureOps ℓ Pt).ioW .idKeyOfPbytes (a.eval ρ) ≤ 2 ^ 40
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io]
      omega)
    (fun ρ hP => by
      have hl := hlen ρ hP
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io, AtomicPureOp.cost]
      omega)

/-- `0`-work `PureBnd` for `snocAtomicE K xsE xE` (`appendL (K + 1) xsE (.cons xE .nil)`). -/
theorem PureBnd.snocAtomic (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {τ : Ty (atomicSig ℓ Pt)} (K : ℕ) (hK : Fits w (K + 1))
    {xsE : AE Γ (.list τ)} {xE : AE Γ τ} {P : Env Γ → Prop} {Bxs Bx : ℕ}
    (hxs : PureBnd ℓ w Pt MP xsE P Bxs) (hx : PureBnd ℓ w Pt MP xE P Bx) :
    PureBnd ℓ w Pt MP (snocAtomicE K xsE xE) P (Bxs + Bx) := by
  refine (PureBnd.appendL (K + 1) hK hxs
    (PureBnd.cons hx (PureBnd.zeroWork hWin .nil rfl)
      (fun _ _ => fits_of_lt64 hWin (by simp [Expr.eval])))).mono (by omega)

end PureBndSec

/-! ## §3. Universal Tabled-Op & `liftLet1E` `KEOK` Rules -/

section TabledAndLift

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

/-- 1-shot `KEOK` rule for any non-HMAC tabled op whose `postE` is `isZeroWork` (`Bpost = 0`). -/
theorem KEOK.tabledSimple (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (hpost0 : isZeroWork (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) = true)
    (a : AE Γ ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bq : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      Q ρ ((((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ).eval (.cons y (.cons x ρ)))) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bq) := by
  refine KEOK.conseq
    (KEOK.tabledOp hWin hℓ hcap o ho hnh a (Ba := Ba) (Bq := Bq) (Bpost := 0) ha hqry
      (fun ρ x y hP _ hqa _ _ hsy => by
        have hno := isZeroWork_noOps _ hpost0
        let pe := (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ)
        have hf : exprFitsW w (aEnc ℓ Pt) pe (.cons y (.cons x ρ)) :=
          isZeroWork_fits w (fits_of_lt64 hWin (by norm_num)) _ pe _ hpost0
        have hp : ExprOps IsPureE2EOp pe :=
          (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
        have hfp : exprFitsW w (aEnc ℓ Pt) (pureifyExpr pe hp) (.cons y (.cons x ρ)) :=
          (exprFitsW_pureifyExpr (w := w) (enc := aEnc ℓ Pt) pe hp (.cons y (.cons x ρ))).2 hf
        have hev : (pureifyExpr pe hp).eval (.cons y (.cons x ρ)) = pe.eval (.cons y (.cons x ρ)) :=
          pureifyExpr_eval pe hp (.cons y (.cons x ρ))
        refine ⟨hfp, ?_, ?_⟩
        · rw [hev]; exact hQ ρ x y hP hqa hsy
        · rw [exprWork_eq_zero_of_noOps _ _ _ (exprOps_noOps_pureifyExpr _ hp hno)]))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

omit [Inhabited Pt] [Zero Pt] in
/-- Direct `KEOK` rule for `liftLet1E argE bodyE`. -/
theorem KEOK.liftLet1 {argTy retTy : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {argE : AE Γ (liftTy (Pt := Pt) argTy)}
    {bodyE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [argTy] retTy}
    {Qa : Env Γ → (liftTy (Pt := Pt) argTy).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) argTy] → (liftTy (Pt := Pt) retTy).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) retTy).denote → Prop} {Ba Bb : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hbody : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1)) (liftE2EExpr (Pt := Pt) bodyE) Qb Bb)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftLet1E argE bodyE) Q (Ba + Bb) := by
  unfold liftLet1E
  refine KEOK.letE harg ?_
  unfold KEOK at hbody ⊢
  rw [Expr.wkTop1, lowerKindE_renameM]
  refine hbody.renameM _ (fun ρ' h hρ' => ?_)
  rcases h with ⟨hP, hQa⟩
  match ρ' with
  | .cons x ρ =>
      refine ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩, ?_,
        fun y hQb => hq ρ x y hP hQa hQb⟩
      intro u v
      cases v with
      | zero => rfl
      | succ v => cases v

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
private theorem pureifyComp_eq_of_eq' {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T₀}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t}
    (h : c₁ = c₂) (h₁ : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsPureE2EOp c₁)
    (h₂ : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  cases h; rfl

private theorem compUnInl_eq_of_eq' {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : _root_.ReductionDsl.Iface S₀ T₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c₁ c₂ : Comp (Ops.sum O₁ O₂) I₀ Γ t} (h : c₁ = c₂)
    (h₁ : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp c₁)
    (h₂ : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsInlOp c₂) :
    compUnInl c₁ h₁ = compUnInl c₂ h₂ := by
  cases h; rfl

omit [BitCodec Pt] [Inhabited Pt] [Zero Pt] in
private theorem pureifyComp_wk1' {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I₀ : _root_.ReductionDsl.Iface (atomicSig ℓ Pt) T₀}
    {Γ : List (Ty (atomicSig ℓ Pt))} {u t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) I₀ Γ t)
    (hc : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsPureE2EOp c)
    (hc' : _root_.Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps IsPureE2EOp
      (c.renameM (fun ⦃_⦄ v => .succ v : ∀ ⦃v'⦄, Var Γ v' → Var (u :: Γ) v'))) :
    pureifyComp (c.renameM (fun ⦃_⦄ v => .succ v)) hc' = (pureifyComp c hc).wk1 := by
  dsimp only [pureifyComp, Comp.wk1]
  have hc1 := (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOps_isInl_of_pure c hc).1
  have hc2 := Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOps_compUnInl c hc1
    (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOps_isInl_of_pure c hc).2
  have hm := (compOps_renameM (compUnInl c hc1) (fun ⦃_⦄ v => Var.succ (u := u) v)).2 hc2
  exact (compUnInl_eq_of_eq' (compUnInl_renameM (fun ⦃_⦄ v => Var.succ (u := u) v) c hc1 _) _ hm).trans
    (compUnInl_renameM (fun ⦃_⦄ v => Var.succ (u := u) v) (compUnInl c hc1) hc2 hm)

omit [Inhabited Pt] [Zero Pt] in
/-- Non-pure (`qFree = false`) `.cons` expression lowering. -/
private theorem lowerKindE_cons_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (ex : AE Γ a) (el : AE Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = false) :
    lowerKindE S ℓ MP w (hwPos hWin) (.cons ex el) =
      .bind (lowerKindE S ℓ MP w (hwPos hWin) ex)
        (.bind (lowerKindE S ℓ MP w (hwPos hWin) el).wk1
          (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (.cons ex el)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ex))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ el)))
        (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq' heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ex,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.cons (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1' _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) el))

omit [Inhabited Pt] [Zero Pt] in
/-- Non-pure (`qFree = false`) `.appendL` expression lowering. -/
private theorem lowerKindE_appendL_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (ea eb : AE Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false) :
    lowerKindE S ℓ MP w (hwPos hWin) (.appendL K ea eb) =
      .bind (lowerKindE S ℓ MP w (hwPos hWin) ea)
        (.bind (lowerKindE S ℓ MP w (hwPos hWin) eb).wk1
          (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)))
        (.appendL K ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq' heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1' _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb))

omit [Inhabited Pt] [Zero Pt] in
/-- General (possibly tabled) `KEOK` rule for `.cons ex el`. -/
theorem KEOK.cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ex : AE Γ a} {el : AE Γ (.list a)}
    {Qx : Env Γ → a.denote → Prop} {Ql : Env Γ → List a.denote → Prop} {Bx Bl : ℕ}
    (hx : KEOK S ℓ w cap MP hWin qc Q_dom P ex Qx Bx)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P el Ql Bl)
    (hfit : ∀ ρ l, P ρ → Ql ρ l → Fits w (l.length + 1)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.cons ex el)
      (fun ρ r => ∃ v l, Qx ρ v ∧ Ql ρ l ∧ r = v :: l) (Bx + Bl) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.cons ex el) hq
    have hpx : ExprOps IsPureE2EOp ex := hp.1
    have hpl : ExprOps IsPureE2EOp el := hp.2
    unfold KEOK at hx hl ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ex hpx] at hx
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) el hpl] at hl
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.cons ex el) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfx, _, _⟩ := kindOK_ret_unpack hx ρ hPρ hρ
        obtain ⟨hfl, hql, _⟩ := kindOK_ret_unpack hl ρ hPρ hρ
        exact ⟨hfx, hfl, hfit ρ _ hPρ hql⟩)
      (fun ρ hPρ hρ => by
        have hqx := (kindOK_ret_unpack hx ρ hPρ hρ).2.1
        have hql := (kindOK_ret_unpack hl ρ hPρ hρ).2.1
        exact ⟨(pureifyExpr ex hpx).eval ρ, (pureifyExpr el hpl).eval ρ, hqx, hql, rfl⟩)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack hx ρ hPρ hρ).2.2 (kindOK_ret_unpack hl ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_cons_nq (hWin := hWin) ex el hqf]
    refine (hx.bind ((hl.renameM (Q' := fun ρ' y => Ql (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0)
        (fun ρ'' ⟨⟨hP, _⟩, hql⟩ _ => by
          rcases ρ'' with _ | ⟨l, _ | ⟨x, ρ⟩⟩
          exact ⟨trivial, trivial, hfit ρ l hP hql⟩)
        (fun ρ'' ⟨⟨_, hqx⟩, hql⟩ _ => by
          rcases ρ'' with _ | ⟨l, _ | ⟨x, ρ⟩⟩
          exact ⟨x, l, hqx, hql, rfl⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [Inhabited Pt] [Zero Pt] in
/-- General (possibly tabled) `KEOK` rule for `.appendL K ea eb`. -/
theorem KEOK.appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w K)
    {P : Env Γ → Prop} {ea eb : AE Γ (.list a)}
    {Qa Qb : Env Γ → List a.denote → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.appendL K ea eb)
      (fun ρ r => ∃ la lb, Qa ρ la ∧ Qb ρ lb ∧ r = (la ++ lb).take K) (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.appendL K ea eb) hq
    have hpa : ExprOps IsPureE2EOp ea := hp.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.appendL K ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => ⟨hK, (kindOK_ret_unpack ha ρ hPρ hρ).1, (kindOK_ret_unpack hb ρ hPρ hρ).1⟩)
      (fun ρ hPρ hρ =>
        ⟨(pureifyExpr ea hpa).eval ρ, (pureifyExpr eb hpb).eval ρ,
         (kindOK_ret_unpack ha ρ hPρ hρ).2.1, (kindOK_ret_unpack hb ρ hPρ hρ).2.1, rfl⟩)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hPρ hρ).2.2 (kindOK_ret_unpack hb ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_appendL_nq (hWin := hWin) K ea eb hqf]
    refine (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨hK, trivial, trivial⟩)
        (fun ρ'' ⟨⟨_, hqa⟩, hqb⟩ _ => by
          rcases ρ'' with _ | ⟨lb, _ | ⟨la, ρ⟩⟩
          exact ⟨la, lb, hqa, hqb, rfl⟩)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [Inhabited Pt] [Zero Pt] in
/-- General (possibly tabled) `KEOK` rule for `snocAtomicE K xsE xE`. -/
theorem KEOK.snocAtomic {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w (K + 1)) {P : Env Γ → Prop}
    {xsE : AE Γ (.list τ)} {xE : AE Γ τ}
    {Qxs : Env Γ → List τ.denote → Prop} {Qx : Env Γ → τ.denote → Prop} {Bxs Bx : ℕ}
    (hxs : KEOK S ℓ w cap MP hWin qc Q_dom P xsE Qxs Bxs)
    (hx : KEOK S ℓ w cap MP hWin qc Q_dom P xE Qx Bx) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (snocAtomicE K xsE xE) (fun _ _ => True) (Bxs + Bx) := by
  refine KEOK.conseq
    (KEOK.appendL (K + 1) hK hxs
      (KEOK.cons hx (KEOK.zeroWork_eq (B := 0) .nil rfl)
        (fun _ l _ hl => by subst hl; exact fits_of_lt64 hWin (by simp [Expr.eval]))))
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) (by omega)

end TabledAndLift

/-! ## §4. Reflective Static Pure Bound (`staticPureBound`, `PureBnd.ofStatic`) -/

section StaticPure

/-- Upper bound on `rkPureOpW ℓ Pt w o x` for fixed-width / input-independent `AtomicPureOp`s
whose output `ValFitsW` and `ioW ≤ 10` hold unconditionally under `RAMWordWindow w`. Written
with one flat arm per `AtomicPureOp` constructor so it compiles directly to a single
`AtomicPureOp.casesOn` with zero decision-tree nesting. -/
@[expose] def smallPureOpWork : AtomicPureOp → Option ℕ
  | .pbytesLit k v =>
      if Nat.ble k.val 64 && Nat.ble v.length 64 then some (1600 * (k.val + v.length + 5)) else none
  | .pbytesCat _ _ => none
  | .pbytesCons _ _ => none
  | .pbytesWiden _ _ => none
  | .pbytesTakeK _ _ => none
  | .pbytesTake _ => none
  | .pbytesDrop _ => none
  | .pbytesLen _ => none
  | .pbytesEq _ _ => none
  | .pbVarint => none
  | .bytesLit k v =>
      if Nat.ble k.val 64 && Nat.ble v.length 64 then some (1600 * (k.val + v.length + 5)) else none
  | .bytesCat _ _ => none
  | .bytesAppend8 => none
  | .bytesAppend16 => none
  | .bytesCons _ _ => none
  | .bytesWiden _ _ => none
  | .bytesTakeK _ _ => none
  | .bytesTake _ => none
  | .bytesDrop _ => none
  | .bytesLen _ => none
  | .bytesEq _ _ => none
  | .bytesLtOp _ _ => none
  | .pbytesToBytes _ => none
  | .bytesToPbytes _ => none
  | .pu32Lit _ => some 4800
  | .pu32OfNat => none
  | .pu32ToNat => some 56000
  | .pu32Eq => some 8000
  | .pu32ToU32 => some 8000
  | .u32ToPu32 => some 8000
  | .u8Lit _ => some 4800
  | .u8OfNat => none
  | .u8ToNat => some 17600
  | .u8Eq => some 8000
  | .u8Lt => some 8000
  | .u32Lit _ => some 4800
  | .u32OfNat => none
  | .u32ToNat => some 56000
  | .u32Eq => some 8000
  | .u32Lt => some 8000
  | .u32Add => some 8000
  | .u32Sub => some 8000
  | .u32BeBytes => none
  | .u64Lit _ => some 6400
  | .u64OfNat => none
  | .u64ToNat => some 107200
  | .u64Eq => some 9600
  | .u64Lt => some 9600
  | .u64Add => some 9600
  | .u64Sub => some 9600
  | .u64Trunc8 => some 8000
  | .u64LeBytes => none
  | .bytesToU64Le => none
  | .finVal _ => none
  | .finEq _ => none
  | .bv128Lit _ => none
  | .bv128Eq => none
  | .bv128Xor => none
  | .bv128ToBytes16 => none
  | .bytesToBv128 => none
  | .bv256Lit _ => some 9600
  | .bv256Eq => some 9600
  | .bv256ToPbytes32 => some 57600
  | .pbytesToBv256 => none
  | .bv256ToBytes32 => some 57600
  | .bytesToBv256 => none
  | .bv512Lit _ => some 11200
  | .bv512ToBytes64 => none
  | .bv512ToPbytes64 => none
  | .idKeyOfPbytes => none
  | .idKeySerialize => none
  | .idKeyEq => some 12800
  | .pkOfPbytes => none
  | .pkDeserialize => none
  | .pkSerialize => none
  | .pkEq => some 12800
  | .plainDefault => none
  | .plainToBytes => none
  | .bytesToPlain => none
  | .fitPlain => none
  | .plainEq => none
  | .checkShortCiphertext => none
  | .parsePreKeyWire => none
  | .partneredInnerBytes => none
  | .wireInnerBytes => none
  | .splitWhisperWire => none
  | .isValidSignalWire => none
  | .signalMsgParse => none
  | .wrapWhisperWire => none
  | .wrapPreKeyWire => none
  | .spqrParsePreamble => none
  | .spqrAssembleMsg => none
  | .spqrStateSplit => none
  | .spqrStateJoin => none
  | .ghostStateSplit => none
  | .ghostStateJoin => none
  | .encodeSessionRecord => none

@[expose] def optAdd : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (a + b)
  | _, _ => none

@[expose] def optMax : Option ℕ → Option ℕ → Option ℕ
  | some a, some b => some (max a b)
  | _, _ => none

@[expose] def optMul (k : ℕ) : Option ℕ → Option ℕ
  | some a => some (k * a)
  | none => none

/-- Computable static pure fit-and-work checker on `Expr (atomicE2EOps ...)`. Returns `some B`
only when `ExprOps IsPureE2EOp e`, `exprFitsW`, and `exprWork ≤ B` hold for EVERY environment `ρ`
unconditionally under `RAMWordWindow w`. -/
@[expose] def staticPureBound {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (atomicE2EOps ℓ P C K decT encT) Γ t → Option ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => some 0
  | _, _, .nat n => if Nat.ble n 1000000000 then some 0 else none
  | _, _, .op o a =>
      match o with
      | Sum.inl (Sum.inl op) => optAdd (staticPureBound a) (smallPureOpWork op)
      | _ => none
  | _, _, .divK k a | _, _, .modK k a =>
      if Nat.ble k 1000000000 then staticPureBound a else none
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => staticPureBound a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      optAdd (staticPureBound a) (staticPureBound b)
  | _, _, .appendL K a b =>
      if Nat.ble K 1000000000 then optAdd (staticPureBound a) (staticPureBound b) else none
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      optAdd (staticPureBound c) (optMax (staticPureBound a) (staticPureBound b))
  | _, _, .tset m i a =>
      optAdd (optAdd (staticPureBound m) (staticPureBound i)) (staticPureBound a)
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      if Nat.ble K 1000000000 then optAdd (staticPureBound l) (optMul K (staticPureBound p))
      else none
  | _, _, .foldrB K l z f =>
      if Nat.ble K 1000000000 then
        optAdd (optAdd (staticPureBound l) (staticPureBound z)) (optMul K (staticPureBound f))
      else none
  | _, _, .add _ _ | _, _, .mulK _ _ | _, _, .cons _ _ => none

private theorem optAdd_eq_some {a b : Option ℕ} {n : ℕ} (h : optAdd a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ x + y = n := by
  cases a with
  | none => cases h
  | some x => cases b with
    | none => cases h
    | some y => cases h; exact ⟨x, y, rfl, rfl, rfl⟩

private theorem optMax_eq_some {a b : Option ℕ} {n : ℕ} (h : optMax a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ max x y = n := by
  cases a with
  | none => cases h
  | some x => cases b with
    | none => cases h
    | some y => cases h; exact ⟨x, y, rfl, rfl, rfl⟩

private theorem optMul_eq_some {k : ℕ} {a : Option ℕ} {n : ℕ} (h : optMul k a = some n) :
    ∃ x, a = some x ∧ k * x = n := by
  cases a with
  | none => cases h
  | some x => cases h; exact ⟨x, rfl, rfl⟩

private theorem fits_of_ble_1G {w n : ℕ} (hWin : RAMWordWindow w)
    (h : Nat.ble n 1000000000 = true) : Fits w n :=
  fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h) (by norm_num))

private theorem valFits_bv {w n : ℕ} (hWin : RAMWordWindow w)
    (hn : n < 2 ^ 64) (v : BitVec n) : Fits w (BitCodec.encode v).length := by
  rw [encode_bv_length]; exact fits_of_lt64 hWin hn

private theorem valFits_u32_toNat {w : ℕ} (hWin : RAMWordWindow w) (v : BitVec 32) :
    Fits w v.toNat := fits_of_lt64 hWin (lt_trans v.isLt (by norm_num))

private theorem valFits_pu32 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (v : UInt32) : ValFitsW w (aEnc ℓ Pt) PU32 v := by
  change Fits w (BitCodec.encode v).length
  have hl : (BitCodec.encode v).length = 32 := by
    change (List.ofFn fun (i : Fin 32) => v.toBitVec.getLsbD i.val).length = 32
    exact List.length_ofFn
  rw [hl]; exact fits_of_lt64 hWin (by norm_num)

private theorem bytes_length_toBEBytes4 (v : BitVec 32) :
    (CryptoGames.HMAC.toBEBytes 4 v).length = 4 := rfl

private theorem bytes_length_toLEBytes8 (v : BitVec 64) :
    (_root_.ReductionDsl.toLEBytes 8 v).length = 8 := rfl

private theorem bytes_length_toLEBytes16 (v : BitVec 128) :
    (_root_.ReductionDsl.toLEBytes 16 v).length = 16 := rfl

private theorem bytes_length_keyToBytes32 (v : BitVec 256) :
    (CryptoGames.HMAC.keyToBytes32 v).length = 32 := by
  simp [CryptoGames.HMAC.keyToBytes32]

private theorem bytes_length_word256ToBytes (v : BitVec 256) :
    (_root_.SignalPqxdh.word256ToBytes v).length = 32 := by
  simp [_root_.SignalPqxdh.word256ToBytes]

private theorem bytes_length_coinBytes (v : BitVec 512) :
    (CryptoVerification.LibsignalSpqrV1.coinBytes v).length = 64 := by
  simp [CryptoVerification.LibsignalSpqrV1.coinBytes, CryptoVerification.LibsignalAesCbc.toLEBytes]

private theorem bytes_length_idKeySer (k : _root_.CryptoGames.LibsignalSession.IdentityKey) :
    k.serialize.length = 33 := by
  simp [_root_.CryptoGames.LibsignalSession.IdentityKey.serialize,
    _root_.CryptoGames.LibsignalSession.PublicKey.serialize]

private theorem bytes_length_pkSer (k : PublicKey) : k.serialize.length = 33 := by
  simp [_root_.CryptoGames.LibsignalSession.PublicKey.serialize]

private theorem smallOp_const {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (o : AtomicPureOp) (cCost cIo Bo : ℕ) (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (hvf : ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x))
    (hc : (atomicPureOps ℓ Pt).cost o = cCost)
    (hio : (atomicPureOps ℓ Pt).ioW o x = cIo)
    (hsz : compSz ℓ Pt w o x = cIo)
    (hle : cIo ≤ 2 ^ 40) (hw : 1600 * cCost + 1600 * cIo ≤ Bo) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
    (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧ rkPureOpW ℓ Pt w o x ≤ Bo := by
  refine ⟨hvf, hio ▸ hle, (rkPureOpW_le_1600 ℓ Pt w o x).trans ?_⟩
  rw [hc, hsz]; exact hw

private theorem smallPureOpWork_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hWin : RAMWordWindow w)
    (o : AtomicPureOp) {Bo : ℕ} (h : smallPureOpWork o = Option.some Bo)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o) ((atomicPureOps ℓ Pt).eval o x) ∧
    (atomicPureOps ℓ Pt).ioW o x ≤ 2 ^ 40 ∧
    rkPureOpW ℓ Pt w o x ≤ Bo := by
  cases o with
  | pu32Lit k =>
      cases h; exact smallOp_const _ 1 2 4800 x (valFits_pu32 hWin k) rfl rfl rfl (by decide) (by decide)
  | u8Lit v =>
      cases h; exact smallOp_const _ 1 2 4800 x (valFits_bv hWin (by norm_num) v) rfl rfl rfl (by decide) (by decide)
  | u32Lit v =>
      cases h; exact smallOp_const _ 1 2 4800 x (valFits_bv hWin (by norm_num) v) rfl rfl rfl (by decide) (by decide)
  | u64Lit v =>
      cases h; exact smallOp_const _ 2 2 6400 x (valFits_bv hWin (by norm_num) v) rfl rfl rfl (by decide) (by decide)
  | bv256Lit v =>
      cases h; exact smallOp_const _ 2 2 9600 x (valFits_bv hWin (by norm_num) v) rfl rfl rfl (by decide) (by decide)
  | bv512Lit v =>
      cases h; exact smallOp_const _ 3 3 11200 x (valFits_bv hWin (by norm_num) v) rfl rfl rfl (by decide) (by decide)
  | pu32Eq => cases h; exact smallOp_const _ 1 4 8000 x trivial rfl rfl rfl (by decide) (by decide)
  | u8Eq => cases h; exact smallOp_const _ 1 4 8000 x trivial rfl rfl rfl (by decide) (by decide)
  | u8Lt => cases h; exact smallOp_const _ 1 4 8000 x trivial rfl rfl rfl (by decide) (by decide)
  | u32Eq => cases h; exact smallOp_const _ 1 4 8000 x trivial rfl rfl rfl (by decide) (by decide)
  | u32Lt => cases h; exact smallOp_const _ 1 4 8000 x trivial rfl rfl rfl (by decide) (by decide)
  | u64Eq => cases h; exact smallOp_const _ 2 4 9600 x trivial rfl rfl rfl (by decide) (by decide)
  | u64Lt => cases h; exact smallOp_const _ 2 4 9600 x trivial rfl rfl rfl (by decide) (by decide)
  | bv256Eq => cases h; exact smallOp_const _ 2 4 9600 x trivial rfl rfl rfl (by decide) (by decide)
  | idKeyEq => cases h; exact smallOp_const _ 2 6 12800 x trivial rfl rfl rfl (by decide) (by decide)
  | pkEq => cases h; exact smallOp_const _ 2 6 12800 x trivial rfl rfl rfl (by decide) (by decide)
  | pu32ToU32 =>
      cases h; exact smallOp_const _ 1 2 8000 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u32ToPu32 =>
      cases h; exact smallOp_const _ 1 2 8000 x (valFits_pu32 hWin _) rfl rfl rfl (by decide) (by decide)
  | u64Trunc8 =>
      cases h; exact smallOp_const _ 1 2 8000 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u32Add =>
      cases h; exact smallOp_const _ 1 4 8000 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u32Sub =>
      cases h; exact smallOp_const _ 1 4 8000 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u64Add =>
      cases h; exact smallOp_const _ 2 4 9600 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u64Sub =>
      cases h; exact smallOp_const _ 2 4 9600 x (valFits_bv hWin (by norm_num) _) rfl rfl rfl (by decide) (by decide)
  | u8ToNat =>
      cases h
      have hb : _root_.ReductionDsl.bits x.toNat ≤ 9 :=
        bits_le_of_le_pow (le_of_lt (lt_of_lt_of_le x.isLt (by norm_num)))
      refine ⟨fits_of_lt64 hWin (lt_trans x.isLt (by norm_num)),
        by change 1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1) ≤ 2 ^ 40; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 8 + 1600 * (1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1)) ≤ 17600; omega
  | pu32ToNat =>
      cases h
      have hb : _root_.ReductionDsl.bits x.toNat ≤ 33 :=
        bits_le_of_le_pow (le_of_lt (lt_of_lt_of_le x.toBitVec.isLt (by norm_num)))
      refine ⟨fits_of_lt64 hWin (lt_trans x.toBitVec.isLt (by norm_num)),
        by change 1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1) ≤ 2 ^ 40; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 32 + 1600 * (1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1)) ≤ 56000; omega
  | u32ToNat =>
      cases h
      have hb : _root_.ReductionDsl.bits x.toNat ≤ 33 :=
        bits_le_of_le_pow (le_of_lt (lt_of_lt_of_le x.isLt (by norm_num)))
      refine ⟨valFits_u32_toNat hWin x,
        by change 1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1) ≤ 2 ^ 40; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 32 + 1600 * (1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1)) ≤ 56000; omega
  | u64ToNat =>
      cases h
      have hb : _root_.ReductionDsl.bits x.toNat ≤ 65 :=
        bits_le_of_le_pow (le_of_lt (lt_of_lt_of_le x.isLt (by norm_num)))
      refine ⟨fits_of_lt64 hWin x.isLt,
        by change 1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1) ≤ 2 ^ 40; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 64 + 1600 * (1 + (_root_.ReductionDsl.bits x.toNat / 256 + 1)) ≤ 107200; omega
  | bv256ToPbytes32 =>
      cases h; have hl := bytes_length_word256ToBytes x
      refine ⟨fits_of_lt64 hWin (by rw [aEnc_pbytes_length]; change 9 * (_root_.SignalPqxdh.word256ToBytes x).length + 1 < 2 ^ 64; rw [hl]; norm_num),
        by change 1 + ((_root_.SignalPqxdh.word256ToBytes x).length + 31) / 32 + 1 ≤ 2 ^ 40; rw [hl]; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 32 + 1600 * (1 + (((_root_.SignalPqxdh.word256ToBytes x).length + 31) / 32 + 1)) ≤ 57600
      rw [hl]; omega
  | bv256ToBytes32 =>
      cases h; have hl := bytes_length_keyToBytes32 x
      refine ⟨fits_of_lt64 hWin (by rw [aEnc_bytes_length]; change 9 * (CryptoGames.HMAC.keyToBytes32 x).length + 1 < 2 ^ 64; rw [hl]; norm_num),
        by change 1 + ((CryptoGames.HMAC.keyToBytes32 x).length + 31) / 32 + 1 ≤ 2 ^ 40; rw [hl]; omega,
        (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
      change 1600 * 32 + 1600 * (1 + (((CryptoGames.HMAC.keyToBytes32 x).length + 31) / 32 + 1)) ≤ 57600
      rw [hl]; omega
  | bytesLit k v =>
      dsimp only [smallPureOpWork] at h
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 hcond
        have hk' : k.val ≤ 64 := Nat.le_of_ble_eq_true hk
        have hv' : v.length ≤ 64 := Nat.le_of_ble_eq_true hv
        refine ⟨fits_of_lt64 hWin (by rw [aEnc_bytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega),
          by change 1 + ((v.length + 31) / 32 + 1) ≤ 2 ^ 40; omega,
          (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
        change 1600 * (k.val + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) ≤ 1600 * (k.val + v.length + 5)
        omega
      · cases h
  | pbytesLit k v =>
      dsimp only [smallPureOpWork] at h
      split at h
      · rename_i hcond
        cases h
        obtain ⟨hk, hv⟩ := Bool.and_eq_true_iff.1 hcond
        have hk' : k.val ≤ 64 := Nat.le_of_ble_eq_true hk
        have hv' : v.length ≤ 64 := Nat.le_of_ble_eq_true hv
        refine ⟨fits_of_lt64 hWin (by rw [aEnc_pbytes_length]; change 9 * v.length + 1 < 2 ^ 64; omega),
          by change 1 + ((v.length + 31) / 32 + 1) ≤ 2 ^ 40; omega,
          (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_⟩
        change 1600 * (k.val + v.length) + 1600 * (1 + ((v.length + 31) / 32 + 1)) ≤ 1600 * (k.val + v.length + 5)
        omega
      · cases h
  | _ => cases h

theorem PureBnd.ofStatic {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    {B : ℕ} (h : staticPureBound e = Option.some B) :
    PureBnd ℓ w Pt MP e P B := by
  induction e generalizing B with
  | var _ | unit | bool _ | none | nil =>
      cases h; exact ⟨trivial, fun _ _ => ⟨trivial, le_rfl⟩⟩
  | nat n =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hn; cases h; exact ⟨trivial, fun _ _ => ⟨fits_of_ble_1G hWin hn, le_rfl⟩⟩
      · cases h
  | op o a iha =>
      rcases o with (o | o) | o
      · dsimp only [staticPureBound] at h
        obtain ⟨Ba, Bo, ha, ho, hsum⟩ := optAdd_eq_some h
        subst hsum
        exact PureBnd.atomicOp hWin o a (iha (P := P) ha)
          (fun ρ _ => (smallPureOpWork_ok hWin o ho _).1)
          (fun ρ _ => (smallPureOpWork_ok hWin o ho _).2.1)
          (fun ρ _ => (smallPureOpWork_ok hWin o ho _).2.2)
      · cases h
      · cases h
  | divK k a iha =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hk
        obtain ⟨hpa, hba⟩ := iha (P := P) h
        exact ⟨hpa, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hk, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩
      · cases h
  | modK k a iha =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hk
        obtain ⟨hpa, hba⟩ := iha (P := P) h
        exact ⟨hpa, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hk, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩
      · cases h
  | not a iha => exact (iha (P := P) h).not
  | fst a iha => exact (iha (P := P) h).fst
  | snd a iha => exact (iha (P := P) h).snd
  | inl a iha =>
      obtain ⟨hpa, hba⟩ := iha (P := P) h; exact ⟨hpa, hba⟩
  | inr a iha =>
      obtain ⟨hpa, hba⟩ := iha (P := P) h; exact ⟨hpa, hba⟩
  | some a iha => exact (iha (P := P) h).some
  | len a iha => exact (iha (P := P) h).len
  | tconst a iha =>
      obtain ⟨hpa, hba⟩ := iha (P := P) h; exact ⟨hpa, hba⟩
  | sub a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      obtain ⟨hpa, hba⟩ := iha (P := P) ha; obtain ⟨hpb, hbb⟩ := ihb (P := P) hb
      exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  | lt a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      obtain ⟨hpa, hba⟩ := iha (P := P) ha; obtain ⟨hpb, hbb⟩ := ihb (P := P) hb
      exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  | eqN a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      exact (iha (P := P) ha).eqN (ihb (P := P) hb)
  | and a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      exact (iha (P := P) ha).and (ihb (P := P) hb)
  | pair a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      exact (iha (P := P) ha).pair (ihb (P := P) hb)
  | take a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      obtain ⟨hpa, hba⟩ := iha (P := P) ha; obtain ⟨hpb, hbb⟩ := ihb (P := P) hb
      exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  | tget a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      obtain ⟨hpa, hba⟩ := iha (P := P) ha; obtain ⟨hpb, hbb⟩ := ihb (P := P) hb
      exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩, Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  | letE a b iha ihb =>
      obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
      exact (iha (P := P) ha).letE (ihb (P := fun _ => True) hb |>.conseq (fun _ _ => trivial) le_rfl)
  | appendL K a b iha ihb =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hK
        obtain ⟨Ba, Bb, ha, hb, hsum⟩ := optAdd_eq_some h; subst hsum
        exact PureBnd.appendL K (fits_of_ble_1G hWin hK) (iha (P := P) ha) (ihb (P := P) hb)
      · cases h
  | ite c a b ihc iha ihb =>
      obtain ⟨Bc, Bm, hc, hm, hsum⟩ := optAdd_eq_some h
      obtain ⟨Ba, Bb, ha, hb, hmax⟩ := optMax_eq_some hm
      subst hsum hmax
      exact (ihc (P := P) hc).ite (iha (P := P) ha) (ihb (P := P) hb)
  | caseOpt c a b ihc iha ihb =>
      obtain ⟨Bc, Bm, hc, hm, hsum⟩ := optAdd_eq_some h
      obtain ⟨Ba, Bb, ha, hb, hmax⟩ := optMax_eq_some hm
      subst hsum hmax
      exact (ihc (P := P) hc).caseOpt
        (iha (P := fun _ => True) ha |>.conseq (fun _ _ => trivial) le_rfl)
        (ihb (P := fun _ => True) hb |>.conseq (fun _ _ => trivial) le_rfl)
  | caseSum c a b ihc iha ihb =>
      obtain ⟨Bc, Bm, hc, hm, hsum⟩ := optAdd_eq_some h
      obtain ⟨Ba, Bb, ha, hb, hmax⟩ := optMax_eq_some hm
      subst hsum hmax
      exact (ihc (P := P) hc).caseSum
        (iha (P := fun _ => True) ha |>.conseq (fun _ _ => trivial) le_rfl)
        (ihb (P := fun _ => True) hb |>.conseq (fun _ _ => trivial) le_rfl)
  | tset m i a ihm ihi iha =>
      obtain ⟨Bmi, Ba, hmi, ha, hsum⟩ := optAdd_eq_some h
      obtain ⟨Bm, Bi, hm, hi, hsum2⟩ := optAdd_eq_some hmi
      subst hsum hsum2
      obtain ⟨hpm, hbm⟩ := ihm (P := P) hm
      obtain ⟨hpi, hbi⟩ := ihi (P := P) hi
      obtain ⟨hpa, hba⟩ := iha (P := P) ha
      refine ⟨⟨hpm, hpi, hpa⟩, fun ρ hP => ⟨⟨(hbm ρ hP).1, (hbi ρ hP).1, (hba ρ hP).1⟩, ?_⟩⟩
      exact Nat.add_le_add (Nat.add_le_add (hbm ρ hP).2 (hbi ρ hP).2) (hba ρ hP).2
  | findB K l p ihl ihp =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hK
        obtain ⟨Bl, Bkp, hl, hkp, hsum⟩ := optAdd_eq_some h
        obtain ⟨Bp, hp, hmul⟩ := optMul_eq_some hkp
        subst hsum hmul
        obtain ⟨hpl, hbl⟩ := ihl (P := P) hl
        obtain ⟨hpp, hbp⟩ := ihp (P := fun _ => True) hp
        refine ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hK, (hbl ρ hP).1,
          fun x _ => (hbp (.cons x ρ) trivial).1⟩, ?_⟩⟩
        exact Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K Bp _ (fun x => (hbp (.cons x ρ) trivial).2))
      · cases h
  | anyB K l p ihl ihp =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hK
        obtain ⟨Bl, Bkp, hl, hkp, hsum⟩ := optAdd_eq_some h
        obtain ⟨Bp, hp, hmul⟩ := optMul_eq_some hkp
        subst hsum hmul
        obtain ⟨hpl, hbl⟩ := ihl (P := P) hl
        obtain ⟨hpp, hbp⟩ := ihp (P := fun _ => True) hp
        refine ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hK, (hbl ρ hP).1,
          fun x _ => (hbp (.cons x ρ) trivial).1⟩, ?_⟩⟩
        exact Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K Bp _ (fun x => (hbp (.cons x ρ) trivial).2))
      · cases h
  | mapB K l p ihl ihp =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hK
        obtain ⟨Bl, Bkp, hl, hkp, hsum⟩ := optAdd_eq_some h
        obtain ⟨Bp, hp, hmul⟩ := optMul_eq_some hkp
        subst hsum hmul
        obtain ⟨hpl, hbl⟩ := ihl (P := P) hl
        obtain ⟨hpp, hbp⟩ := ihp (P := fun _ => True) hp
        refine ⟨⟨hpl, hpp⟩, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hK, (hbl ρ hP).1,
          fun x _ => (hbp (.cons x ρ) trivial).1⟩, ?_⟩⟩
        exact Nat.add_le_add (hbl ρ hP).2 (loopX_le_mul K Bp _ (fun x => (hbp (.cons x ρ) trivial).2))
      · cases h
  | foldrB K l z f ihl ihz ihf =>
      dsimp only [staticPureBound] at h
      split at h
      · rename_i hK
        obtain ⟨Blz, Bkf, hlz, hkf, hsum⟩ := optAdd_eq_some h
        obtain ⟨Bl, Bz, hl, hz, hsum2⟩ := optAdd_eq_some hlz
        obtain ⟨Bf, hf, hmul⟩ := optMul_eq_some hkf
        subst hsum hsum2 hmul
        obtain ⟨hpl, hbl⟩ := ihl (P := P) hl
        obtain ⟨hpz, hbz⟩ := ihz (P := P) hz
        obtain ⟨hpf, hbf⟩ := ihf (P := fun _ => True) hf
        refine ⟨⟨hpl, hpz, hpf⟩, fun ρ hP => ⟨⟨fits_of_ble_1G hWin hK, (hbl ρ hP).1, (hbz ρ hP).1,
          fun _ x _ => (hbf _ trivial).1⟩, ?_⟩⟩
        exact Nat.add_le_add (Nat.add_le_add (hbl ρ hP).2 (hbz ρ hP).2)
          (foldrX_le_mul _ K Bf _ _ (fun x acc => (hbf (.cons x (.cons acc ρ)) trivial).2))
      · cases h
  | add _ _ | mulK _ _ | cons _ _ => cases h

theorem KEOK.ofStatic {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    {B B' : ℕ} (h : staticPureBound e = some B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ y => y = e.eval ρ) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK

theorem KEOK.ofStatic_true {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    {B B' : ℕ} (h : staticPureBound e = some B) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P e (fun _ _ => True) B' :=
  ((PureBnd.ofStatic hWin e h).mono hB).toKEOK_post (fun _ _ => trivial)

end StaticPure

/-! ## §5. Extended `PureBnd` Combinators (`foldrB_inv`, arithmetic, tables, ops) -/

section PureBndExt

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

theorem PureBnd.add {Γ : List (Ty (atomicSig ℓ Pt))} {ea eb : AE Γ .nat}
    {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb)
    (hfit : ∀ ρ, P ρ → Fits w (ea.eval ρ + eb.eval ρ)) :
    PureBnd ℓ w Pt MP (.add ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  refine ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1, ?_⟩,
    Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩
  change Fits w ((pureifyExpr ea hpa).eval ρ + (pureifyExpr eb hpb).eval ρ)
  rw [pureifyExpr_eval, pureifyExpr_eval]; exact hfit ρ hP

theorem PureBnd.sub {Γ : List (Ty (atomicSig ℓ Pt))} {ea eb : AE Γ .nat}
    {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.sub ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩,
    Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.lt {Γ : List (Ty (atomicSig ℓ Pt))} {ea eb : AE Γ .nat}
    {P : Env Γ → Prop} {Ba Bb : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba) (hb : PureBnd ℓ w Pt MP eb P Bb) :
    PureBnd ℓ w Pt MP (.lt ea eb) P (Ba + Bb) := by
  obtain ⟨hpa, hba⟩ := ha; obtain ⟨hpb, hbb⟩ := hb
  exact ⟨⟨hpa, hpb⟩, fun ρ hP => ⟨⟨(hba ρ hP).1, (hbb ρ hP).1⟩,
    Nat.add_le_add (hba ρ hP).2 (hbb ρ hP).2⟩⟩

theorem PureBnd.mulK {Γ : List (Ty (atomicSig ℓ Pt))} (k : ℕ) {ea : AE Γ .nat}
    {P : Env Γ → Prop} {Ba : ℕ} (hk : Fits w k) (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hfit : ∀ ρ, P ρ → Fits w (k * ea.eval ρ)) :
    PureBnd ℓ w Pt MP (.mulK k ea) P Ba := by
  obtain ⟨hpa, hba⟩ := ha
  refine ⟨hpa, fun ρ hP => ⟨⟨hk, (hba ρ hP).1, ?_⟩, (hba ρ hP).2⟩⟩
  change Fits w (k * (pureifyExpr ea hpa).eval ρ)
  rw [pureifyExpr_eval]; exact hfit ρ hP

theorem PureBnd.divK {Γ : List (Ty (atomicSig ℓ Pt))} (k : ℕ) {ea : AE Γ .nat}
    {P : Env Γ → Prop} {Ba : ℕ} (hk : Fits w k) (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP (.divK k ea) P Ba := by
  obtain ⟨hpa, hba⟩ := ha
  exact ⟨hpa, fun ρ hP => ⟨⟨hk, (hba ρ hP).1⟩, (hba ρ hP).2⟩⟩

theorem PureBnd.take {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {en : AE Γ .nat} {el : AE Γ (.list a)} {P : Env Γ → Prop} {Bn Bl : ℕ}
    (hn : PureBnd ℓ w Pt MP en P Bn) (hl : PureBnd ℓ w Pt MP el P Bl) :
    PureBnd ℓ w Pt MP (.take en el) P (Bn + Bl) := by
  obtain ⟨hpn, hbn⟩ := hn; obtain ⟨hpl, hbl⟩ := hl
  exact ⟨⟨hpn, hpl⟩, fun ρ hP => ⟨⟨(hbn ρ hP).1, (hbl ρ hP).1⟩,
    Nat.add_le_add (hbn ρ hP).2 (hbl ρ hP).2⟩⟩

theorem PureBnd.tconst {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {ea : AE Γ a} {P : Env Γ → Prop} {Ba : ℕ} (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP (.tconst ea) P Ba := by
  obtain ⟨hpa, hba⟩ := ha; exact ⟨hpa, hba⟩

theorem PureBnd.tget {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {em : AE Γ (.tbl a)} {ei : AE Γ .nat} {P : Env Γ → Prop} {Bm Bi : ℕ}
    (hm : PureBnd ℓ w Pt MP em P Bm) (hi : PureBnd ℓ w Pt MP ei P Bi) :
    PureBnd ℓ w Pt MP (.tget em ei) P (Bm + Bi) := by
  obtain ⟨hpm, hbm⟩ := hm; obtain ⟨hpi, hbi⟩ := hi
  exact ⟨⟨hpm, hpi⟩, fun ρ hP => ⟨⟨(hbm ρ hP).1, (hbi ρ hP).1⟩,
    Nat.add_le_add (hbm ρ hP).2 (hbi ρ hP).2⟩⟩

theorem PureBnd.tset {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {em : AE Γ (.tbl a)} {ei : AE Γ .nat} {ea : AE Γ a} {P : Env Γ → Prop} {Bm Bi Ba : ℕ}
    (hm : PureBnd ℓ w Pt MP em P Bm) (hi : PureBnd ℓ w Pt MP ei P Bi)
    (ha : PureBnd ℓ w Pt MP ea P Ba) :
    PureBnd ℓ w Pt MP (.tset em ei ea) P (Bm + Bi + Ba) := by
  obtain ⟨hpm, hbm⟩ := hm; obtain ⟨hpi, hbi⟩ := hi; obtain ⟨hpa, hba⟩ := ha
  exact ⟨⟨hpm, hpi, hpa⟩, fun ρ hP => ⟨⟨(hbm ρ hP).1, (hbi ρ hP).1, (hba ρ hP).1⟩,
    Nat.add_le_add (Nat.add_le_add (hbm ρ hP).2 (hbi ρ hP).2) (hba ρ hP).2⟩⟩

theorem foldr_inv_len {α β : Type} (f : α → β → β) (z : β) (Inv : ℕ → β → Prop)
    (hz : Inv 0 z) (hstep : ∀ x m acc, Inv m acc → Inv (m + 1) (f x acc)) :
    ∀ xs : List α, Inv xs.length (xs.foldr f z)
  | [] => hz
  | x :: xs => hstep x xs.length (xs.foldr f z) (foldr_inv_len f z Inv hz hstep xs)

private theorem foldrX_le_of_inv {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (z : β) (Inv : ℕ → β → Prop) (Bf : ℕ) (K : ℕ)
    (hz : Inv 0 z) (hstep : ∀ x m acc, m < K → Inv m acc → Inv (m + 1) (f x acc))
    (hg : ∀ x m acc, m < K → Inv m acc → g x acc ≤ Bf) :
    ∀ xs : List α, xs.length ≤ K → Inv xs.length (xs.foldr f z) ∧ foldrX f g xs z ≤ xs.length * Bf
  | [], _ => ⟨hz, Nat.zero_le _⟩
  | x :: xs, hlen => by
      have hlt : xs.length < K := by simp only [List.length_cons] at hlen; omega
      obtain ⟨hinv, hwx⟩ := foldrX_le_of_inv f g z Inv Bf K hz hstep hg xs (le_of_lt hlt)
      refine ⟨hstep x xs.length _ hlt hinv, ?_⟩
      have hstepW := hg x xs.length _ hlt hinv
      simp only [foldrX, List.length_cons, Nat.succ_mul]
      omega

/-- Invariant-guided `PureBnd` rule for `.foldrB K l z f`. The invariant `Inv ρ m acc` is indexed
by the number `m < K` of suffix steps already folded, discharging `.add`/`.cons` fit obligations
inside `f` directly from `m < K`. -/
theorem PureBnd.foldrB_inv {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (hK : Fits w K) {el : AE Γ (.list a)} {ez : AE Γ b}
    {ef : AE (a :: b :: Γ) b} {P : Env Γ → Prop} {Bl Bz Bf : ℕ}
    (Inv : Env Γ → ℕ → b.denote → Prop)
    (hl : PureBnd ℓ w Pt MP el P Bl) (hz : PureBnd ℓ w Pt MP ez P Bz)
    (hz_inv : ∀ ρ, P ρ → Inv ρ 0 (ez.eval ρ))
    (hf_step : ∀ ρ x m acc, P ρ → m < K → Inv ρ m acc →
      Inv ρ (m + 1) (ef.eval (.cons x (.cons acc ρ))))
    (hf : PureBnd ℓ w Pt MP ef
      (fun ρ' => ∃ m < K, P (envTl (envTl ρ')) ∧ Inv (envTl (envTl ρ')) m (envHd (envTl ρ'))) Bf) :
    PureBnd ℓ w Pt MP (.foldrB K el ez ef) P (Bl + Bz + K * Bf) := by
  obtain ⟨hpl, hbl⟩ := hl; obtain ⟨hpz, hbz⟩ := hz; obtain ⟨hpf, hbf⟩ := hf
  refine ⟨⟨hpl, hpz, hpf⟩, fun ρ hP => ?_⟩
  have hevl : (pureifyExpr el hpl).eval ρ = el.eval ρ := pureifyExpr_eval el hpl ρ
  have hevz : (pureifyExpr ez hpz).eval ρ = ez.eval ρ := pureifyExpr_eval ez hpz ρ
  have hevf : ∀ x acc, (pureifyExpr ef hpf).eval (.cons x (.cons acc ρ)) =
      ef.eval (.cons x (.cons acc ρ)) := fun x acc => pureifyExpr_eval ef hpf _
  dsimp only [pureifyExpr] at hevl hevz hevf
  have hfold_eq : ∀ s : List a.denote,
      s.foldr (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ))) (ez.eval ρ) =
      s.foldr (fun y acc => ef.eval (.cons y (.cons acc ρ))) (ez.eval ρ) :=
    fun s => by congr 1; funext y acc; exact pureifyExpr_eval ef hpf _
  have htake_len : ((el.eval ρ).take K).length ≤ K := by simp only [List.length_take]; omega
  refine ⟨⟨hK, (hbl ρ hP).1, (hbz ρ hP).1, ?_⟩, ?_⟩
  · intro j x hj
    rw [hevl] at hj ⊢
    rw [hevz]
    have hjlt : j < ((el.eval ρ).take K).length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
      cases hj
    set suf := ((el.eval ρ).take K).drop (j + 1)
    have hsuf_lt : suf.length < K := by
      simp only [suf, List.length_drop]; omega
    change exprFitsW w (aEnc ℓ Pt) (pureifyExpr ef hpf) (.cons x (.cons
      (suf.foldr (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ))) (ez.eval ρ)) ρ))
    rw [hfold_eq suf]
    set acc0 := suf.foldr (fun y acc => ef.eval (.cons y (.cons acc ρ))) (ez.eval ρ)
    have hinv_suf : Inv ρ suf.length acc0 := by
      have h := foldrX_le_of_inv (fun y acc => ef.eval (.cons y (.cons acc ρ)))
        (fun _ _ => 0) (ez.eval ρ) (Inv ρ) 0 K (hz_inv ρ hP)
        (fun y m acc hm hi => hf_step ρ y m acc hP hm hi) (fun _ _ _ _ _ => le_rfl)
        suf (le_of_lt hsuf_lt)
      exact h.1
    exact (hbf (.cons x (.cons acc0 ρ)) ⟨suf.length, hsuf_lt, hP, hinv_suf⟩).1
  · change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr el hpl) ρ +
      exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ez hpz) ρ +
      foldrX (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
        (fun y acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
        (((pureifyExpr el hpl).eval ρ).take K) ((pureifyExpr ez hpz).eval ρ) ≤ Bl + Bz + K * Bf
    have h1 := (hbl ρ hP).2; have h2 := (hbz ρ hP).2
    have hfx := (foldrX_le_of_inv
      (fun y acc => (pureifyExpr ef hpf).eval (.cons y (.cons acc ρ)))
      (fun y acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ef hpf) (.cons y (.cons acc ρ)))
      (ez.eval ρ) (Inv ρ) Bf K (hz_inv ρ hP)
      (fun y m acc hm hi => by rw [pureifyExpr_eval ef hpf]; exact hf_step ρ y m acc hP hm hi)
      (fun y m acc hm hi => (hbf (.cons y (.cons acc ρ)) ⟨m, hm, hP, hi⟩).2)
      ((el.eval ρ).take K) htake_len).2
    have hmul : ((el.eval ρ).take K).length * Bf ≤ K * Bf := Nat.mul_le_mul_right Bf htake_len
    rw [pureifyExpr_eval el hpl, pureifyExpr_eval ez hpz]
    omega

/-- `PureBnd` leaf for `.u8OfNat a` when `a.eval ρ < 2 ^ 64`. -/
theorem PureBnd.u8OfNat (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : AE Γ .nat} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hbound : ∀ ρ, P ρ → a.eval ρ < 2 ^ 64) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl .u8OfNat)) a) P (Ba + 8000) := by
  refine PureBnd.atomicOp hWin (Bo := 8000) .u8OfNat a ha
    (fun _ _ => valFits_bv hWin (by norm_num) _)
    (fun ρ hP => by
      have hb := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      simp only [Ops.ioW, Ty.io, _root_.ReductionDsl.AtomicSort.io]; omega)
    (fun ρ hP => by
      have hb := bits_le_of_le_pow (le_of_lt (hbound ρ hP))
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      simp only [compSz, Ops.ioW, Ty.io, AtomicPureOp.cost, _root_.ReductionDsl.AtomicSort.io]; omega)

/-- `PureBnd` leaf for `.bytesEq m m (.pair a (.op (.bytesLit m []) .unit))` when
`a.eval ρ` has length `≤ 2 ^ 20`. -/
theorem PureBnd.bytesEq_nil (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    (m : ℕ+) {a : AE Γ (B m)} {P : Env Γ → Prop} {Ba : ℕ}
    (ha : PureBnd ℓ w Pt MP a P Ba) (hlen : ∀ ρ, P ρ → (a.eval ρ).length ≤ 2 ^ 20) :
    PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.bytesEq m m)))
        (.pair a (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (.inl (.inl (.bytesLit m []))) .unit)))
      P (Ba + 1600 * (3 * m.val + 11) + 1600 * (2 ^ 15)) := by
  have hlit : PureBnd ℓ w Pt MP
      (Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (.inl (.inl (.bytesLit m []))) .unit : AE Γ (B m)) P (1600 * (m.val + 5)) := by
    refine (PureBnd.atomicOp hWin (Bo := 1600 * (m.val + 5)) (.bytesLit m []) .unit
      (PureBnd.zeroWork hWin .unit rfl)
      (fun _ _ => fits_of_lt64 hWin (by rw [aEnc_bytes_length]; change 9 * ([] : List (BitVec 8)).length + 1 < 2 ^ 64; simp))
      (fun _ _ => by change 1 + ((([] : List (BitVec 8)).length + 31) / 32 + 1) ≤ 2 ^ 40; simp)
      (fun _ _ => (rkPureOpW_le_1600 ℓ Pt w _ _).trans (by
        change 1600 * (m.val + ([] : List (BitVec 8)).length) +
          1600 * (1 + ((([] : List (BitVec 8)).length + 31) / 32 + 1)) ≤ 1600 * (m.val + 5)
        simp only [List.length_nil]; omega))).mono (by omega)
  refine (PureBnd.atomicOp hWin (Bo := 1600 * (2 * m.val + 6) + 1600 * 2 ^ 15) (.bytesEq m m) _
    (ha.pair hlit) (fun _ _ => trivial)
    (fun ρ hP => by
      have hl : (a.eval ρ).length ≤ 2 ^ 20 := hlen ρ hP
      change 1 + (((a.eval ρ).length + 31) / 32 + 1) +
        ((([] : List (BitVec 8)).length + 31) / 32 + 1) + 1 ≤ 2 ^ 40
      simp only [List.length_nil]
      omega)
    (fun ρ hP => by
      have hl : (a.eval ρ).length ≤ 2 ^ 20 := hlen ρ hP
      refine (rkPureOpW_le_1600 ℓ Pt w _ _).trans ?_
      change 1600 * (m.val + m.val) + 1600 *
        (min (a.eval ρ).length ([] : List (BitVec 8)).length / w + 1) ≤ _
      simp only [List.length_nil, Nat.min_zero, Nat.zero_div]
      omega)).mono (by omega)

end PureBndExt

/-! ## §6. Shared SPQR Tabled-Op `KEOK` Rules (`KEOK.spqrTabledLay`, `KEOK.spqrTabled`) -/

section SpqrTabled

/-- `KEOK.tabledOp` passing both the `layEnc` guard-cap bound and `Sat` to `hpost`. -/
theorem KEOK.tabledOpLay {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o))
    {P : Env Γ → Prop}
    {Qa : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom o).denote → Prop}
    {Q : Env Γ → ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod o).denote → Prop}
    {Ba Bq Bpost : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqry : ∀ ρ x, P ρ → Qa ρ x →
      qc.XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ Bq ∧ Q_dom (.inl (.inl ⟨o, ho⟩)) x)
    (hpost : ∀ ρ x y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) _ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y →
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y →
      let pe := pureifyExpr (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ)
        ((exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho))
      exprFitsW w (aEnc ℓ Pt) pe (.cons y (.cons x ρ)) ∧
        Q ρ (pe.eval (.cons y (.cons x ρ))) ∧
        exprWork (rkPureOpW ℓ Pt w) pe (.cons y (.cons x ρ)) ≤ Bpost) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op o a) Q (Ba + Bq + Bpost) := by
  have hpPost : ExprOps IsPureE2EOp (((modelRawTbl ℓ Pt (keyIndSpec S) MP o).get ho).postE Γ) :=
    (exprOps_renameM _ _).2 (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP o ho)
  unfold KEOK
  rw [lowerKindE_tabledOp S ℓ MP w (hwPos hWin) o ho a hpPost]
  refine (ha.bind ((KindOK.query (Be := 0) (Bq := Bq)
    _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (.inl (.inl ⟨o, ho⟩)) (.var .zero)
    (Q := fun _ y =>
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
      ValFitsW w (aEnc ℓ Pt) codT y ∧
        (∀ hn : codT.NoTbl,
          (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤ e2eOpGuardCap ℓ o) ∧
        Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y)
    (fun ρ' ⟨hP, hqa⟩ _ => by
      rcases ρ' with _ | ⟨x, ρ⟩
      exact ⟨trivial, le_rfl, hqry ρ x hP hqa⟩)
    (fun _ _ _ y hA =>
      ⟨compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       compKindAnsPred_valFitsW MP hWin hℓ hcap (.inl (.inl ⟨o, ho⟩)) hnh _ y hA,
       fun _ => (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).1,
       (compKindAnsPred_sat_op MP hWin o ho hnh _ y hA).2⟩)).bind
    (KindOK.ret _ _ _ (B := Bpost)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.1)
      (fun ρ'' ⟨⟨hP, hqa⟩, hvy, hly, hsy⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
        exact (hpost ρ x y hP hρ''.2.2 hqa hρ''.2.1 hvy hly hsy).2.2)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `KEOK` rule for any tabled `AtomicSpqrKemOp` with `layEnc` cap bound and `Sat`. -/
theorem KEOK.spqrTabledLay {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote →
        Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote →
        Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      (∀ hn : codT.NoTbl, (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT hn) y).length ≤
        e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) →
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) := by
  have hnh : isNonHmacE2EOp (spqrAOp ℓ MP op) = true := by cases op <;> rfl
  refine KEOK.conseq
    (KEOK.tabledOpLay hWin hℓ hcap (spqrAOp ℓ MP op) (spqrAOp_tabled S ℓ Pt MP op) hnh a
      (Ba := Ba) (Bq := Bq) (Bpost := 0) ha
      (fun ρ x hP hx => hQry x (hqlen ρ x hP hx))
      (fun ρ x y hP _ hx _ _ hly hsy => ⟨trivial, hQ ρ x y hP hx hly hsy, le_rfl⟩))
    (fun _ h _ => h) (fun _ _ _ _ h => h) (by omega)

/-- `KEOK` rule for any tabled `AtomicSpqrKemOp` (drop-in replacement for `HaltedKindSpqrRecvPrepKCOK.KEOK.spqrTabled`). -/
theorem KEOK.spqrTabled {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcap : cap ≤ 2 ^ 30)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (op : AtomicSpqrKemOp) {N Bq Ba : ℕ}
    (hQry : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom op N Bq)
    (a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)))
    {P : Env Γ → Prop}
    {Qa : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).dom (spqrAOp ℓ MP op)).denote →
        Prop}
    {Q : Env Γ →
      ((atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cod (spqrAOp ℓ MP op)).denote →
        Prop}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hqlen : ∀ ρ x, P ρ → Qa ρ x →
      (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
        (spqrKTag S ℓ Pt MP w hWin op) x)).length ≤ N)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x →
      let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (spqrKTag S ℓ Pt MP w hWin op)
      Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ (spqrAOp ℓ MP op)) 0 codT) y →
      Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.op (spqrAOp ℓ MP op) a) Q (Ba + Bq) :=
  KEOK.spqrTabledLay hWin hℓ hcap op hQry a ha hqlen (fun ρ x y hP hx _ hsy => hQ ρ x y hP hx hsy)

end SpqrTabled

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
