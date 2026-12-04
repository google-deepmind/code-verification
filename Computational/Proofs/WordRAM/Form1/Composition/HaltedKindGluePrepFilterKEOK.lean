/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`SetupFits32` appears in exported signatures)
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import (`KEOK` and `kindUniformShp` appear in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`isStruct` appears in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
-- proof-setup: allow-public-import (`e2eTargetGameCodecSat` appears in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`liftE2EExpr` appears in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
-- proof-setup: allow-public-import (`liftCtx` and `liftTy` appear in exported signatures)
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
-- proof-setup: allow-public-import (`filterLocalSmQueryE` appears in exported signatures)
public import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# `filterLocalSmQueryE` `KEOK` Sub-Walk for `PrepFuel` (`HaltedKindGluePrepFilterKEOK`, `#67`)

Untrusted, proofs only (`Computational/Proofs/`). Discharges the pure wire-filter sub-walk of
`prepLocalSmE2EE` using `AutoCompHaltedKindKOK.PureBnd`:
* `SmQCtLe` / `smQCtLe_of_qenc`: ciphertext bit-length cap `Wc` on `.dl` / `.ij` arms.
* `filterB nIO := 24 * nIO + 3000000` and `filterLocalSmQuery_lift_keok`.
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort B Env Expr PB PU32 Ty U32 Var atomicE2EOps
  atomicPureOps atomicSig bits e2ePartneredInnerBytes hdrOfV hdrT)
open SignalPqxdh (Primitives Setup SetupFits32)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (filterLocalSmQueryE hdrEqE initRegIdE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eCaseOpt eCaseSum eLet ext_refl_wk ext_step_wk
  hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId isNoneE optEqByE v)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Caps Sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (fits_of_lt64
  fits_opFitsK_of_le40)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKOK (PureBnd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (castExprTy_eq_self)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (isStruct
  isStruct_fits isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr pureifyExpr_eval
  rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (hdrConstShp outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK

private theorem env_get_zero_hd {S₀ : ReductionDsl.Sig} {a : Ty S₀} {Γ₀ : List (Ty S₀)}
    (ρ : Env (a :: Γ₀)) : ρ.get .zero = envHd ρ := by cases ρ; rfl

private theorem env_get_succ_tl {S₀ : ReductionDsl.Sig} {a t : Ty S₀} {Γ₀ : List (Ty S₀)}
    (ρ : Env (a :: Γ₀)) (i : Var Γ₀ t) : ρ.get (.succ i) = (envTl ρ).get i := by cases ρ; rfl

/-! ## §1. Ciphertext Wire-Length Predicate `SmQCtLe` & `smQCtLe_of_qenc` -/

/-- Ciphertext bit-length cap `Wc` on the `.dl` and `.ij` arms of a lifted `smQT` value. -/
@[expose] def SmQCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.smQT (ℓ := ℓ))).denote → Prop
  | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inl dl)) => (aEnc ℓ Pt (.bytes 32) dl.2).length ≤ Wc
  | .inr (.inr (.inr (.inl ij))) => (aEnc ℓ Pt (.bytes 32) ij.2).length ≤ Wc

/-- Every session query decoded by `(e2eTargetGameCodecSat S ℓ Pt w).qenc` from a target query
`t : (BhG S ℓ).Domain` with `(BitCodec.encode t).length ≤ nIO` satisfies `SmQCtLe ℓ Pt nIO`. -/
theorem smQCtLe_of_qenc {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.smQT (ℓ := ℓ)))).denote}
    (ht : (BitCodec.encode t).length ≤ nIO)
    (hq : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) :
    SmQCtLe ℓ Pt nIO p.2 := by
  rcases t with (_ | _) | ⟨i, sq⟩
  · cases hq
  · cases hq
  · cases Sum.inr.inj hq
    rcases sq with (((_ | _) | ⟨pt, c⟩) | ⟨pt, c⟩) | _
    · trivial
    · trivial
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤
        (true :: (BitCodec.encode i ++
          (false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      simp only [List.length_cons, List.length_append]; omega
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤
        (true :: (BitCodec.encode i ++
          (false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      simp only [List.length_cons, List.length_append]; omega
    · trivial

/-! ## §2. Pure-Op Lift Lemmas & `PureBnd` Combinators -/

/-- Dynamic step budget for `liftE2EExpr (filterLocalSmQueryE …)`. -/
@[expose] def filterB (nIO : ℕ) : ℕ := 24 * nIO + 3000000

section PureCombinators

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private abbrev mkAOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : AE Γ ((atomicPureOps ℓ Pt).dom o)) : AE Γ ((atomicPureOps ℓ Pt).cod o) :=
  Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.inl (.inl o)) a

private theorem lift_u32Lit {Γ} (x : BitVec 32) (a : EE Γ .unit) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.u32Lit x) a) = mkAOp (MP := MP) (.u32Lit x) (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) (.u32Lit x)) (castExprTy_eq_self _ _))

private theorem lift_finVal {Γ} {N : ℕ} (a : EE Γ (.base (.fin N))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.finVal N) a) = mkAOp (MP := MP) (.finVal N) (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) (.finVal N)) (castExprTy_eq_self _ _))

private theorem lift_u32OfNat {Γ} (a : EE Γ .nat) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .u32OfNat a) = mkAOp (MP := MP) .u32OfNat (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) .u32OfNat) (castExprTy_eq_self _ _))

private theorem lift_pu32Eq {Γ} (a : EE Γ (.prod (.base .pu32) (.base .pu32))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pu32Eq a) = mkAOp (MP := MP) .pu32Eq (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) .pu32Eq) (castExprTy_eq_self _ _))

private theorem lift_pbytesEq {Γ} (m n : ℕ+) (a : EE Γ (.prod (.base (.pbytes m)) (.base (.pbytes n)))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.pbytesEq m n) a) = mkAOp (MP := MP) (.pbytesEq m n) (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) (.pbytesEq m n)) (castExprTy_eq_self _ _))

private theorem lift_parsePreKeyWire {Γ} (a : EE Γ (.base (.bytes 32))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .parsePreKeyWire a) = mkAOp (MP := MP) .parsePreKeyWire (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) .parsePreKeyWire) (castExprTy_eq_self _ _))

private theorem lift_partneredInnerBytes {Γ} (a : EE Γ (.prod .bool (.prod (.base .u32)
    (.prod Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT (.base (.bytes 32)))))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .partneredInnerBytes a) =
      mkAOp (MP := MP) .partneredInnerBytes (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) .partneredInnerBytes) (castExprTy_eq_self _ _))

private theorem lift_checkShortCiphertext {Γ} (a : EE Γ (.prod (.base (.bytes 32)) (.opt (.base (.bytes 32))))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .checkShortCiphertext a) =
      mkAOp (MP := MP) .checkShortCiphertext (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (mkAOp (MP := MP) .checkShortCiphertext) (castExprTy_eq_self _ _))

private theorem eval_lift_parsePreKeyWire {Γ} (a : EE Γ (.base (.bytes 32))) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) (e2ePureOp .parsePreKeyWire a)).eval ρ =
      AtomicPureOp.eval ℓ Pt .parsePreKeyWire ((liftE2EExpr (Pt := Pt) a).eval ρ) :=
  congrArg (fun e => Expr.eval e ρ) (lift_parsePreKeyWire (MP := MP) a)

variable [BitCodec Pt]

private theorem pb_struct {Γ} {t} (e : AE Γ t) (hs : isStruct e = true) {P : Env Γ → Prop} :
    PureBnd ℓ w Pt MP e P 0 := by
  have h0 := isStruct_noOps e hs
  have hp : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine ⟨hp, fun ρ _ => ⟨?_, ?_⟩⟩
  · rw [exprFitsW_pureifyExpr]; exact isStruct_fits w (aEnc ℓ Pt) e ρ hs
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr e hp h0)]

private theorem pb_structB {Γ} {t} (e : AE Γ t) (hs : isStruct e = true) {P : Env Γ → Prop} {B : ℕ} :
    PureBnd ℓ w Pt MP e P B := (pb_struct e hs).mono (Nat.zero_le B)

private theorem pb_letStruct {Γ} {a b} {ea : AE Γ a} (ha : isStruct ea = true) {eb : AE (a :: Γ) b}
    {P : Env Γ → Prop} {B : ℕ}
    (hb : PureBnd ℓ w Pt MP eb (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) B) :
    PureBnd ℓ w Pt MP (.letE ea eb) P B :=
  (PureBnd.letE (pb_struct ea ha) hb).mono (by omega)

private theorem pb_iteStruct {Γ} {t} {ec : AE Γ .bool} (hc : isStruct ec = true) {ea eb : AE Γ t}
    {P : Env Γ → Prop} {B : ℕ} (ha : PureBnd ℓ w Pt MP ea P B) (hb : PureBnd ℓ w Pt MP eb P B) :
    PureBnd ℓ w Pt MP (.ite ec ea eb) P B :=
  (PureBnd.ite (pb_struct ec hc) ha hb).mono (by omega)

private theorem pb_caseSumStruct {Γ} {a b t} {ee : AE Γ (.sum a b)} (he : isStruct ee = true)
    {el : AE (a :: Γ) t} {er : AE (b :: Γ) t} {P : Env Γ → Prop} {B : ℕ}
    (hl : PureBnd ℓ w Pt MP el (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inl (envHd ρ')) B)
    (hr : PureBnd ℓ w Pt MP er (fun ρ' => P (envTl ρ') ∧ ee.eval (envTl ρ') = .inr (envHd ρ')) B) :
    PureBnd ℓ w Pt MP (.caseSum ee el er) P B :=
  (PureBnd.caseSum (pb_struct ee he) hl hr).mono (by omega)

/-- Single-`hioW` `PureBnd` combinator for ops whose `rkPureOpW = 1600 * cost + 1600 * ioW`. -/
private theorem pb_aop_io {Γ} (o : AtomicPureOp) {ea : AE Γ ((atomicPureOps ℓ Pt).dom o)}
    {P : Env Γ → Prop} {Ba Bo I : ℕ}
    (ha : PureBnd ℓ w Pt MP ea P Ba)
    (hval : ∀ ρ, P ρ → ValFitsW w (aEnc ℓ Pt) ((atomicPureOps ℓ Pt).cod o)
      ((atomicPureOps ℓ Pt).eval o (ea.eval ρ)))
    (hio : ∀ ρ, P ρ → (atomicPureOps ℓ Pt).ioW o (ea.eval ρ) ≤ I)
    (hFitI : Fits w (opFitsK * w * (I + 1)))
    (hrk : ∀ x, rkPureOpW ℓ Pt w o x = 1600 * AtomicPureOp.cost ℓ o + 1600 * (atomicPureOps ℓ Pt).ioW o x)
    (hBo : 1600 * AtomicPureOp.cost ℓ o + 1600 * I ≤ Bo) :
    PureBnd ℓ w Pt MP (mkAOp o ea) P (Ba + Bo) := by
  obtain ⟨hpa, hba⟩ := ha
  refine ⟨⟨trivial, hpa⟩, fun ρ hP => ?_⟩
  obtain ⟨hfa, hwa⟩ := hba ρ hP
  have hioρ := hio ρ hP
  have hop : pureifyExpr (mkAOp (MP := MP) o ea) ⟨trivial, hpa⟩ =
      Expr.op (O := atomicPureOps ℓ Pt) o (pureifyExpr ea hpa) := rfl
  rw [hop]; dsimp only [exprFitsW, exprWork]; rw [pureifyExpr_eval ea hpa ρ]
  refine ⟨⟨hfa, hval ρ hP, lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.succ_le_succ hioρ)) hFitI⟩, ?_⟩
  rw [hrk]; omega

omit [BitCodec Pt] in
private theorem bits_lt32_div {n : ℕ} (hn : n < 2 ^ 32) : bits n / 256 = 0 := by
  have h1 : Nat.log 2 n ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1; simp only [bits]; omega

private theorem valFitsW_u32 (hWin : RAMWordWindow w) (x : BitVec 32) :
    ValFitsW w (aEnc ℓ Pt) U32 x := by
  change Fits w (BitCodec.encode x).length; rw [encode_bv_length]; exact fits_of_lt64 hWin (by norm_num)

private theorem initRegId_lift_pb (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {Γe} {P : Env (liftCtx (Pt := Pt) Γe) → Prop}
    (sE : EE Γe (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sE) = true) :
    PureBnd ℓ w Pt MP (liftE2EExpr (Pt := Pt) (initRegIdE sE)) P 9600 := by
  have heq : liftE2EExpr (Pt := Pt) (initRegIdE sE) =
      .letE (liftE2EExpr (Pt := Pt) sE)
        (.caseOpt (liftE2EExpr (Pt := Pt)
            (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.initPrinOptE (.var .zero)))
          (mkAOp (.u32Lit 0#32) .unit)
          (mkAOp .u32OfNat (mkAOp (.finVal S.N_id) (.var .zero)))) := by
    unfold initRegIdE; dsimp only [eLet, eCaseOpt, v, liftE2EExpr]
    rw [lift_u32Lit, lift_u32OfNat, lift_finVal]; rfl
  have hFin : ∀ {Δ} {P' : Env (ReductionDsl.FinT S.N_id :: Δ) → Prop},
      PureBnd ℓ w Pt MP (mkAOp (.finVal S.N_id) (.var .zero)) P' 4800 := fun {Δ} {P'} =>
    (pb_aop_io (.finVal S.N_id) (Ba := 0) (Bo := 4800) (I := 2) (pb_struct (.var .zero) rfl)
      (fun ρ _ => fits_of_lt64 hWin (by
        let u : Fin S.N_id := ρ.get .zero; change u.val < 2 ^ 64; have := u.isLt; have := hS.1; omega))
      (fun ρ _ => by
        change (bits (ρ.get .zero).val / 256 + 1) + (bits (ρ.get .zero).val / 256 + 1) ≤ 2
        rw [bits_lt32_div (lt_of_lt_of_le (ρ.get .zero).isLt hS.1)])
      (fits_opFitsK_of_le40 hWin (by norm_num)) (fun _ => rfl) (by show 1600 * 1 + 1600 * 2 ≤ 4800; norm_num)).mono (by omega)
  have hU32 : ∀ {Δ} {P' : Env (ReductionDsl.FinT S.N_id :: Δ) → Prop},
      PureBnd ℓ w Pt MP (mkAOp .u32OfNat (mkAOp (.finVal S.N_id) (.var .zero))) P' 9600 := fun {Δ} {P'} =>
    pb_aop_io .u32OfNat (Ba := 4800) (Bo := 4800) (I := 2) hFin
      (fun _ _ => valFitsW_u32 hWin _)
      (fun ρ _ => by
        change (bits (ρ.get .zero).val / 256 + 1) + 1 ≤ 2
        rw [bits_lt32_div (lt_of_lt_of_le (ρ.get .zero).isLt hS.1)])
      (fits_opFitsK_of_le40 hWin (by norm_num)) (fun _ => rfl) (by show 1600 * 1 + 1600 * 2 ≤ 4800; norm_num)
  have hLit : ∀ {Δ} {P' : Env Δ → Prop},
      PureBnd ℓ w Pt MP (mkAOp (.u32Lit 0#32) .unit) P' 4800 := fun {Δ} {P'} =>
    (pb_aop_io (.u32Lit 0#32) (Ba := 0) (Bo := 4800) (I := 2) (pb_struct .unit rfl)
      (fun _ _ => valFitsW_u32 hWin _) (fun _ _ => by change 2 ≤ 2; norm_num)
      (fits_opFitsK_of_le40 hWin (by norm_num)) (fun _ => rfl) (by show 1600 * 1 + 1600 * 2 ≤ 4800; norm_num)).mono (by omega)
  exact PureBnd.ofEq heq
    ((PureBnd.letE (pb_struct _ hsS) (PureBnd.caseOpt (pb_struct _ rfl) hLit hU32)).mono (by omega))

private theorem pu32Eq_pb (hWin : RAMWordWindow w) {Γ} {P : Env Γ → Prop}
    (ea : AE Γ (.prod PU32 PU32)) (ha : isStruct ea = true) :
    PureBnd ℓ w Pt MP (mkAOp .pu32Eq ea) P 8000 :=
  (pb_aop_io .pu32Eq (Ba := 0) (Bo := 8000) (I := 4) (pb_struct ea ha) (fun _ _ => trivial)
    (fun ρ _ => by rcases ea.eval ρ with ⟨_, _⟩; change (1 + 1 + 1) + 1 ≤ 4; omega)
    (fits_opFitsK_of_le40 hWin (by norm_num)) (fun _ => rfl) (by show 1600 * 1 + 1600 * 4 ≤ 8000; norm_num)).mono (by omega)

/-- Unified `pbytesEq m m` bound for `(const, uniform)` pairs (`m = 32` or `m = 1568`). -/
private theorem pbytesEq_pb (hWin : RAMWordWindow w) {m : ℕ+} {L1 B : ℕ}
    (hB : 139 * (L1 / 64 + 1) + 1500 ≤ B)
    (hL1 : L1 ≤ 2000) {Γ} {P : Env Γ → Prop}
    (ea : AE Γ (.prod (PB m) (PB m))) (ha : isStruct ea = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (PB m) (1, 9 * L1 + 1) (ea.eval ρ).1 ∧
      Sat (aEnc ℓ Pt) (PB m) (500, 2 ^ 17) (ea.eval ρ).2) :
    PureBnd ℓ w Pt MP (mkAOp (.pbytesEq m m) ea) P B := by
  refine (PureBnd.atomicOp hWin (Bo := B) (.pbytesEq m m) ea (pb_struct ea ha)
    (fun _ _ => trivial) (fun ρ hP => ?_) (fun ρ hP => ?_)).mono (by omega)
  · obtain ⟨hs1, hs2⟩ := hSat ρ hP
    rcases hx : ea.eval ρ with ⟨pa, pb⟩; rw [hx] at hs1 hs2
    have h1 : (aEnc ℓ Pt (.pbytes m) pa).length ≤ 9 * L1 + 1 := hs1.2
    have h2 : (aEnc ℓ Pt (.pbytes m) pb).length ≤ 2 ^ 17 := hs2.2
    rw [aEnc_pbytes_length] at h1 h2
    change (1 + ((pa.length + 31) / 32 + 1) + ((pb.length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; omega
  · obtain ⟨hs1, _⟩ := hSat ρ hP
    rcases hx : ea.eval ρ with ⟨pa, pb⟩; rw [hx] at hs1
    have hal : (aEnc ℓ Pt (.pbytes m) pa).length ≤ 9 * L1 + 1 := hs1.2
    rw [aEnc_pbytes_length] at hal
    have hdiv : min pa.length pb.length / w ≤ L1 / 64 :=
      (Nat.div_le_div_left hWin.1 (by norm_num)).trans
        (Nat.div_le_div_right (le_trans (Nat.min_le_left _ _) (by omega)))
    have hex := blobEqExtra_pbytes_le w pa pb
    dsimp only [rkPureOpW]
    omega

section HdrEqOpaque
attribute [local irreducible] e2ePureOp

private theorem hdrEq_lift_pb (hWin : RAMWordWindow w)
    {Γe} {P : Env (liftCtx (Pt := Pt) Γe) → Prop}
    (h1 h2 : EE Γe Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT)
    (h1S : isStruct (liftE2EExpr (Pt := Pt) h1) = true)
    (h2S : isStruct (liftE2EExpr (Pt := Pt) h2) = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ hdrConstShp ((liftE2EExpr (Pt := Pt) h1).eval ρ) ∧
      Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) ((liftE2EExpr (Pt := Pt) h2).eval ρ)) :
    PureBnd ℓ w Pt MP (liftE2EExpr (Pt := Pt) (hdrEqE h1 h2)) P 35000 := by
  unfold hdrEqE optEqByE isNoneE eLet eCaseOpt
  dsimp only [liftE2EExpr, v, liftVar, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt]
  apply pb_letStruct (by dsimp only [isStruct]; simp only [h1S, h2S, Bool.and_self])
  have hProj : ∀ (ρ' : Env (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (hdrT (ℓ := ℓ) (Pt := Pt)) :: liftCtx (Pt := Pt) Γe)),
      (P (envTl ρ') ∧ envHd ρ' = ((liftE2EExpr (Pt := Pt) h1).eval (envTl ρ'),
      (liftE2EExpr (Pt := Pt) h2).eval (envTl ρ'))) →
      Sat (aEnc ℓ Pt) _ hdrConstShp (envHd ρ').1 ∧
      Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) (envHd ρ').2 := fun ρ' ⟨hP, heq⟩ => by
    rw [heq]; exact hSat (envTl ρ') hP
  refine (PureBnd.and
    (PureBnd.ofEq (lift_pbytesEq 32 32 _) (pbytesEq_pb hWin (m := 32) (L1 := 32) (B := 2000) (by norm_num) (by omega)
      _ rfl fun ρ' h => by rcases ρ' with _ | ⟨ab, _⟩; exact ⟨(hProj _ h).1.1, (hProj _ h).2.1⟩))
    (PureBnd.and
      (PureBnd.ofEq (lift_pbytesEq 32 32 _) (pbytesEq_pb hWin (m := 32) (L1 := 32) (B := 2000) (by norm_num) (by omega)
        _ rfl fun ρ' h => by rcases ρ' with _ | ⟨ab, _⟩; exact ⟨(hProj _ h).1.2.1, (hProj _ h).2.2.1⟩))
      (PureBnd.and
        (PureBnd.ofEq (lift_pu32Eq _) (pu32Eq_pb hWin _ rfl))
        (PureBnd.and
          (PureBnd.letE (pb_struct _ rfl)
            (PureBnd.caseOpt (pb_struct _ rfl) (pb_struct _ rfl)
              (PureBnd.caseOpt (pb_struct _ rfl) (pb_struct _ rfl)
                (PureBnd.ofEq (lift_pu32Eq _) (pu32Eq_pb hWin _ rfl)))))
          (PureBnd.and
            (PureBnd.ofEq (lift_pu32Eq _) (pu32Eq_pb hWin _ rfl))
            (PureBnd.ofEq (lift_pbytesEq 1568 1568 _)
              (pbytesEq_pb hWin (m := 1568) (L1 := 1568) (B := 5500) (by norm_num) (by omega)
                _ rfl fun ρ' h => by
                  rcases ρ' with _ | ⟨ab, _⟩; exact ⟨(hProj _ h).1.2.2.2.2.2, (hProj _ h).2.2.2.2.2.2⟩))))))).mono (by omega)

end HdrEqOpaque

private theorem bytes_io_le {c : Bytes} {Lbit : ℕ}
    (hc : (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) :
    AtomicSort.io ℓ Pt (.bytes 32) c ≤ Lbit / 288 + 2 := by
  have hl := aEnc_bytes_length ℓ Pt 32 c; change (c.length + 31) / 32 + 1 ≤ Lbit / 288 + 2; omega

omit [BitCodec Pt] in
private theorem caps_hdrConstShp (hWin : RAMWordWindow w) :
    Caps w (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp := by
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun k hk => fits_of_lt64 hWin hk
  dsimp only [hdrT, PB, PU32, hdrConstShp, Caps]
  exact ⟨hf _ (by norm_num), hf _ (by norm_num), hf _ (by norm_num),
    hf _ (by norm_num), hf _ (by norm_num), hf _ (by norm_num)⟩

private theorem hdrT_io_le {h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote} {C1 C2 Lct : ℕ}
    (h1 : (h.1.length + 31) / 32 ≤ C1) (h2 : (h.2.1.length + 31) / 32 ≤ C2)
    (hct : (aEnc ℓ Pt (.pbytes 1568) h.2.2.2.2.2).length ≤ Lct) :
    (hdrT (ℓ := ℓ) (Pt := Pt)).io h ≤ C1 + C2 + Lct / 288 + 15 := by
  rcases h with ⟨ik, ek, spk, opk?, pqspk, ct⟩
  rw [aEnc_pbytes_length] at hct
  have hopk : (Ty.opt (PU32 (ℓ := ℓ) (Pt := Pt))).io opk? ≤ 2 := by
    cases opk? with | none => change 1 ≤ 2; omega | some _ => change 1 + 1 ≤ 2; omega
  dsimp only [hdrT, PB, Ty.io, atomicSig, AtomicSort.io] at *; omega

private theorem parsePreKeyWire_sat (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {Lbit : ℕ} {c : Bytes} (hcL : (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) :
    Sat (aEnc ℓ Pt) (.opt (.prod U32 (.prod hdrT (B 32))))
      ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit)))
      (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) := by
  have hcSat : Sat (aEnc ℓ Pt) (B 32) (Lbit / 288 + 1, Lbit) c :=
    ⟨by have := aEnc_bytes_length ℓ Pt 32 c; show (c.length + 31) / 32 ≤ Lbit / 288 + 1; omega, hcL⟩
  exact (outerPureHooks_sound ℓ Pt hPt .parsePreKeyWire (Lbit / 288 + 1, Lbit) c hcSat).1

private theorem parsePreKeyWire_lift_pb (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {nIO : ℕ} (hFit : Fits w (16 * w * (nIO + 128)))
    {Γe} {P : Env (liftCtx (Pt := Pt) Γe) → Prop}
    (cE : EE Γe (.base (.bytes 32))) (hcS : isStruct (liftE2EExpr (Pt := Pt) cE) = true)
    (hcL : ∀ ρ, P ρ → (aEnc ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) cE).eval ρ)).length ≤ nIO) :
    PureBnd ℓ w Pt MP (liftE2EExpr (Pt := Pt) (e2ePureOp .parsePreKeyWire cE)) P (12 * nIO + 350000) := by
  have hnIOfit : Fits w nIO := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (nIO + 128) (show 1 ≤ 16 * w by have := hWin.1; omega); omega) hFit
  refine PureBnd.ofEq (lift_parsePreKeyWire cE)
    ((pb_aop_io .parsePreKeyWire (Ba := 0) (Bo := 12 * nIO + 350000) (I := 2 * (nIO / 288) + 82)
      (pb_struct _ hcS)
      (fun ρ hP => valFitsW_of_sat (aEnc ℓ Pt) w (.opt (.prod U32 (.prod hdrT (B 32))))
        ((1, 32), (hdrConstShp, (nIO / 288 + 1, nIO))) _
        ⟨fits_of_lt64 hWin (by norm_num), caps_hdrConstShp hWin, hnIOfit⟩
        (parsePreKeyWire_sat hPt (hcL ρ hP)))
      (fun ρ hP => by
        have hc := hcL ρ hP; have hy := parsePreKeyWire_sat hPt hc
        have hcio := bytes_io_le hc
        have hcod : (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
            (AtomicPureOp.eval ℓ Pt .parsePreKeyWire ((liftE2EExpr (Pt := Pt) cE).eval ρ)) ≤
            nIO / 288 + 80 := by
          cases hres : AtomicPureOp.eval ℓ Pt .parsePreKeyWire ((liftE2EExpr (Pt := Pt) cE).eval ρ) with
          | none => change 1 ≤ nIO / 288 + 80; omega
          | some p =>
            rw [hres] at hy; rcases p with ⟨r, h, inn⟩
            have hhio := hdrT_io_le (h := h) (C1 := 1) (C2 := 1) (Lct := 14113)
              hy.2.1.1.1 hy.2.1.2.1.1 hy.2.1.2.2.2.2.2.2
            have hiIo := bytes_io_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ nIO from hy.2.2.2)
            change 1 + (1 + AtomicSort.io ℓ Pt .u32 r + (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io h + AtomicSort.io ℓ Pt (.bytes 32) inn)) ≤ nIO / 288 + 80
            have hr1 : AtomicSort.io ℓ Pt .u32 r = 1 := rfl; rw [hr1]; omega
        change AtomicSort.io ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) cE).eval ρ) +
          (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
            (AtomicPureOp.eval ℓ Pt .parsePreKeyWire ((liftE2EExpr (Pt := Pt) cE).eval ρ)) ≤ _; omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFit)
      (fun _ => rfl) (by show 1600 * 96 + 1600 * (2 * (nIO / 288) + 82) ≤ 12 * nIO + 350000; omega)).mono (by omega))

private theorem partneredInnerBytes_lift_pb (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {nIO : ℕ} (hFit : Fits w (16 * w * (nIO + 2000)))
    {Γe} {P : Env (liftCtx (Pt := Pt) Γe) → Prop}
    (sE : EE Γe (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (hE : EE Γe Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT)
    (cE : EE Γe (.base (.bytes 32)))
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sE) = true)
    (hhS : isStruct (liftE2EExpr (Pt := Pt) hE) = true)
    (hcS : isStruct (liftE2EExpr (Pt := Pt) cE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) ((liftE2EExpr (Pt := Pt) hE).eval ρ) ∧
      (aEnc ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) cE).eval ρ)).length ≤ nIO) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt)
        (e2ePureOp .partneredInnerBytes (.pair (.bool false) (.pair (initRegIdE sE) (.pair hE cE)))))
      P (12 * nIO + 2660000) := by
  have hnIOfit : Fits w nIO := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (nIO + 2000) (show 1 ≤ 16 * w by have := hWin.1; omega); omega) hFit
  have hsat : ∀ (reg : BitVec 32) (hdr : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) (c : Bytes),
      Sat (aEnc ℓ Pt) hdrT (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) hdr →
      (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO →
      Sat (aEnc ℓ Pt) (.opt (B 32)) (nIO / 288 + 1, nIO) (e2ePartneredInnerBytes false reg (hdrOfV hdr) c) := by
    intro reg hdr c hh hcL
    exact (outerPureHooks_sound ℓ Pt hPt .partneredInnerBytes
      ((), ((1, 32), (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _, (nIO / 288 + 1, nIO))))
      (false, (reg, (hdr, c)))
      ⟨trivial, ⟨le_rfl, by change (BitCodec.encode reg).length ≤ 32; rw [encode_bv_length]⟩, hh,
        ⟨by have := aEnc_bytes_length ℓ Pt 32 c; show (c.length + 31) / 32 ≤ nIO / 288 + 1; omega, hcL⟩⟩).1
  refine PureBnd.ofEq (lift_partneredInnerBytes _)
    ((pb_aop_io .partneredInnerBytes (Ba := 9600) (Bo := 12 * nIO + 2650000) (I := 2 * (nIO / 288) + 1528)
      ((PureBnd.pair (pb_struct (.bool false) rfl)
        (PureBnd.pair (initRegId_lift_pb hWin hS sE hsS)
          (PureBnd.pair (pb_struct _ hhS) (pb_struct _ hcS)))).mono (by omega))
      (fun ρ hP => by
        obtain ⟨hh, hcL⟩ := hPre ρ hP; dsimp only [liftE2EExpr, Expr.eval]
        exact valFitsW_of_sat (aEnc ℓ Pt) w (.opt (B 32)) (nIO / 288 + 1, nIO) _ hnIOfit (hsat _ _ _ hh hcL))
      (fun ρ hP => by
        obtain ⟨hh, hcL⟩ := hPre ρ hP; dsimp only [liftE2EExpr, Expr.eval]
        set reg := (liftE2EExpr (Pt := Pt) (initRegIdE sE)).eval ρ
        set hdr := (liftE2EExpr (Pt := Pt) hE).eval ρ
        set c := (liftE2EExpr (Pt := Pt) cE).eval ρ
        have hy := hsat reg hdr c hh hcL
        have hhio := hdrT_io_le (C1 := 500) (C2 := 500) (Lct := 2 ^ 17) hh.1.1 hh.2.1.1 hh.2.2.2.2.2.2
        have hcio := bytes_io_le hcL
        have hcod : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io
            (e2ePartneredInnerBytes false reg (hdrOfV hdr) c) ≤ nIO / 288 + 3 := by
          cases hres : e2ePartneredInnerBytes false reg (hdrOfV hdr) c with
          | none => change 1 ≤ nIO / 288 + 3; omega
          | some inn =>
            rw [hres] at hy
            have := bytes_io_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ nIO from hy.2)
            dsimp only [B, Ty.io]; omega
        change (1 + 1 + (1 + AtomicSort.io ℓ Pt .u32 reg + (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c))) +
          (Ty.opt (B 32)).io (e2ePartneredInnerBytes false reg (hdrOfV hdr) c) ≤ _
        have hr1 : AtomicSort.io ℓ Pt .u32 reg = 1 := rfl; rw [hr1]; omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFit)
      (fun _ => rfl) (by show 1600 * 128 + 1600 * (2 * (nIO / 288) + 1528) ≤ 12 * nIO + 2650000; omega)).mono (by omega))

private theorem checkShortCiphertext_lift_pb
    {nIO : ℕ} (hFit : Fits w (16 * w * (nIO + 32)))
    {Γe} {P : Env (liftCtx (Pt := Pt) Γe) → Prop}
    (cE innE : EE Γe (.base (.bytes 32)))
    (hcS : isStruct (liftE2EExpr (Pt := Pt) cE) = true)
    (hiS : isStruct (liftE2EExpr (Pt := Pt) innE) = true)
    (hLen : ∀ ρ, P ρ →
      (aEnc ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) cE).eval ρ)).length ≤ nIO ∧
      (aEnc ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) innE).eval ρ)).length ≤ nIO) :
    PureBnd ℓ w Pt MP
      (liftE2EExpr (Pt := Pt) (e2ePureOp .checkShortCiphertext (.pair cE (.some innE))))
      P (12 * nIO + 50000) := by
  refine PureBnd.ofEq (lift_checkShortCiphertext _)
    ((pb_aop_io .checkShortCiphertext (Ba := 0) (Bo := 12 * nIO + 50000) (I := 2 * (nIO / 288) + 7)
      (pb_struct _ (by dsimp only [liftE2EExpr, isStruct]; simp only [hcS, hiS, Bool.and_self]))
      (fun _ _ => trivial)
      (fun ρ hP => by
        obtain ⟨hcL, hiL⟩ := hLen ρ hP; dsimp only [liftE2EExpr, Expr.eval]
        have hcio := bytes_io_le hcL; have hiio := bytes_io_le hiL
        change (1 + AtomicSort.io ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) cE).eval ρ) +
          (1 + AtomicSort.io ℓ Pt (.bytes 32) ((liftE2EExpr (Pt := Pt) innE).eval ρ))) + 1 ≤ _
        omega)
      (lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFit)
      (fun _ => rfl) (by show 1600 * 4 + 1600 * (2 * (nIO / 288) + 7) ≤ 12 * nIO + 50000; omega)).mono (by omega))

end PureCombinators

/-! ## §3. Exported `filterLocalSmQuery_lift_keok` Theorem -/

section MainTheorem
attribute [local irreducible] e2ePureOp initRegIdE hdrEqE

/-- **`KEOK` certificate for `liftE2EExpr (filterLocalSmQueryE bobAccE sidE hdrE qE)`** at
budget `filterB nIO = 24 * nIO + 3000000`. -/
theorem filterLocalSmQuery_lift_keok {S : Setup} {ℓ w cap nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)))
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bobAccE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (sidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (hdrE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT)
    (qE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hbaS : isStruct (liftE2EExpr (Pt := Pt) bobAccE) = true)
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hhS : isStruct (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hqS : isStruct (liftE2EExpr (Pt := Pt) qE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) ((liftE2EExpr (Pt := Pt) sidE).eval ρ) ∧
      Sat (aEnc ℓ Pt) _ (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) ((liftE2EExpr (Pt := Pt) hdrE).eval ρ) ∧
      SmQCtLe ℓ Pt nIO ((liftE2EExpr (Pt := Pt) qE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)).eval ρ)
      (filterB nIO) := by
  have _ := hℓ
  have hFit128 : Fits w (16 * w * (nIO + 128)) := lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFw
  have hFit2000 : Fits w (16 * w * (nIO + 2000)) := lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFw
  have hFit32 : Fits w (16 * w * (nIO + 32)) := lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFw
  apply PureBnd.toKEOK
  unfold filterLocalSmQueryE
  dsimp only [eLet, eCaseSum, eCaseOpt, v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  apply pb_letStruct (by dsimp only [isStruct]; simp only [hbaS, hsS, hhS, hqS, Bool.and_self])
  apply pb_letStruct rfl; apply pb_letStruct rfl; apply pb_letStruct rfl; apply pb_letStruct rfl
  refine pb_caseSumStruct rfl (pb_structB _ rfl) ?_
  refine pb_caseSumStruct rfl (pb_structB _ rfl) ?_
  refine pb_caseSumStruct rfl ?_ ?_
  · -- `.dl` arm
    apply pb_letStruct rfl; apply pb_letStruct rfl
    refine pb_iteStruct rfl ?_ (pb_iteStruct rfl ?_ ?_)
    · exact (PureBnd.caseOpt (parsePreKeyWire_lift_pb hWin hPt hFit128 _ rfl fun ρd hd => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, _⟩, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩, hc⟩ := hd
          dsimp only [Expr.eval] at hargs
          simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hq0 hr1 hr2 hdl hc ⊢
          have hSm := (hPre _ hP0).2.2; rw [hargs] at hq0; dsimp only at hq0
          rw [← hq0, hr1, hr2, hdl] at hSm; dsimp only [SmQCtLe] at hSm; rw [hc]; exact hSm)
        (pb_struct _ rfl) (pb_struct _ rfl)).mono (by unfold filterB; omega)
    · exact (PureBnd.caseOpt (partneredInnerBytes_lift_pb hWin hS hPt hFit2000 _ _ _ rfl rfl rfl
          fun ρd hd => by
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, hh⟩, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩, hc⟩ := hd
            dsimp only [Expr.eval] at hargs
            simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hh hq0 hr1 hr2 hdl hc ⊢
            obtain ⟨_, hhSat, hSm⟩ := hPre _ hP0; rw [hargs] at hh hq0; dsimp only at hh hq0
            rw [← hq0, hr1, hr2, hdl] at hSm; dsimp only [SmQCtLe] at hSm; rw [hh, hc]; exact ⟨hhSat, hSm⟩)
        (pb_struct _ rfl) (pb_struct _ rfl)).mono (by unfold filterB; omega)
    · exact (PureBnd.caseOpt (parsePreKeyWire_lift_pb hWin hPt hFit128 _ rfl fun ρd hd => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, _⟩, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩, hc⟩ := hd
          dsimp only [Expr.eval] at hargs
          simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hq0 hr1 hr2 hdl hc ⊢
          have hSm := (hPre _ hP0).2.2; rw [hargs] at hq0; dsimp only at hq0
          rw [← hq0, hr1, hr2, hdl] at hSm; dsimp only [SmQCtLe] at hSm; rw [hc]; exact hSm)
        (pb_struct _ rfl)
        (PureBnd.ite (hdrEq_lift_pb hWin _ _ rfl rfl fun ρp hp => by
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, hh⟩, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩, hc⟩, hpk⟩ := hp
            rw [eval_lift_parsePreKeyWire] at hpk; dsimp only [Expr.eval] at hargs
            simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hh hq0 hr1 hr2 hdl hc hpk ⊢
            obtain ⟨_, hhSat, hSm⟩ := hPre _ hP0; rw [hargs] at hh hq0; dsimp only at hh hq0
            rw [← hq0, hr1, hr2, hdl] at hSm; dsimp only [SmQCtLe] at hSm; rw [← hc] at hSm; rw [hh]
            have hy := parsePreKeyWire_sat hPt hSm; rw [hpk] at hy; exact ⟨hy.2.1, hhSat⟩)
          (pb_struct _ rfl) (pb_struct _ rfl))).mono (by unfold filterB; omega)
  · -- `.ij` / `.cr` arm
    refine pb_caseSumStruct rfl ?_ (pb_structB _ rfl)
    apply pb_letStruct rfl; apply pb_letStruct rfl
    refine pb_iteStruct rfl ?_ (pb_iteStruct rfl (pb_structB _ rfl) ?_)
    · exact (PureBnd.caseOpt (parsePreKeyWire_lift_pb hWin hPt hFit128 _ rfl fun ρd hd => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, _⟩, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩, hc⟩ := hd
          dsimp only [Expr.eval] at hargs
          simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hq0 hr1 hr2 hr3 hij hc ⊢
          have hSm := (hPre _ hP0).2.2; rw [hargs] at hq0; dsimp only at hq0
          rw [← hq0, hr1, hr2, hr3, hij] at hSm; dsimp only [SmQCtLe] at hSm; rw [hc]; exact hSm)
        (pb_struct _ rfl) (pb_struct _ rfl)).mono (by unfold filterB; omega)
    · exact (PureBnd.caseOpt (parsePreKeyWire_lift_pb hWin hPt hFit128 _ rfl fun ρd hd => by
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, _⟩, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩, hc⟩ := hd
          dsimp only [Expr.eval] at hargs
          simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hq0 hr1 hr2 hr3 hij hc ⊢
          have hSm := (hPre _ hP0).2.2; rw [hargs] at hq0; dsimp only at hq0
          rw [← hq0, hr1, hr2, hr3, hij] at hSm; dsimp only [SmQCtLe] at hSm; rw [hc]; exact hSm)
        (pb_struct _ rfl)
        (PureBnd.ite (PureBnd.and
          (hdrEq_lift_pb hWin _ _ rfl rfl fun ρp hp => by
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, hh⟩, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩, hc⟩, hpk⟩ := hp
            rw [eval_lift_parsePreKeyWire] at hpk; dsimp only [Expr.eval] at hargs
            simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hh hq0 hr1 hr2 hr3 hij hc hpk ⊢
            obtain ⟨_, hhSat, hSm⟩ := hPre _ hP0; rw [hargs] at hh hq0; dsimp only at hh hq0
            rw [← hq0, hr1, hr2, hr3, hij] at hSm; dsimp only [SmQCtLe] at hSm; rw [← hc] at hSm; rw [hh]
            have hy := parsePreKeyWire_sat hPt hSm; rw [hpk] at hy; exact ⟨hy.2.1, hhSat⟩)
          (checkShortCiphertext_lift_pb hFit32 _ _ rfl rfl fun ρp hp => by
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, _⟩, _⟩, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩, hc⟩, hpk⟩ := hp
            rw [eval_lift_parsePreKeyWire] at hpk; dsimp only [Expr.eval] at hargs
            simp only [liftE2EExpr, liftVar, Expr.eval, env_get_zero_hd, env_get_succ_tl] at hq0 hr1 hr2 hr3 hij hc hpk ⊢
            have hSm := (hPre _ hP0).2.2; rw [hargs] at hq0; dsimp only at hq0
            rw [← hq0, hr1, hr2, hr3, hij] at hSm; dsimp only [SmQCtLe] at hSm; rw [← hc] at hSm
            have hy := parsePreKeyWire_sat hPt hSm; rw [hpk] at hy; exact ⟨hSm, hy.2.2.2⟩))
          (pb_struct _ rfl) (pb_struct _ rfl))).mono (by unfold filterB; omega)

end MainTheorem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
