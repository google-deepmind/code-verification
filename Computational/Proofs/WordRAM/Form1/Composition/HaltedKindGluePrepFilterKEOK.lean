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
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-! # `filterLocalSmQueryE` `KEOK` Sub-Walk for `PrepFuel` (`HaltedKindGluePrepFilterKEOK`) -/

public section

set_option autoImplicit false

open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (E2EPureOp e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open MainSecurity (BitCodec Fits RAMWordWindow)
open ReductionDsl (AtomicPureOp AtomicSort B Env Expr PB PU32 Ty U32 Var atomicE2EOps
  atomicPureOps atomicSig bits e2ePartneredInnerBytes hdrOfV hdrT)
open SignalPqxdh (Setup SetupFits32)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy liftE2EExpr)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (filterLocalSmQueryE hdrEqE initPrinOptE
  initRegIdE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eCaseOpt eCaseSum eLet ext_refl_wk ext_step_wk
  hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId isNoneE optEqByE v)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.caseSum
  KEOK.checkShortCiphertext KEOK.conseq KEOK.ite KEOK.parsePreKeyWire atomicPureOpE castExprTy_eq_self)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (KEOK.mono
  KEOK.struct isStruct isStruct_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindE_pure
  pureifyExpr pureifyExpr_eval rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.caseOpt
  KEOK.letE KEOK.pair KEOK.pure kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.and)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (fits_of_lt64
  fits_opFitsK_of_le40 kindOK_ret_unpack)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (hdrConstShp outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK

private abbrev ESidT {ℓ : ℕ} (S : Setup) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT (ℓ := ℓ) S
private abbrev EHdrT {ℓ : ℕ} :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT (ℓ := ℓ)
private abbrev UnifShp {ℓ : ℕ} {Pt : Type} (t : Ty (atomicSig ℓ Pt)) :=
  kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) t

/-- Ciphertext bit-length cap `Wc` on the `.dl` and `.ij` arms of a lifted `smQT` value. -/
@[expose] def SmQCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (liftTy (Pt := Pt) (smQT (ℓ := ℓ))).denote → Prop
  | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inl dl)) => (aEnc ℓ Pt (.bytes 32) dl.2).length ≤ Wc
  | .inr (.inr (.inr (.inl ij))) => (aEnc ℓ Pt (.bytes 32) ij.2).length ≤ Wc

/-- Every session query decoded by `(e2eTargetGameCodecSat S ℓ Pt w).qenc` from a target query
`t : (BhG S ℓ).Domain` with `(BitCodec.encode t).length ≤ nIO` satisfies `SmQCtLe ℓ Pt nIO`. -/
theorem smQCtLe_of_qenc {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (smQT (ℓ := ℓ)))).denote}
    (ht : (BitCodec.encode t).length ≤ nIO)
    (hq : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) :
    SmQCtLe ℓ Pt nIO p.2 := by
  rcases t with (_ | _) | ⟨i, sq⟩
  · cases hq
  · cases hq
  · cases Sum.inr.inj hq
    rcases sq with (((_ | _) | ⟨pt, c⟩) | ⟨pt, c⟩) | _ <;> try trivial
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤ (true :: (BitCodec.encode i ++
        (false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      simp only [List.length_cons, List.length_append]; omega
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤ (true :: (BitCodec.encode i ++
        (false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      simp only [List.length_cons, List.length_append]; omega

/-- Dynamic step budget for `liftE2EExpr (filterLocalSmQueryE …)`. -/
@[expose] def filterB (nIO : ℕ) : ℕ := 24 * nIO + 3000000

section Helpers

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem pure_of_struct {Γ t} (e : AE Γ t) (hs : isStruct e = true) :
    ExprOps IsPureE2EOp e := ExprOps.mono (fun _ h => h.elim) e (isStruct_noOps e hs)

private theorem exprOps_cast {Γ t₁ t₂} (h : t₁ = t₂) (e : AE Γ t₁) (he : ExprOps IsPureE2EOp e) :
    ExprOps IsPureE2EOp (castExprTy h e) := by subst h; exact he

private theorem exprOps_liftPure {Γ} (o : E2EPureOp) (a : EE Γ (o.dom ℓ))
    (ha : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) a)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (e2ePureOp o a)) :=
  exprOps_cast _ _ ⟨trivial, exprOps_cast _ _ ha⟩

private theorem lift_parsePreKeyWire {Γ} (a : EE Γ (.base (.bytes 32))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .parsePreKeyWire a) = atomicPureOpE .parsePreKeyWire (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (atomicPureOpE .parsePreKeyWire) (castExprTy_eq_self _ _))

private theorem lift_checkShortCiphertext {Γ} (a : EE Γ (.prod (.base (.bytes 32)) (.opt (.base (.bytes 32))))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .checkShortCiphertext a) =
      atomicPureOpE .checkShortCiphertext (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (atomicPureOpE .checkShortCiphertext) (castExprTy_eq_self _ _))

private def hdrEqBodyE {Γ : List (Ty (atomicSig ℓ Pt))} :
    AE (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) hdrT :: Γ) .bool :=
  let a : AE _ (hdrT (ℓ := ℓ) (Pt := Pt)) := .fst (.var .zero)
  let b : AE _ (hdrT (ℓ := ℓ) (Pt := Pt)) := .snd (.var .zero)
  .and (atomicPureOpE (.pbytesEq 32 32) (.pair (.fst a) (.fst b)))
    (.and (atomicPureOpE (.pbytesEq 32 32) (.pair (.fst (.snd a)) (.fst (.snd b))))
      (.and (atomicPureOpE .pu32Eq (.pair (.fst (.snd (.snd a))) (.fst (.snd (.snd b)))))
        (.and (.letE (.pair (.fst (.snd (.snd (.snd a)))) (.fst (.snd (.snd (.snd b)))))
            (.caseOpt (.fst (.var .zero)) (.caseOpt (.snd (.var .zero)) (.bool true) (.bool false))
              (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
                (atomicPureOpE .pu32Eq (.pair (.var (.succ .zero)) (.var .zero))))))
          (.and (atomicPureOpE .pu32Eq
              (.pair (.fst (.snd (.snd (.snd (.snd a))))) (.fst (.snd (.snd (.snd (.snd b)))))))
            (atomicPureOpE (.pbytesEq 1568 1568)
              (.pair (.snd (.snd (.snd (.snd (.snd a))))) (.snd (.snd (.snd (.snd (.snd b)))))))))))

private theorem lift_hdrEq {Γe} (h1 h2 : EE Γe EHdrT) :
    liftE2EExpr (Pt := Pt) (hdrEqE h1 h2) =
      .letE (.pair (liftE2EExpr (Pt := Pt) h1) (liftE2EExpr (Pt := Pt) h2))
        (hdrEqBodyE (MP := MP)) := by
  unfold hdrEqE optEqByE isNoneE eLet eCaseOpt hdrEqBodyE
  dsimp only [liftE2EExpr, v, liftVar, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt]
  simp only [e2ePureOp, liftE2EExpr]; rfl

private abbrev initRegIdAE {Γ} (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id))) : AE Γ U32 :=
  .letE sE (.caseOpt eOpt (atomicPureOpE (.u32Lit 0#32) .unit)
    (atomicPureOpE .u32OfNat (atomicPureOpE (.finVal S.N_id) (.var .zero))))

private theorem lift_partneredCall {Γe} (sE : EE Γe (ESidT S)) (hE : EE Γe EHdrT)
    (cE : EE Γe (.base (.bytes 32))) :
    liftE2EExpr (Pt := Pt)
      (e2ePureOp .partneredInnerBytes (.pair (.bool false) (.pair (initRegIdE sE) (.pair hE cE)))) =
    atomicPureOpE .partneredInnerBytes (.pair (.bool false) (.pair
      (initRegIdAE (S := S) (liftE2EExpr (Pt := Pt) sE) (liftE2EExpr (Pt := Pt) (initPrinOptE (.var .zero))))
      (.pair (liftE2EExpr (Pt := Pt) hE) (liftE2EExpr (Pt := Pt) cE)))) := by
  unfold initRegIdE
  simp only [e2ePureOp, eLet, eCaseOpt, v, liftE2EExpr]; rfl

private theorem bits_lt32_div {n : ℕ} (hn : n < 2 ^ 32) : bits n / 256 = 0 := by
  have h1 := Nat.log_mono_right (b := 2) (show n ≤ 2 ^ 32 by omega)
  rw [Nat.log_pow (by norm_num)] at h1; simp only [bits]; omega

private theorem exprOps_hdrEq {Γ} (a b : EE Γ EHdrT)
    (ha : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) a))
    (hb : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) b)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (hdrEqE a b)) := by
  rw [lift_hdrEq]; exact ⟨⟨ha, hb⟩, by simp only [hdrEqBodyE, atomicPureOpE, ExprOps, IsPureE2EOp, and_self]⟩

private theorem exprOps_initRegId {Γ} (s : EE Γ (ESidT S))
    (hs : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) s)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (initRegIdE s)) := by
  unfold initRegIdE eLet eCaseOpt; dsimp only [liftE2EExpr, v]
  exact ⟨hs, pure_of_struct _ rfl, exprOps_liftPure _ _ trivial, exprOps_liftPure _ _ (exprOps_liftPure _ _ trivial)⟩

section FilterPureOpaque
attribute [local irreducible] e2ePureOp initRegIdE hdrEqE

private theorem exprOps_filter {Γ} (bobAccE : EE Γ .bool) (sidE : EE Γ (ESidT S))
    (hdrE : EE Γ EHdrT) (qE : EE Γ smQT)
    (hbaS : isStruct (liftE2EExpr (Pt := Pt) bobAccE) = true)
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hhS : isStruct (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hqS : isStruct (liftE2EExpr (Pt := Pt) qE) = true) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)) := by
  unfold filterLocalSmQueryE eLet eCaseSum eCaseOpt
  dsimp only [liftE2EExpr, v, ext_refl_wk, ext_step_wk]
  exact ⟨⟨pure_of_struct _ hbaS, pure_of_struct _ hsS, pure_of_struct _ hhS, pure_of_struct _ hqS⟩,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨trivial, trivial, trivial, ⟨exprOps_liftPure _ _ trivial, trivial, trivial⟩,
      ⟨trivial, ⟨exprOps_liftPure _ _ ⟨trivial, exprOps_initRegId _ trivial, trivial, trivial⟩,
          trivial, ⟨trivial, trivial⟩⟩,
        ⟨exprOps_liftPure _ _ trivial, ⟨trivial, trivial⟩,
          ⟨exprOps_hdrEq _ _ trivial trivial, ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩,
    ⟨trivial, ⟨trivial, trivial, trivial, ⟨exprOps_liftPure _ _ trivial, trivial, trivial⟩,
      ⟨trivial, trivial, ⟨exprOps_liftPure _ _ trivial, ⟨trivial, trivial⟩,
        ⟨⟨exprOps_hdrEq _ _ trivial trivial, exprOps_liftPure _ _ ⟨trivial, trivial⟩⟩,
          ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩

end FilterPureOpaque

section KeokHelpers
variable [BitCodec Pt] {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "K" => KEOK S ℓ w cap MP hWin qc Q_dom

private theorem keok_ofEq {Γ t} {P : Env Γ → Prop} {e₁ e₂ : AE Γ t} {Q : Env Γ → t.denote → Prop}
    {B : ℕ} (he : e₁ = e₂) (h : K P e₂ Q B) : K P e₁ Q B := he ▸ h

private theorem keok_triv {Γ t} {P : Env Γ → Prop} (e : AE Γ t) (h : isStruct e = true) (B : ℕ := 0) :
    K P e (fun _ _ => True) B := KEOK.struct e h fun _ _ => trivial

private theorem keok_pure_eq {Γ t} {P : Env Γ → Prop} {e : AE Γ t} {Q : Env Γ → t.denote → Prop}
    {B : ℕ} (hp : ExprOps IsPureE2EOp e) (h : K P e Q B) :
    K P e (fun ρ y => y = e.eval ρ) B := by
  unfold KEOK at h; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hp] at h
  exact KEOK.pure e hp (fun ρ hP hρ => (kindOK_ret_unpack h ρ hP hρ).1) (fun _ _ _ => rfl)
    (fun ρ hP hρ => (kindOK_ret_unpack h ρ hP hρ).2.2)

private theorem keok_aop {Γ} (o : AtomicPureOp) (ea : AE Γ (o.dom ℓ Pt))
    {P : Env Γ → Prop} {Qa : Env Γ → (o.dom ℓ Pt).denote → Prop}
    {Q : Env Γ → (o.cod ℓ Pt).denote → Prop} {Ba Bo : ℕ}
    (ha : K P ea Qa Ba) (hpa : ExprOps IsPureE2EOp ea)
    (hstep : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o x + 1)) ∧
      rkPureOpW ℓ Pt w o x ≤ Bo ∧ Q ρ (o.eval ℓ Pt x)) :
    K P (atomicPureOpE o ea) Q (Ba + Bo) := by
  unfold KEOK at ha; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
  have h1 := fun ρ hp hρ => kindOK_ret_unpack ha ρ hp hρ
  have hop : pureifyExpr (atomicPureOpE o ea) ⟨trivial, hpa⟩ =
      Expr.op (O := atomicPureOps ℓ Pt) o (pureifyExpr ea hpa) := rfl
  refine KEOK.pure (atomicPureOpE o ea) ⟨trivial, hpa⟩
    (fun ρ hp hρ => by
      rw [hop]; obtain ⟨hfa, hqa, _⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa
      obtain ⟨hv, hio, _, _⟩ := hstep ρ _ hp hqa
      exact ⟨hfa, by rw [pureifyExpr_eval]; exact hv, by rw [pureifyExpr_eval]; exact hio⟩)
    (fun ρ hp hρ => by obtain ⟨_, hqa, _⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa; exact (hstep ρ _ hp hqa).2.2.2)
    (fun ρ hp hρ => by
      rw [hop]; obtain ⟨_, hqa, hwa⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa
      have hwo := (hstep ρ _ hp hqa).2.2.1
      change exprWork _ (pureifyExpr ea hpa) ρ + rkPureOpW ℓ Pt w o ((pureifyExpr ea hpa).eval ρ) ≤ Ba + Bo
      rw [pureifyExpr_eval]; exact Nat.add_le_add hwa hwo)

private theorem keok_letS {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (hs : isStruct ea = true)
    (hq : ∀ ρ, P ρ → Qa ρ (ea.eval ρ))
    (hb : K (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) eb (fun _ _ => True) B) :
    K P (.letE ea eb) (fun _ _ => True) B :=
  KEOK.mono (KEOK.letE (KEOK.struct (B := 0) _ hs hq) hb) (by omega)

private theorem keok_sumS {Γ a b t} {P : Env Γ → Prop} {ee : AE Γ (.sum a b)}
    {el : AE (a :: Γ) t} {er : AE (b :: Γ) t} {B : ℕ} (hs : isStruct ee = true)
    (hl : K (fun ρ' => P (envTl ρ') ∧ .inl (envHd ρ') = ee.eval (envTl ρ')) el (fun _ _ => True) B)
    (hr : K (fun ρ' => P (envTl ρ') ∧ .inr (envHd ρ') = ee.eval (envTl ρ')) er (fun _ _ => True) B) :
    K P (.caseSum ee el er) (fun _ _ => True) B :=
  KEOK.mono (KEOK.caseSum (Be := 0) (Qe := fun ρ v => v = ee.eval ρ)
    (KEOK.struct (B := 0) ee hs fun _ _ => rfl) hl hr) (Nat.zero_add _).le

private theorem keok_iteS {Γ t} {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t} {B : ℕ}
    (hs : isStruct ec = true) (ha : K P ea (fun _ _ => True) B) (hb : K P eb (fun _ _ => True) B) :
    K P (.ite ec ea eb) (fun _ _ => True) B :=
  KEOK.mono (KEOK.ite (Bc := 0) (Qc := fun _ _ => True) (keok_triv _ hs) ha hb
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (by omega)

private theorem keok_iteBranchesS {Γ t} {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t}
    {Bc : ℕ} (hc : K P ec (fun _ _ => True) Bc) (ha : isStruct ea = true) (hb : isStruct eb = true) :
    K P (.ite ec ea eb) (fun _ _ => True) Bc :=
  KEOK.mono (KEOK.ite (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0) hc
    (keok_triv _ ha) (keok_triv _ hb) fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (by omega)

private theorem keok_initRegId (hS : SetupFits32 S) {Γ} {P : Env Γ → Prop}
    (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id)))
    (hsS : isStruct sE = true) (hoS : isStruct eOpt = true) :
    K P (initRegIdAE (S := S) sE eOpt) (fun _ _ => True) 9600 := by
  have hF2 : Fits w (opFitsK * w * (2 + 1)) := fits_opFitsK_of_le40 hWin (by norm_num)
  have hU : ∀ x : BitVec 32, ValFitsW w (aEnc ℓ Pt) U32 x := fun x => by
    change Fits w (BitCodec.encode x).length; rw [encode_bv_length]; exact fits_of_lt64 hWin (by norm_num)
  refine keok_letS (Qa := fun _ _ => True) hsS (fun _ _ => trivial) (KEOK.mono (KEOK.caseOpt
    (Qe := fun _ _ => True) (Bbody := 9600) (keok_triv _ hoS)
    (KEOK.mono (keok_aop (.u32Lit 0#32) .unit (Qa := fun _ _ => True) (keok_triv .unit rfl) trivial
      (Bo := 4800) fun _ _ _ _ => ⟨hU _, hF2, by change 1600 * 1 + 1600 * 2 ≤ 4800; norm_num, trivial⟩) (by omega))
    (keok_aop .u32OfNat _
      (KEOK.mono (keok_aop (.finVal S.N_id) (.var .zero) (Qa := fun _ _ => True) (Q := fun _ n => n < 2 ^ 32)
        (keok_triv (.var .zero) rfl) trivial (Bo := 4800) fun _ u _ _ => by
          have hlt := lt_of_lt_of_le u.isLt hS.1; have hb := bits_lt32_div hlt
          exact ⟨fits_of_lt64 hWin (by change u.val < 2 ^ 64; omega),
            by change Fits w (opFitsK * w * (((bits u.val / 256 + 1) + (bits u.val / 256 + 1)) + 1)); rw [hb]; exact hF2,
            by change 1600 * 1 + 1600 * ((bits u.val / 256 + 1) + (bits u.val / 256 + 1)) ≤ 4800; rw [hb], hlt⟩)
        (B' := 4800) (by omega))
      ⟨trivial, trivial⟩ (Bo := 4800) fun _ n _ hn => by
        have hb := bits_lt32_div hn
        exact ⟨hU _, by change Fits w (opFitsK * w * (((bits n / 256 + 1) + 1) + 1)); rw [hb]; exact hF2,
          by change 1600 * 1 + 1600 * ((bits n / 256 + 1) + 1) ≤ 4800; rw [hb], trivial⟩)) (by omega))

private theorem pbytesEq_ok (hWin : RAMWordWindow w) (m : ℕ+) {L1 B : ℕ}
    (hB : 139 * (L1 / 64 + 1) + 1500 ≤ B)
    (hL1 : L1 ≤ 2000) {pa pb : (PB (ℓ := ℓ) (Pt := Pt) m).denote}
    (h1 : (aEnc ℓ Pt (.pbytes m) pa).length ≤ 9 * L1 + 1) (h2 : (aEnc ℓ Pt (.pbytes m) pb).length ≤ 2 ^ 17) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.pbytesEq m m) (pa, pb) + 1)) ∧
    rkPureOpW ℓ Pt w (.pbytesEq m m) (pa, pb) ≤ B := by
  rw [aEnc_pbytes_length] at h1 h2
  have hdiv : min pa.length pb.length / w ≤ L1 / 64 :=
    (Nat.div_le_div_left hWin.1 (by norm_num)).trans (Nat.div_le_div_right (le_trans (Nat.min_le_left _ _) (by omega)))
  have hex := blobEqExtra_pbytes_le w pa pb
  exact ⟨fits_opFitsK_of_le40 hWin (by change (1 + ((pa.length + 31) / 32 + 1) + ((pb.length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40; omega),
    by dsimp only [rkPureOpW]; omega⟩

private theorem keok_pu32Eq {Γ} {P : Env Γ → Prop} (ea : AE Γ (.prod PU32 PU32))
    (ha : isStruct ea = true) : K P (atomicPureOpE .pu32Eq ea) (fun _ _ => True) 8000 :=
  KEOK.mono (keok_aop .pu32Eq ea (Qa := fun _ _ => True) (keok_triv ea ha) (pure_of_struct ea ha)
    (Bo := 8000) fun _ ⟨_, _⟩ _ _ => ⟨trivial, fits_opFitsK_of_le40 hWin (by change (1 + 1 + 1) + 1 ≤ 2 ^ 40; decide),
      by change 1600 * 1 + 1600 * 4 ≤ 8000; decide, trivial⟩) (by omega)

private theorem keok_pbytesEq {m : ℕ+} {L1 B : ℕ} (hB : 139 * (L1 / 64 + 1) + 1500 ≤ B)
    (hL1 : L1 ≤ 2000) {Γ} {P : Env Γ → Prop} (ea : AE Γ (.prod (PB m) (PB m)))
    (ha : isStruct ea = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (PB m) (1, 9 * L1 + 1) (ea.eval ρ).1 ∧ Sat (aEnc ℓ Pt) (PB m) (500, 2 ^ 17) (ea.eval ρ).2) :
    K P (atomicPureOpE (.pbytesEq m m) ea) (fun _ _ => True) B :=
  KEOK.mono (keok_aop (.pbytesEq m m) ea
    (Qa := fun _ (x : ((PB m).prod (PB m)).denote) =>
      Sat (aEnc ℓ Pt) (PB m) (1, 9 * L1 + 1) x.1 ∧ Sat (aEnc ℓ Pt) (PB m) (500, 2 ^ 17) x.2)
    (KEOK.struct (B := 0) ea ha hSat) (pure_of_struct ea ha) (Bo := B) fun _ ⟨pa, pb⟩ _ ⟨hs1, hs2⟩ => by
      have ⟨hF, hW⟩ := pbytesEq_ok hWin m hB hL1 hs1.2 hs2.2; exact ⟨trivial, hF, hW, trivial⟩) (by omega)

private theorem keok_hdrEq {Γ} {P : Env Γ → Prop} (h1 h2 : AE Γ (hdrT (ℓ := ℓ) (Pt := Pt)))
    (h1S : isStruct h1 = true) (h2S : isStruct h2 = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ hdrConstShp (h1.eval ρ) ∧ Sat (aEnc ℓ Pt) _ (UnifShp _) (h2.eval ρ)) :
    K P (.letE (.pair h1 h2) (hdrEqBodyE (MP := MP))) (fun _ _ => True) 35000 := by
  unfold hdrEqBodyE
  have and0 : ∀ {Γ'} {P' : Env Γ' → Prop} {a b : AE Γ' .bool} {Ba Bb},
      K P' a (fun _ _ => True) Ba → K P' b (fun _ _ => True) Bb → K P' (.and a b) (fun _ _ => True) (Ba + Bb) :=
    fun ha hb => KEOK.and ha hb fun _ _ _ _ _ _ => trivial
  refine keok_letS (Qa := fun _ (ab : (Ty.prod (hdrT (ℓ := ℓ) (Pt := Pt)) hdrT).denote) =>
      Sat (aEnc ℓ Pt) _ hdrConstShp ab.1 ∧ Sat (aEnc ℓ Pt) _ (UnifShp _) ab.2)
    (by dsimp only [isStruct]; simp only [h1S, h2S, Bool.and_self]) hSat (KEOK.mono (and0
    (keok_pbytesEq (m := 32) (L1 := 32) (B := 2000) (by decide) (by omega) _ rfl fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.1, hs.2.1⟩)
    (and0 (keok_pbytesEq (m := 32) (L1 := 32) (B := 2000) (by decide) (by omega) _ rfl fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.2.1, hs.2.2.1⟩)
      (and0 (keok_pu32Eq _ rfl) (and0 (keok_letS (Qa := fun _ _ => True) rfl (fun _ _ => trivial)
          (KEOK.caseOpt (Qe := fun _ _ => True) (keok_triv _ rfl) (keok_triv _ rfl (B := 8000))
            (KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (keok_triv _ rfl) (keok_triv _ rfl (B := 8000)) (keok_pu32Eq _ rfl)) (by omega))))
        (and0 (keok_pu32Eq _ rfl)
          (keok_pbytesEq (m := 1568) (L1 := 1568) (B := 5500) (by decide) (by omega) _ rfl fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.2.2.2.2.2, hs.2.2.2.2.2.2⟩)))))) (by omega))

private theorem keok_partneredInnerBytes (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {nIO : ℕ} (hFit : Fits w (16 * w * (nIO + 2000))) {Γ} {P : Env Γ → Prop}
    (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id)))
    (hE : AE Γ (hdrT (ℓ := ℓ) (Pt := Pt))) (cE : AE Γ (B 32))
    (hsS : isStruct sE = true) (hoS : isStruct eOpt = true)
    (hhS : isStruct hE = true) (hcS : isStruct cE = true)
    (hPre : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (UnifShp _) (hE.eval ρ) ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ)).length ≤ nIO) :
    K P (atomicPureOpE .partneredInnerBytes (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt)
        (.pair hE cE)))) (fun _ _ => True) (12 * nIO + 2660000) := by
  have hnIOfit : Fits w nIO := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (nIO + 2000) (show 1 ≤ 16 * w by have := hWin.1; omega); omega) hFit
  have hpa : ExprOps IsPureE2EOp (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt) (.pair hE cE))) :=
    ⟨trivial, ⟨pure_of_struct _ hsS, pure_of_struct _ hoS, ⟨trivial, trivial⟩,
      ⟨trivial, ⟨trivial, trivial⟩⟩⟩, pure_of_struct _ hhS, pure_of_struct _ hcS⟩
  have harg : K P (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt) (.pair hE cE)))
      (fun _ x => Sat (aEnc ℓ Pt) hdrT (UnifShp _) x.2.2.1 ∧ (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ nIO) 9600 :=
    KEOK.conseq (KEOK.pair (keok_triv (.bool false) rfl (B := 0)) (KEOK.pair (keok_initRegId hS sE eOpt hsS hoS)
      (KEOK.pair (KEOK.struct (B := 0) _ hhS (Q := fun _ h => Sat (aEnc ℓ Pt) hdrT (UnifShp _) h) fun ρ hP => (hPre ρ hP).1)
        (KEOK.struct (B := 0) _ hcS (Q := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO) fun ρ hP => (hPre ρ hP).2))))
      (fun _ h _ => h) (fun _ _ _ _ h => h.2.2) (by omega)
  refine KEOK.mono (keok_aop .partneredInnerBytes _ harg hpa (Bo := 12 * nIO + 2650000) fun _ ⟨ba, reg, hdr, c⟩ _ ⟨hh, hcL⟩ => ?_) (by omega)
  dsimp only at hh hcL
  have hy : Sat (aEnc ℓ Pt) (.opt (B 32)) (nIO / 288 + 1, nIO) (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) :=
    (outerPureHooks_sound ℓ Pt hPt .partneredInnerBytes
      ((), ((1, 32), (UnifShp _, (nIO / 288 + 1, nIO)))) (ba, (reg, (hdr, c)))
      ⟨trivial, ⟨le_rfl, by change (BitCodec.encode reg).length ≤ 32; rw [encode_bv_length]⟩, hh,
        ⟨by have hcl := hcL; rw [aEnc_bytes_length] at hcl; show (c.length + 31) / 32 ≤ nIO / 288 + 1; omega, hcL⟩⟩).1
  have hhio : (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr ≤ 500 + 500 + 2 ^ 17 / 288 + 15 := by
    rcases hdr with ⟨ik, ek, spk, opk?, pqspk, ct⟩
    have hct : (aEnc ℓ Pt (.pbytes 1568) ct).length ≤ 2 ^ 17 := hh.2.2.2.2.2.2; rw [aEnc_pbytes_length] at hct
    have hopk : (Ty.opt (PU32 (ℓ := ℓ) (Pt := Pt))).io opk? ≤ 2 := by
      cases opk? <;> [change 1 ≤ 2; change 1 + 1 ≤ 2] <;> omega
    have h1 : AtomicSort.blocks ℓ Pt (.pbytes 32) ik ≤ 500 := hh.1.1
    have h2 : AtomicSort.blocks ℓ Pt (.pbytes 32) ek ≤ 500 := hh.2.1.1
    dsimp only [hdrT, PB, Ty.io, atomicSig, AtomicSort.io, AtomicSort.blocks, PNat.val_ofNat] at h1 h2 ⊢; omega
  have hbio : ∀ b : Bytes, (aEnc ℓ Pt (.bytes 32) b).length ≤ nIO →
      AtomicSort.io ℓ Pt (.bytes 32) b ≤ nIO / 288 + 2 := fun b hb => by
    have := aEnc_bytes_length ℓ Pt 32 b; change (b.length + 31) / 32 + 1 ≤ nIO / 288 + 2; omega
  have hcio := hbio c hcL
  have hcod : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ nIO / 288 + 3 := by
    cases hres : e2ePartneredInnerBytes ba reg (hdrOfV hdr) c with
    | none => change 1 ≤ nIO / 288 + 3; omega
    | some inn => rw [hres] at hy; have := hbio inn hy.2; dsimp only [B, Ty.io]; omega
  have hio : (atomicPureOps ℓ Pt).ioW .partneredInnerBytes (ba, (reg, (hdr, c))) ≤ 2 * (nIO / 288) + 1528 := by
    have hr1 : AtomicSort.io ℓ Pt .u32 reg = 1 := rfl
    change (1 + 1 + (1 + AtomicSort.io ℓ Pt .u32 reg +
      (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c))) +
      (Ty.opt (B 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ _; rw [hr1]; omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (B 32)) (nIO / 288 + 1, nIO) _ hnIOfit hy,
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFit,
    by change 1600 * 128 + 1600 * (atomicPureOps ℓ Pt).ioW .partneredInnerBytes _ ≤ _; omega, trivial⟩

private theorem keok_pkwCase (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {nIO : ℕ}
    (hFit : Fits w (16 * w * (nIO + 128))) {Δ t} {P' : Env (B 32 :: Δ) → Prop}
    {en : AE (B 32 :: Δ) t}
    {es : AE (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)) :: B 32 :: Δ) t} {Bbody : ℕ}
    (hc : ∀ ρ, P' ρ → (aEnc ℓ Pt (.bytes 32) (envHd ρ)).length ≤ nIO) (hn : isStruct en = true)
    (hs : K (fun ρ' => P' (envTl ρ') ∧
        ∀ p : (Ty.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32))).denote,
          some (envHd ρ') = some p → Sat (aEnc ℓ Pt) U32 (1, 32) p.1 ∧
            Sat (aEnc ℓ Pt) hdrT hdrConstShp p.2.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ nIO)
      es (fun _ _ => True) Bbody) (hB : Bbody ≤ 12 * nIO + 2600000) :
    K P' (.caseOpt (atomicPureOpE .parsePreKeyWire (.var .zero)) en es) (fun _ _ => True) (filterB nIO) :=
  KEOK.mono (KEOK.caseOpt (KEOK.parsePreKeyWire hWin hPt hFit (pure_of_struct _ rfl)
    (KEOK.struct (B := 0) _ rfl fun | .cons _ _, h => hc _ h))
    (keok_triv _ hn (B := Bbody)) hs) (by unfold filterB; omega)

end KeokHelpers

end Helpers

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
    (qE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ smQT)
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
  have hFit : ∀ k, k ≤ 2000 → Fits w (16 * w * (nIO + k)) := fun _ hk =>
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by omega)) hFw
  refine keok_pure_eq (Q := fun _ _ => True) (exprOps_filter bobAccE sidE hdrE qE hbaS hsS hhS hqS) ?_
  unfold filterLocalSmQueryE
  dsimp only [eLet, eCaseSum, eCaseOpt, v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  refine keok_letS (Qa := fun _ (a : (Ty.prod .bool (.prod (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S))
      (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (liftTy (Pt := Pt) smQT)))).denote) =>
      Sat (aEnc ℓ Pt) _ (UnifShp _) a.2.2.1 ∧ SmQCtLe ℓ Pt nIO a.2.2.2)
    (by dsimp only [isStruct]; simp only [hbaS, hsS, hhS, hqS, Bool.and_self]) (fun ρ hP => (hPre ρ hP).2) ?_
  refine keok_letS (Qa := fun _ _ => True) rfl (fun _ _ => trivial)
    (keok_letS (Qa := fun _ _ => True) rfl (fun _ _ => trivial) ?_)
  refine keok_letS (Qa := fun _ h => Sat (aEnc ℓ Pt) _ (UnifShp _) h) rfl
    (fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ha⟩, _⟩, _⟩ => ha.1) ?_
  refine keok_letS (Qa := fun _ q0 => SmQCtLe ℓ Pt nIO q0) rfl
    (fun | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, ha⟩, _⟩, _⟩, _⟩ => ha.2) ?_
  refine keok_sumS rfl (keok_triv _ rfl (filterB nIO))
    (keok_sumS rfl (keok_triv _ rfl (filterB nIO)) (keok_sumS rfl ?_ ?_))
  · -- `.dl` arm
    refine keok_letS (Qa := fun _ _ => True) rfl (fun _ _ => trivial)
      (keok_letS (Qa := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO) rfl
        (fun ρ hρ => by
          rcases ρ with _ | ⟨_, _ | ⟨dl, _ | ⟨r2, _ | ⟨r1, _ | ⟨q0, _⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨_, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩ := hρ
          simp only [envHd, envTl, Expr.eval, Env.get, liftVar] at hq0 hr1 hr2 hdl ⊢
          rw [← hr1, ← hr2, ← hdl] at hq0; exact hq0) ?_)
    refine keok_iteS rfl ?_ (keok_iteS rfl ?_ ?_)
    · rw [lift_parsePreKeyWire]
      exact keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl (keok_triv _ rfl (B := 0)) (by omega)
    · refine KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 12 * nIO + 2660000) (Bbody := 0) ?_
        (keok_triv _ rfl) (keok_triv _ rfl)) (by unfold filterB; omega)
      refine keok_ofEq (lift_partneredCall _ _ _)
        (keok_partneredInnerBytes hS hPt (hFit 2000 le_rfl) _ _ _ _ rfl rfl rfl rfl fun ρ hρ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hc⟩ := hρ
          simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hc ⊢; exact ⟨hh, hc⟩)
    · rw [lift_parsePreKeyWire]
      refine keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl (Bbody := 35000) ?_ (by omega)
      refine keok_iteBranchesS (keok_ofEq (lift_hdrEq _ _) (keok_hdrEq _ _ rfl rfl fun ρ hρ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpk⟩ := hρ
        simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hpk ⊢; exact ⟨(hpk _ rfl).2.1, hh⟩)) rfl rfl
  · -- `.ij` / `.cr` arm
    refine keok_sumS rfl ?_ (keok_triv _ rfl (filterB nIO))
    refine keok_letS (Qa := fun _ _ => True) rfl (fun _ _ => trivial)
      (keok_letS (Qa := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO) rfl
        (fun ρ hρ => by
          rcases ρ with _ | ⟨_, _ | ⟨ij, _ | ⟨r3, _ | ⟨r2, _ | ⟨r1, _ | ⟨q0, _⟩⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨_, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩ := hρ
          simp only [envHd, envTl, Expr.eval, Env.get, liftVar] at hq0 hr1 hr2 hr3 hij ⊢
          rw [← hr1, ← hr2, ← hr3, ← hij] at hq0; exact hq0) ?_)
    refine keok_iteS rfl ?_ (keok_iteS rfl (keok_triv _ rfl (filterB nIO)) ?_)
    · rw [lift_parsePreKeyWire]
      exact keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl (keok_triv _ rfl (B := 0)) (by omega)
    · rw [lift_parsePreKeyWire]
      refine keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl
        (Bbody := 35000 + (0 + 12 * nIO + 50000)) ?_ (by omega)
      refine keok_iteBranchesS (KEOK.and (keok_ofEq (lift_hdrEq _ _) (keok_hdrEq _ _ rfl rfl fun ρ hρ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpk⟩ := hρ
          simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hpk ⊢; exact ⟨(hpk _ rfl).2.1, hh⟩))
        (keok_ofEq (lift_checkShortCiphertext _) (KEOK.checkShortCiphertext hWin (hFit 32 (by decide))
          (pure_of_struct _ rfl) (KEOK.struct (B := 0) _ rfl fun ρp hρp => by
            rcases ρp with _ | ⟨_, _ | ⟨_, _⟩⟩; obtain ⟨⟨_, hc⟩, hpk⟩ := hρp
            simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hc hpk ⊢
            exact ⟨hc, fun _ hi => by cases hi; exact (hpk _ rfl).2.2⟩)))
        fun _ _ _ _ _ _ => trivial) rfl rfl

end MainTheorem

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
