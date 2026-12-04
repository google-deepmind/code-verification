/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import slotSwMacroBundle and swBaseTy appear in public signatures
public import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted  -- proof-setup: allow-public-import SaltWireCosted slot subprograms appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps  -- proof-setup: allow-public-import reused slot AEAD op bounds and FsSimSlotBase/Ops exports appear in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LinkSlices

/-!
# Shared Lifted Subprogram `SessOK` Bounds for `SlotG` Reductions (`Session/FsSimSlotStep`, C6B)

**Not trusted.** Provides the reusable `SessOK` combinators and compiled-subprogram bounds shared
by **both** `slotSaltRed` (SESS-FS-2) and `slotWireRed` (SESS-FS-4):

1. **`slotLiftC` / `slotLiftE` structural combinators (`§1`)**: equations & `SessOK` rules for
   `.ret`, `.bind`, `.ite`, `.caseOpt`, `.caseSum`, `.iter`, `.sample`, `.query`, `.some`, `.inl`,
   `.inr`, `.not`, `Expr.wkTop1`, `compWkTop1`, and `orE`.
2. **State-slot reachability predicates (`§2`)**: `OstSlotOK`, `SaltSlotOK`, `SlotSaltReach`,
   `SlotWireReach`, and response/challenge-pair helpers (`slotRespOK_of_wireSaltCtBound`,
   `chalBound_some_of_enc`).
3. **Samplers, oracle queries, and helper expressions (`§3`)**: `sampleSlotSeedC`,
   `sampleSlotMsgKeyC`, `querySlotEncC`, `querySlotDecC`, `eqChalSomeE` (`n`-independent via
   stored `ChalBound`), and `isSlotChalSaltE`.
4. **Shared compiled subprograms (`§4`)**: `slotSaltInitC`, `slotKeyOfC`, `slotSaltEncC false q`,
   `slotSaltDecC nf b q` (parametric in `nf b`), `otImplEncC`, `otImplDecC`, `slotRedEncC`,
   `slotRedDecC`, and `slotRedHandleC`, culminating in `slotSaltRed_init_ok` and
   `slotSaltRed_handle_ok`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.AEAD.Costed (saltWireOps saltWireSig slotOtccaIface)
open CryptoGames.OTCCA.Costed (OtccaTag)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalOptTy chalPairTy decKE decRE
  emptySaltSlotStE encKE encRE eqADE eqCE eqChalSomeE eqSaltE isSlotChalSaltE isSomeE leE
  orE ostTy otImplDecC otImplEncC querySlotDecC querySlotEncC saltOfE saltSlotStTy
  sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC slotRedDecC slotRedEncC
  slotRedHandleC slotReplyTy slotSaltDecC slotSaltEncC slotSaltInitC)
open CryptoVerification.E2E.RAM (SlotG fsQ sessionRAMTimeMax)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif BV256 Comp Env Expr OTCCATag PlainT Sig Ty UniformSamplerTag Var
  atomicFsOps atomicSig derivedMsgKeysT liftRen slotAdOfV slotAdT slotAdV slotOtccaCodec
  slotOtccaTargetIface wireSaltCtOfV wireSaltCtT wireSaltCtV)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr opPure
  saltOfSlotAdExpr sampleMsgKeyComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl exprFitsW_renameM
  exprWork_renameM)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsOtherXMax fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV slotOtccaWireBij
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot sessSendMaxSlot
  slotQueryFit)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len fits_of_lt_2p64 sessOK_caseOpt_max sessOK_caseSum_max
  sessOK_ite_max sessOK_vac slotE slotEC slotEC_queryX_eq slotEC_sampX_eq slotLiftC slotLiftE
  slotOtccaQC_XQ_chal_le slotPadA_enc_respOK slotPadI slotQueryFit_dec_bound
  slotQueryFit_dec_sum_bound slotQueryFit_enc_bound slotSiteD valFitsW_bv128 valFitsW_bv256
  valFitsW_plain valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (bv256Eq_op_ok eqSaltExpr_ok
  eqWireSaltCtExpr_ok qFree_eqSaltExpr qFree_eqWireSaltCtExpr qFree_renameM qFree_saltOfSlotAdExpr
  sessOK_wk1 sessOK_wkTop1 slotLiftC_renameM slotLiftE_and slotLiftE_caseOpt slotLiftE_eqSlotAdExpr_ok
  slotLiftE_ite_eq slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM slotLiftE_ret_of_qFree
  wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadKEncExpr_ok slotLiftE_aeadRDecExpr_ok slotLiftE_aeadREncExpr_ok)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotStep

/-! ## §1. Structural `slotLiftC` & `slotLiftE` combinators -/

section LiftComb

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
  (C : Crypto) (encT : Pt → PublicKey)

theorem slotLiftE_inl_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ a)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.inl e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)) = false) :
    slotLiftE hw0 C encT (Expr.inl e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)) =
      .bind (slotLiftE hw0 C encT e) (.ret (.inl (.var .zero))) := by
  dsimp only [slotLiftE, liftE, guardQ]; rw [hq]; rfl

theorem slotLiftE_inr_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ b)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.inr e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)) = false) :
    slotLiftE hw0 C encT (Expr.inr e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)) =
      .bind (slotLiftE hw0 C encT e) (.ret (.inr (.var .zero))) := by
  dsimp only [slotLiftE, liftE, guardQ]; rw [hq]; rfl

theorem slotLiftE_some_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ a)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.some e) = false) :
    slotLiftE hw0 C encT (.some e) =
      .bind (slotLiftE hw0 C encT e) (.ret (.some (.var .zero))) := by
  dsimp only [slotLiftE, liftE, guardQ]; rw [hq]; rfl


theorem slotLiftE_wkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) [a] b) :
    slotLiftE (Γ := a :: Γ) hw0 C encT (Expr.wkTop1 e) =
      (slotLiftE hw0 C encT e).renameM wkTop1Ren := by
  dsimp only [Expr.wkTop1]
  rw [← slotLiftE_renameM hw0 C encT]
  rfl

theorem slotLiftC_compWkTop1 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [a] b) :
    slotLiftC (Γ := a :: Γ) hw0 C encT (compWkTop1 c) =
      (slotLiftC hw0 C encT c).renameM wkTop1Ren := by
  dsimp only [compWkTop1]
  rw [← slotLiftC_renameM hw0 C encT]
  rfl

theorem slotLiftE_some {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr (atomicFsOps ℓ Pt C encT) Γ a}
    {Qa : Env Γ → a.denote → Prop} {Be : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.some e) = false)
    (he : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT e) Qa Be) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT (.some e))
      (fun ρ y => ∀ x, y = some x → Qa ρ x) Be := by
  rw [slotLiftE_some_eq hw0 C encT e hq]
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (.ret (.some (.var .zero)))
      (fun ρ' (y : Option a.denote) => ∀ x, y = some x → Qa (envTl ρ') x) 0 :=
    SessOK.ret _ _
      (fun _ _ _ => trivial)
      (fun ρ' hp _ x hx => by
        cases ρ' with
        | cons v _ =>
          change some v = some x at hx
          have hv : v = x := Option.some.inj hx
          subst hv; exact hp.2)
      (fun _ _ _ => le_refl 0)
  exact (SessOK.bind (Qa := Qa) (Qb := fun ρ y => ∀ x, y = some x → Qa ρ x) he hret).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Be).le

theorem slotLiftC_ret_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    slotLiftC hw0 C encT (.ret e) = slotLiftE hw0 C encT e := rfl

theorem slotLiftC_bind_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ a)
    (k : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (a :: Γ) t) :
    slotLiftC hw0 C encT (.bind c k) =
      .bind (slotLiftC hw0 C encT c) (slotLiftC hw0 C encT k) := rfl

theorem slotLiftC_ite_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (c d : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) b = true) :
    slotLiftC hw0 C encT (.ite b c d) =
      .ite b (slotLiftC hw0 C encT c) (slotLiftC hw0 C encT d) := by
  dsimp only [slotLiftC, reSampC, liftC]; rw [hq]; rfl

theorem slotLiftC_ite_false {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (c d : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) b = false) :
    slotLiftC hw0 C encT (.ite b c d) =
      .bind (slotLiftE hw0 C encT b)
        (.ite (.var .zero) (slotLiftC hw0 C encT c).wk1 (slotLiftC hw0 C encT d).wk1) := by
  dsimp only [slotLiftC, reSampC, liftC]
  rw [hq]
  change Comp.inlR _ _ (.bind _ (.ite (.var .zero) _ _)) = _
  dsimp only [Comp.inlR, Comp.wk1]
  congr 1; congr 1
  · exact (FsSimSlotBase.inlR_renameM _ _ _ _).symm
  · exact (FsSimSlotBase.inlR_renameM _ _ _ _).symm

theorem slotLiftC_caseOpt_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a))
    (cn : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (cs : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (a :: Γ) t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e = true) :
    slotLiftC hw0 C encT (.caseOpt e cn cs) =
      .caseOpt e (slotLiftC hw0 C encT cn) (slotLiftC hw0 C encT cs) := by
  dsimp only [slotLiftC, reSampC, liftC]; rw [hq]; rfl

theorem slotLiftC_caseSum_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b))
    (cl : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (a :: Γ) t)
    (cr : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (b :: Γ) t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e = true) :
    slotLiftC hw0 C encT (.caseSum e cl cr) =
      .caseSum e (slotLiftC hw0 C encT cl) (slotLiftC hw0 C encT cr) := by
  dsimp only [slotLiftC, reSampC, liftC]; rw [hq]; rfl

theorem slotLiftC_iter_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (N : ℕ) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (body : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (t :: Γ) t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e = true) :
    slotLiftC hw0 C encT (.iter N e body) =
      .iter N e (slotLiftC hw0 C encT body) := by
  dsimp only [slotLiftC, reSampC, liftC]; rw [hq]; rfl

theorem slotLiftC_ite_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool}
    {c d : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    {Bb Bt Bf : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) b = false)
    (hb : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT b) (fun _ _ => True) Bb)
    (hc : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT c) Q Bt)
    (hd : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT d) Q Bf) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT (.ite b c d)) Q
      (Bb + max Bt Bf) := by
  rw [slotLiftC_ite_false hw0 C encT b c d hq]
  have hIte : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.bool :: Γ) => P (envTl ρ') ∧ True)
      (.ite (.var .zero) (slotLiftC hw0 C encT c).wk1 (slotLiftC hw0 C encT d).wk1)
      (fun ρ' y => Q (envTl ρ') y) (0 + max Bt Bf) :=
    sessOK_ite_max (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      ((sessOK_wk1 hc).conseq (fun _ h => h.1.1) (fun _ _ _ hx => hx) le_rfl)
      ((sessOK_wk1 hd).conseq (fun _ h => h.1.1) (fun _ _ _ hx => hx) le_rfl)
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := Q) hb hIte).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotLiftE_or_sessOK {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {Ba Bb : ℕ}
    (hqa : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) a = true)
    (hqb : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) b = false)
    (ha : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) a ρ ∧ exprWork (slotE ℓ Pt C encT w).opX a ρ ≤ Ba)
    (hb : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT b) (fun _ _ => True) Bb) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT (.ite a (.bool true) b))
      (fun _ _ => True) (Ba + Bb) := by
  have hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite a (.bool true) b) = false := by
    dsimp only [qFree]; rw [hqa, hqb]; rfl
  rw [slotLiftE_ite_eq hw0 C encT a (.bool true) b hq]
  have hA : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT a) (fun _ _ => True) Ba :=
    slotLiftE_ret_of_qFree hw0 C encT hqa (fun ρ hp hρ => (ha ρ hp hρ).1)
      (fun _ _ _ => trivial) (fun ρ hp hρ => (ha ρ hp hρ).2)
  have hT : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.bool :: Γ) => (P (envTl ρ') ∧ True) ∧
        (Expr.var .zero : Expr (atomicFsOps ℓ Pt C encT) (.bool :: Γ) .bool).eval ρ' = true)
      (slotLiftE hw0 C encT (.bool true)).wk1 (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hIte : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.bool :: Γ) => P (envTl ρ') ∧ True)
      (.ite (.var .zero) (slotLiftE hw0 C encT (.bool true)).wk1 (slotLiftE hw0 C encT b).wk1)
      (fun _ _ => True) (0 + max 0 Bb) :=
    sessOK_ite_max (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      hT ((sessOK_wk1 hb).conseq (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl)
  exact (SessOK.bind (Qb := fun _ _ => True) hA hIte).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

@[simp] theorem env_get_zero {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

@[simp] theorem env_get_succ {S : Sig} {a b : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) (v : Var Γ b) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

theorem sessOK_of_cm_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    (heq : c₁ = c₂)
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P c₂ Q B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P c₁ Q B :=
  heq ▸ h

end LiftComb

/-! ## §2. Slot Types & Reachability Predicates (shared by SESS-FS-2 & SESS-FS-4) -/

section ReachPreds

/-- Atomic type of `ostTy` (`seed × (bool × Option (slotAd × ct))`). -/
@[expose, reducible] def ostAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod BV256 (.prod .bool (.opt (.prod slotAdT wireSaltCtT)))

/-- Atomic type of `saltSlotStTy` (`Option (slotAd × ct) × List (salt × msgKey)`). -/
@[expose, reducible] def saltSlotStAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.opt (.prod slotAdT wireSaltCtT)) (.list (.prod BV256 derivedMsgKeysT))

/-- Left-table slot invariant for `slotSaltRed`: ideal flag is `false` and challenge fits. -/
@[expose] def OstSlotOK {ℓ : ℕ} {Pt : Type} (s : (ostAT ℓ Pt).denote) : Prop :=
  s.2.1 = false ∧ ChalBound s.2.2

/-- Table slot invariant for `saltSlotStTy` (used by `slotSaltRed` and `slotWireRed`). -/
@[expose] def SaltSlotOK {ℓ : ℕ} {Pt : Type} (bound : ℕ)
    (s : (saltSlotStAT ℓ Pt).denote) : Prop :=
  ChalBound s.1 ∧ s.2.length ≤ bound

theorem saltSlotOK_mono {ℓ : ℕ} {Pt : Type} {b₁ b₂ : ℕ} (h : b₁ ≤ b₂)
    {s : (saltSlotStAT ℓ Pt).denote} (hs : SaltSlotOK b₁ s) : SaltSlotOK b₂ s :=
  ⟨hs.1, hs.2.trans h⟩

/-- Reachable state invariant for `slotSaltRed` indexed by remaining query fuel `kLeft`. -/
@[expose] def SlotSaltReach {ℓ : ℕ} {Pt : Type} (qR kLeft : ℕ)
    (st : (Ty.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote) : Prop :=
  (∀ i : ℕ, OstSlotOK (st.1 i)) ∧ (∀ i : ℕ, SaltSlotOK (qR - kLeft) (st.2 i))

/-- Reachable state invariant for `slotWireRed` indexed by remaining query fuel `kLeft`. -/
@[expose] def SlotWireReach {ℓ : ℕ} {Pt : Type} (qR kLeft : ℕ)
    (st : (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote) : Prop :=
  (∀ i : ℕ, SaltSlotOK (qR - kLeft) (st.1 i)) ∧ (∀ i : ℕ, SaltSlotOK (qR - kLeft) (st.2 i))

theorem enc_opt_len_le_of_wireSaltCtBound {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    (o : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (ho : ∀ ct, o = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) :
    (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc := by
  cases o with
  | none =>
    show (BitCodec.encode (none : Option _)).length ≤ fsSlotAnsCap ℓ .enc
    rw [encode_option_none_len]
    dsimp only [fsSlotAnsCap]; omega
  | some ct =>
    have hct := ho ct rfl
    change 9 * ct.1.1.length + 1 ≤ 24 * ℓ + 2 ^ 16 at hct
    show (BitCodec.encode (some (wireSaltCtOfV ct))).length ≤ fsSlotAnsCap ℓ .enc
    rw [encode_option_some_len, encode_wireSaltCtOfV_len]
    dsimp only [fsSlotAnsCap]; omega


theorem wireSaltCtBound_le_ansCap {ℓ : ℕ} {Pt : Type}
    {ct : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hct : WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) :
    WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct := by
  dsimp only [WireSaltCtBound] at hct ⊢
  dsimp only [fsSlotAnsCap]; omega

theorem chalBound_some_of_enc {ℓ : ℕ} {Pt : Type}
    {a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote}
    {ct : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (ha : SlotAdBound (sessSendMaxSlot ℓ) a)
    (hct : WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) :
    ChalBound (some (a, ct)) :=
  ⟨ha, wireSaltCtBound_le_ansCap hct⟩

theorem slotAdBound_mono {ℓ : ℕ} {Pt : Type} {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    {a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote} (ha : SlotAdBound c₁ a) :
    SlotAdBound c₂ a :=
  ⟨ha.1.trans hc, fun ad had => (ha.2 ad had).trans hc⟩

end ReachPreds

/-! ## §3. Compiled Samplers, Challenge Queries, `eqChalSomeE`, & `isSlotChalSaltE` -/

section PrimHelpers

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

@[expose] def slotCompileC {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) t) :=
  compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c

@[expose] def slotCompileE {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ t) :
    Expr (atomicFsOps ℓ Pt C encT)
      (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) t) :=
  compilePureExpr (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) e

section SlotCompileSimp
omit [BitCodec Pt] [Zero Pt]

@[simp] theorem slotCompileE_var {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (v : Var Γ t) :
    slotCompileE C ℓ encT idOf (.var v) = .var (mapPureVar (swBaseTy (Pt := Pt) (ℓ := ℓ)) v) := rfl
@[simp] theorem slotCompileE_unit {Γ : List (Ty (saltWireSig Pt ℓ))} :
    slotCompileE C ℓ encT idOf (.unit : Expr _ Γ .unit) = .unit := rfl
@[simp] theorem slotCompileE_bool {Γ : List (Ty (saltWireSig Pt ℓ))} (b : Bool) :
    slotCompileE C ℓ encT idOf (.bool b : Expr _ Γ .bool) = .bool b := rfl
@[simp] theorem slotCompileE_nat {Γ : List (Ty (saltWireSig Pt ℓ))} (m : ℕ) :
    slotCompileE C ℓ encT idOf (.nat m : Expr _ Γ .nat) = .nat m := rfl
@[simp] theorem slotCompileE_none {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)} :
    slotCompileE C ℓ encT idOf (.none : Expr _ Γ (.opt t)) = .none := rfl
@[simp] theorem slotCompileE_nil {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)} :
    slotCompileE C ℓ encT idOf (.nil : Expr _ Γ (.list t)) = .nil := rfl
@[simp] theorem slotCompileE_some {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ t) :
    slotCompileE C ℓ encT idOf (.some e) = .some (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_inl {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ a) :
    slotCompileE C ℓ encT idOf (.inl e : Expr _ Γ (.sum a b)) =
      .inl (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_inr {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ b) :
    slotCompileE C ℓ encT idOf (.inr e : Expr _ Γ (.sum a b)) =
      .inr (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_fst {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ (.prod a b)) :
    slotCompileE C ℓ encT idOf (.fst e) = .fst (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_snd {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ (.prod a b)) :
    slotCompileE C ℓ encT idOf (.snd e) = .snd (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_not {Γ : List (Ty (saltWireSig Pt ℓ))} (e : Expr _ Γ .bool) :
    slotCompileE C ℓ encT idOf (.not e) = .not (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_add {Γ : List (Ty (saltWireSig Pt ℓ))} (a b : Expr _ Γ .nat) :
    slotCompileE C ℓ encT idOf (.add a b) =
      .add (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf b) := rfl
@[simp] theorem slotCompileE_lt {Γ : List (Ty (saltWireSig Pt ℓ))} (a b : Expr _ Γ .nat) :
    slotCompileE C ℓ encT idOf (.lt a b) =
      .lt (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf b) := rfl
@[simp] theorem slotCompileE_eqN {Γ : List (Ty (saltWireSig Pt ℓ))} (a b : Expr _ Γ .nat) :
    slotCompileE C ℓ encT idOf (.eqN a b) =
      .eqN (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf b) := rfl
@[simp] theorem slotCompileE_and {Γ : List (Ty (saltWireSig Pt ℓ))} (a b : Expr _ Γ .bool) :
    slotCompileE C ℓ encT idOf (.and a b) =
      .and (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf b) := rfl
@[simp] theorem slotCompileE_pair {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (x : Expr _ Γ a) (y : Expr _ Γ b) :
    slotCompileE C ℓ encT idOf (.pair x y) =
      .pair (slotCompileE C ℓ encT idOf x) (slotCompileE C ℓ encT idOf y) := rfl
@[simp] theorem slotCompileE_cons {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (x : Expr _ Γ t) (xs : Expr _ Γ (.list t)) :
    slotCompileE C ℓ encT idOf (.cons x xs) =
      .cons (slotCompileE C ℓ encT idOf x) (slotCompileE C ℓ encT idOf xs) := rfl
@[simp] theorem slotCompileE_tconst {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ t) :
    slotCompileE C ℓ encT idOf (.tconst e) = .tconst (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileE_tget {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (m : Expr _ Γ (.tbl t)) (i : Expr _ Γ .nat) :
    slotCompileE C ℓ encT idOf (.tget m i) =
      .tget (slotCompileE C ℓ encT idOf m) (slotCompileE C ℓ encT idOf i) := rfl
@[simp] theorem slotCompileE_tset {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (m : Expr _ Γ (.tbl t)) (i : Expr _ Γ .nat) (v : Expr _ Γ t) :
    slotCompileE C ℓ encT idOf (.tset m i v) =
      .tset (slotCompileE C ℓ encT idOf m) (slotCompileE C ℓ encT idOf i)
        (slotCompileE C ℓ encT idOf v) := rfl
@[simp] theorem slotCompileE_letE {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (x : Expr _ Γ a) (y : Expr _ (a :: Γ) b) :
    slotCompileE C ℓ encT idOf (.letE x y) =
      .letE (slotCompileE C ℓ encT idOf x) (slotCompileE C ℓ encT idOf y) := rfl
@[simp] theorem slotCompileE_ite {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (b : Expr _ Γ .bool) (x y : Expr _ Γ t) :
    slotCompileE C ℓ encT idOf (.ite b x y) =
      .ite (slotCompileE C ℓ encT idOf b) (slotCompileE C ℓ encT idOf x)
        (slotCompileE C ℓ encT idOf y) := rfl
@[simp] theorem slotCompileE_caseOpt {Γ : List (Ty (saltWireSig Pt ℓ))}
    {a t : Ty (saltWireSig Pt ℓ)} (e : Expr _ Γ (.opt a)) (cn : Expr _ Γ t)
    (cs : Expr _ (a :: Γ) t) :
    slotCompileE C ℓ encT idOf (.caseOpt e cn cs) =
      .caseOpt (slotCompileE C ℓ encT idOf e) (slotCompileE C ℓ encT idOf cn)
        (slotCompileE C ℓ encT idOf cs) := rfl
@[simp] theorem slotCompileE_findB {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (K : ℕ) (xs : Expr _ Γ (.list t)) (p : Expr _ (t :: Γ) .bool) :
    slotCompileE C ℓ encT idOf (.findB K xs p) =
      .findB K (slotCompileE C ℓ encT idOf xs) (slotCompileE C ℓ encT idOf p) := rfl

@[simp] theorem slotCompileE_eqSaltE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (s₁ s₂ : Expr _ Γ (.base .salt)) :
    slotCompileE C ℓ encT idOf (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 s₁ s₂) =
      .letE (.pair (slotCompileE C ℓ encT idOf s₁) (slotCompileE C ℓ encT idOf s₂))
        (Expr.wkTop1 (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) := rfl
@[simp] theorem slotCompileE_saltOfE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (a : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)) :
    slotCompileE C ℓ encT idOf (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 a) =
      .letE (slotCompileE C ℓ encT idOf a)
        (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))) := rfl
@[simp] theorem slotCompileE_eqADE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (a₁ a₂ : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)) :
    slotCompileE C ℓ encT idOf (eqADE C clampedProtoSignalCodec ℓ encT idOf 1 a₁ a₂) =
      .letE (.pair (slotCompileE C ℓ encT idOf a₁) (slotCompileE C ℓ encT idOf a₂))
        (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) := rfl
@[simp] theorem slotCompileE_eqCE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (c₁ c₂ : Expr _ Γ (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) :
    slotCompileE C ℓ encT idOf (eqCE C clampedProtoSignalCodec ℓ encT idOf 1 c₁ c₂) =
      .letE (.pair (slotCompileE C ℓ encT idOf c₁) (slotCompileE C ℓ encT idOf c₂))
        (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) := rfl
@[simp] theorem slotCompileE_encKE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (mk : Expr _ Γ (.base .msgKey))
    (a : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (m : Expr _ Γ (.base .plain)) :
    slotCompileE C ℓ encT idOf (encKE C clampedProtoSignalCodec ℓ encT idOf 1 mk a m) =
      .letE (.pair (slotCompileE C ℓ encT idOf mk)
        (.pair (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf m)))
        (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf)) := rfl
@[simp] theorem slotCompileE_decKE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (mk : Expr _ Γ (.base .msgKey))
    (a : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (e : Expr _ Γ (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) :
    slotCompileE C ℓ encT idOf (decKE C clampedProtoSignalCodec ℓ encT idOf 1 mk a e) =
      .letE (.pair (slotCompileE C ℓ encT idOf mk)
        (.pair (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf e)))
        (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf)) := rfl
@[simp] theorem slotCompileE_encRE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (key : Expr _ Γ (.base .seed))
    (a : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (m : Expr _ Γ (.base .plain)) :
    slotCompileE C ℓ encT idOf (encRE C clampedProtoSignalCodec ℓ encT idOf 1 key a m) =
      .letE (.pair (slotCompileE C ℓ encT idOf key)
        (.pair (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf m)))
        (Expr.wkTop1 (aeadREncExpr ℓ Pt C encT idOf)) := rfl
@[simp] theorem slotCompileE_decRE {Γ : List (Ty (saltWireSig Pt ℓ))}
    (key : Expr _ Γ (.base .seed))
    (a : Expr _ Γ (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (e : Expr _ Γ (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) :
    slotCompileE C ℓ encT idOf (decRE C clampedProtoSignalCodec ℓ encT idOf 1 key a e) =
      .letE (.pair (slotCompileE C ℓ encT idOf key)
        (.pair (slotCompileE C ℓ encT idOf a) (slotCompileE C ℓ encT idOf e)))
        (Expr.wkTop1 (aeadRDecExpr ℓ Pt C encT idOf)) := rfl

@[simp] theorem slotCompileC_ret {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (e : Expr _ Γ t) :
    slotCompileC C ℓ encT idOf (.ret e) = .ret (slotCompileE C ℓ encT idOf e) := rfl
@[simp] theorem slotCompileC_bind {Γ : List (Ty (saltWireSig Pt ℓ))} {a b : Ty (saltWireSig Pt ℓ)}
    (c : Comp _ _ Γ a) (k : Comp _ _ (a :: Γ) b) :
    slotCompileC C ℓ encT idOf (.bind c k) =
      .bind (slotCompileC C ℓ encT idOf c) (slotCompileC C ℓ encT idOf k) := rfl
@[simp] theorem slotCompileC_ite {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (b : Expr _ Γ .bool) (c d : Comp _ _ Γ t) :
    slotCompileC C ℓ encT idOf (.ite b c d) =
      .ite (slotCompileE C ℓ encT idOf b) (slotCompileC C ℓ encT idOf c)
        (slotCompileC C ℓ encT idOf d) := rfl
@[simp] theorem slotCompileC_caseOpt {Γ : List (Ty (saltWireSig Pt ℓ))}
    {a t : Ty (saltWireSig Pt ℓ)} (e : Expr _ Γ (.opt a)) (cn : Comp _ _ Γ t)
    (cs : Comp _ _ (a :: Γ) t) :
    slotCompileC C ℓ encT idOf (.caseOpt e cn cs) =
      .caseOpt (slotCompileE C ℓ encT idOf e) (slotCompileC C ℓ encT idOf cn)
        (slotCompileC C ℓ encT idOf cs) := rfl
@[simp] theorem slotCompileC_caseSum {Γ : List (Ty (saltWireSig Pt ℓ))}
    {a b t : Ty (saltWireSig Pt ℓ)} (e : Expr _ Γ (.sum a b)) (cl : Comp _ _ (a :: Γ) t)
    (cr : Comp _ _ (b :: Γ) t) :
    slotCompileC C ℓ encT idOf (.caseSum e cl cr) =
      .caseSum (slotCompileE C ℓ encT idOf e) (slotCompileC C ℓ encT idOf cl)
        (slotCompileC C ℓ encT idOf cr) := rfl
@[simp] theorem slotCompileC_iter {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (N : ℕ) (e : Expr _ Γ t) (body : Comp _ _ (t :: Γ) t) :
    slotCompileC C ℓ encT idOf (.iter N e body) =
      .iter N (slotCompileE C ℓ encT idOf e) (slotCompileC C ℓ encT idOf body) := rfl
@[simp] theorem slotCompileC_querySlotEncC {Γ : List (Ty (saltWireSig Pt ℓ))}
    (x : Expr _ Γ (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain))) :
    slotCompileC C ℓ encT idOf (querySlotEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 x) =
      .bind (.ret (slotCompileE C ℓ encT idOf x))
        (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))) := rfl
@[simp] theorem slotCompileC_querySlotDecC {Γ : List (Ty (saltWireSig Pt ℓ))}
    (x : Expr _ Γ (.prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
      (CryptoGames.AEAD.Costed.lctTy Pt ℓ))) :
    slotCompileC C ℓ encT idOf (querySlotDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 x) =
      .bind (.ret (slotCompileE C ℓ encT idOf x))
        (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))) := rfl

end SlotCompileSimp

include hWin in
theorem slotLiftC_sampleSlotSeedC_ok
    {Γ : List (Ty (saltWireSig Pt ℓ))} {P : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop} :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ _ => True) 6 := by
  change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
    (.bind (.ret .unit) (Comp.sample (I := slotPadI ℓ Pt C encT w hw0)
      (UniformSamplerTag.base .bv256) .unit)) (fun _ _ => True) 6
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (.ret .unit) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hsmp : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.unit :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv256) .unit)
      (fun _ _ => True) 6 :=
    (SessOK.sample (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0)
      (w := w) (enc := aEnc ℓ Pt) (A := fsSlotPadA ℓ Pt C encT w hw0 n)
      (W := slotSiteD ℓ Pt C encT w hw0 n)
      (P := fun ρ' : Env (.unit :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      (Q := fun _ _ => True)
      (UniformSamplerTag.base .bv256) .unit
      (Be := 0) (Bs := 6)
      (fun _ _ _ => ⟨by trivial, le_refl 0,
        (slotEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT _ _).le⟩)
      (fun _ _ _ y _ => ⟨valFitsW_bv256 hWin.1 y, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hret hsmp).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

include hWin in
theorem slotLiftC_sampleSlotMsgKeyC_ok
    {Γ : List (Ty (saltWireSig Pt ℓ))} {P : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop} :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (sampleSlotMsgKeyC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ _ => True) 18 := by
  have hsmp1 : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif)
      (hb : ∀ y : (Ty.base b.sort : Ty (atomicSig ℓ Pt)).denote,
        ValFitsW w (aEnc ℓ Pt) (.base b.sort) y)
      {Q0 : Env Δ → Prop},
      SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
        Q0 (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base b) .unit)
        (fun _ _ => True) 6 := fun {Δ} b hb _ =>
    (SessOK.sample (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0)
      (w := w) (enc := aEnc ℓ Pt) (A := fsSlotPadA ℓ Pt C encT w hw0 n)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (Γ := Δ)
      (UniformSamplerTag.base b) .unit (Be := 0) (Bs := 6)
      (fun _ _ _ => ⟨trivial, le_refl 0,
        (slotEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT _ _).le⟩)
      (fun _ _ _ y _ => ⟨hb y, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
    (.bind (.ret .unit)
      (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv128) .unit)
          (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair (.pair (.var (.succ (.succ .zero))) (.var (.succ .zero)))
              (.var .zero)))))))
    (fun _ _ => True) 18
  have hunit : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (.ret .unit) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hinner : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.unit :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv128) .unit)
          (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair (.pair (.var (.succ (.succ .zero))) (.var (.succ .zero)))
              (.var .zero))))))
      (fun _ _ => True) 18 := by
    refine (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 6) (Bk := 12)
      (hsmp1 .bv256 (valFitsW_bv256 hWin.1)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
    refine (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 6) (Bk := 6)
      (hsmp1 .bv128 (valFitsW_bv128 hWin.1)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
    refine (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bc := 6) (Bk := 0)
      (hsmp1 .bv256 (valFitsW_bv256 hWin.1)) ?_).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)
    exact SessOK.ret _ _ (fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩)
      (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hunit hinner).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by decide)

omit [DecidableEq Pt] in
include hWin hℓ in
theorem slotLiftC_querySlotEncC_ok
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {x : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod slotAdT PlainT)}
    (hqx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (slotE ℓ Pt C encT w).opX x ρ = 0 ∧
      (BitCodec.encode (slotAdOfV (x.eval ρ).1, (x.eval ρ).2)).length ≤ sessSendMaxSlot ℓ) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (.bind (.ret x) (compWkTop1
        (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero)))))
      (fun _ y => (BitCodec.encode (y.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (10000 * ℓ + 2 ^ 30) := by
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT (.ret x))
      (fun _ v => (BitCodec.encode (slotAdOfV v.1, v.2)).length ≤ sessSendMaxSlot ℓ) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT hqx
      (fun ρ hp hρ => (hx ρ hp hρ).1)
      (fun ρ hp hρ => (hx ρ hp hρ).2.2)
      (fun ρ hp hρ => (hx ρ hp hρ).2.1.le)
  have hqry : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.prod slotAdT PlainT :: Γ) =>
        P (envTl ρ') ∧ (BitCodec.encode (slotAdOfV (envHd ρ').1, (envHd ρ').2)).length ≤
          sessSendMaxSlot ℓ)
      (Comp.query (I := slotPadI ℓ Pt C encT w hw0)
        (.inl (.inr (.inr OTCCATag.enc))) (.var .zero))
      (fun _ y => (BitCodec.encode (y.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (10000 * ℓ + 2 ^ 30) := by
    refine (SessOK.query (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0)
      (w := w) (enc := aEnc ℓ Pt)
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (W := slotSiteD ℓ Pt C encT w hw0 n)
      (Γ := .prod slotAdT PlainT :: Γ)
      (Sum.inl (Sum.inr (Sum.inr OTCCATag.enc))) (.var .zero)
      (Q := fun _ y => (BitCodec.encode (y.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (Be := 0) (Bq := 10000 * ℓ + 2 ^ 30)
      (fun ρ' hp _ => ⟨trivial, le_refl 0, ?_⟩)
      (fun ρ' _ _ y hy => ?_)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
    · cases ρ' with
      | cons v _ =>
        change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .enc))) v + 6 ≤
          10000 * ℓ + 2 ^ 30
        have hxq := slotOtccaQC_XQ_chal_le (Pt := Pt) (ℓ := ℓ) (w := w) (n := n)
          hw0 C encT .enc v
        have hlen : (BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ .enc v : (SlotG Pt ℓ).Domain)).length =
            1 + (BitCodec.encode (slotAdOfV v.1, v.2)).length :=
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len _
        have hcap : (BitCodec.encode (slotAdOfV v.1, v.2)).length ≤ sessSendMaxSlot ℓ := hp.2
        rw [hlen] at hxq
        dsimp only [sessSendMaxSlot, fsSlotAnsCap] at hcap hxq ⊢
        omega
    · have hlen := slotPadA_enc_respOK (n := n) hw0 C encT (envHd ρ') y hy
      have hfit : ValFitsW w (aEnc ℓ Pt) (.opt wireSaltCtT) y := by
        cases y with
        | none => trivial
        | some ct =>
          have hcl : (BitCodec.encode (some (wireSaltCtOfV ct))).length ≤ fsSlotAnsCap ℓ .enc :=
            hlen
          rw [encode_option_some_len, encode_wireSaltCtOfV_len] at hcl
          have hser : Fits w (BitCodec.encode ct.1.1).length := by
            rw [Computational.Proofs.WordRAM.Compile.InlineWordOps.encode_bytes_length]
            dsimp only [fsSlotAnsCap] at hcl
            exact fits_of_lt_2p64 hWin.1 (by omega)
          exact ⟨⟨hser, valFitsW_u64 hWin.1 ct.1.2⟩,
            valFitsW_bv256 hWin.1 ct.2⟩
      exact ⟨hfit, hlen⟩
  rw [slotLiftC_bind_eq]
  exact (SessOK.bind
    (Qa := fun _ (v : (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) PlainT).denote) =>
      (BitCodec.encode (slotAdOfV v.1, v.2)).length ≤ sessSendMaxSlot ℓ)
    (Qb := fun _ (y : Option (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) =>
      (BitCodec.encode (y.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    hret hqry).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [DecidableEq Pt] in
include hWin hℓ in
theorem slotLiftC_querySlotDecC_ok
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {x : Expr (atomicFsOps ℓ Pt C encT) Γ (.prod slotAdT wireSaltCtT)}
    (hqx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hx : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) x ρ ∧ exprWork (slotE ℓ Pt C encT w).opX x ρ = 0 ∧
      (BitCodec.encode (slotAdOfV (x.eval ρ).1, wireSaltCtOfV (x.eval ρ).2)).length ≤
        sessQueryMaxSlot ℓ n) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (.bind (.ret x) (compWkTop1
        (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero)))))
      (fun _ _ => True) (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) := by
  have hret : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT (.ret x))
      (fun _ v => (BitCodec.encode (slotAdOfV v.1, wireSaltCtOfV v.2)).length ≤
        sessQueryMaxSlot ℓ n) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT hqx
      (fun ρ hp hρ => (hx ρ hp hρ).1)
      (fun ρ hp hρ => (hx ρ hp hρ).2.2)
      (fun ρ hp hρ => (hx ρ hp hρ).2.1.le)
  have hqry : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.prod slotAdT wireSaltCtT :: Γ) =>
        P (envTl ρ') ∧ (BitCodec.encode (slotAdOfV (envHd ρ').1, wireSaltCtOfV (envHd ρ').2)).length ≤
          sessQueryMaxSlot ℓ n)
      (Comp.query (I := slotPadI ℓ Pt C encT w hw0)
        (.inl (.inr (.inr OTCCATag.dec))) (.var .zero))
      (fun _ _ => True) (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) := by
    refine (SessOK.query (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0)
      (w := w) (enc := aEnc ℓ Pt)
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (W := slotSiteD ℓ Pt C encT w hw0 n)
      (Γ := .prod slotAdT wireSaltCtT :: Γ)
      (Sum.inl (Sum.inr (Sum.inr OTCCATag.dec))) (.var .zero)
      (Q := fun _ _ => True)
      (Be := 0) (Bq := 97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20)
      (fun ρ' hp _ => ⟨trivial, le_refl 0, ?_⟩)
      (fun _ _ _ y _ => ⟨?_, trivial⟩)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    · cases ρ' with
      | cons v _ =>
        change (slotOtccaQC ℓ Pt C encT w hw0 n).XQ (.inl (.inr (.inr .dec))) v + 6 ≤
          97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20
        have hxq := slotOtccaQC_XQ_chal_le (Pt := Pt) (ℓ := ℓ) (w := w) (n := n)
          hw0 C encT .dec v
        have hlen : (BitCodec.encode ((slotOtccaWireBij ℓ Pt).toQ .dec v : (SlotG Pt ℓ).Domain)).length =
            1 + (BitCodec.encode (slotAdOfV v.1, wireSaltCtOfV v.2)).length :=
          Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inr_len _
        have hcap : (BitCodec.encode (slotAdOfV v.1, wireSaltCtOfV v.2)).length ≤
            sessQueryMaxSlot ℓ n := hp.2
        rw [hlen] at hxq
        dsimp only [fsSlotAnsCap] at hxq ⊢
        omega
    · cases y with
      | none => trivial
      | some m => exact valFitsW_plain hWin.1 hℓ m
  rw [slotLiftC_bind_eq]
  exact (SessOK.bind
    (Qa := fun _ (v : (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) wireSaltCtT).denote) =>
      (BitCodec.encode (slotAdOfV v.1, wireSaltCtOfV v.2)).length ≤ sessQueryMaxSlot ℓ n)
    (Qb := fun _ _ => True)
    hret hqry).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

omit [BitCodec Pt] [Zero Pt] in
theorem qFree_compile_eqSaltE
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (s₁ s₂ : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (.base .salt))
    (h₁ : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf s₁) = true)
    (h₂ : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf s₂) = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 s₁ s₂)) = true := by
  let Δ := mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  have hstep : ((qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf s₁) &&
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf s₂)) &&
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.wkTop1 (Γ := Δ) (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) = true := by
    rw [h₁, h₂, show Expr.wkTop1 (Γ := Δ) (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) =
      (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).renameM _ from rfl,
      qFree_renameM]
    exact qFree_eqSaltExpr C encT (.fst (.var .zero)) (.snd (.var .zero)) rfl rfl
  exact hstep

omit [BitCodec Pt] [Zero Pt] in
theorem qFree_compile_saltOfE
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (a : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ
      (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (ha : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf a) = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 a)) = true := by
  let Δ := mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  have hstep : (qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf a) &&
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.wkTop1 (Γ := Δ) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))) = true := by
    rw [ha, show Expr.wkTop1 (Γ := Δ) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)) =
      (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)).renameM _ from rfl, qFree_renameM]
    exact qFree_saltOfSlotAdExpr C encT (.var .zero) rfl
  exact hstep

omit [BitCodec Pt] [Zero Pt] in
theorem qFree_compile_isSlotChalSaltE
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (salt : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (.base .salt))
    (hc : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf chal) = true)
    (hs : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf salt) = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 chal salt)) = true := by
  have hstep : ((qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf chal) && true) &&
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 salt
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)))))) = true := by
    rw [hc, qFree_compile_eqSaltE C encT idOf _ _ hs
      (qFree_compile_saltOfE C encT idOf _ rfl)]
    rfl
  exact hstep

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem qFree_eqSlotAdExpr_var0 :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) = false :=
  rfl

omit [BitCodec Pt] [Zero Pt] in
theorem qFree_compile_eqChalSomeE
    {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (a : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e)) = false := by
  let Δ := .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  have h : ∀ x y : Bool, y = false → (x && y) = false := by intro _ y hy; subst hy; simp
  have hL : ∀ x y : Bool, x = false → (x && y) = false := by intro x _ hx; subst hx; simp
  have hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT])
        (.fst (.var .zero)) (.snd (.var .zero)))) = false := by
    rw [show Expr.wkTop1 (Γ := Δ) (eqSlotAdExpr ℓ Pt C encT (Γ := [.prod slotAdT slotAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) =
      (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))).renameM _ from rfl,
      qFree_renameM]
    exact qFree_eqSlotAdExpr_var0 C encT
  exact h _ _ (hL _ _ (h _ _ hq))

omit [Zero Pt] in
include hWin hℓ hW in
theorem compile_eqSaltE_ok {Γ : List (Ty (saltWireSig Pt ℓ))}
    (s₁ s₂ : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (.base .salt))
    (ρ : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ))
    (h₁ : exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf s₁) ρ)
    (h₂ : exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf s₂) ρ) :
    exprFitsW w (aEnc ℓ Pt)
        (slotCompileE C ℓ encT idOf
          (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 s₁ s₂)) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf
          (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 s₁ s₂)) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf s₁) ρ +
          exprWork (slotE ℓ Pt C encT w).opX (slotCompileE C ℓ encT idOf s₂) ρ +
          2 ^ 16 := by
  let c₁ := slotCompileE C ℓ encT idOf s₁
  let c₂ := slotCompileE C ℓ encT idOf s₂
  have hwk : Expr.wkTop1 (Γ := mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) =
      eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  have hbase := eqSaltExpr_ok hWin hℓ hW C encT
    (.fst (.var .zero)) (.snd (.var .zero)) (.cons (c₁.eval ρ, c₂.eval ρ) ρ) trivial trivial
  rw [slotCompileE_eqSaltE]
  refine ⟨⟨⟨h₁, h₂⟩, by rw [hwk]; exact hbase.1⟩, ?_⟩
  change exprWork (slotE ℓ Pt C encT w).opX c₁ ρ + exprWork (slotE ℓ Pt C encT w).opX c₂ ρ +
    exprWork (slotE ℓ Pt C encT w).opX
      (Expr.wkTop1 (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      (.cons (c₁.eval ρ, c₂.eval ρ) ρ) ≤ _
  rw [hwk]
  have hb := hbase.2
  change _ ≤ 0 + 0 + 2 ^ 16 at hb
  dsimp only [c₁, c₂] at hb ⊢
  omega

omit [Zero Pt] in
include hWin hℓ hW in
theorem compile_isSlotChalSaltE_ok {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (salt : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (.base .salt))
    (ρ : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ))
    (hcf : exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf chal) ρ)
    (hcw : exprWork (slotE ℓ Pt C encT w).opX
      (slotCompileE C ℓ encT idOf chal) ρ = 0)
    (hs : ∀ p, exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf salt) (.cons p ρ) ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf salt) (.cons p ρ) = 0) :
    exprFitsW w (aEnc ℓ Pt)
        (slotCompileE C ℓ encT idOf
          (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 chal salt)) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf
          (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 chal salt)) ρ ≤ 2 ^ 16 := by
  have hsc : slotCompileE C ℓ encT idOf
      (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1 chal salt) =
      .caseOpt (slotCompileE C ℓ encT idOf chal) (.bool false)
        (slotCompileE C ℓ encT idOf
          (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 salt
            (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))))) := rfl
  rw [hsc]
  cases hce : (slotCompileE C ℓ encT idOf chal).eval ρ with
  | none =>
    refine ⟨⟨hcf, by rw [hce]; trivial⟩, ?_⟩
    dsimp only [exprWork]; rw [hce, hcw]; simp
  | some p =>
    have hsp := hs p
    have heq := compile_eqSaltE_ok hWin hℓ hW C encT idOf salt
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))) (.cons p ρ)
      hsp.1 ⟨trivial, trivial⟩
    refine ⟨⟨hcf, by rw [hce]; exact heq.1⟩, ?_⟩
    dsimp only [exprWork]; rw [hce, hcw]
    have hsw : exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero))))
        (.cons p ρ) = 0 := rfl
    have heq2 := heq.2
    rw [hsp.2, hsw] at heq2
    dsimp only [Option.elim]; omega

include hWin hPtLe hPtEq hℓ hW in
theorem slotLiftE_compile_eqChalSomeE_ok {Γ : List (Ty (saltWireSig Pt ℓ))}
    (chal : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1) Γ (chalOptTy (Pt := Pt) ℓ))
    (a : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ))
    (e : Expr (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (chalPairTy (Pt := Pt) ℓ :: Γ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ))
    {P : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hqc : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf chal) = true)
    (hqa : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf a) = true)
    (hqe : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf e) = true)
    (hchal : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf chal) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf chal) ρ = 0 ∧
      ChalBound ((slotCompileE C ℓ encT idOf chal).eval ρ))
    (hae : ∀ ρ p, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf a) (.cons p ρ) ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf a) (.cons p ρ) = 0 ∧
      SlotAdBound (sessQueryMaxSlot ℓ n)
        ((slotCompileE C ℓ encT idOf a).eval (.cons p ρ)) ∧
      exprFitsW w (aEnc ℓ Pt) (slotCompileE C ℓ encT idOf e) (.cons p ρ) ∧
      exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf e) (.cons p ρ) = 0 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n)
        ((slotCompileE C ℓ encT idOf e).eval (.cons p ρ))) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e)))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
  let cc := slotCompileE C ℓ encT idOf chal
  let ca := slotCompileE C ℓ encT idOf a
  let ce := slotCompileE C ℓ encT idOf e
  let capAd : ℕ := 4 * ℓ + 2 ^ 18
  let capCt : ℕ := 6 * ℓ + 2 ^ 20
  let Qa : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun _ p => SlotAdBound (sessSendMaxSlot ℓ) p.1 ∧ WireSaltCtBound (fsSlotAnsCap ℓ .enc) p.2
  let P1 : Env (.prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop :=
    fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')
  have hChall : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftE hw0 C encT cc)
      (fun ρ op => ∀ p, op = some p → Qa ρ p) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT hqc
      (fun ρ hp hρ => (hchal ρ hp hρ).1)
      (fun ρ hp hρ p hpeq => by
        have hcb := (hchal ρ hp hρ).2.2
        rw [hpeq] at hcb; exact hcb)
      (fun ρ hp hρ => (hchal ρ hp hρ).2.1.le)
  have hNone : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) (fun ρ => P ρ)
      (slotLiftE hw0 C encT (.bool false)) (fun _ _ => True) 0 :=
    SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  let PadPair : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (slotAdT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun p =>
      SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.1 ∧
      SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.2 ∧
      min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ capAd ∧
      ∀ x ∈ p.1.2.2.2.2.2, ∀ y ∈ p.2.2.2.2.2.2, min x.length y.length ≤ capAd
  have hPairAd : SessOK (t := .prod slotAdT slotAdT)
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P1
      (slotLiftE hw0 C encT (.pair (.fst (.var .zero)) ca))
      (fun _ p => PadPair p) 0 := by
    refine slotLiftE_ret_of_qFree hw0 C encT (by dsimp only [qFree]; rw [hqa]; rfl)
      (fun ρ' hp hρ' => by
        cases ρ' with
        | cons p ρ => exact ⟨trivial, (hae ρ p hp.1 hρ'.2).1⟩)
      (fun ρ' hp hρ' => by
        cases ρ' with
        | cons p ρ =>
          have hcb : SlotAdBound (sessSendMaxSlot ℓ) p.1 := hp.2.1
          have haB := (hae ρ p hp.1 hρ'.2).2.2.1
          have hsend : sessSendMaxSlot ℓ ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
            unfold sessSendMaxSlot sessQueryMaxSlot; omega
          have hqle : sessQueryMaxSlot ℓ n ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
            omega
          show PadPair (p.1, ca.eval (.cons p ρ))
          refine ⟨slotAdBound_mono hsend hcb, slotAdBound_mono hqle haB, ?_, ?_⟩
          · have h1 := hcb.1; unfold sessSendMaxSlot at h1
            exact (Nat.min_le_left _ _).trans (by dsimp only [capAd]; omega)
          · intro x hx y _
            have h1 := hcb.2 x hx; unfold sessSendMaxSlot at h1
            exact (Nat.min_le_left _ _).trans (by dsimp only [capAd]; omega))
      (fun ρ' hp hρ' => by
        cases ρ' with
        | cons p ρ =>
          have hw : exprWork (slotE ℓ Pt C encT w).opX ca (.cons p ρ) = 0 :=
            (hae ρ p hp.1 hρ'.2).2.1
          change 0 + exprWork (slotE ℓ Pt C encT w).opX ca (.cons p ρ) ≤ 0
          omega)
  have hEqAd : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P1
      (slotLiftE hw0 C encT (.letE (.pair (.fst (.var .zero)) ca)
        (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))
      (fun _ _ => True) (44 * capAd + 2 ^ 23) := by
    have hqPair : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (.letE (.pair (.fst (.var .zero)) ca)
          (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) = false := by
      dsimp only [qFree]; rw [qFree_renameM, qFree_eqSlotAdExpr_var0 C encT]; simp
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqPair, slotLiftE_wkTop1 hw0 C encT]
    have hBaseAd : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] =>
          PadPair (envHd ρ))
        (slotLiftE hw0 C encT (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
        (fun _ _ => True) (44 * capAd + 2 ^ 23) :=
      (slotLiftE_eqSlotAdExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT capAd).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
    have hInner := sessOK_wkTop1
      (a := .prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt)))
      (P := PadPair)
      (Q := fun _ _ => True)
      (Γ := .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      hBaseAd
    exact (SessOK.bind (Qb := fun _ _ => True) hPairAd
      (hInner.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hwkC : Expr.wkTop1
      (Γ := .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) =
      eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)) := rfl
  have hqEqC : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (.letE (.pair (.snd (.var .zero)) ce)
        (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))) = true := by
    dsimp only [qFree]; rw [hqe, hwkC]
    exact qFree_eqWireSaltCtExpr C encT (.fst (.var .zero)) (.snd (.var .zero)) rfl rfl
  have hEqC : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P1
      (slotLiftE hw0 C encT (.letE (.pair (.snd (.var .zero)) ce)
        (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))))
      (fun _ _ => True) (22 * capCt + 2 ^ 19) := by
    refine slotLiftE_ret_of_qFree hw0 C encT hqEqC (fun ρ' hp hρ' => ?_)
      (fun _ _ _ => trivial) (fun ρ' hp hρ' => ?_)
    · cases ρ' with
      | cons p ρ =>
        have haep := hae ρ p hp.1 hρ'.2
        have hp2 : WireSaltCtBound (fsSlotAnsCap ℓ .enc) p.2 := hp.2.2
        have h1 : 9 * p.2.1.1.length + 1 ≤
            sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          dsimp only [WireSaltCtBound, fsSlotAnsCap] at hp2; omega
        have h2 : 9 * (ce.eval (.cons p ρ)).1.1.length + 1 ≤
            sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          have h2' : WireSaltCtBound (sessQueryMaxSlot ℓ n) (ce.eval (.cons p ρ)) := haep.2.2.2.2.2
          dsimp only [WireSaltCtBound] at h2'; omega
        have hmin : min p.2.1.1.length (ce.eval (.cons p ρ)).1.1.length ≤ capCt := by
          dsimp only [WireSaltCtBound, fsSlotAnsCap] at hp2
          exact (Nat.min_le_left _ _).trans (by dsimp only [capCt]; omega)
        have hbase := (eqWireSaltCtExpr_ok hWin hℓ hW C encT
          (.fst (.var .zero)) (.snd (.var .zero))
          (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) capCt trivial trivial h1 h2 hmin).1
        exact ⟨⟨trivial, haep.2.2.2.1⟩, by rw [hwkC]; exact hbase⟩
    · cases ρ' with
      | cons p ρ =>
        have haep := hae ρ p hp.1 hρ'.2
        have hp2 : WireSaltCtBound (fsSlotAnsCap ℓ .enc) p.2 := hp.2.2
        have h1 : 9 * p.2.1.1.length + 1 ≤
            sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          dsimp only [WireSaltCtBound, fsSlotAnsCap] at hp2; omega
        have h2 : 9 * (ce.eval (.cons p ρ)).1.1.length + 1 ≤
            sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
          have h2' : WireSaltCtBound (sessQueryMaxSlot ℓ n) (ce.eval (.cons p ρ)) := haep.2.2.2.2.2
          dsimp only [WireSaltCtBound] at h2'; omega
        have hmin : min p.2.1.1.length (ce.eval (.cons p ρ)).1.1.length ≤ capCt := by
          dsimp only [WireSaltCtBound, fsSlotAnsCap] at hp2
          exact (Nat.min_le_left _ _).trans (by dsimp only [capCt]; omega)
        have hbase := (eqWireSaltCtExpr_ok hWin hℓ hW C encT
          (.fst (.var .zero)) (.snd (.var .zero))
          (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) capCt trivial trivial h1 h2 hmin).2
        change (0 + exprWork (slotE ℓ Pt C encT w).opX ce (.cons p ρ)) +
          exprWork (slotE ℓ Pt C encT w).opX
            (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
            (.cons (p.2, ce.eval (.cons p ρ)) (.cons p ρ)) ≤ 22 * capCt + 2 ^ 19
        have hce0 : exprWork (slotE ℓ Pt C encT w).opX ce (.cons p ρ) = 0 := haep.2.2.2.2.1
        rw [hwkC, hce0]
        change _ ≤ 0 + 0 + (22 * capCt + 2 ^ 19) at hbase
        omega
  have hqAnd : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (.and
        (.letE (.pair (.fst (.var .zero)) ca)
          (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
        (.letE (.pair (.snd (.var .zero)) ce)
          (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) = false := by
    dsimp only [qFree]; rw [qFree_renameM, qFree_eqSlotAdExpr_var0 C encT]; simp
  have hSome := slotLiftE_and hw0 C encT hqAnd hEqAd hEqC
  have hqOuter := qFree_compile_eqChalSomeE C encT idOf chal a e
  have heqComp : slotCompileE C ℓ encT idOf
      (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 chal a e) =
      .caseOpt cc (.bool false)
        (.and
          (.letE (.pair (.fst (.var .zero)) ca)
            (Expr.wkTop1 (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))
          (.letE (.pair (.snd (.var .zero)) ce)
            (Expr.wkTop1 (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))))) := rfl
  rw [heqComp]
  exact (slotLiftE_caseOpt hw0 C encT (Qa := Qa) (Q := fun _ _ => True)
    (by rw [← heqComp]; exact hqOuter) hChall hNone hSome).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [capAd, capCt]; omega)

end PrimHelpers

/-! ## §4. Compiled Subprogram `SessOK` Lemmas (`slotSaltInitC` .. `slotRedHandleC`) -/

section Subprograms

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hw0 : 0 < w)
  (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
  (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem qFree_aeadKEncExpr :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (aeadKEncExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c : Bool, a = false → ((a && b) && c) = false := by
    intro a _ _ ha; subst ha; simp
  exact h _ _ _ rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem qFree_aeadREncExpr :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (aeadREncExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c : Bool, a = false → ((a && b) && c) = false := by
    intro a _ _ ha; subst ha; simp
  exact h _ _ _ rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem qFree_aeadKDecExpr :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (aeadKDecExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c d e f : Bool, c = false → ((a && b) && (((c && d) && e) && f)) = false := by
    intro _ _ c _ _ _ hc; subst hc; simp
  exact h _ _ _ _ _ _ rfl

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem qFree_aeadRDecExpr :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (aeadRDecExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c d : Bool, b = false → ((a && (b && c)) && d) = false := by
    intro _ b _ _ hb; subst hb; simp
  exact h _ _ _ _ rfl

include hWin in
/-- `slotSaltInitC N` (`init` of `slotSaltRedProg`). -/
theorem slotLiftC_slotSaltInitC_ok (N qR : ℕ) (hN : N + 2 < 2 ^ 64)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {P : Env (mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop} :
    SessOK (t := .prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltInitC C clampedProtoSignalCodec ℓ encT idOf 1 1 N (Γ := Γ))))
      (fun _ y => SlotSaltReach qR qR y.2) (6 + N * 6) := by
  have hscInit : slotCompileC C ℓ encT idOf
      (slotSaltInitC C clampedProtoSignalCodec ℓ encT idOf 1 1 N (Γ := Γ)) =
    .bind (slotCompileC C ℓ encT idOf
        (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)))
      (.bind (.iter N
          (.pair (.nat 1) (.tconst (.pair (.var .zero) (.pair (.bool false) .none))))
          (.bind (slotCompileC C ℓ encT idOf
              (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1
                (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)))
            (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
              (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
                (.pair (.var .zero) (.pair (.bool false) .none)))))))
        (.ret (.pair .unit (.pair (.snd (.var .zero))
          (.tconst (.pair .none .nil)))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscInit).trans (slotLiftC_bind_eq hw0 C encT _ _)) ?_
  have hseed0 : SessOK (t := BV256) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ _ => True) 6 :=
    slotLiftC_sampleSlotSeedC_ok hWin hw0 C encT idOf
  let Inv : Env (BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → ℕ →
      (Ty.prod .nat (.tbl (ostAT ℓ Pt))).denote → Prop :=
    fun _ j p => p.1 = j + 1 ∧ ∀ i : ℕ, OstSlotOK (p.2 i)
  have h1fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  have hNfit : Fits w N := fits_of_lt_2p64 hWin.1 (by omega)
  have hIterBody : ∀ j < N,
      SessOK (t := .prod .nat (.tbl (ostAT ℓ Pt)))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.prod .nat (.tbl (ostAT ℓ Pt)) :: BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
          (P (envTl (envTl ρ')) ∧ True) ∧ Inv (envTl ρ') j (envHd ρ'))
        (slotLiftC hw0 C encT (.bind
          (slotCompileC C ℓ encT idOf
            (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1
              (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)))
          (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
            (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
              (.pair (.var .zero) (.pair (.bool false) .none)))))))
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) 6 := fun j hj => by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hs := slotLiftC_sampleSlotSeedC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 C encT idOf
      (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)
      (P := fun ρ' : Env (.prod .nat (.tbl (ostAT ℓ Pt)) :: BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (P (envTl (envTl ρ')) ∧ True) ∧ Inv (envTl ρ') j (envHd ρ'))
    have hret : SessOK (t := .prod .nat (.tbl (ostAT ℓ Pt)))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (BV256 :: .prod .nat (.tbl (ostAT ℓ Pt)) :: BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
          ((P (envTl (envTl (envTl ρ''))) ∧ True) ∧ Inv (envTl (envTl ρ'')) j (envHd (envTl ρ''))) ∧
            True)
        (slotLiftC hw0 C encT (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
          (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
            (.pair (.var .zero) (.pair (.bool false) .none))))))
        (fun _ y => y.1 = j + 1 + 1 ∧ ∀ i : ℕ, OstSlotOK (y.2 i)) 0 := by
      refine SessOK.ret _ _ (fun ρ'' hp _ => ?_) (fun ρ'' hp _ => ?_) (fun _ _ _ => le_refl 0)
      · have hidx : ((envHd (envTl ρ'')).1 : ℕ) = j + 1 := hp.1.2.1
        refine ⟨⟨trivial, h1fit, ?_⟩, ⟨trivial, trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩
        simp only [Expr.eval, env_get_succ, env_get_zero]
        rw [hidx]
        exact fits_of_lt_2p64 hWin.1 (by omega)
      · have hidx : ((envHd (envTl ρ'')).1 : ℕ) = j + 1 := hp.1.2.1
        simp only [Expr.eval, env_get_succ, env_get_zero]
        refine ⟨by rw [hidx], fun i => ?_⟩
        split_ifs
        · exact ⟨rfl, trivial⟩
        · exact hp.1.2.2 i
    exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun ρ' y => Inv (envTl ρ') (j + 1) y)
      hs hret).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let iterB := slotLiftC hw0 C encT (.bind
    (slotCompileC C ℓ encT idOf
      (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1
        (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)))
    (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
      (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
        (.pair (.var .zero) (.pair (.bool false) .none))))))
  have hIter : SessOK (t := .prod .nat (.tbl (ostAT ℓ Pt)))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      (slotLiftC hw0 C encT (.iter N
        (.pair (.nat 1) (.tconst (.pair (.var .zero) (.pair (.bool false) .none))))
        (.bind (slotCompileC C ℓ encT idOf
            (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1
              (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)))
          (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
            (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
              (.pair (.var .zero) (.pair (.bool false) .none))))))))
      (fun ρ' y => Inv ρ' N y) (N * 6) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_iter_qFree hw0 C encT _ _ _ rfl) ?_
    exact (SessOK.iter (w := w) (enc := aEnc ℓ Pt)
      (A := fsSlotPadA ℓ Pt C encT w hw0 n) (W := slotSiteD ℓ Pt C encT w hw0 n)
      (t := .prod .nat (.tbl (ostAT ℓ Pt)))
      (P := fun ρ' : Env (BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      N (.pair (.nat 1) (.tconst (.pair (.var .zero) (.pair (.bool false) .none)))) iterB Inv
      (Be := 0) (Bb := 6) hNfit
      (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨h1fit, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
        le_refl 0, ⟨rfl, fun _ => ⟨rfl, trivial⟩⟩⟩)
      hIterBody).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add (N * 6)).le
  have hFinal : SessOK (t := .prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env (.prod .nat (.tbl (ostAT ℓ Pt)) :: BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (P (envTl (envTl ρ'')) ∧ True) ∧ Inv (envTl ρ'') N (envHd ρ''))
      (slotLiftC hw0 C encT (.ret (.pair .unit (.pair (.snd (.var .zero))
        (.tconst (.pair .none .nil))))))
      (fun _ y => SlotSaltReach qR qR y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩)
      (fun ρ'' hp _ => by
        simp only [Expr.eval, env_get_zero]
        exact ⟨hp.2.2, fun _ => ⟨trivial, by change 0 ≤ qR - qR; omega⟩⟩)
      (fun _ _ _ => le_refl 0)
  have hBody : SessOK (t := .prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (BV256 :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) => P (envTl ρ') ∧ True)
      (slotLiftC hw0 C encT (.bind (.iter N
          (.pair (.nat 1) (.tconst (.pair (.var .zero) (.pair (.bool false) .none))))
          (.bind (slotCompileC C ℓ encT idOf
              (sampleSlotSeedC C clampedProtoSignalCodec ℓ encT idOf 1 1
                (Γ := .prod .nat (.tbl (ostTy (Pt := Pt) ℓ)) :: .base .seed :: Γ)))
            (.ret (.pair (.add (.fst (.var (.succ .zero))) (.nat 1))
              (.tset (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero)))
                (.pair (.var .zero) (.pair (.bool false) .none)))))))
        (.ret (.pair .unit (.pair (.snd (.var .zero))
          (.tconst (.pair .none .nil)))))))
      (fun _ y => SlotSaltReach qR qR y.2) (N * 6) :=
    sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
      ((SessOK.bind (b := .prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
        (Qa := fun ρ' y => Inv ρ' N y)
        (Qb := fun _ (y : (Ty.prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)))).denote) =>
          SlotSaltReach qR qR y.2) hIter hFinal).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero (N * 6)).le)
  exact (SessOK.bind (b := .prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
    (Qa := fun _ _ => True)
    (Qb := fun _ (y : (Ty.prod .unit (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)))).denote) =>
      SlotSaltReach qR qR y.2) hseed0 hBody).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hℓ hW in
/-- `slotKeyOfC qR`: pure `findB qR` over `table` using `eqSaltExpr`, adding at most 1 entry. -/
theorem slotLiftC_slotKeyOfC_ok (qR bound : ℕ) (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (BV256 :: saltSlotStAT ℓ Pt :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd (envTl ρ)))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR (Γ := Γ))))
      (fun ρ y => y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.length ≤ bound + 1)
      (qR * 2 ^ 16 + 18) := by
  let Γ_sw := .base .salt :: saltSlotStTy (Pt := Pt) ℓ :: Γ
  let tblE : Expr (atomicFsOps ℓ Pt C encT)
      (BV256 :: saltSlotStAT ℓ Pt :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
      (.list (.prod BV256 derivedMsgKeysT)) :=
    .snd (.var (.succ .zero))
  let predE : Expr (atomicFsOps ℓ Pt C encT)
      (.prod BV256 derivedMsgKeysT :: BV256 :: saltSlotStAT ℓ Pt ::
        mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) .bool :=
    slotCompileE C ℓ encT idOf
      (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
        (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
        (.var (.succ .zero)) (.fst (.var .zero)))
  have hqPred : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) predE = true :=
    qFree_compile_eqSaltE C encT idOf
      (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw) _ _ rfl rfl
  have hqFind : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (.findB qR tblE predE) = true := by
    dsimp only [qFree]; rw [hqPred]; rfl
  have hscKey : slotCompileC C ℓ encT idOf
      (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR (Γ := Γ)) =
    .caseOpt (.findB qR tblE predE)
      (.bind (slotCompileC C ℓ encT idOf
          (sampleSlotMsgKeyC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ_sw)))
        (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero))))
          (.cons (.pair (.var (.succ .zero)) (.var .zero))
            (.snd (.var (.succ (.succ .zero)))))))))
      (.ret (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscKey).trans
      (slotLiftC_caseOpt_qFree hw0 C encT _ _ _ hqFind)) ?_
  have hqRfit : Fits w qR := fits_of_lt_2p64 hWin.1 (by omega)
  have hFind : ∀ (ρ : Env (BV256 :: saltSlotStAT ℓ Pt :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)),
      SaltSlotOK bound (envHd (envTl ρ)) →
      EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (.findB qR tblE predE) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (.findB qR tblE predE) ρ ≤ qR * 2 ^ 16 ∧
      ∀ x, (Expr.findB qR tblE predE).eval ρ = some x → True := by
    intro ρ _ _
    refine ⟨⟨hqRfit, trivial, fun x _ => ?_⟩, ?_, fun _ _ => trivial⟩
    · have hf1 : exprFitsW w (aEnc ℓ Pt)
          (slotCompileE C ℓ encT idOf (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
            (.var (.succ .zero))) (.cons x ρ) := trivial
      have hf2 : exprFitsW w (aEnc ℓ Pt)
          (slotCompileE C ℓ encT idOf (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
            (.fst (.var .zero))) (.cons x ρ) := trivial
      exact (compile_eqSaltE_ok hWin hℓ hW C encT idOf
        (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
        (.var (.succ .zero)) (.fst (.var .zero)) (.cons x ρ) hf1 hf2).1
    · dsimp only [exprWork, Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
      have hlen : ((tblE.eval ρ).take qR).length ≤ qR := List.length_take_le qR _
      have hsum : ∀ (xs : List (BitVec 256 × (derivedMsgKeysT (ℓ := ℓ) (Pt := Pt)).denote)),
          (xs.map fun x => exprWork (slotE ℓ Pt C encT w).opX predE (.cons x ρ)).sum ≤
            xs.length * 2 ^ 16 := by
        intro xs; induction xs with
        | nil => simp
        | cons x rest ih =>
          have hf1 : exprFitsW w (aEnc ℓ Pt)
              (slotCompileE C ℓ encT idOf (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
                (.var (.succ .zero))) (.cons x ρ) := trivial
          have hf2 : exprFitsW w (aEnc ℓ Pt)
              (slotCompileE C ℓ encT idOf (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
                (.fst (.var .zero))) (.cons x ρ) := trivial
          have h1 := (compile_eqSaltE_ok hWin hℓ hW C encT idOf
            (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
            (.var (.succ .zero)) (.fst (.var .zero)) (.cons x ρ) hf1 hf2).2
          have hx0 : exprWork (slotE ℓ Pt C encT w).opX
              (slotCompileE C ℓ encT idOf
                (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
                (Expr.var (.succ .zero))) (.cons x ρ) = 0 := rfl
          have hx1 : exprWork (slotE ℓ Pt C encT w).opX
              (slotCompileE C ℓ encT idOf
                (Γ := .prod (.base .salt) (.base .msgKey) :: Γ_sw)
                (Expr.fst (.var .zero))) (.cons x ρ) = 0 := rfl
          change exprWork (slotE ℓ Pt C encT w).opX predE (.cons x ρ) +
            (rest.map fun y => exprWork (slotE ℓ Pt C encT w).opX predE (.cons y ρ)).sum ≤
            (rest.length + 1) * 2 ^ 16
          have hb : exprWork (slotE ℓ Pt C encT w).opX predE (.cons x ρ) ≤ 2 ^ 16 := by
            have := h1; rw [hx0, hx1] at this; exact this
          omega
      have h0 : exprWork (slotE ℓ Pt C encT w).opX tblE ρ = 0 := rfl
      have hbd := (hsum ((tblE.eval ρ).take qR)).trans (Nat.mul_le_mul_right (2 ^ 16) hlen)
      omega
  have hNone : SessOK (t := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (BV256 :: saltSlotStAT ℓ Pt :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd (envTl ρ)) ∧
        (Expr.findB qR tblE predE).eval ρ = none)
      (slotLiftC hw0 C encT (.bind
        (slotCompileC C ℓ encT idOf
          (sampleSlotMsgKeyC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ_sw)))
        (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero))))
          (.cons (.pair (.var (.succ .zero)) (.var .zero))
            (.snd (.var (.succ (.succ .zero))))))))))
      (fun ρ y => y.2.1 = (envHd (envTl ρ)).1 ∧ y.2.2.length ≤ bound + 1) 18 := by
    rw [slotLiftC_bind_eq]
    have hmk := slotLiftC_sampleSlotMsgKeyC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 C encT idOf
      (Γ := Γ_sw)
      (P := fun ρ : Env (BV256 :: saltSlotStAT ℓ Pt :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd (envTl ρ)) ∧
        (Expr.findB qR tblE predE).eval ρ = none)
    have hret : SessOK (t := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (derivedMsgKeysT :: BV256 :: saltSlotStAT ℓ Pt ::
            mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
          (SaltSlotOK bound (envHd (envTl (envTl ρ'))) ∧
            (Expr.findB qR tblE predE).eval (envTl ρ') = none) ∧ True)
        (slotLiftC hw0 C encT (.ret (.pair (.var .zero)
          (.pair (.fst (.var (.succ (.succ .zero))))
            (.cons (.pair (.var (.succ .zero)) (.var .zero))
              (.snd (.var (.succ (.succ .zero)))))))))
        (fun ρ' y => y.2.1 = (envHd (envTl (envTl ρ'))).1 ∧ y.2.2.length ≤ bound + 1) 0 :=
      SessOK.ret _ _
        (fun ρ' hp _ => by
          cases ρ' with
          | cons mk ρ0 =>
            cases ρ0 with
            | cons s ρ1 =>
              cases ρ1 with
              | cons st _ =>
                rcases st with ⟨ch, tbl⟩
                have hlen : tbl.length ≤ bound := hp.1.1.2
                exact ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial,
                  fits_of_lt_2p64 hWin.1 (by show tbl.length + 1 < 2 ^ 64; omega)⟩⟩⟩)
        (fun ρ' hp _ => by
          cases ρ' with
          | cons mk ρ0 =>
            cases ρ0 with
            | cons s ρ1 =>
              cases ρ1 with
              | cons st _ =>
                rcases st with ⟨ch, tbl⟩
                have hlen : tbl.length ≤ bound := hp.1.1.2
                exact ⟨rfl, by show tbl.length + 1 ≤ bound + 1; omega⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qa := fun _ _ => True) hmk hret).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hSome : SessOK (t := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (.prod BV256 derivedMsgKeysT :: BV256 :: saltSlotStAT ℓ Pt ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd (envTl (envTl ρ'))) ∧ True)
      (slotLiftC hw0 C encT (.ret (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ' y => y.2.1 = (envHd (envTl (envTl ρ'))).1 ∧ y.2.2.length ≤ bound + 1) 0 :=
    SessOK.ret _ _
      (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ' hp _ => by
        cases ρ' with
        | cons kv ρ0 =>
          cases ρ0 with
          | cons s ρ1 =>
            cases ρ1 with
            | cons st _ =>
              rcases st with ⟨ch, tbl⟩
              have hlen : tbl.length ≤ bound := hp.1.2
              exact ⟨rfl, by show tbl.length ≤ bound + 1; omega⟩)
      (fun _ _ _ => le_refl 0)
  exact (sessOK_caseOpt_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n) (e := .findB qR tblE predE) hFind hNone hSome).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtLe hPtEq hℓ hW in
/-- `slotSaltEncC false qR` (both `slotSaltRed` and `slotWireRed` left side!). -/
theorem slotLiftC_slotSaltEncC_false_ok (qR bound : ℕ)
    (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))))
      (fun _ y =>
        SaltSlotOK (bound + 1) y.2 ∧
        (∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct))
      (qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ ::
    .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ
  let Γ₀ := saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Γ₁ := BV256 :: Γ₀
  let Γ₂ := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: Γ₁
  let ctExpr : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSaltCtT :=
    .letE (.pair (.fst (.var .zero))
      (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ (.succ .zero)))))))
      (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
  let idealBr : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₂
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    .bind (slotCompileC C ℓ encT idOf
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1
          (Γ := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw)
          (.fst (.var (.succ (.succ (.succ .zero)))))))
      (.ret (.pair (.some (.var .zero))
        (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
          (.snd (.snd (.var (.succ .zero)))))))
  have hscEnc : slotCompileC C ℓ encT idOf
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ)) =
    .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
      (.ret (.pair .none (.var .zero)))
      (.bind (.ret (slotCompileE C ℓ encT idOf
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.fst (.var (.succ .zero))))))
        (.bind (slotCompileC C ℓ encT idOf
            (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
              (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)))
          (.ite (.bool false) idealBr
            (.ret (.pair (.some ctExpr)
              (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
                (.snd (.snd (.var .zero))))))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscEnc).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hThen : SessOK (t := .prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env Γ₀ =>
        (SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1) ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.fst (.var .zero)) (.bool false) (.bool true)).eval ρ = true)
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => SaltSlotOK (bound + 1) y.2 ∧
        ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by
        simp only [Expr.eval, env_get_zero]
        exact ⟨saltSlotOK_mono (Nat.le_succ _) hp.1.1, fun _ h => by cases h⟩)
      (fun _ _ _ => le_refl 0)
  have hSalt : SessOK (t := BV256) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env Γ₀ =>
        (SaltSlotOK bound (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1) ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.fst (.var .zero)) (.bool false) (.bool true)).eval ρ = false)
      (slotLiftC hw0 C encT (.ret (slotCompileE C ℓ encT idOf
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw) (.fst (.var (.succ .zero)))))))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hKey := (slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 hℓ hW C encT idOf
    qR bound hqR hbound (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)).conseq
    (P' := fun ρ' : Env Γ₁ =>
      ((SaltSlotOK bound (envHd (envTl ρ')) ∧
          SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ'))).1) ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.fst (.var .zero)) (.bool false) (.bool true)).eval (envTl ρ') = false) ∧
      True)
    (fun _ h => h.1.1.1) (fun _ _ _ h => h) le_rfl
  have hqCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ctExpr = false := by
    dsimp only [ctExpr, qFree]; rw [qFree_renameM, qFree_aeadKEncExpr]; simp
  let P2 : Env Γ₂ → Prop := fun ρ'' =>
    (((SaltSlotOK bound (envHd (envTl (envTl ρ''))) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl (envTl ρ'')))).1) ∧
      (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
        (.fst (.var .zero)) (.bool false) (.bool true)).eval (envTl (envTl ρ'')) = false) ∧
      True) ∧
    ((envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1 ∧ (envHd ρ'').2.2.length ≤ bound + 1)
  have hCt : SessOK (t := wireSaltCtT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT ctExpr)
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (20000 * ℓ + 2 ^ 27) := by
    dsimp only [ctExpr]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqCt, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK (t := .prod derivedMsgKeysT (.prod slotAdT PlainT))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2
        (slotLiftE hw0 C encT (.pair (.fst (.var .zero))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.snd (.var (.succ (.succ (.succ .zero))))))))
        (fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ'' hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.1.2)
        (fun _ _ _ => le_refl 0)
    have hEnc := sessOK_wkTop1
      (a := .prod derivedMsgKeysT (.prod slotAdT PlainT))
      (P := fun x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
      (Q := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (Γ := Γ₂)
      (slotLiftE_aeadKEncExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf)
    exact (SessOK.bind (Qb := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      hArg (hEnc.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy => hy) (by omega)
  have hRet : SessOK (t := .prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftC hw0 C encT (.ite (.bool false) idealBr
        (.ret (.pair (.some ctExpr)
          (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
            (.snd (.snd (.var .zero))))))))
      (fun _ y => SaltSlotOK (bound + 1) y.2 ∧
        ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      ((20000 * ℓ + 2 ^ 27) + (20000 * ℓ + 2 ^ 27)) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl) ?_
    let PF2 : Env Γ₂ → Prop := fun ρ'' =>
      P2 ρ'' ∧ (Expr.bool (O := atomicFsOps ℓ Pt C encT) false).eval ρ'' = false
    have hElse2 : SessOK (t := .prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PF2
        (slotLiftC hw0 C encT (.ret (.pair (.some ctExpr)
          (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
            (.snd (.snd (.var .zero)))))))
        (fun _ y => SaltSlotOK (bound + 1) y.2 ∧
          ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
        ((20000 * ℓ + 2 ^ 27) + (20000 * ℓ + 2 ^ 27)) := by
      rw [slotLiftC_ret_eq]
      have hqLeft : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.some ctExpr) = false := by
        dsimp only [qFree]; exact hqCt
      have hqPairIn : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
          (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr) = false := by
        dsimp only [qFree]; rw [hqCt]; simp
      have hqOuter : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
          (.pair (.some ctExpr)
            (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) ctExpr))
              (.snd (.snd (.var .zero))))) = false := by
        dsimp only [qFree]; rw [hqCt]; simp
      have hCtF := hCt.conseq (P' := PF2) (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl
      have hLeft := slotLiftE_some hw0 C encT hqLeft hCtF
      have hAdVar : SessOK (t := slotAdT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n) PF2
          (slotLiftE hw0 C encT (.fst (.var (.succ (.succ (.succ .zero))))))
          (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
          (fun ρ'' hp _ => by
            simp only [Expr.eval, env_get_succ, env_get_zero]
            exact hp.1.1.1.1.2)
          (fun _ _ _ => le_refl 0)
      have hPairAC := slotLiftE_pair hw0 C encT hqPairIn hAdVar hCtF
      have hSomeAC := slotLiftE_some hw0 C encT
        (by dsimp only [qFree]; rw [hqCt]; simp) hPairAC
      have hTbl : SessOK (t := .list (.prod BV256 derivedMsgKeysT))
          w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n) PF2
          (slotLiftE hw0 C encT (.snd (.snd (.var .zero))))
          (fun _ l => l.length ≤ bound + 1) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
          (fun ρ'' hp _ => by
            simp only [Expr.eval, env_get_zero]
            exact hp.1.2.2)
          (fun _ _ _ => le_refl 0)
      have hRight := slotLiftE_pair hw0 C encT
        (by dsimp only [qFree]; rw [hqCt]; simp) hSomeAC hTbl
      exact (slotLiftE_pair hw0 C encT hqOuter hLeft hRight).conseq
        (fun _ h => h)
        (fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) _ hy => by
          refine ⟨⟨?_, hy.2.2⟩, hy.1⟩
          cases hch : y.2.1 with
          | none => trivial
          | some p =>
            have hp := hy.2.1 p hch
            exact chalBound_some_of_enc hp.1 hp.2)
        (by omega)
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (b := .bool false) (Bb := 0)
      (fun _ _ _ => ⟨by simp only [exprFitsW], le_refl 0⟩)
      (sessOK_vac _ _ 0 fun _ h => Bool.noConfusion h.2) hElse2).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hElse := sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
    (SessOK.bind (Qa := fun _ _ => True)
      (Qb := fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) =>
        SaltSlotOK (bound + 1) y.2 ∧ ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      hSalt (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind
          (Qb := fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) =>
            SaltSlotOK (bound + 1) y.2 ∧ ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
          hKey hRet)))
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (b := .caseOpt (.fst (.var .zero)) (.bool false) (.bool true)) (Bb := 0)
    (fun ρ _ _ => by
      simp only [exprFitsW, exprWork, Expr.eval, env_get_zero]
      cases (envHd ρ).1 <;> exact ⟨⟨trivial, trivial⟩, le_refl 0⟩)
    hThen hElse).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtLe hPtEq hℓ hW in
/-- `slotSaltDecC nf b qR` (**parametric in `nf b : Bool`** — shared by SESS-FS-2 AND SESS-FS-4!). -/
theorem slotLiftC_slotSaltDecC_ok (nf b : Bool) (qR bound : ℕ)
    (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b qR (Γ := Γ))))
      (fun _ y => SaltSlotOK (bound + 1) y.2)
      (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ ::
    .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ
  let Γ₀ := saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    SaltSlotOK bound (envHd ρ) ∧
    SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
    WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2
  let eqSaltTerm := slotCompileE C ℓ encT idOf (Γ := Γ_sw)
    (.not (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
  have hqSalt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) eqSaltTerm = true := by
    dsimp only [eqSaltTerm, slotCompileE_not, qFree]
    exact qFree_compile_eqSaltE C encT idOf (Γ := Γ_sw) _ _ rfl
      (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
  have hSaltCond : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) eqSaltTerm ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX eqSaltTerm ρ ≤ 2 ^ 16 := fun ρ _ _ => by
    have h := compile_eqSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))
      ρ trivial ⟨trivial, trivial⟩
    refine ⟨h.1, ?_⟩
    have h0 : exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
            (.fst (.var (.succ .zero))))) ρ = 0 := rfl
    have h1 : exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (.snd (.snd (.var (.succ .zero))))) ρ = 0 := rfl
    dsimp only [eqSaltTerm, slotCompileE_not, exprWork]
    have h2 := h.2; rw [h0, h1] at h2; omega
  have hRetNone : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => SaltSlotOK (bound + 1) y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ (hp : P0 ρ) _ => by
        simp only [Expr.eval, env_get_zero]
        exact saltSlotOK_mono (Nat.le_succ _) hp.1)
      (fun _ _ _ => le_refl 0)
  have hEqChal : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
          (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
          (.snd (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw)
      _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by
        simp only [slotCompileE_fst, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
        exact hp.1.1⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar,
          Expr.eval, env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, hp.2.1, trivial, rfl, hp.2.2⟩)
  let Γ_dec := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw
  have hBody : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.bind
        (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
        (.bind (slotCompileC C ℓ encT idOf
            (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
              (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
                (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)))
          (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
              (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var (.succ (.succ (.succ .zero)))))))
            (.snd (.var .zero)))))))
      (fun _ y => SaltSlotOK (bound + 1) y.2)
      (qR * 2 ^ 16 + 18 + (340 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 26)) := by
    have hSalt : SessOK (t := BV256) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftC hw0 C encT (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero)))))))
        (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT
        (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hKey := (slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 hℓ hW C encT idOf
      qR bound hqR hbound (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
        (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)).conseq
      (P' := fun ρ' : Env (BV256 :: Γ₀) => P0 (envTl ρ') ∧ True)
      (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl
    let Γ₂ := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: BV256 :: Γ₀
    let P2 : Env Γ₂ → Prop := fun ρ'' =>
      (P0 (envTl (envTl ρ'')) ∧ True) ∧
      ((envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1 ∧ (envHd ρ'').2.2.length ≤ bound + 1)
    let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₂
        (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
      .pair (.fst (.var .zero))
        (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero))))))
    let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
    have hqDec : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decComp = false := by
      dsimp only [decComp, qFree]; rw [qFree_renameM, qFree_aeadKDecExpr]; simp
    have hDec : SessOK (t := .opt PlainT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT decComp)
        (fun _ _ => True) (340 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 26) := by
      dsimp only [decComp]
      rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
      have hArg : SessOK (t := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
          w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT decArgE)
          (fun _ x => SlotAdBound (sessQueryMaxSlot ℓ n) x.2.1 ∧
            WireSaltCtBound (sessQueryMaxSlot ℓ n) x.2.2) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ'' hp _ => by
            simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]
            exact ⟨hp.1.1.2.1, hp.1.1.2.2⟩)
          (fun _ _ _ => le_refl 0)
      have hKD := sessOK_wkTop1
        (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
        (P := fun p => SlotAdBound (sessQueryMaxSlot ℓ n) p.2.1 ∧
          WireSaltCtBound (sessQueryMaxSlot ℓ n) p.2.2)
        (Q := fun _ _ => True)
        (Γ := Γ₂)
        (slotLiftE_aeadKDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf
          (sessQueryMaxSlot ℓ n) le_rfl)
      exact (SessOK.bind (Qb := fun _ _ => True) hArg
        (hKD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hStRet : SessOK (t := saltSlotStAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2
        (slotLiftE hw0 C encT (.snd (.var .zero)))
        (fun _ s => SaltSlotOK (bound + 1) s) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ'' hp _ => by
          simp only [Expr.eval, env_get_zero]
          exact ⟨hp.2.1.symm ▸ hp.1.1.1.1, hp.2.2⟩)
        (fun _ _ _ => le_refl 0)
    have hRetPair := slotLiftE_pair hw0 C encT
      (by dsimp only [qFree]; rw [hqDec]; simp) hDec hStRet
    have hPair : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2
        (slotLiftC hw0 C encT (.ret (.pair decComp (.snd (.var .zero)))))
        (fun _ y => SaltSlotOK (bound + 1) y.2)
        (340 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 26) :=
      hRetPair.conseq (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
    have hDecEq : slotCompileE C ℓ encT idOf (Γ := Γ_dec)
        (decKE C clampedProtoSignalCodec ℓ encT idOf 1
          (.fst (.var .zero))
          (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero)))))) = decComp := rfl
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    exact (SessOK.bind (Qa := fun _ _ => True)
      (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
      hSalt (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind
          (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
          hKey (sessOK_of_cm_eq hw0 C encT (by rw [hDecEq]) hPair)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  cases nf
  · -- `nf = false`: `orE (bool b) (eqChalSomeE ...)`
    have hscDecF : slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false b qR (Γ := Γ)) =
      .ite eqSaltTerm (.ret (.pair .none (.var .zero)))
        (.ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
                (.snd (.var (.succ (.succ .zero)))))))
          (.ret (.pair .none (.var .zero)))
          (.bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
            (.bind (slotCompileC C ℓ encT idOf
                (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
                  (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
                    (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)))
              (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
                  (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var .zero))
                    (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.var .zero))))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT
      ((congrArg (slotLiftC hw0 C encT) hscDecF).trans
        (slotLiftC_ite_qFree hw0 C encT _ _ _ hqSalt)) ?_
    have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))) = false := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]
      rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
    have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))))
        (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
      have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) =
        .ite (.bool b) (.bool true)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) := rfl
      refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
      exact (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT
        (a := .bool b) rfl
        (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
        (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hElse := slotLiftC_ite_sessOK hw0 C encT hqRej hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (b := eqSaltTerm) hSaltCond
      (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · -- `nf = true`: `orE (orE (bool b) !(isSlotChalSaltE ...)) (eqChalSomeE ...)`
    have hscDecT : slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true b qR (Γ := Γ)) =
      .ite eqSaltTerm (.ret (.pair .none (.var .zero)))
        (.ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1
              (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
                (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var .zero))
                  (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var (.succ (.succ .zero))))))))
              (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
                (.snd (.var (.succ (.succ .zero)))))))
          (.ret (.pair .none (.var .zero)))
          (.bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
            (.bind (slotCompileC C ℓ encT idOf
                (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
                  (Γ := .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ)
                    (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)))
              (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
                  (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var .zero))
                    (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.var .zero))))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT
      ((congrArg (slotLiftC hw0 C encT) hscDecT).trans
        (slotLiftC_ite_qFree hw0 C encT _ _ _ hqSalt)) ?_
    have hqLeft : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero))
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var (.succ (.succ .zero))))))))) = true := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not, qFree]
      rw [qFree_compile_isSlotChalSaltE C encT idOf (Γ := Γ_sw) _ _ rfl
        (qFree_compile_saltOfE C encT idOf _ rfl)]
      rfl
    have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))) = false := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]
      rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
    have hLeftOk : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) ρ ∧
        exprWork (slotE ℓ Pt C encT w).opX
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) ρ ≤ 2 ^ 16 := fun ρ _ _ => by
      have his := compile_isSlotChalSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw)
        (.fst (.var .zero))
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero)))))
        ρ trivial rfl (fun _ => ⟨⟨trivial, trivial⟩, rfl⟩)
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not]
      refine ⟨⟨trivial, by cases b <;> [exact his.1; exact trivial]⟩, ?_⟩
      change (0 + max 0 _) ≤ 2 ^ 16
      dsimp only [exprWork]
      have h2 := his.2; omega
    have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))))
        (fun _ _ => True) (2 ^ 16 + (400 * ℓ + 2 ^ 26)) := by
      have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) =
        .ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) (.bool true)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) := rfl
      refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
      exact slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT hqLeft
        (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _) hLeftOk hEqChal
    have hElse := slotLiftC_ite_sessOK hw0 C encT hqRej hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (b := eqSaltTerm) hSaltCond
      (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtLe hPtEq hℓ hW in
/-- `otImplEncC` under `OstSlotOK st` (`b = false`, killing the ideal branch via `sessOK_vac`). -/
theorem slotLiftC_otImplEncC_ok {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt wireSaltCtT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (ostAT ℓ Pt :: .prod slotAdT PlainT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        OstSlotOK (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ y =>
        OstSlotOK y.2 ∧ (∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct))
      (40000 * ℓ + 2 ^ 29) := by
  let Γ_sw := ostTy (Pt := Pt) ℓ ::
    .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ
  let Γ₀ := ostAT ℓ Pt :: .prod slotAdT PlainT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop :=
    fun ρ => OstSlotOK (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1
  let ctExpr : Expr (atomicFsOps ℓ Pt C encT) Γ₀ wireSaltCtT :=
    .letE (.pair (.fst (.var .zero))
      (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
      (Expr.wkTop1 (aeadREncExpr ℓ Pt C encT idOf))
  let idealBr : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ₀
      (.prod (.opt wireSaltCtT) (ostAT ℓ Pt)) :=
    .bind (slotCompileC C ℓ encT idOf
        (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ_sw)
          (.fst (.var (.succ .zero)))))
      (.ret (.pair (.some (.var .zero))
        (.pair (.fst (.var (.succ .zero)))
          (.pair (.fst (.snd (.var (.succ .zero))))
            (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
  have hscOtEnc : slotCompileC C ℓ encT idOf
      (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) =
    .ite (.caseOpt (.snd (.snd (.var .zero))) (.bool false) (.bool true))
      (.ret (.pair .none (.var .zero)))
      (.ite (.fst (.snd (.var .zero))) idealBr
        (.ret (.pair (.some ctExpr)
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.var .zero)))
            (.some (.pair (.fst (.var (.succ .zero))) ctExpr))))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscOtEnc).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hNoneBranch : SessOK (t := .prod (.opt wireSaltCtT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env Γ₀ =>
        P0 ρ ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.snd (.snd (.var .zero))) (.bool false) (.bool true)).eval ρ = true)
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => OstSlotOK y.2 ∧ ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by
        simp only [Expr.eval, env_get_zero]
        exact ⟨hp.1.1, fun _ h => by cases h⟩)
      (fun _ _ _ => le_refl 0)
  have hqCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) ctExpr = false := by
    dsimp only [ctExpr, qFree]; rw [qFree_renameM, qFree_aeadREncExpr]; simp
  let PF : Env Γ₀ → Prop := fun ρ =>
    (P0 ρ ∧ (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
      (.snd (.snd (.var .zero))) (.bool false) (.bool true)).eval ρ = false) ∧
    (Expr.fst (O := atomicFsOps ℓ Pt C encT) (.snd (.var .zero))).eval ρ = false
  have hCt : SessOK (t := wireSaltCtT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PF (slotLiftE hw0 C encT ctExpr)
      (fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct) (20000 * ℓ + 2 ^ 28) := by
    dsimp only [ctExpr]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqCt, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK (t := .prod BV256 (.prod slotAdT PlainT))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PF
        (slotLiftE hw0 C encT (.pair (.fst (.var .zero))
          (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
        (fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.2)
        (fun _ _ _ => le_refl 0)
    have hEnc := sessOK_wkTop1
      (a := .prod BV256 (.prod slotAdT PlainT))
      (P := fun x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
      (Q := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (Γ := Γ₀)
      (slotLiftE_aeadREncExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf)
    exact (SessOK.bind (Qb := fun _ ct => WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      hArg (hEnc.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy => hy) (by omega)
  have hFalse : SessOK (t := .prod (.opt wireSaltCtT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PF
      (slotLiftC hw0 C encT (.ret (.pair (.some ctExpr)
        (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.var .zero)))
          (.some (.pair (.fst (.var (.succ .zero))) ctExpr)))))))
      (fun _ y => OstSlotOK y.2 ∧ ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (40000 * ℓ + 2 ^ 29) := by
    rw [slotLiftC_ret_eq]
    have hLeft := slotLiftE_some hw0 C encT (by dsimp only [qFree]; exact hqCt) hCt
    have hAdVar : SessOK (t := slotAdT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PF
        (slotLiftE hw0 C encT (.fst (.var (.succ .zero))))
        (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.2)
        (fun _ _ _ => le_refl 0)
    have hPairAC := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqCt]; simp) hAdVar hCt
    have hSomeAC := slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqCt]; simp) hPairAC
    have hBool : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PF
        (slotLiftE hw0 C encT (.fst (.snd (.var .zero))))
        (fun _ b => b = false) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_zero]
          exact hp.1.1.1.1)
        (fun _ _ _ => le_refl 0)
    have hBC := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqCt]; simp) hBool hSomeAC
    have hKeyVar : SessOK (t := BV256) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PF
        (slotLiftE hw0 C encT (.fst (.var .zero))) (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hRight := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqCt]; simp) hKeyVar hBC
    exact (slotLiftE_pair hw0 C encT
      (by dsimp only [qFree]; rw [hqCt]; simp) hLeft hRight).conseq
      (fun _ h => h)
      (fun _ (y : (Ty.prod (.opt wireSaltCtT) (ostAT ℓ Pt)).denote) _ hy => by
        refine ⟨⟨hy.2.2.1, ?_⟩, hy.1⟩
        cases hch : y.2.2.2 with
        | none => trivial
        | some p =>
          have hp := hy.2.2.2 p hch
          exact chalBound_some_of_enc hp.1 hp.2)
      (by omega)
  have hElse : SessOK (t := .prod (.opt wireSaltCtT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env Γ₀ =>
        P0 ρ ∧
        (Expr.caseOpt (O := atomicFsOps ℓ Pt C encT)
          (.snd (.snd (.var .zero))) (.bool false) (.bool true)).eval ρ = false)
      (slotLiftC hw0 C encT (.ite (.fst (.snd (.var .zero))) idealBr
        (.ret (.pair (.some ctExpr)
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.var .zero)))
            (.some (.pair (.fst (.var (.succ .zero))) ctExpr))))))))
      (fun _ y => OstSlotOK y.2 ∧ ∀ ct, y.1 = some ct → WireSaltCtBound (24 * ℓ + 2 ^ 16) ct)
      (0 + max 0 (40000 * ℓ + 2 ^ 29)) :=
    sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
      (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
        (W := slotSiteD ℓ Pt C encT w hw0 n)
        (b := .fst (.snd (.var .zero))) (Bb := 0)
        (fun _ _ _ => ⟨by simp only [exprFitsW], le_refl 0⟩)
        (sessOK_vac _ _ 0 fun ρ hp => by
          have h1 : (envHd ρ).2.1 = false := hp.1.1.1.1
          have h2 : (Expr.fst (O := atomicFsOps ℓ Pt C encT) (.snd (.var .zero))).eval ρ = true := hp.2
          simp only [Expr.eval, env_get_zero] at h2
          exact Bool.noConfusion (h1.symm.trans h2))
        hFalse)
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (b := .caseOpt (.snd (.snd (.var .zero))) (.bool false) (.bool true)) (Bb := 0)
    (fun ρ _ _ => by
      simp only [exprFitsW, exprWork, Expr.eval, env_get_zero]
      cases (envHd ρ).2.2 <;> exact ⟨⟨trivial, trivial⟩, le_refl 0⟩)
    hNoneBranch hElse).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hPtLe hPtEq hℓ hW in
/-- `otImplDecC` under `OstSlotOK st`. -/
theorem slotLiftC_otImplDecC_ok {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt PlainT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        OstSlotOK (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ y => OstSlotOK y.2)
      (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + 2 ^ 28) := by
  let Γ_sw := ostTy (Pt := Pt) ℓ ::
    .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ
  let Γ₀ := ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    OstSlotOK (envHd ρ) ∧
    SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
    WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2
  have hEqChal : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
          (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
          (.snd (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw)
      _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by
        simp only [slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
        exact hp.1.2⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar,
          Expr.eval, env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, hp.2.1, trivial, rfl, hp.2.2⟩)
  have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero))))))) = false := by
    dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_fst, slotCompileE_snd,
      slotCompileE_var, mapPureVar, qFree]
    rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
  have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero))))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
    have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))) =
      .ite (.fst (.snd (.var .zero))) (.bool true)
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
    exact (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT
      (a := .fst (.snd (.var .zero))) rfl
      (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hThen : SessOK (t := .prod (.opt PlainT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => OstSlotOK y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ (hp : P0 ρ) _ => by simp only [Expr.eval, env_get_zero]; exact hp.1)
      (fun _ _ _ => le_refl 0)
  let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.prod BV256 (.prod slotAdT wireSaltCtT)) :=
    .pair (.fst (.var .zero)) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))
  let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadRDecExpr ℓ Pt C encT idOf))
  have hqDec : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decComp = false := by
    dsimp only [decComp, qFree]; rw [qFree_renameM, qFree_aeadRDecExpr]; simp
  have hDec : SessOK (t := .opt PlainT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT decComp)
      (fun _ _ => True) (340 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27) := by
    dsimp only [decComp]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK (t := .prod BV256 (.prod slotAdT wireSaltCtT))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT decArgE)
        (fun _ x => SlotAdBound (sessQueryMaxSlot ℓ n) x.2.1 ∧
          WireSaltCtBound (sessQueryMaxSlot ℓ n) x.2.2) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ hp _ => by simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]; exact hp.2)
        (fun _ _ _ => le_refl 0)
    have hRD := sessOK_wkTop1
      (a := .prod BV256 (.prod slotAdT wireSaltCtT))
      (P := fun p => SlotAdBound (sessQueryMaxSlot ℓ n) p.2.1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) p.2.2)
      (Q := fun _ _ => True)
      (Γ := Γ₀)
      (slotLiftE_aeadRDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf
        (sessQueryMaxSlot ℓ n) le_rfl)
    exact (SessOK.bind (Qb := fun _ _ => True) hArg
      (hRD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hSt : SessOK (t := ostAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT (.var .zero))
      (fun _ s => OstSlotOK s) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun ρ (hp : P0 ρ) _ => by simp only [Expr.eval, env_get_zero]; exact hp.1)
      (fun _ _ _ => le_refl 0)
  have hElse : SessOK (t := .prod (.opt PlainT) (ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair decComp (.var .zero))))
      (fun _ y => OstSlotOK y.2) (340 * sessQueryMaxSlot ℓ n + 2000 * ℓ + 2 ^ 27) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqDec]; simp) hDec hSt).conseq
      (fun _ h => h) (fun _ _ _ hy => hy.2) (by omega)
  have hscOtDec : slotCompileC C ℓ encT idOf
      (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) =
    .ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))))
      (.ret (.pair .none (.var .zero)))
      (.ret (.pair decComp (.var .zero))) := rfl
  refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftC hw0 C encT) hscOtDec) ?_
  exact (slotLiftC_ite_sessOK hw0 C encT hqRej hRej hThen hElse).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hℓ in
/-- Generic `slotRedEncC` `SessOK` combinator shared by `slotSaltRed` and `slotWireRed`. -/
theorem slotLiftC_slotRedEncC_ok
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    {BL BR : ℕ} {Γ : List (Ty (saltWireSig Pt ℓ))}
    (hEncL : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvL1 y.2 ∧
        ((BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)) BL)
    (hEncR : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvR1 y.2 ∧
        ((BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)) BR) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ))))
      (fun _ y =>
        (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧
        ∃ o, y.1 = .inl o ∧ (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      (max (10000 * ℓ + 2 ^ 30) (max BR BL)) := by
  let tOut : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let Γ_e := .prod slotAdT PlainT ::
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Qe : Env Γ_e → tOut.denote → Prop := fun _ y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧
      ∃ o, y.1 = .inl o ∧ (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc
  have hscEnc : slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ)) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero))))))))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscEnc).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hk1Fit : Fits w (k + 1) := fits_of_lt_2p64 hWin.1 (by omega)
  have hkFit : Fits w k := fits_of_lt_2p64 hWin.1 (by omega)
  have h1Fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  let PExt : Env Γ_e → Prop := fun ρ =>
    ((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
      SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
      (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
    (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = true
  have hExt : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PExt
      (slotLiftC hw0 C encT (.bind
        (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
      Qe (10000 * ℓ + 2 ^ 30) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hq := slotLiftC_querySlotEncC_ok (n := n) (P := PExt) hWin hw0 hℓ C encT
      (x := .var .zero) rfl (fun ρ hp _ =>
        ⟨trivial, rfl, by simp only [Expr.eval, env_get_zero]; exact hp.1.2.2.2⟩)
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.opt wireSaltCtT :: Γ_e) =>
          PExt (envTl ρ') ∧
          (BitCodec.encode ((envHd ρ').map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun ρ' y => Qe (envTl ρ') y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp _ => by
          simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
          exact ⟨fun i => hML _ (hp.1.1.1 i), fun i => hMR _ (hp.1.1.2.1 i),
            envHd ρ', rfl, hp.2⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qe) hq hret).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRight : Env Γ_e → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = true
  have hRight : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PRight
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inl (.fst (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
      Qe BR := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PRight
        (slotLiftC hw0 C encT (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvR0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.2.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidR := hEncR.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_e) =>
        PRight (envTl ρ') ∧ InvR0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_e) =>
          (PRight (envTl (envTl ρ'')) ∧ InvR0 (envHd (envTl ρ''))) ∧
          (InvR1 (envHd ρ'').2 ∧
            (BitCodec.encode ((envHd ρ'').1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc))
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
        (fun ρ'' y => Qe (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => hML _ (hp.1.1.1.1.1 i), fun i => ?_, (envHd ρ'').1, rfl, hp.2.2⟩
          change InvR1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).2 i)
          split_ifs
          · exact hp.2.1
          · exact hMR _ (hp.1.1.1.1.2.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qe) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qe (envTl ρ') y) hMidR hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PLeft : Env Γ_e → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = false
  have hLeft : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PLeft
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inl (.fst (.var .zero)))
            (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      Qe BL := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PLeft
        (slotLiftC hw0 C encT (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvL0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidL := hEncL.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_e) =>
        PLeft (envTl ρ') ∧ InvL0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_e) =>
          (PLeft (envTl (envTl ρ'')) ∧ InvL0 (envHd (envTl ρ''))) ∧
          (InvL1 (envHd ρ'').2 ∧
            (BitCodec.encode ((envHd ρ'').1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc))
        (slotLiftC hw0 C encT (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (fun ρ'' y => Qe (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qe, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => ?_, fun i => hMR _ (hp.1.1.1.1.2.1 i), (envHd ρ'').1, rfl, hp.2.2⟩
          change InvL1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).1 i)
          split_ifs
          · exact hp.2.1
          · exact hML _ (hp.1.1.1.1.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qe) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qe (envTl ρ') y) hMidL hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hInner := sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
    (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n)
      (b := .and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
        (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
      (Bb := 0)
      (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨⟨trivial, h1Fit⟩, ⟨hkFit, trivial⟩⟩,
        le_refl 0⟩) hRight hLeft)
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (b := .eqN (.fst (.fst (.var .zero))) (.nat (k + 1))) (Bb := 0)
    (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨trivial, hk1Fit⟩, le_refl 0⟩)
    hExt hInner).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

include hWin hℓ in
/-- Generic `slotRedDecC` `SessOK` combinator shared by `slotSaltRed` and `slotWireRed`. -/
theorem slotLiftC_slotRedDecC_ok
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) slTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) srTy))
    {BL BR : ℕ} {Γ : List (Ty (saltWireSig Pt ℓ))}
    (hDecL : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvL0 (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvL1 y.2) BL)
    (hDecR : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvR0 (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvR1 y.2) BR) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          sessQueryMaxSlot ℓ n)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ))))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ ∃ o, y.1 = .inr o)
      (max (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BR BL)) := by
  let tOut : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let Γ_d := .prod slotAdT wireSaltCtT ::
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Qd : Env Γ_d → tOut.denote → Prop := fun _ y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ ∃ o, y.1 = .inr o
  have hscDec : slotCompileC C ℓ encT idOf
      (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ)) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero))))))))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscDec).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hk1Fit : Fits w (k + 1) := fits_of_lt_2p64 hWin.1 (by omega)
  have hkFit : Fits w k := fits_of_lt_2p64 hWin.1 (by omega)
  have h1Fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  let PExt : Env Γ_d → Prop := fun ρ =>
    ((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
      SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2 ∧
      (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
        sessQueryMaxSlot ℓ n) ∧
    (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = true
  have hExt : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PExt
      (slotLiftC hw0 C encT (.bind
        (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero)))))))
      Qd (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hq := slotLiftC_querySlotDecC_ok (n := n) (P := PExt) hWin hw0 hℓ C encT
      (x := .var .zero) rfl (fun ρ hp _ =>
        ⟨trivial, rfl, by simp only [Expr.eval, env_get_zero]; exact hp.1.2.2.2.2⟩)
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.opt PlainT :: Γ_d) => PExt (envTl ρ') ∧ True)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun ρ' y => Qd (envTl ρ') y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          exact ⟨fun i => hML _ (hp.1.1.1 i), fun i => hMR _ (hp.1.1.2.1 i), envHd ρ', rfl⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qa := fun _ _ => True) (Qb := Qd) hq hret).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRight : Env Γ_d → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          sessQueryMaxSlot ℓ n) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = true
  have hRight : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PRight
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
      Qd BR := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PRight
        (slotLiftC hw0 C encT (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvR0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.2.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidR := hDecR.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_d) =>
        PRight (envTl ρ') ∧ InvR0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_d) =>
          (PRight (envTl (envTl ρ'')) ∧ InvR0 (envHd (envTl ρ''))) ∧ InvR1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => hML _ (hp.1.1.1.1.1 i), fun i => ?_, (envHd ρ'').1, rfl⟩
          change InvR1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).2 i)
          split_ifs
          · exact hp.2
          · exact hMR _ (hp.1.1.1.1.2.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMidR hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PLeft : Env Γ_d → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          sessQueryMaxSlot ℓ n) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = false
  have hLeft : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PLeft
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero)))
            (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      Qd BL := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PLeft
        (slotLiftC hw0 C encT (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvL0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by
          simp only [Expr.eval, env_get_succ, env_get_zero]
          exact hp.1.1.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidL := hDecL.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_d) =>
        PLeft (envTl ρ') ∧ InvL0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_d) =>
          (PLeft (envTl (envTl ρ'')) ∧ InvL0 (envHd (envTl ρ''))) ∧ InvL1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero)))
          (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => ?_, fun i => hMR _ (hp.1.1.1.1.2.1 i), (envHd ρ'').1, rfl⟩
          change InvL1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).1 i)
          split_ifs
          · exact hp.2
          · exact hML _ (hp.1.1.1.1.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMidL hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hInner := sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
    (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n)
      (b := .and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
        (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
      (Bb := 0)
      (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨⟨trivial, h1Fit⟩, ⟨hkFit, trivial⟩⟩,
        le_refl 0⟩) hRight hLeft)
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (b := .eqN (.fst (.fst (.var .zero))) (.nat (k + 1))) (Bb := 0)
    (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨trivial, hk1Fit⟩, le_refl 0⟩)
    hExt hInner).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

omit [DecidableEq Pt] in
/-- Non-`abbrev` (`ReducibilityHints.regular`) alias of `slotLiftC` so the C++ kernel's
`is_def_eq` checks head congruence (`is_def_eq_app`) before unfolding `slotLiftC`. -/
@[expose] def slotLiftCOpq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t :=
  slotLiftC hw0 C encT cm

omit [DecidableEq Pt] in
theorem sessOK_of_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    (heq : c₁ = c₂)
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P c₂ Q B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P c₁ Q B :=
  heq ▸ h

omit [DecidableEq Pt] in
theorem sessOK_to_opq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT cm) Q B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftCOpq hw0 C encT cm) Q B :=
  h

omit [DecidableEq Pt] in
theorem sessOK_of_opq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (h : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftCOpq hw0 C encT cm) Q B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P (slotLiftC hw0 C encT cm) Q B :=
  h

private theorem slotLiftC_slotRedHandleC_unfold
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) srTy)) :
    slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) := by
  dsimp only [slotLiftCOpq]
  have hscH : slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR) =
    .caseSum (.var (.succ .zero))
      (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))
      (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))) := rfl
  exact (congrArg (slotLiftC hw0 C encT) hscH).trans (slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl)

attribute [local irreducible] slotLiftCOpq slotCompileC slotCompileE

include hWin hℓ in
/-- End-to-end generic `slotRedHandleC` `SessOK` theorem (reused by both `slotSaltRed` & `slotWireRed`). -/
theorem slotLiftC_slotRedHandleC_ok
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (.base .plain) :: Γ)
      (.prod (.opt (CryptoGames.AEAD.Costed.lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (CryptoGames.AEAD.Costed.slotAdTy Pt ℓ) (CryptoGames.AEAD.Costed.lctTy Pt ℓ) :: Γ)
      (.prod (.opt (.base .plain)) srTy))
    {BeL BeR BdL BdR : ℕ}
    (hEncL : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BeL)
    (hEncR : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2 ∧
        (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc) BeR)
    (hDecL : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2) BdL)
    (hDecR : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧
        SlotAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2) BdR)
    (t : (SlotG Pt ℓ).Domain) (hqf : slotQueryFit ℓ n t)
    (s : (Ty.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))).denote)
    (hsL : ∀ i, InvL0 (s.1 i)) (hsR : ∀ i, InvR0 (s.2 i)) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
           (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ SlotRespOK ℓ t y.1)
      (max (max (10000 * ℓ + 2 ^ 30) (max BeR BeL))
        (max (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BdR BdL))) := by
  refine sessOK_of_cm_eq hw0 C encT
    (slotLiftC_slotRedHandleC_unfold hw0 C encT idOf k encL decL encR decR) ?_
  let tOutH : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let Γ_tail : List (Ty (atomicSig ℓ Pt)) :=
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let QH : tOutH.denote → Prop := fun y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ SlotRespOK ℓ t y.1
  have hEnc := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedEncC_ok hWin hw0 hℓ C encT idOf k hk
    InvL0 InvL1 InvR0 InvR1 hML hMR encL encR
    (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])
    (sessOK_of_opq hw0 C encT hEncL) (sessOK_of_opq hw0 C encT hEncR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod PlainT :: Γ_tail) =>
      (ρ' = .cons (envHd ρ') (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) → True) ∧
      (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
      (∃ t0, t = .inl t0 ∧ envHd ρ' = (slotAdV t0.1, t0.2)))
    (Q' := fun _ y => QH y)
    (fun ρ' hp => by
      rcases hp with ⟨_, hρ, t0, ht, hhd⟩
      subst ht
      have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hqf0 : slotQueryFit ℓ n (.inl t0) := hqf
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i, ?_, ?_⟩
      · rw [hhd]; exact slotQueryFit_enc_bound t0.1 t0.2 hqf0
      · rw [hhd]
        change (BitCodec.encode (slotAdOfV (slotAdV t0.1), t0.2)).length ≤ sessSendMaxSlot ℓ
        rw [slotAdOfV_slotAdV]
        have hp0 : (t0.1, t0.2) = t0 := rfl
        rw [hp0]
        have hlen := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_sum_inl_len
          (α := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
          (β := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) t0
        dsimp only [slotQueryFit] at hqf0; omega)
    (fun _ y hP hy => by
      rcases hP with ⟨_, _, t0, ht, _⟩
      subst ht
      rcases hy with ⟨hL, hR, o, ho, hlen⟩
      dsimp only [QH]
      rw [ho]
      exact ⟨hL, hR, hlen⟩)
    le_rfl
  have hDec := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedDecC_ok hWin hw0 hℓ C encT idOf k hk
    InvL0 InvL1 InvR0 InvR1 hML hMR decL decR
    (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])
    (sessOK_of_opq hw0 C encT hDecL) (sessOK_of_opq hw0 C encT hDecR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod wireSaltCtT :: Γ_tail) =>
      (ρ' = .cons (envHd ρ') (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) → True) ∧
      (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
      (∃ t0, t = .inr t0 ∧ envHd ρ' = (slotAdV t0.1, wireSaltCtV t0.2)))
    (Q' := fun _ y => QH y)
    (fun ρ' hp => by
      rcases hp with ⟨_, hρ, t0, ht, hhd⟩
      subst ht
      have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hqf0 : slotQueryFit ℓ n (.inr t0) := hqf
      have hbd := slotQueryFit_dec_bound t0.1 t0.2 hqf0
      have hsum := slotQueryFit_dec_sum_bound t0.1 t0.2 hqf0
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i,
        by rw [hhd]; exact hbd.1, by rw [hhd]; exact hbd.2, ?_⟩
      rw [hhd]
      change (BitCodec.encode (slotAdOfV (slotAdV t0.1),
        wireSaltCtOfV (wireSaltCtV t0.2))).length ≤ sessQueryMaxSlot ℓ n
      rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
      have hp0 : (t0.1, t0.2) = t0 := rfl
      rw [hp0, Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_prod_len t0]
      exact hsum)
    (fun _ y hP hy => by
      rcases hP with ⟨_, _, t0, ht, _⟩
      subst ht
      rcases hy with ⟨hL, hR, o, ho⟩
      dsimp only [QH]
      rw [ho]
      exact ⟨hL, hR, trivial⟩)
    le_rfl
  have hEnc' : SessOK (t := tOutH) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT.prod PlainT :: Γ_tail) =>
        (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
        (∃ t0, t = .inl t0 ∧ envHd ρ' = (slotAdV t0.1, t0.2)))
      _ (fun _ y => QH y) _ :=
    hEnc.conseq (fun _ h => ⟨fun _ => trivial, h.1, h.2⟩) (fun _ _ _ hy => hy) le_rfl
  have hDec' : SessOK (t := tOutH) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (slotAdT.prod wireSaltCtT :: Γ_tail) =>
        (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
        (∃ t0, t = .inr t0 ∧ envHd ρ' = (slotAdV t0.1, wireSaltCtV t0.2)))
      _ (fun _ y => QH y) _ :=
    hDec.conseq (fun _ h => ⟨fun _ => trivial, h.1, h.2⟩) (fun _ _ _ hy => hy) le_rfl
  have he : ∀ ρ : Env Γ_tail,
      ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil) →
      EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ≤ 0 ∧
      (∀ x : (slotAdT.prod PlainT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inl x →
        ∃ t0, t = .inl t0 ∧ x = (slotAdV t0.1, t0.2)) ∧
      (∀ y : (slotAdT.prod wireSaltCtT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inr y →
        ∃ t0, t = .inr t0 ∧ y = (slotAdV t0.1, wireSaltCtV t0.2)) := by
    intro ρ hρ _
    refine ⟨trivial, le_refl 0, ?_, ?_⟩
    · intro x hx
      subst hρ
      cases t with
      | inl t0 => exact ⟨t0, rfl, Sum.inl.inj hx.symm⟩
      | inr t0 =>
        have hx' : (Sum.inr (slotAdV t0.1, wireSaltCtV t0.2) :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) = .inl x := hx
        cases hx'
    · intro y hy
      subst hρ
      cases t with
      | inl t0 =>
        have hy' : (Sum.inl (slotAdV t0.1, t0.2) :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) = .inr y := hy
        cases hy'
      | inr t0 => exact ⟨t0, rfl, Sum.inr.inj hy.symm⟩
  refine (sessOK_caseSum_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (Γ := Γ_tail)
    (e := .var (.succ .zero)) (Be := 0)
    (Qa := fun _ x => ∃ t0, t = .inl t0 ∧ x = (slotAdV t0.1, t0.2))
    (Qb := fun _ y => ∃ t0, t = .inr t0 ∧ y = (slotAdV t0.1, wireSaltCtV t0.2))
    (Q := fun _ y => QH y)
    he hEnc' hDec').conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem slotSaltRed_handle_budget_le (ℓ n qR : ℕ) :
    max (max (10000 * ℓ + 2 ^ 30)
        (max (qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) (40000 * ℓ + 2 ^ 29)))
      (max (97 * sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20)
        (max (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28)
          (340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + 2 ^ 28))) ≤
      340 * sessQueryMaxSlot ℓ n + 40000 * ℓ + qR * 2 ^ 16 + 2 ^ 30 := by
  omega

include hWin hPtLe hPtEq hℓ hW in
/-- Instantiated `SessOK` step bound for `slotSaltRedProg.handle` (**SESS-FS-2**). -/
theorem slotSaltRed_handle_sessOK (k qR stepLeft : ℕ)
    (hk : k + 1 < 2 ^ 32) (hqR : qR < 2 ^ 32) (hstep : stepLeft < qR)
    (t : (SlotG Pt ℓ).Domain) (hqf : slotQueryFit ℓ n t)
    (s : (Ty.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote)
    (hs : SlotSaltReach qR (stepLeft + 1) s) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)),
          (slotOtccaCodec ℓ Pt).Q] =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ)))))
      (fun _ y => SlotSaltReach qR stepLeft y.2 ∧ SlotRespOK ℓ t y.1)
      (340 * sessQueryMaxSlot ℓ n + 40000 * ℓ + qR * 2 ^ 16 + 2 ^ 30) := by
  let b0 := qR - (stepLeft + 1)
  have hbEq : b0 + 1 = qR - stepLeft := by dsimp only [b0]; omega
  have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; omega
  have hEncL := (sessOK_to_opq hw0 C encT (slotLiftC_otImplEncC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (ostAT ℓ Pt)).denote) => OstSlotOK y.2 ∧
      (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h)
    (fun _ (y : (Ty.prod (.opt wireSaltCtT) (ostAT ℓ Pt)).denote) _ hy =>
      ⟨hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hEncR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf qR b0 hqR hb32
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) =>
      SaltSlotOK (qR - stepLeft) y.2 ∧
      (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h)
    (fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) _ hy =>
      ⟨hbEq ▸ hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hDecL := sessOK_to_opq hw0 C encT (slotLiftC_otImplDecC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))
  have hDecR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltDecC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf false false qR b0 hqR hb32
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (fun _ h => h) (fun _ _ _ hy => hbEq ▸ hy) le_rfl
  have hMain := slotLiftC_slotRedHandleC_ok (slTy := ostTy (Pt := Pt) ℓ)
    (srTy := saltSlotStTy (Pt := Pt) ℓ) hWin hw0 hℓ C encT idOf k hk
    OstSlotOK OstSlotOK (SaltSlotOK b0) (SaltSlotOK (qR - stepLeft))
    (fun _ h => h)
    (fun _ h => saltSlotOK_mono (Nat.sub_le_sub_left (Nat.le_succ stepLeft) qR) h)
    (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
    (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ))
    (BeL := 40000 * ℓ + 2 ^ 29)
    (BeR := qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29)
    (BdL := 340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + 2 ^ 28)
    (BdR := 340 * sessQueryMaxSlot ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28)
    hEncL hEncR hDecL hDecR t hqf s hs.1 hs.2
  exact hMain.conseq
    (fun _ h => h)
    (fun _ (y : (Ty.prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)))).denote) _ hy =>
      ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
    (slotSaltRed_handle_budget_le ℓ n qR)

theorem slotSaltRed_dynX_le_fsOtherXMax (ℓ n q : ℕ) (hℓ : ℓ < 10 ^ 6) :
    340 * sessQueryMaxSlot ℓ n + 40000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 30 ≤
      fsOtherXMax ℓ n q := by
  unfold sessQueryMaxSlot fsOtherXMax
  omega

end Subprograms

end Computational.Proofs.WordRAM.Session.FsSimSlotStep
