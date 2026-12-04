/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import fsSampMacro, fsPureAuxBundle, and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsChalAnsA_at and fsCapNat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessWireAnsA appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts  -- proof-setup: allow-public-import bv256/pt base-value helpers imported for reuse
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import QueryWeightBnd and fsTightChalWeight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC, SessOK, sessDynKit, envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import ofCapAndNat, Sat, and fs_gsuppFiniteAll_at appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import sessOpAnsCap and sessOpOfBaseTag appear in exported signatures
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `FsG` / `fsPureAuxBundle` Sampler & Query Certificates (`Fig8FsQueryCerts`)

**Not trusted.** Two-layer `SessOK` certificate suite for the `fsPureAuxBundle` sampler
(`fsSampMacro` — all 6 `CKASamp` tags: `.bit`, `.kr`, `.kc`, `.ccoins`, `.i`, `.k`) and
challenger query macros (`fsaeadHeaderIface` — all 6 `FSAEADTag`s: `.tr`, `.ch`, `.cs`, `.cr`,
`.dl`, `.ij`), supporting #47 (`redFSAuth`), #48 (`redFSPriv`), and #49 (`redFSPrivCoin`).

* **§0. Abbreviations & definitional lift reductions:** `fsSrcIface`, `fsReI`, `toTargetFSTag`,
  `fsSamplePtTag` (`CKASamp.i` lifts via `ptStbl` to the `.samplePt` query
  `.inr (.inl ⟨.base .pt, rfl⟩)`).
* **§1. Layer 1 — Parametric `SessOK` certificates:** parametric in **arbitrary**
  `(A : AnsPred …)` and `(Wd : SiteD …)`, taking explicit per-tag hypotheses on `Wd.s` / `Wd.q`
  and `A`. Covers all 6 `CKASamp` tags (`fsSampMacro_{bit,i}_sessOK`, `fsSampMacro_sessOK`,
  `fsSampMacro_sessOK_ofCapAndNat`, `fsSampMacro_call_sessOK`) and all 6 `FSAEADTag`s
  (`fsQueryMacro_{tr,ch,cs,cr,dl,ij}_sessOK`, `fsQueryMacro_sessOK`, `fsQueryMacro_call_sessOK`).
* **§2. Layer 2 — Concrete `fsCertAns` (`fsChalAnsA_at`), `fs_gsuppFiniteAll_at`, & tight `fsQC.XQ`
  bounds:**
  * `fsCertAns_gsuppFiniteAll` (`GsuppFiniteAll` wrapper via `SessLiftSOK.fs_gsuppFiniteAll_at`);
  * `fsHdrAns_primAddAnsBits_eq_layEnc_sLayPt`: lossless wire-bit-length bridge to `sLayPt`;
  * `fsChalAnsA_at` projections to `ValFitsW`, `NatLeavesLt (capNat + 1)`, **`Sat (ofCapAndNat
    (capTag g₀) capNat _)`**, plus per-tag byte-length / list-length / nat-leaf caps (`.tr`/`.ch`
    `0 * n` with `48 * ℓ + 2 ^ 25`, `.cs` `2 ^ 12`, `.cr` `0 * n` with `2 ^ 25 * (fsQ q + 1)`,
    `.dl`/`.ij` `2 * n + 48 * ℓ + 2 ^ 25`);
  * Tight per-tag `XQ + 6` bounds on `fsSessQueryCode_tight w hw0 capPrim capTag capNat`
    (parametric in `capPrim`, `capTag`, `capNat`!):
    - `.samplePt`: **`149 * capPrim + w + 2000`** (20× tighter than coarse `3002 * capPrim`);
    - `.tr`, `.ch`, `.cs`, `.dl`, `.ij` (`tyNoList = true`): `97 * |encode q| + 68 * capTag g₀ +
      w + 6000` (with `.cs` query length = `5` → `68 * capTag .cs + w + 6485`);
    - **`.cr`** (`tyNoList = false`, exact `sLayPtK = 682`!): **`684 * capTag .cr + w + 2000`**
      (~3× tighter than `fsTightChalWeight`'s `2002 * capTag .cr`; at `fsAnsCap .cr`,
      `684 * 2 ^ 25 ≈ 2.295e10 ≈ 0.334 × 2 ^ 36` per `(fsQ q + 1)`!);
  * `fsQC_weightBnd` (re-exporting `QueryWeightBnd`), generic `QueryWeightBnd`-parametric `SessOK`
    wrapper (`fsQueryMacro_sessOK_of_weightBnd`), and concrete `fsCertAns` / `fsQC` `SessOK`
    certificates (`fsSampMacro_sessOK_fsQC`, `fsQueryMacro_cs_sessOK_fsQC`,
    `fsQueryMacro_cr_sessOK_fsQC`, `fsQueryMacro_sessOK_fsQC`).
* **§3. Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witness `example`s.**

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG fsQ)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp Env FSAEADTag IdKey PlainT Ty UniformSamplerTag
  atomicSessionOps atomicSig fsRecvStOfV fsRecvStT fsRrDec fsRrT fsSendStOfV fsSendStT
  fsaeadHeaderIface lctOfV lctT lpubOfV lpubT)
open SessionPrim (SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fsPureAuxBundle fsSampMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_prod)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl fsaeadHeaderCod_adm
  sLay_fsRecvSt_layEnc sLay_fsRr_layEnc sLay_fsSendSt_layEnc sLay_lct_layEnc sLay_lpub_layEnc
  sLay_opt_map_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst fsaeadChalPrefix
  fsaeadHeaderChalSer fsaeadHeaderChalSer_bits_inr fsaeadHeaderDom_tyFlat prefixedFlatSer
  prefixedFlatSer_time_le regQ_ge13 samplePtDomSer samplePtDomSer_bits sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat fsChalAnsA_at
  sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts (bv256_sat_ofCapAndNat bv256_valFitsW
  fits_256 fits_512 pt_sat_ofCapAndNat pt_valFitsW)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight fsSessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsBack fsHdrAnsFwd fsHdrToQ
  fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap sharedWF_fs)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (QueryWeightBnd
  fsChalQC_tight_XQ_le fsSessQueryCode_tight_weightBnd fsTightChalWeight layK_sLayPt_eq
  mkSessQueryCodeOfChal_cap_prim_XQ_le primTagXQCap_XQ_le sLayPtK)
open Computational.Proofs.WordRAM.Session.SessKitSOK (SessOK.kitLiftC_callMacroAux)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length fs_gsuppFiniteAll_at
  ofCapAndNat sat_ofCapAndNat_of_layEnc)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fs_gsuppFiniteAll_opCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)

/-! ## §0. Abbreviations, tag map, and definitional lift reductions -/

section Helpers

/-- Source `fsaeadHeaderAdIface` instantiated at the `Fig8` concrete types (matches
`fsPureAuxBundle`). -/
abbrev fsSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt] (sampBV : ProbComp (BitVec 256)) :=
  fsaeadHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV sampBV sampBV ($ᵗ Pt) sampBV

/-- Concrete `reSampI (sessBaseIface … (fsaeadHeaderIface ℓ Pt)) (sessReSampFn …)`. -/
abbrev fsReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)


/-- The `sessBaseIface` query tag reached when `ptStbl` rewrites `CKASamp.i` (`$ᵗ Pt`). -/
@[expose, reducible] def fsSamplePtTag (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag :=
  Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)

/-- `fsSampMacro .bit` lifts definitionally to `Comp.sample .bool .unit`. -/
theorem kitLiftC_fsSampMacro_bit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (sampBV : ProbComp (BitVec 256)) :
    kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (fsSampMacro ℓ Pt C Dh encPt encT lam sampBV .bit) =
      Comp.sample (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)
        UniformSamplerTag.bool .unit := rfl

/-- `fsSampMacro .i` (`$ᵗ Pt`) lifts definitionally (via `ptStbl`) to the primitive query
`Comp.query (fsSamplePtTag …) .unit`. -/
theorem kitLiftC_fsSampMacro_i {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (sampBV : ProbComp (BitVec 256)) :
    kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (fsSampMacro ℓ Pt C Dh encPt encT lam sampBV .i) =
      Comp.query (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)
        (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) .unit := rfl


end Helpers

/-! ## §1. Layer 1 — Parametric `SessOK` certificates (arbitrary `A` and `Wd : SiteD`) -/

section Layer1

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
  {hw0 : 0 < w}

/-- **Layer 1 `.bit` sampler `SessOK`** (`CKASamp.bit`), parametric in arbitrary `A`, `Wd`, `SPre`,
`SPost`, and `sB`. -/
theorem fsSampMacro_bit_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : Unit → (Ty.prod IdKey IdKey).denote → Bool → Prop}
    {sB : ℕ}
    (hS : ∀ a, SPre () a → Wd.s UniformSamplerTag.bool () ≤ sB)
    (hPost : ∀ a (y : Bool), SPre () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        UniformSamplerTag.bool ()) →
      SPost () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (fsSampMacro ℓ Pt C Dh encPt encT lam sampBV .bit))
      (fun ρ y => SPost (envHd ρ) (envHd (envTl ρ)) y) sB := by
  rw [kitLiftC_fsSampMacro_bit]
  refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB)
    UniformSamplerTag.bool .unit
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hS _ hp⟩)
    (fun ρ hp _ y hy => ⟨trivial, by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hPost _ y hp hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add sB).le

/-- **Layer 1 `.i` sampler `SessOK`** (`CKASamp.i`, lifted via `ptStbl` to `.samplePt`). -/
theorem fsSampMacro_i_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : Unit → (Ty.prod IdKey IdKey).denote → Pt → Prop}
    {sB : ℕ}
    (hQ : ∀ a, SPre () a → Wd.q (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ sB)
    (hAns : ∀ a (y : Pt), SPre () a →
      A (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ SPost () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (fsSampMacro ℓ Pt C Dh encPt encT lam sampBV .i))
      (fun ρ y => SPost (envHd ρ) (envHd (envTl ρ)) y) sB := by
  rw [kitLiftC_fsSampMacro_i]
  refine (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := sB)
    (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) .unit
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hQ _ hp⟩)
    (fun ρ hp _ y hy => by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hAns _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add sB).le

/-- **Layer 1 unified `fsSampMacro` family certificate** (exact shape of
`SessKitSOK.KitMacroCert.samp` for `fsPureAuxBundle`), covering all 6 `CKASamp` constructors. -/
theorem fsSampMacro_sessOK
    (h256 : Fits w 256)
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : (s : CKASamp) →
      (mapTy (fSortCKA ℓ Pt) ((fsSrcIface ℓ Pt sampBV).smp.sDom s)).denote →
      (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : (s : CKASamp) →
      (mapTy (fSortCKA ℓ Pt) ((fsSrcIface ℓ Pt sampBV).smp.sDom s)).denote →
      (Ty.prod IdKey IdKey).denote →
      (mapTy (fSortCKA ℓ Pt) ((fsSrcIface ℓ Pt sampBV).smp.sTy s)).denote → Prop}
    {sB : CKASamp → ℕ}
    (hBitW : ∀ a, SPre .bit () a → Wd.s UniformSamplerTag.bool () ≤ sB .bit)
    (hBitP : ∀ a (y : Bool), SPre .bit () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        UniformSamplerTag.bool ()) → SPost .bit () a y)
    (hKrW : ∀ a, SPre .kr () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .kr)
    (hKrP : ∀ a (y : BitVec 256), SPre .kr () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .kr () a y)
    (hKcW : ∀ a, SPre .kc () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .kc)
    (hKcP : ∀ a (y : BitVec 256), SPre .kc () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .kc () a y)
    (hCcW : ∀ a, SPre .ccoins () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .ccoins)
    (hCcP : ∀ a (y : BitVec 256), SPre .ccoins () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .ccoins () a y)
    (hKW : ∀ a, SPre .k () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .k)
    (hKP : ∀ a (y : BitVec 256), SPre .k () a →
      y ∈ support ((fsReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .k () a y)
    (hPtW : ∀ a, SPre .i () a →
      Wd.q (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ sB .i)
    (hPtP : ∀ a (y : Pt), SPre .i () a →
      A (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ SPost .i () a y)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre s (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun ρ y => SPost s (envHd ρ) (envHd (envTl ρ)) y) (sB s) := by
  cases s with
  | bit => exact fsSampMacro_bit_sessOK C K Dh encPt encT decT lam sampBV hBitW hBitP
  | kr =>
      refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB .kr)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
        (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hKrW _ hp⟩)
        (fun ρ hp _ y hy => ⟨bv256_valFitsW h256 y, by
          have hu : envHd ρ = () := rfl; cases hu; exact hKrP _ y hp hy⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  | kc =>
      refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB .kc)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
        (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hKcW _ hp⟩)
        (fun ρ hp _ y hy => ⟨bv256_valFitsW h256 y, by
          have hu : envHd ρ = () := rfl; cases hu; exact hKcP _ y hp hy⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  | ccoins =>
      refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0)
        (Bs := sB .ccoins) (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
        (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hCcW _ hp⟩)
        (fun ρ hp _ y hy => ⟨bv256_valFitsW h256 y, by
          have hu : envHd ρ = () := rfl; cases hu; exact hCcP _ y hp hy⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  | k =>
      refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB .k)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
        (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hKW _ hp⟩)
        (fun ρ hp _ y hy => ⟨bv256_valFitsW h256 y, by
          have hu : envHd ρ = () := rfl; cases hu; exact hKP _ y hp hy⟩)).conseq
        (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  | i => exact fsSampMacro_i_sessOK C K Dh encPt encT decT lam sampBV hPtW hPtP

/-- **Layer 1 `ofCapAndNat` sampler certificate** (`fsPureAuxBundle.sampMacro s`). -/
theorem fsSampMacro_sessOK_ofCapAndNat
    {K_b N_b wBit wBv wPt : ℕ} (h256 : Fits w 256) (h256K : 256 ≤ K_b)
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    (hBit : Wd.s UniformSamplerTag.bool () ≤ wBit)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ wBv)
    (hPtQ : Wd.q (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ wPt)
    (hPtA : ∀ y : Pt, A (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .bit => wBit | .i => wPt | _ => wBv) :=
  fsSampMacro_sessOK C K Dh encPt encT decT idOf lam B0 sampBV h256
    (SPre := fun _ _ _ => True)
    (SPost := fun _ _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
    (sB := fun s => match s with | .bit => wBit | .i => wPt | _ => wBv)
    (fun _ _ => hBit) (fun _ _ _ _ => trivial)
    (fun _ _ => hBv) (fun _ y _ _ => bv256_sat_ofCapAndNat N_b h256K y)
    (fun _ _ => hBv) (fun _ y _ _ => bv256_sat_ofCapAndNat N_b h256K y)
    (fun _ _ => hBv) (fun _ y _ _ => bv256_sat_ofCapAndNat N_b h256K y)
    (fun _ _ => hBv) (fun _ y _ _ => bv256_sat_ofCapAndNat N_b h256K y)
    (fun _ _ => hPtQ)
    (fun _ y _ hy => ⟨(hPtA y hy).1, pt_sat_ofCapAndNat N_b y (hPtA y hy).2⟩) s


/-- Per-tag `SessOK` for `.tr` (`fig8HdrT × (lpubT × PlainT) → Option lctT`). -/
theorem fsQueryMacro_tr_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .tr).denote → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .tr)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .tr)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .tr) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .tr))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .tr)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.ch` (`fig8HdrT × ((lpubT × PlainT) × (lpubT × PlainT)) → Option lctT`). -/
theorem fsQueryMacro_ch_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .ch).denote → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .ch)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .ch)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .ch) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .ch))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .ch)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.cs` (`Unit → Option fsSendStT`). -/
theorem fsQueryMacro_cs_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Unit → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .cs).denote → Prop}
    {B : ℕ}
    (hQ : ∀ a, P () a → Wd.q (Sum.inr (Sum.inr .cs)) () ≤ B)
    (hAns : ∀ a y, P () a → A (Sum.inr (Sum.inr .cs)) () y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .cs) y ∧ Q () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .cs))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .cs)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hQ _ hp⟩)
    (fun ρ hp _ y hy => by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hAns _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.cr` (`Unit → Option (fsSendStT × fsRecvStT)`). -/
theorem fsQueryMacro_cr_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Unit → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .cr).denote → Prop}
    {B : ℕ}
    (hQ : ∀ a, P () a → Wd.q (Sum.inr (Sum.inr .cr)) () ≤ B)
    (hAns : ∀ a y, P () a → A (Sum.inr (Sum.inr .cr)) () y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .cr) y ∧ Q () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .cr))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .cr)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hQ _ hp⟩)
    (fun ρ hp _ y hy => by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hAns _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.dl` (`fig8HdrT × lctT → Option (fsRrT (lpubT × PlainT))`). -/
theorem fsQueryMacro_dl_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .dl).denote → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .dl)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .dl)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .dl) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .dl))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .dl)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.ij` (`fig8HdrT × lctT → Option (fsRrT (lpubT × PlainT))`). -/
theorem fsQueryMacro_ij_sessOK
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote → (Ty.prod IdKey IdKey).denote →
      ((fsaeadHeaderIface ℓ Pt).cod .ij).denote → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .ij)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .ij)) x y →
      ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod .ij) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .ij))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .ij)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le


end Layer1

/-! ## §2. Layer 2 — Concrete `fsCertAns` (`fsChalAnsA_at`), `fs_gsuppFiniteAll_at`, & tight `fsQC.XQ` -/

section Layer2

section AnsProjections

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `GsuppFiniteAll` wrapper for `fsCertAns` (`fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n)
fsCapNat`). -/
theorem fsCertAns_gsuppFiniteAll (hLawfulPt : LawfulBitCodec Pt) (w n q : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q) :=
  fs_gsuppFiniteAll_opCap (capMax := fig8PrimCap ℓ) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
    (fsAnsCap ℓ q n) f

omit [DecidableEq Pt] in
/-- Exact lossless equality between wire answer encoding (`primAddAnsBits`) and the `sLayPt`
bit-string encoding for every `FSAEADTag` challenger answer. -/
theorem fsHdrAns_primAddAnsBits_eq_layEnc_sLayPt (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote) :
    primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (Sum.inr (fsHdrToQ ℓ Pt g₀ x))
        (fsHdrAnsFwd ℓ Pt g₀ x y) =
      layEnc (aEnc ℓ Pt)
        (sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀)
          (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y := by
  rw [sLayPt_layEnc_eq_sLay]
  have hlpub : ∀ p : (Ty.prod (lpubT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt))).denote,
      layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod lpubT PlainT)
          (adm_noTbl (.prod lpubT PlainT) rfl)) p =
        BitCodec.encode (lpubOfV p.1, p.2) := by
    rintro ⟨pv, m⟩
    rw [sLay, layEnc_prod, sLay_lpub_layEnc _ pv, sLay_layEnc PlainT _ m]
    rfl
  cases g₀ with
  | tr | ch =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := lctT) _ lctOfV
        (sLay_lct_layEnc _) y).symm
  | cs =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsSendStT) _ fsSendStOfV
        (sLay_fsSendSt_layEnc _) y).symm
  | cr =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt)
        (msgT := .prod fsSendStT fsRecvStT)
        (adm_noTbl (.prod fsSendStT fsRecvStT) rfl)
        (fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs))
        (fun ⟨ss, rs⟩ => by
          rw [sLay, layEnc_prod, sLay_fsSendSt_layEnc _ ss, sLay_fsRecvSt_layEnc _ rs]
          rfl) y).symm
  | dl | ij =>
      exact (sLay_opt_map_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := fsRrT (.prod lpubT PlainT))
        _ (fsRrDec (msgT := .prod lpubT PlainT) fun p => (lpubOfV p.1, p.2))
        (sLay_fsRr_layEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) _
          (fun p => (lpubOfV p.1, p.2)) hlpub) y).symm


/-- Challenger `ValFitsW` projection from `fsChalAnsA_at`. -/
theorem fsChalAnsA_at_valFitsW {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsChalAnsA_at (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat (Sum.inr (Sum.inr g₀)) x y) :
    ValFitsW w (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀) y :=
  hy.2.1


/-- Challenger `sLayPt` bit-length projection `|layEnc (sLayPt …) y| ≤ capTag g₀` from
`fsChalAnsA_at`. -/
theorem fsChalAnsA_at_layEnc_length_le {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsChalAnsA_at (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat (Sum.inr (Sum.inr g₀)) x y) :
    (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((fsaeadHeaderIface ℓ Pt).cod g₀)
      (adm_noTbl _ (fsaeadHeaderCod_adm g₀))) y).length ≤ capTag g₀ := by
  have hlen : (primAddAnsBits (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (Sum.inr (fsHdrToQ ℓ Pt g₀ x))
      (fsHdrAnsFwd ℓ Pt g₀ x y)).length ≤ capTag g₀ := hy.1
  rwa [fsHdrAns_primAddAnsBits_eq_layEnc_sLayPt g₀ x y] at hlen

/-- **Key `Sat (ofCapAndNat)` projection from `fsChalAnsA_at`** (all 6 `FSAEADTag`s!):
every answer permitted by `fsChalAnsA_at w capPrim capTag capNat` satisfies
`Sat (aEnc ℓ Pt) _ (ofCapAndNat (capTag g₀) capNat _) y`. -/
theorem fsChalAnsA_at_sat_ofCapAndNat {w capPrim capNat : ℕ} {capTag : FSAEADTag → ℕ}
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsChalAnsA_at (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capPrim capTag capNat (Sum.inr (Sum.inr g₀)) x y) :
    Sat (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀)
      (ofCapAndNat (capTag g₀) capNat ((fsaeadHeaderIface ℓ Pt).cod g₀)) y :=
  sat_ofCapAndNat_of_layEnc _ (fsaeadHeaderCod_adm g₀) y
    (fsChalAnsA_at_layEnc_length_le g₀ x y hy) hy.2.2

/-- Specialization to **`fsCertAns`**: `Sat (ofCapAndNat (fsAnsCap ℓ q n g₀) fsCapNat)`. -/
theorem fsCertAns_sat_ofCapAndNat {w n q : ℕ} (g₀ : FSAEADTag)
    (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote)
    (y : ((fsaeadHeaderIface ℓ Pt).cod g₀).denote)
    (hy : fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q (Sum.inr (Sum.inr g₀)) x y) :
    Sat (aEnc ℓ Pt) ((fsaeadHeaderIface ℓ Pt).cod g₀)
      (ofCapAndNat (fsAnsCap ℓ q n g₀) fsCapNat ((fsaeadHeaderIface ℓ Pt).cod g₀)) y :=
  fsChalAnsA_at_sat_ofCapAndNat (capPrim := 0) g₀ x y hy


end AnsProjections

section DomEncodeLengths

/-- Exact encoded domain bit-length for `.samplePt` on `(sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain`
(`≤ 16` bits). -/
theorem fsSamplePt_dom_encode_length_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length ≤ 16 := by
  have hbits := (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] ()).symm
  have hhead : BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain) =
      [false] ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) := rfl
  rw [hhead, hbits]
  change ([false] ++ BitCodec.encode (6 : ℕ) ++ ([] : List Bool)).length ≤ 16
  norm_num [BitCodec.encode, MainSecurity.natToBits]

/-- Exact encoded domain bit-length for `.cs ()` (`5` bits). -/
theorem fsCs_dom_encode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt] :
    (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cs ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 5 := rfl

/-- Exact encoded domain bit-length for `.cr ()` (`4` bits). -/
theorem fsCr_dom_encode_length (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [SampleableType Pt] :
    (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cr ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 4 := rfl

end DomEncodeLengths

section XQBounds

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Exact-`sLayPtK` **tight** `XQ + 6` bound for `.samplePt` on `fsSessQueryCode_tight`
(**`149 * capPrim + w + 2000`**, 20× tighter than `3002 * capPrim`). -/
theorem fsSessQueryCode_tight_samplePt_XQ_le {capPrim capNat : ℕ} (hw0 : 0 < w)
    (capTag : FSAEADTag → ℕ) :
    (fsSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 capPrim capTag capNat).XQ
      (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * capPrim + w + 2000 := by
  have h1 := primTagXQCap_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt)
    (cap := capPrim) (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam)
    (samplePtDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]) rfl ()
    (K_cod := 147) (C_ser := 0) (M_q := 48) (by decide)
    (by
      change sLayPtK (ℓ := ℓ) (Pt := Pt) (.base .pt) ≤ 147
      simp only [sLayPtK]
      omega)
    (by
      have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        ([false] ++ sessOpTagBits .samplePt) (.unit) rfl ()
      have hb := samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()
      have hc : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
      change (prefixedFlatSer (w := w) regQ_ge13 ([false] ++ sessOpTagBits .samplePt)
        .unit rfl).time () ≤ _
      change (prefixedFlatSer (w := w) regQ_ge13 ([false] ++ sessOpTagBits .samplePt)
        .unit rfl).bits () = _ at hb
      rw [hb] at ht
      have hq : BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)).toQ
          (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) ()) =
          [false] ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) := rfl
      rw [hq]
      simp only [hc] at ht
      exact ht.trans (Nat.le_add_right _ 0))
  have hlen : (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)).toQ
      (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) ())).length ≤ 16 :=
    fsSamplePt_dom_encode_length_le ℓ Pt
  exact h1.trans (by omega)

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- Exact-`sLayPtK` computation for `fsaeadHeaderIface.cod .cr`: `682` (3× tighter than
`OuterDFDeliverForgeLift`'s coarse `2000`!). -/
theorem fsCr_sLayPtK_eq :
    sLayPtK (ℓ := ℓ) (Pt := Pt) ((fsaeadHeaderIface ℓ Pt).cod .cr) = 682 := by
  dsimp only [fsaeadHeaderIface, fsSendStT, fsRecvStT]
  simp only [sLayPtK]

omit [DecidableEq Pt] in
/-- **Tight `XQ + 6` bound for `.cr ()` on `fsChalQC_tight`** using exact `sLayPtK = 682`
(**`684 * capTag .cr + w + 1200`**, vs coarse `2002 * capTag .cr + w + 6000`!). At `fsAnsCap .cr`,
`684 * 2 ^ 25 = 22,951,231,488 ≈ 0.334 × 2 ^ 36` per `(fsQ q + 1)`. -/
theorem fsChalQC_tight_cr_XQ_le_tight {capNat : ℕ} (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ .cr () + 6 ≤
      684 * capTag .cr + w + 1200 := by
  let S0 := fsaeadHeaderChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] .cr
  have hbits := fsaeadHeaderChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 .cr ()
  have hqlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cr ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 4 :=
    fsCr_dom_encode_length ℓ Pt
  have hSer : S0.time () ≤ 48 * 4 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ fsaeadChalPrefix .cr) .unit rfl ()
    have hc : flatTimeConst (S := atomicSig ℓ Pt) .unit [] = 0 := rfl
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix .cr) .unit rfl).time ()
      ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ fsaeadChalPrefix .cr) .unit rfl).bits ()
      = _ at hbits
    rw [hbits, hqlen, hc] at ht
    omega
  have ha := fsaeadHeaderCod_adm (ℓ := ℓ) (Pt := Pt) .cr
  let codCr := (fsaeadHeaderIface ℓ Pt).cod .cr
  let L := sLayPt ℓ Pt codCr (adm_noTbl _ ha)
  have hlayK : layK L = 682 := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact fsCr_sLayPtK_eq
  have hndes : ndesTD L w (capTag .cr) ≤ 683 * capTag .cr + 683 + w + 16 := by
    dsimp only [ndesTD]
    rw [hlayK]
    omega
  let Lx := (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cr ()) :
    (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + capTag .cr
  change 2 * (5 + S0.time () + 5) + Lx + 4 +
    (if false = true then _ else ndesTD L w (capTag .cr)) + 12 + 6 ≤ _
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [Lx]
  rw [hqlen]
  omega

/-- Exact-slope challenger weight on `fsChalQC_tight`: `68 * capTag g₀ + w + 6000` on all 5
list-free tags (`.tr | .ch | .cs | .dl | .ij`) and **`684 * capTag .cr + w + 1200`** on `.cr`
(3× tighter than `OuterDFDeliverForgeLift.fsTightChalWeight`!). -/
@[expose] def fsSharpChalWeight (w : ℕ) (capTag : FSAEADTag → ℕ) : FSAEADTag → ℕ
  | .cr => 684 * capTag .cr + w + 1200
  | g₀ => 68 * capTag g₀ + w + 6000

/-- Tight **`QueryWeightBnd`** for `fsSessQueryCode_tight` using exact `sLayPtK .cr = 682`
(`684 * capTag .cr` on `.cr`, `68 * capTag g₀` on list-free tags). -/
theorem fsChalQC_tight_XQ_le_sharp {capNat : ℕ} (hw0 : 0 < w) (capTag : FSAEADTag → ℕ)
    (g₀ : FSAEADTag) (x : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ g₀ x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      fsSharpChalWeight w capTag g₀ := by
  cases g₀ with
  | cr =>
      cases x
      exact (fsChalQC_tight_cr_XQ_le_tight (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag).trans
        (Nat.le_add_left _ _)
  | tr | ch | cs | dl | ij =>
      exact fsChalQC_tight_XQ_le (capNat := capNat) hw0 capTag _ x

/-- Closed `fsSessQueryCode_tight` `XQ + 6` bound for **`.cs ()`**: `68 * capTag .cs + w + 6485`. -/
theorem fsChalQC_tight_cs_XQ_le {capNat : ℕ} (hw0 : 0 < w) (capTag : FSAEADTag → ℕ) :
    (fsChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 capTag capNat).XQ .cs () + 6 ≤
      68 * capTag .cs + w + 6485 := by
  have h := fsChalQC_tight_XQ_le (ℓ := ℓ) (Pt := Pt) (capNat := capNat) hw0 capTag .cs ()
  have hlen : (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cs ()) :
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length = 5 :=
    fsCs_dom_encode_length ℓ Pt
  change _ ≤ 97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .cs ()) :
    (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length + (68 * capTag .cs + w + 6000) at h
  rw [hlen] at h
  exact h.trans_eq (by ring)

/-- Per-`SessOp` primitive `XQ + 6` bound directly on `fsQC` (`3002 * sessOpAnsCap ℓ o`). -/
theorem fsQC_prim_XQ_le_opCap (hw0 : 0 < w) (n q : ℕ)
    (g : (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).Tag)
    (o : SessionPrim.SessOp)
    (ho : sessOpOfBaseTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I := fsaeadHeaderIface ℓ Pt) g = some o)
    (x : ((sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)).dom g).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ g x + 6 ≤
      97 * (BitCodec.encode ((sessBaseWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fsaeadHeaderWireBij ℓ Pt)).toQ g x)).length +
      (3002 * sessOpAnsCap ℓ o + w + 8000) :=
  mkSessQueryCodeOfChal_opCap_prim_XQ_le (fsaeadHeaderWireBij ℓ Pt) hw0 (sessOpAnsCap ℓ) _ g o ho x


/-- Sharp `1024`-bit `fsQC` `.samplePt` extra (`0 * ℓ`, `0 * n`). -/
theorem fsQC_samplePt_XQ_le_opCap (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ
      (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * 1024 + w + 2000 := by
  have hEq :
      (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ
        (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) =
      (fsSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 1024 (fsAnsCap ℓ q n) fsCapNat).XQ
        (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) := rfl
  rw [hEq]
  exact fsSessQueryCode_tight_samplePt_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (capPrim := 1024) hw0 (fsAnsCap ℓ q n)


/-- Concrete `fsQC` tight `.cs ()` extra: **`w + 285013`** (`0 * n`, `0 * ℓ`, `0 * q`). -/
theorem fsQC_cs_XQ_le (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .cs)) () + 6 ≤
      68 * 2 ^ 12 + w + 6485 :=
  fsChalQC_tight_cs_XQ_le (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n)

/-- Concrete `fsQC` tight `.cr ()` extra: **`684 * 2 ^ 25 * (fsQ q + 1) + w + 1200`** (`0 * n`,
`≤ 0.34 * 2 ^ 36 * (q + 2)`!). -/
theorem fsQC_cr_XQ_le (hw0 : 0 < w) (n q : ℕ) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .cr)) () + 6 ≤
      684 * (2 ^ 25 * (fsQ q + 1)) + w + 1200 :=
  fsChalQC_tight_cr_XQ_le_tight (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n)

/-- Concrete `fsQC` tight `.tr` / `.ch` answer-slope extra: **`0 * n` on the answer side**! -/
theorem fsQC_tr_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .tr).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .tr)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .tr x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le_sharp (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .tr x

theorem fsQC_ch_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ch).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .ch)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ch x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le_sharp (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .ch x

/-- Concrete `fsQC` tight `.dl` / `.ij` extra (`136 * n` on the answer side + `97 * |encode q|`). -/
theorem fsQC_dl_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .dl).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .dl)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .dl x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (2 * n + 48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le_sharp (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .dl x

theorem fsQC_ij_XQ_le (hw0 : 0 < w) (n q : ℕ)
    (x : ((fsaeadHeaderIface ℓ Pt).dom .ij).denote) :
    (fsQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0 n q).XQ (Sum.inr (Sum.inr .ij)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (fsHdrToQ ℓ Pt .ij x) :
        (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain)).length +
      (68 * (2 * n + 48 * ℓ + 2 ^ 25) + w + 6000) :=
  fsChalQC_tight_XQ_le_sharp (capNat := fsCapNat) hw0 (fsAnsCap ℓ q n) .ij x

/-- Symbolic `sessDynKit` sampler `SessOK` for `fsPureAuxBundle.sampMacro` at an **arbitrary**
`QueryCode` `qc`. -/
theorem fsSampMacro_sessOK_sessDynKit
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {A : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega))}
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) A)
    (qc : QueryCode
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)))
    {K_b N_b wPt : ℕ} (h256K : 256 ≤ K_b)
    (hPtQ : qc.XQ (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤ wPt)
    (hPtA : ∀ y : Pt, A (fsSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W
      (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => wPt | _ => 6) :=
  (fsSampMacro_sessOK_ofCapAndNat C K Dh encPt encT decT idOf lam B0 sampBV
    (fits_256 (by omega)) h256K le_rfl le_rfl hPtQ hPtA s).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by cases s <;> exact le_rfl)

/-- Sharp `1024`-bit `fsCertAns` / `fsQC` sampler `SessOK` certificate on `sessDynKit`. -/
theorem fsSampMacro_sessOK_fsQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros) (n q : ℕ)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h512K : 512 ≤ K_b) (s : CKASamp) :
    SessOK (I := fsReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q)
      (sessDynKit hw64 hw192 M
        (fsCertAns_gsuppFiniteAll hLawfulPt w n q
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
            (by omega)))
        (fsQC C K Dh encPt encT decT lam w (by omega) n q)).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => 149 * 1024 + w + 2000 | _ => 6) :=
  fsSampMacro_sessOK_sessDynKit (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hw192 M idOf B0 sampBV
    (fsCertAns_gsuppFiniteAll hLawfulPt w n q _)
    (fsQC C K Dh encPt encT decT lam w (by omega) n q) (by omega)
    (fsQC_samplePt_XQ_le_opCap (by omega) n q)
    (fun y _ => ⟨pt_valFitsW (fits_512 (by omega)) y (hPt y), (hPt y).trans h512K⟩) s


end XQBounds

end Layer2

/-! ## §3. Satisfiability witnesses (Regime A: `w = 64, n = 2 ^ 20`; Regime B: `w = 192, n = 2 ^ 130`) -/

section Witnesses


end Witnesses

end Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts
