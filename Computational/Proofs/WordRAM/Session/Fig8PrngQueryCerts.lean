/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import prngSampMacro, prngPureAuxBundle, and fSortCKA appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessWireAnsA appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import prngCertAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import QueryWeightBnd appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import kitLiftC, SessOK, sessDynKit, envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import ofCapAndNat and Sat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaPrngAnsCap, sessOpAnsCap, and sessOpOfBaseTag appear in exported signatures
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# `PrngG` / `prngPureAuxBundle` Sampler & Query Certificates (`Fig8PrngQueryCerts`)

**Not trusted.** Two-layer `SessOK` certificate suite for the `prngPureAuxBundle` sampler
(`prngSampMacro` — all 6 `CKASamp` tags: `.bit`, `.kr`, `.kc`, `.ccoins`, `.i`, `.k`) and
challenger query macros (`prngTargetIface` — all 4 `PRNGTag`s: `.process`, `.challPrng`,
`.challPrf`, `.corr`), supporting #43 (`redPRNGAuth`) and #46 (`redPRNGPriv`).

* **§0. Abbreviations, base-value bounds, & definitional lift reductions:** `prngSrcIface`,
  `prngSamplePtTag`, `bv256_valFitsW`, `bv256_sat_ofCapAndNat`, `pt_valFitsW`, `pt_sat_ofCapAndNat`,
  and unconditional `prngTarget_cod_valFitsW` / `prngTarget_cod_sat_ofCapAndNat`. `CKASamp.i` lifts
  via `ptStbl` to the primitive query tag `.inr (.inl ⟨.base .pt, rfl⟩)` (`samplePt`).
* **§1. Layer 1 — Parametric `SessOK` certificates:** parametric in **arbitrary**
  `(A : AnsPred …)` and `(Wd : SiteD …)`, taking explicit per-tag hypotheses on `Wd.s` / `Wd.q`
  and `A`. Plugs directly into `SessKitSOK.KitMacroCert.{samp, query}` and
  `Fig8LiftReSOK.SrcOK.{sample_of_call, query_of_call}` (`callMacroAux` wrappers).
* **§2. Layer 2 — Concrete `prngCertAns`, `prng_gsuppFiniteAll`, & tight `prngQC.XQ` bounds:**
  * `prngCertAns_gsuppFiniteAll` (`GsuppFiniteAll` wrapper around `Fig8AstOps.prng_gsuppFiniteAll`);
  * `ValFitsW` and `Sat (aEnc ℓ Pt) _ (ofCapAndNat K N _)` projections for `.samplePt` and every
    `PRNGTag`;
  * Exact-`sLayPtK` tight `XQ + 6` bounds on `prngSessQueryCode_tight w hw0 cap` (parametric in
    `cap`: **`149 * cap`** on `.samplePt`, **`184 * cap`** on `.process`/`.challPrng`/`.corr`,
    **`343 * cap`** on `.challPrf`, 6–20× tighter than the coarse `3002 * cap` / `2002 * cap` of
    `prngSessQueryCode_tight_weightBnd`), plus `prngQC` specializations (`cap = fig8PrimCap ℓ`);
  * Symbolic `sessDynKit` and `QueryWeightBnd` wrappers (`prngSampMacro_sessOK_sessDynKit`,
    `prngQueryMacro_sessOK_of_weightBnd`) and concrete `prngQC` certificates.
* **§3. Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) witness `example`s.**

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun ckaSamplers)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.PRFPRNG (prngIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWordWindow)
open ReductionDsl (AtomicBaseUnif Comp Env IdKey Iface Ty UniformSamplerTag atomicSessionOps
  atomicSig prngTargetIface)
open SessionPrim (SessPrimQuery sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA prngPureAuxBundle prngSampMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl prngCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst prefixedFlatSer
  prefixedFlatSer_time_le prngChalPrefix prngChalSer prngChalSer_bits_inr prngDom_tyFlat regQ_ge13
  samplePtDomSer samplePtDomSer_bits sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessBaseWireBij sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8PrimCap prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (prngSessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (prngToQ prngWireBij)
open Computational.Proofs.WordRAM.Session.KitLiftRe (kitLiftC)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (QueryWeightBnd flatTimeUpper
  layK_sLayPt_eq mkSessQueryCodeOfChal_cap_prim_XQ_le primTagXQCap_XQ_le
  prngSessQueryCode_tight_weightBnd sLayPtK)
open Computational.Proofs.WordRAM.Session.SessKitSOK (SessOK.kitLiftC_callMacroAux)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap
  mkSessQueryCodeOfChal_opCap_prim_XQ_le prng_chalAns_opCap prng_gsuppFiniteAll_opCap sessOpAnsCap
  sessOpAnsCap_le_primCap sessOpOfBaseTag)

/-! ## §0. Target-tag mapping, base-value fit helpers, and definitional lift equations -/

section Helpers

/-- Source `prngIface` instantiated at the `Fig8` concrete types (matches `prngPureAuxBundle`). -/
abbrev prngSrcIface (ℓ : ℕ) (Pt : Type) [SampleableType Pt]
    (sampBV : ProbComp (BitVec 256)) :=
  prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
    (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV sampBV sampBV ($ᵗ Pt) sampBV

/-- Concrete `reSampI (sessBaseIface … (prngTargetIface ℓ Pt)) (sessReSampFn …)`. -/
abbrev prngReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
    (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0)

/-- Map a source `CryptoGames.PRFPRNG.PRNGTag` to the corresponding `ReductionDsl.PRNGTag`. -/
@[expose, reducible] def toTargetPRNGTag :
    CryptoGames.PRFPRNG.PRNGTag → ReductionDsl.PRNGTag
  | .process => .process
  | .challPrng => .challPrng
  | .challPrf => .challPrf
  | .corr => .corr

/-- The `sessBaseIface` query tag reached when `ptStbl` rewrites `CKASamp.i` (`$ᵗ Pt`). -/
@[expose, reducible] def prngSamplePtTag (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)).Tag :=
  Sum.inr (Sum.inl ⟨UniformSamplerTag.base .pt, rfl⟩)

/-- Exact bit-length of an encoded `BitVec 256`. -/
theorem bv256_encode_length (x : BitVec 256) : (BitCodec.encode x).length = 256 := by
  change (List.ofFn fun (i : Fin 256) => x.getLsbD i.val).length = 256
  exact List.length_ofFn

/-- Exact `aEnc` bit-length of a `BV256` base value (`256`). -/
theorem bv256_aEnc_length {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (x : BitVec 256) :
    (aEnc ℓ Pt .bv256 x).length = 256 :=
  bv256_encode_length x

/-- `256 < 2 ^ w` whenever `9 ≤ w`. -/
theorem fits_256 {w : ℕ} (hw : 9 ≤ w) : Fits w 256 :=
  lt_of_lt_of_le (by norm_num : 256 < 2 ^ 9) (Nat.pow_le_pow_right (by omega) hw)

/-- `512 < 2 ^ w` whenever `10 ≤ w`. -/
theorem fits_512 {w : ℕ} (hw : 10 ≤ w) : Fits w 512 :=
  lt_of_lt_of_le (by norm_num : 512 < 2 ^ 10) (Nat.pow_le_pow_right (by omega) hw)

/-- Every `BitVec 256` satisfies `ValFitsW w (aEnc ℓ Pt) (.base .bv256)` when `Fits w 256`. -/
theorem bv256_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (h256 : Fits w 256) (x : BitVec 256) :
    ValFitsW w (aEnc ℓ Pt) (.base .bv256) x := by
  show Fits w (aEnc ℓ Pt .bv256 x).length
  rw [bv256_aEnc_length]
  exact h256

/-- Every `BitVec 256` satisfies `Sat (aEnc ℓ Pt) (.base .bv256) (ofCapAndNat K N _)` whenever
`256 ≤ K`. -/
theorem bv256_sat_ofCapAndNat {ℓ K : ℕ} (N : ℕ) {Pt : Type} [BitCodec Pt] (hK : 256 ≤ K)
    (x : BitVec 256) :
    Sat (aEnc ℓ Pt) (.base .bv256) (ofCapAndNat K N (.base .bv256)) x := by
  refine ⟨?_, ?_⟩
  · show 1 ≤ K + 2; omega
  · rw [bv256_aEnc_length]; exact hK

/-- Any `p : Pt` with encoded length `≤ capPt` satisfies `ValFitsW w` when `Fits w capPt`. -/
theorem pt_valFitsW {ℓ w capPt : ℕ} {Pt : Type} [BitCodec Pt] (hfit : Fits w capPt) (p : Pt)
    (hp : (BitCodec.encode p).length ≤ capPt) :
    ValFitsW w (aEnc ℓ Pt) (.base .pt) p :=
  lt_of_le_of_lt hp hfit

/-- Any `p : Pt` with encoded length `≤ K` satisfies `Sat (aEnc ℓ Pt) (.base .pt) (ofCapAndNat K N _)`. -/
theorem pt_sat_ofCapAndNat {ℓ K : ℕ} (N : ℕ) {Pt : Type} [BitCodec Pt] (p : Pt)
    (hp : (BitCodec.encode p).length ≤ K) :
    Sat (aEnc ℓ Pt) (.base .pt) (ofCapAndNat K N (.base .pt)) p :=
  ⟨by show 1 ≤ K + 2; omega, hp⟩

/-- Unconditional `ValFitsW` for **every** answer of `prngTargetIface ℓ Pt` (`Option BV256` or
`Option (BV256 × BV256)`) whenever `Fits w 256`. -/
theorem prngTarget_cod_valFitsW {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (h256 : Fits w 256) (g : ReductionDsl.PRNGTag)
    (y : ((prngTargetIface ℓ Pt).cod g).denote) :
    ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod g) y := by
  cases g with
  | process | challPrng | corr =>
      cases y with
      | none => trivial
      | some v => exact bv256_valFitsW h256 v
  | challPrf =>
      cases y with
      | none => trivial
      | some v => exact ⟨bv256_valFitsW h256 v.1, bv256_valFitsW h256 v.2⟩

/-- Unconditional `Sat (ofCapAndNat K N)` for **every** answer of `prngTargetIface ℓ Pt` whenever
`256 ≤ K`. -/
theorem prngTarget_cod_sat_ofCapAndNat {ℓ K : ℕ} (N : ℕ) {Pt : Type} [BitCodec Pt]
    [SampleableType Pt] (hK : 256 ≤ K) (g : ReductionDsl.PRNGTag)
    (y : ((prngTargetIface ℓ Pt).cod g).denote) :
    Sat (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod g)
      (ofCapAndNat K N ((prngTargetIface ℓ Pt).cod g)) y := by
  cases g with
  | process | challPrng | corr =>
      cases y with
      | none => trivial
      | some v => exact bv256_sat_ofCapAndNat N hK v
  | challPrf =>
      cases y with
      | none => trivial
      | some v => exact ⟨bv256_sat_ofCapAndNat N hK v.1, bv256_sat_ofCapAndNat N hK v.2⟩

/-- `prngSampMacro .bit` lifts definitionally to `Comp.sample .bool .unit`. -/
theorem kitLiftC_prngSampMacro_bit {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (sampBV : ProbComp (BitVec 256)) :
    kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV .bit) =
      Comp.sample (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)
        UniformSamplerTag.bool .unit := rfl

/-- `prngSampMacro .i` (`$ᵗ Pt`) lifts definitionally (via `ptStbl`) to the primitive query
`Comp.query (prngSamplePtTag …) .unit`. -/
theorem kitLiftC_prngSampMacro_i {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) (sampBV : ProbComp (BitVec 256)) :
    kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV .i) =
      Comp.query (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (I := prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)
        (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) .unit := rfl

end Helpers

/-! ## §1. Layer 1 — Parametric `SessOK` certificates (arbitrary `A` and `Wd : SiteD`) -/

section Layer1

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
  {hw0 : 0 < w}

/-- **Layer 1 `.bit` sampler `SessOK`** (`CKASamp.bit`), parametric in arbitrary `A`, `Wd`, `SPre`,
`SPost`, and budget `sB`. -/
theorem prngSampMacro_bit_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : Unit → (Ty.prod IdKey IdKey).denote → Bool → Prop}
    {sB : ℕ}
    (hS : ∀ a, SPre () a → Wd.s UniformSamplerTag.bool () ≤ sB)
    (hPost : ∀ a (y : Bool), SPre () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        UniformSamplerTag.bool ()) →
      SPost () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV .bit))
      (fun ρ y => SPost (envHd ρ) (envHd (envTl ρ)) y) sB := by
  rw [kitLiftC_prngSampMacro_bit]
  refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB)
    UniformSamplerTag.bool .unit
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hS _ hp⟩)
    (fun ρ hp _ y hy => ⟨trivial, by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hPost _ y hp hy⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add sB).le

/-- **Layer 1 `.i` sampler `SessOK`** (`CKASamp.i`, lifted via `ptStbl` to the `.samplePt` query
`.inr (.inl ⟨.base .pt, rfl⟩)`), parametric in arbitrary `A`, `Wd`, `SPre`, `SPost`, and `sB`. -/
theorem prngSampMacro_i_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : Unit → (Ty.prod IdKey IdKey).denote → Pt → Prop}
    {sB : ℕ}
    (hQ : ∀ a, SPre () a → Wd.q (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ sB)
    (hAns : ∀ a (y : Pt), SPre () a →
      A (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ SPost () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV .i))
      (fun ρ y => SPost (envHd ρ) (envHd (envTl ρ)) y) sB := by
  rw [kitLiftC_prngSampMacro_i]
  refine (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := sB)
    (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) .unit
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hQ _ hp⟩)
    (fun ρ hp _ y hy => by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hAns _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add sB).le

/-- **Layer 1 unified `prngSampMacro` family certificate** (exact shape of
`SessKitSOK.KitMacroCert.samp` for `prngPureAuxBundle`), covering all 6 `CKASamp` constructors.
Parametric in arbitrary `A`, `Wd`, `SPre`, `SPost`, and `sB : CKASamp → ℕ`. -/
theorem prngSampMacro_sessOK
    (h256 : Fits w 256)
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {SPre : (s : CKASamp) →
      (mapTy (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).smp.sDom s)).denote →
      (Ty.prod IdKey IdKey).denote → Prop}
    {SPost : (s : CKASamp) →
      (mapTy (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).smp.sDom s)).denote →
      (Ty.prod IdKey IdKey).denote →
      (mapTy (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).smp.sTy s)).denote → Prop}
    {sB : CKASamp → ℕ}
    (hBitW : ∀ a, SPre .bit () a → Wd.s UniformSamplerTag.bool () ≤ sB .bit)
    (hBitP : ∀ a (y : Bool), SPre .bit () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        UniformSamplerTag.bool ()) → SPost .bit () a y)
    (hKrW : ∀ a, SPre .kr () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .kr)
    (hKrP : ∀ a (y : BitVec 256), SPre .kr () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .kr () a y)
    (hKcW : ∀ a, SPre .kc () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .kc)
    (hKcP : ∀ a (y : BitVec 256), SPre .kc () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .kc () a y)
    (hCcW : ∀ a, SPre .ccoins () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .ccoins)
    (hCcP : ∀ a (y : BitVec 256), SPre .ccoins () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .ccoins () a y)
    (hKW : ∀ a, SPre .k () a →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ sB .k)
    (hKP : ∀ a (y : BitVec 256), SPre .k () a →
      y ∈ support ((prngReI ℓ w Pt C K Dh encPt encT decT lam hw0).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()) → SPost .k () a y)
    (hPtW : ∀ a, SPre .i () a →
      Wd.q (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ sB .i)
    (hPtP : ∀ a (y : Pt), SPre .i () a →
      A (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ SPost .i () a y)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => SPre s (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun ρ y => SPost s (envHd ρ) (envHd (envTl ρ)) y) (sB s) := by
  cases s with
  | bit => exact prngSampMacro_bit_sessOK C K Dh encPt encT decT lam sampBV hBitW hBitP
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
      refine (SessOK.sample (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bs := sB .ccoins)
        (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit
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
  | i => exact prngSampMacro_i_sessOK C K Dh encPt encT decT lam sampBV hPtW hPtP

/-- **Layer 1 `ofCapAndNat` sampler certificate** (`prngPureAuxBundle.sampMacro s`): every output
satisfies `Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _)` (parametric in `A`, `Wd`, `K_b`, `N_b`,
and symbolic cost bounds `wBit`, `wBv`, `wPt`). -/
theorem prngSampMacro_sessOK_ofCapAndNat
    {K_b N_b wBit wBv wPt : ℕ}
    (h256 : Fits w 256) (h256K : 256 ≤ K_b)
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    (hBit : Wd.s UniformSamplerTag.bool () ≤ wBit)
    (hBv : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ wBv)
    (hPtQ : Wd.q (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () ≤ wPt)
    (hPtA : ∀ y : Pt, A (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .bit => wBit | .i => wPt | _ => wBv) :=
  prngSampMacro_sessOK C K Dh encPt encT decT idOf lam B0 sampBV h256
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

/-- Per-tag `SessOK` for `.process` (`Option Pt → Option (BitVec 256)`). -/
theorem prngQueryMacro_process_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Option Pt → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Option Pt → (Ty.prod IdKey IdKey).denote → Option (BitVec 256) → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .process)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .process)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .process) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .process))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .process)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.challPrng` (`Option Pt → Option (BitVec 256)`). -/
theorem prngQueryMacro_challPrng_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Option Pt → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Option Pt → (Ty.prod IdKey IdKey).denote → Option (BitVec 256) → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .challPrng)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .challPrng)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .challPrng) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .challPrng))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .challPrng)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.challPrf` (`Pt → Option (BitVec 256 × BitVec 256)`). -/
theorem prngQueryMacro_challPrf_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Pt → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Pt → (Ty.prod IdKey IdKey).denote → Option (BitVec 256 × BitVec 256) → Prop}
    {B : ℕ}
    (hQ : ∀ x a, P x a → Wd.q (Sum.inr (Sum.inr .challPrf)) x ≤ B)
    (hAns : ∀ x a y, P x a → A (Sum.inr (Sum.inr .challPrf)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .challPrf) y ∧ Q x a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .challPrf))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .challPrf)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hQ x a hp⟩)
    (fun ρ hp _ y hy => by rcases ρ with _ | ⟨x, _ | ⟨a, _⟩⟩; exact hAns x a y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- Per-tag `SessOK` for `.corr` (`Unit → Option (BitVec 256)`). -/
theorem prngQueryMacro_corr_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {P : Unit → (Ty.prod IdKey IdKey).denote → Prop}
    {Q : Unit → (Ty.prod IdKey IdKey).denote → Option (BitVec 256) → Prop}
    {B : ℕ}
    (hQ : ∀ a, P () a → Wd.q (Sum.inr (Sum.inr .corr)) () ≤ B)
    (hAns : ∀ a y, P () a → A (Sum.inr (Sum.inr .corr)) () y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .corr) y ∧ Q () a y) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => P (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .corr))
      (fun ρ y => Q (envHd ρ) (envHd (envTl ρ)) y) B :=
  (SessOK.query (w := w) (enc := aEnc ℓ Pt) (A := A) (W := Wd) (Be := 0) (Bq := B)
    (Sum.inr (Sum.inr .corr)) (.var .zero)
    (fun ρ hp _ => ⟨by trivial, le_rfl, by cases envHd ρ; exact hQ _ hp⟩)
    (fun ρ hp _ y hy => by
      have hu : envHd ρ = () := rfl
      cases hu
      exact hAns _ y hp hy)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add B).le

/-- **Layer 1 unified challenger-query `SessOK` for `prngPureAuxBundle.queryMacro`** (all 4
`PRNGTag`s: `.process`, `.challPrng`, `.challPrf`, `.corr`), exact shape of
`SessKitSOK.KitMacroCert.query`. Parametric in arbitrary `A`, `Wd`, `QPre`, `QPost`, `qB`. -/
theorem prngQueryMacro_sessOK
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {QPre : (g : CryptoGames.PRFPRNG.PRNGTag) →
      (mapTy (S₂ := atomicSig ℓ Pt) (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).dom g)).denote →
      (Ty.prod IdKey IdKey).denote → Prop}
    {QPost : (g : CryptoGames.PRFPRNG.PRNGTag) →
      (mapTy (S₂ := atomicSig ℓ Pt) (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).dom g)).denote →
      (Ty.prod IdKey IdKey).denote →
      (mapTy (S₂ := atomicSig ℓ Pt) (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).cod g)).denote →
      Prop}
    {qB : CryptoGames.PRFPRNG.PRNGTag → ℕ}
    (hProcQ : ∀ (x : Option Pt) a, QPre .process x a →
      Wd.q (Sum.inr (Sum.inr .process)) x ≤ qB .process)
    (hProcA : ∀ (x : Option Pt) a (y : Option (BitVec 256)), QPre .process x a →
      A (Sum.inr (Sum.inr .process)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .process) y ∧
      QPost .process x a y)
    (hPrngQ : ∀ (x : Option Pt) a, QPre .challPrng x a →
      Wd.q (Sum.inr (Sum.inr .challPrng)) x ≤ qB .challPrng)
    (hPrngA : ∀ (x : Option Pt) a (y : Option (BitVec 256)), QPre .challPrng x a →
      A (Sum.inr (Sum.inr .challPrng)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .challPrng) y ∧
      QPost .challPrng x a y)
    (hPrfQ : ∀ (x : Pt) a, QPre .challPrf x a →
      Wd.q (Sum.inr (Sum.inr .challPrf)) x ≤ qB .challPrf)
    (hPrfA : ∀ x a y, QPre .challPrf x a →
      A (Sum.inr (Sum.inr .challPrf)) x y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .challPrf) y ∧
      (QPost .challPrf : Pt → (Ty.prod IdKey IdKey).denote →
        Option (BitVec 256 × BitVec 256) → Prop) x a y)
    (hCorrQ : ∀ a, QPre .corr () a → Wd.q (Sum.inr (Sum.inr .corr)) () ≤ qB .corr)
    (hCorrA : ∀ a (y : Option (BitVec 256)), QPre .corr () a →
      A (Sum.inr (Sum.inr .corr)) () y →
      ValFitsW w (aEnc ℓ Pt) ((prngTargetIface ℓ Pt).cod .corr) y ∧ QPost .corr () a y)
    (g : CryptoGames.PRFPRNG.PRNGTag) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => QPre g (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun ρ y => QPost g (envHd ρ) (envHd (envTl ρ)) y) (qB g) := by
  cases g with
  | process =>
      exact prngQueryMacro_process_sessOK C K Dh encPt encT decT idOf lam B0 sampBV hProcQ hProcA
  | challPrng =>
      exact prngQueryMacro_challPrng_sessOK C K Dh encPt encT decT idOf lam B0 sampBV hPrngQ hPrngA
  | challPrf =>
      exact prngQueryMacro_challPrf_sessOK C K Dh encPt encT decT idOf lam B0 sampBV hPrfQ hPrfA
  | corr =>
      exact prngQueryMacro_corr_sessOK C K Dh encPt encT decT idOf lam B0 sampBV hCorrQ hCorrA

/-- **Layer 1 `ofCapAndNat` challenger-query certificate** for `prngPureAuxBundle.queryMacro`:
because every `prngTargetIface` codomain consists solely of `Option`/`Prod` over `BitVec 256`,
both `ValFitsW` and `Sat (ofCapAndNat K_b N_b)` hold **unconditionally for arbitrary `A`**! -/
theorem prngQueryMacro_sessOK_ofCapAndNat
    {K_b N_b : ℕ} (h256 : Fits w 256) (h256K : 256 ≤ K_b)
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam hw0)}
    {QPre : (g : CryptoGames.PRFPRNG.PRNGTag) →
      (mapTy (fSortCKA ℓ Pt) ((prngSrcIface ℓ Pt sampBV).dom g)).denote →
      (Ty.prod IdKey IdKey).denote → Prop}
    {qB : CryptoGames.PRFPRNG.PRNGTag → ℕ}
    (hProc : ∀ x a, QPre .process x a → Wd.q (Sum.inr (Sum.inr .process)) x ≤ qB .process)
    (hPrng : ∀ x a, QPre .challPrng x a → Wd.q (Sum.inr (Sum.inr .challPrng)) x ≤ qB .challPrng)
    (hPrf : ∀ x a, QPre .challPrf x a → Wd.q (Sum.inr (Sum.inr .challPrf)) x ≤ qB .challPrf)
    (hCorr : ∀ a, QPre .corr () a → Wd.q (Sum.inr (Sum.inr .corr)) () ≤ qB .corr)
    (g : CryptoGames.PRFPRNG.PRNGTag) :
    SessOK w (aEnc ℓ Pt) A Wd
      (fun ρ => QPre g (envHd ρ) (envHd (envTl ρ)))
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y) (qB g) :=
  prngQueryMacro_sessOK C K Dh encPt encT decT idOf lam B0 sampBV
    (QPre := QPre)
    (QPost := fun _ _ _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
    hProc (fun _ _ y _ _ => ⟨prngTarget_cod_valFitsW h256 .process y,
      prngTarget_cod_sat_ofCapAndNat N_b h256K .process y⟩)
    hPrng (fun _ _ y _ _ => ⟨prngTarget_cod_valFitsW h256 .challPrng y,
      prngTarget_cod_sat_ofCapAndNat N_b h256K .challPrng y⟩)
    hPrf (fun _ _ y _ _ => ⟨prngTarget_cod_valFitsW h256 .challPrf y,
      prngTarget_cod_sat_ofCapAndNat N_b h256K .challPrf y⟩)
    hCorr (fun _ y _ _ => ⟨prngTarget_cod_valFitsW h256 .corr y,
      prngTarget_cod_sat_ofCapAndNat N_b h256K .corr y⟩) g

end Layer1

/-! ## §2. Layer 2 — Concrete `prngCertAns`, `prng_gsuppFiniteAll`, & tight `prngQC.XQ` bounds -/

section Layer2

/-- Local replica of `flatTimeConst_le_upper` (private in `OuterDFDeliverForgeLift`). -/
private theorem flatTimeConst_le_upper_prng {S : ReductionDsl.Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ flatTimeUpper t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => Nat.zero_le _
  | .bool, π | .nat, π | .base _, π => by
      have := navCode_length_le π
      simp only [flatTimeConst, flatTimeUpper]
      omega
  | .opt t, π => by
      have h1 := navCode_length_le π
      have h2 := flatTimeConst_le_upper_prng t (π ++ [false])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h2 ⊢
      omega
  | .prod t u, π => by
      have h1 := flatTimeConst_le_upper_prng t (π ++ [false])
      have h2 := flatTimeConst_le_upper_prng u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega
  | .sum t u, π => by
      have h0 := navCode_length_le π
      have h1 := flatTimeConst_le_upper_prng t (π ++ [true])
      have h2 := flatTimeConst_le_upper_prng u (π ++ [true])
      simp only [flatTimeConst, flatTimeUpper, List.length_append, List.length_singleton] at h1 h2 ⊢
      omega

section AnsProjections

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- `GsuppFiniteAll` wrapper for `prngCertAns` (`prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap`). -/
theorem prngCertAns_gsuppFiniteAll (hLawfulPt : LawfulBitCodec Pt)
    (f : SampFn (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))) :
    GsuppFiniteAll
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam) :=
  prng_gsuppFiniteAll_opCap (capMax := fig8PrimCap ℓ) hLawfulPt (sessOpAnsCap_le_primCap ℓ)
    (by dsimp only [ckaPrngAnsCap, fig8PrimCap]; omega) f


end AnsProjections

section DomEncodeLengths

/-- Exact encoded domain bit-length for `.samplePt` on `(sessPrimSpec ℓ Pt + PrngG Pt).Domain`
(`≤ 16` bits). -/
theorem samplePt_dom_encode_length_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] :
    (BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ :
      (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length ≤ 16 := by
  have hbits := (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) 64 regQ_ge13 [false] ()).symm
  have hhead : BitCodec.encode (Sum.inl ⟨.samplePt, ()⟩ :
      (sessPrimSpec ℓ Pt + PrngG Pt).Domain) =
      [false] ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) := rfl
  rw [hhead, hbits]
  change ([false] ++ BitCodec.encode (6 : ℕ) ++ ([] : List Bool)).length ≤ 16
  norm_num [BitCodec.encode, MainSecurity.natToBits]

/-- Encoded domain bit-length bound for `prngTargetIface` queries (`capPt` bounds `Pt`). -/
theorem prngTag_dom_encode_length_le {ℓ capPt : ℕ} {Pt : Type} [BitCodec Pt] [SampleableType Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ capPt)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
      (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length ≤
      match g₀ with
      | .process => capPt + 5
      | .challPrng => capPt + 5
      | .challPrf => capPt + 3
      | .corr => 2 := by
  cases g₀ with
  | process =>
      cases x with
      | none =>
          change ([true, false, false, false, false] : List Bool).length ≤ capPt + 5
          simp
      | some p =>
          change (true :: false :: false :: false :: true :: BitCodec.encode p).length ≤ capPt + 5
          simp only [List.length_cons]
          have := hPt p
          omega
  | challPrng =>
      cases x with
      | none =>
          change ([true, false, false, true, false] : List Bool).length ≤ capPt + 5
          simp
      | some p =>
          change (true :: false :: false :: true :: true :: BitCodec.encode p).length ≤ capPt + 5
          simp only [List.length_cons]
          have := hPt p
          omega
  | challPrf =>
      change (true :: false :: true :: BitCodec.encode x).length ≤ capPt + 3
      simp only [List.length_cons]
      have := hPt x
      omega
  | corr =>
      cases x
      change ([true, true] : List Bool).length ≤ 2
      decide

end DomEncodeLengths

section XQBounds

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Exact-`sLayPtK` **tight** `XQ + 6` bound for `.samplePt` on `prngSessQueryCode_tight w hw0 cap`
(**`149 * cap`** vs the coarse `3002 * cap` of `prngSessQueryCode_tight_weightBnd`). -/
theorem prngSessQueryCode_tight_samplePt_XQ_le {cap : ℕ} (hw0 : 0 < w) :
    (prngSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 cap).XQ
      (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * cap + w + 2000 := by
  have h1 := primTagXQCap_XQ_le (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (prngWireBij ℓ Pt) (cap := cap)
    (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam)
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
      have hq : BitCodec.encode ((sessBaseWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) (prngWireBij ℓ Pt)).toQ
          (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) ()) =
          [false] ++ BitCodec.encode (⟨.samplePt, ()⟩ : SessPrimQuery ℓ Pt) := rfl
      rw [hq]
      simp only [hc] at ht
      exact ht.trans (Nat.le_add_right _ 0))
  have hlen : (BitCodec.encode ((sessBaseWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (prngWireBij ℓ Pt)).toQ
      (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) ())).length ≤ 16 :=
    samplePt_dom_encode_length_le ℓ Pt
  exact h1.trans (by omega)

/-- Symbolic exact-`sLayPtK` answer-deserialization slope for each `ReductionDsl.PRNGTag`:
`182` for `.process` / `.challPrng` / `.corr` (`.opt BV256`), `341` for `.challPrf`
(`.opt (BV256 × BV256)`). -/
@[expose] def prngTagDesK : ReductionDsl.PRNGTag → ℕ
  | .process => 182
  | .challPrng => 182
  | .challPrf => 341
  | .corr => 182

/-- Exact-`sLayPtK` **tight** `XQ + 6` bound for every challenger tag of `prngSessQueryCode_tight`
(**`184 * cap`** on `.process`/`.challPrng`/`.corr`, **`343 * cap`** on `.challPrf`, ~6–11× tighter
than `prngSessQueryCode_tight_chal_XQ_le`'s `2002 * cap`!). -/
theorem prngSessQueryCode_tight_chal_XQ_tight {cap : ℕ} (hw0 : 0 < w)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 cap).XQ (Sum.inr (Sum.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length +
      ((prngTagDesK g₀ + 2) * cap + w + 500) := by
  let S0 := prngChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := prngChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have ha := prngCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  have hK : sLayPtK ((prngTargetIface ℓ Pt).cod g₀) = prngTagDesK g₀ := by
    cases g₀ <;> rfl
  have hSer : S0.time x ≤
      48 * (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + 40 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ prngChalPrefix g₀) ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀) x
    have hc : flatTimeConst ((prngTargetIface ℓ Pt).dom g₀) [] ≤ 40 :=
      (flatTimeConst_le_upper_prng ((prngTargetIface ℓ Pt).dom g₀) []).trans
        (by cases g₀ <;> simp only [flatTimeUpper, List.length_nil] <;> omega)
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ prngChalPrefix g₀)
      ((prngTargetIface ℓ Pt).dom g₀) (prngDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  let codT := (prngTargetIface ℓ Pt).cod g₀
  let L := sLayPt ℓ Pt codT (adm_noTbl _ ha)
  have hlayK : layK L = prngTagDesK g₀ := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha]
    exact hK
  have hKle : prngTagDesK g₀ ≤ 341 := by cases g₀ <;> decide
  have hndes : ndesTD L w cap ≤ (prngTagDesK g₀ + 1) * cap + prngTagDesK g₀ + 1 + w + 16 := by
    dsimp only [ndesTD]
    rw [hlayK]
    have hd : (prngTagDesK g₀ + 1) * (cap + 1) =
        (prngTagDesK g₀ + 1) * cap + prngTagDesK g₀ + 1 := by ring
    omega
  have hcap2 : cap + (prngTagDesK g₀ + 1) * cap = (prngTagDesK g₀ + 2) * cap := by ring
  let Lx := (BitCodec.encode (Sum.inr (prngToQ ℓ Pt g₀ x) :
    (sessPrimSpec ℓ Pt + PrngG Pt).Domain)).length + cap
  change 2 * (5 + S0.time x + 5) + Lx + 4 + ndesTD L w cap + 12 + 6 ≤ _
  dsimp only [Lx]
  omega

/-- Closed `Pt`-length-instantiated `XQ + 6` bound for all 4 `PRNGTag`s on
`prngSessQueryCode_tight w hw0 cap` (parametric in `cap` and `capPt`). -/
@[expose] def prngChalXQBound (w cap capPt : ℕ) : ReductionDsl.PRNGTag → ℕ
  | .process => 97 * (capPt + 5) + 184 * cap + w + 500
  | .challPrng => 97 * (capPt + 5) + 184 * cap + w + 500
  | .challPrf => 97 * (capPt + 3) + 343 * cap + w + 500
  | .corr => 194 + 184 * cap + w + 500

theorem prngSessQueryCode_tight_chal_XQ_bound {cap capPt : ℕ} (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ capPt)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 cap).XQ (Sum.inr (Sum.inr g₀)) x + 6 ≤
      prngChalXQBound w cap capPt g₀ := by
  have h1 := prngSessQueryCode_tight_chal_XQ_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := cap) hw0 g₀ x
  have h2 := prngTag_dom_encode_length_le (ℓ := ℓ) hPt g₀ x
  cases g₀ with
  | process =>
      exact h1.trans (by
        have hm := Nat.mul_le_mul_left 97 h2
        exact (Nat.add_le_add_right hm _).trans_eq (by
          change _ = 97 * (capPt + 5) + 184 * cap + w + 500
          dsimp only [prngTagDesK]; ring))
  | challPrng =>
      exact h1.trans (by
        have hm := Nat.mul_le_mul_left 97 h2
        exact (Nat.add_le_add_right hm _).trans_eq (by
          change _ = 97 * (capPt + 5) + 184 * cap + w + 500
          dsimp only [prngTagDesK]; ring))
  | challPrf =>
      exact h1.trans (by
        have hm := Nat.mul_le_mul_left 97 h2
        exact (Nat.add_le_add_right hm _).trans_eq (by
          change _ = 97 * (capPt + 3) + 343 * cap + w + 500
          dsimp only [prngTagDesK]; ring))
  | corr =>
      exact h1.trans (by
        have hm := Nat.mul_le_mul_left 97 h2
        exact (Nat.add_le_add_right hm _).trans_eq (by
          change _ = 194 + 184 * cap + w + 500
          dsimp only [prngTagDesK]; ring))


/-- Sharp `1024`-bit `.samplePt` query-extra bound directly on `prngQC` (`0 * ℓ`, `0 * n`). -/
theorem prngQC_samplePt_XQ_le_opCap (hw0 : 0 < w) :
    (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ
      (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * 1024 + w + 2000 := by
  have hEq :
      (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ
        (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) =
      (prngSessQueryCode_tight (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 1024).XQ
        (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) := rfl
  rw [hEq]
  exact prngSessQueryCode_tight_samplePt_XQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := 1024) hw0

/-- Tight `.samplePt` query-extra bound directly on `prngQC` (`149 * (18 * ℓ + 2^23) + w + 2000`). -/
theorem prngQC_samplePt_XQ_le (hw0 : 0 < w) :
    (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ
      (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤
      149 * fig8PrimCap ℓ + w + 2000 :=
  (prngQC_samplePt_XQ_le_opCap hw0).trans (by dsimp only [fig8PrimCap]; omega)

/-- Sharp `ckaPrngAnsCap = 2048` challenger query-extra bound directly on `prngQC` (`0 * ℓ`,
`0 * n`, `0 * q` across all 4 `PRNGTag`s). -/
theorem prngQC_chal_XQ_le_opCap (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ (Sum.inr (Sum.inr g₀)) x + 6 ≤
      prngChalXQBound w ckaPrngAnsCap 512 g₀ :=
  prngSessQueryCode_tight_chal_XQ_bound (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := ckaPrngAnsCap) hw0 hPt g₀ x

/-- Tight challenger query-extra bound directly on `prngQC`, for `capPt = 512`. -/
theorem prngQC_chal_XQ_le (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (g₀ : ReductionDsl.PRNGTag) (x : ((prngTargetIface ℓ Pt).dom g₀).denote) :
    (prngQC (ℓ := ℓ) C K Dh encPt encT decT lam w hw0).XQ (Sum.inr (Sum.inr g₀)) x + 6 ≤
      prngChalXQBound w (fig8PrimCap ℓ) 512 g₀ :=
  (prngQC_chal_XQ_le_opCap hw0 hPt g₀ x).trans
    (by cases g₀ <;> dsimp only [prngChalXQBound, ckaPrngAnsCap, fig8PrimCap] <;> omega)

/-- Symbolic `sessDynKit` sampler `SessOK` for `prngPureAuxBundle.sampMacro` at an **arbitrary**
`QueryCode` `qc` (wired to `(sessDynKit … qc).W` via a single `samplePt` extra bound `hPtQ`). -/
theorem prngSampMacro_sessOK_sessDynKit
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {A : AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega))}
    (hfin : GsuppFiniteAll (prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) A)
    (qc : QueryCode
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)))
    {K_b N_b wPt : ℕ} (h256K : 256 ≤ K_b)
    (hPtQ : qc.XQ (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () + 6 ≤ wPt)
    (hPtA : ∀ y : Pt, A (prngSamplePtTag ℓ Pt C K Dh encPt encT decT lam) () y →
      ValFitsW w (aEnc ℓ Pt) (.base .pt) y ∧ (BitCodec.encode y).length ≤ K_b)
    (s : CKASamp) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W
      (fun _ => True)
      (kitLiftC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => wPt | _ => 6) :=
  (prngSampMacro_sessOK_ofCapAndNat C K Dh encPt encT decT idOf lam B0 sampBV
    (fits_256 (by omega)) h256K le_rfl le_rfl hPtQ hPtA s).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by cases s <;> exact le_rfl)

/-- Sharp `1024`-bit `prngCertAns` / `prngQC` sampler `SessOK` certificate on `sessDynKit`. -/
theorem prngSampMacro_sessOK_prngQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h512K : 512 ≤ K_b) (s : CKASamp) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => 149 * 1024 + w + 2000 | _ => 6) :=
  prngSampMacro_sessOK_sessDynKit (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hw192 M idOf B0 sampBV
    (prngCertAns_gsuppFiniteAll hLawfulPt _)
    (prngQC C K Dh encPt encT decT lam w (by omega)) (by omega)
    (prngQC_samplePt_XQ_le_opCap (by omega))
    (fun y _ => ⟨pt_valFitsW (fits_512 (by omega)) y (hPt y), (hPt y).trans h512K⟩) s

/-- Sharp `ckaPrngAnsCap = 2048` challenger-query `SessOK` certificate on `sessDynKit`. -/
theorem prngQueryMacro_sessOK_prngQC_opCap
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h256K : 256 ≤ K_b) (g : CryptoGames.PRFPRNG.PRNGTag) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (prngChalXQBound w ckaPrngAnsCap 512 (toTargetPRNGTag g)) :=
  prngQueryMacro_sessOK_ofCapAndNat C K Dh encPt encT decT idOf lam B0 sampBV
    (fits_256 (by omega)) h256K
    (QPre := fun _ _ _ => True)
    (qB := fun g => prngChalXQBound w ckaPrngAnsCap 512 (toTargetPRNGTag g))
    (fun x _ _ => prngQC_chal_XQ_le_opCap (by omega) hPt .process x)
    (fun x _ _ => prngQC_chal_XQ_le_opCap (by omega) hPt .challPrng x)
    (fun x _ _ => prngQC_chal_XQ_le_opCap (by omega) hPt .challPrf x)
    (fun _ _ => prngQC_chal_XQ_le_opCap (by omega) hPt .corr ()) g

/-- Concrete `prngCertAns` / `prngQC` sampler `SessOK` certificate on `sessDynKit`. -/
theorem prngSampMacro_sessOK_prngQC
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h512K : 512 ≤ K_b) (s : CKASamp) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (match s with | .i => 149 * fig8PrimCap ℓ + w + 2000 | _ => 6) :=
  prngSampMacro_sessOK_sessDynKit (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) hw64 hw192 M idOf B0 sampBV
    (prngCertAns_gsuppFiniteAll hLawfulPt _)
    (prngQC C K Dh encPt encT decT lam w (by omega)) (by omega)
    (prngQC_samplePt_XQ_le (by omega))
    (fun y _ => ⟨pt_valFitsW (fits_512 (by omega)) y (hPt y), (hPt y).trans h512K⟩) s

/-- Concrete `prngCertAns` / `prngQC` challenger-query `SessOK` certificate on `sessDynKit`, for
all 4 `PRNGTag`s (unconditional post `Sat (ofCapAndNat K_b N_b)` whenever `256 ≤ K_b`). -/
theorem prngQueryMacro_sessOK_prngQC
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (M : RAMMacros)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (idOf : Party → IdentityKey) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {K_b N_b : ℕ} (h256K : 256 ≤ K_b) (g : CryptoGames.PRFPRNG.PRNGTag) :
    SessOK (I := prngReI ℓ w Pt C K Dh encPt encT decT lam (by omega)) w (aEnc ℓ Pt)
      (prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam)
      (sessDynKit hw64 hw192 M
        (prngCertAns_gsuppFiniteAll hLawfulPt
          (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
            (by omega)))
        (prngQC C K Dh encPt encT decT lam w (by omega))).W
      (fun _ => True)
      (kitLiftC (w := w) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (by omega)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ y => Sat (aEnc ℓ Pt) _ (ofCapAndNat K_b N_b _) y)
      (prngChalXQBound w (fig8PrimCap ℓ) 512 (toTargetPRNGTag g)) :=
  prngQueryMacro_sessOK_ofCapAndNat C K Dh encPt encT decT idOf lam B0 sampBV
    (fits_256 (by omega)) h256K
    (QPre := fun _ _ _ => True)
    (qB := fun g => prngChalXQBound w (fig8PrimCap ℓ) 512 (toTargetPRNGTag g))
    (fun x _ _ => prngQC_chal_XQ_le (by omega) hPt .process x)
    (fun x _ _ => prngQC_chal_XQ_le (by omega) hPt .challPrng x)
    (fun x _ _ => prngQC_chal_XQ_le (by omega) hPt .challPrf x)
    (fun _ _ => prngQC_chal_XQ_le (by omega) hPt .corr ()) g


end XQBounds

end Layer2

/-! ## §3. Satisfiability witnesses (Regime A: `w = 64, n = 2 ^ 20`; Regime B: `w = 192, n = 2 ^ 130`) -/

section Witnesses


end Witnesses

end Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts
