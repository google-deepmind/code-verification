/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts  -- proof-setup: allow-public-import sessOK_callQueryVar appears in exported wrappers
public import Computational.Proofs.WordRAM.Session.Fig8OpCerts  -- proof-setup: allow-public-import Fig8Budget and Fig8LoopBudget appear in exported theorem statements
public import Computational.Proofs.WordRAM.Session.KitDFSimBridge  -- proof-setup: allow-public-import KitSessTriple and DFSimPkg appear in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import RedOps witness names appear in clamped wrappers
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf and DFPkgCka appear in exported signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness

/-!
# `ckaPureAuxBundle` query/sampler certs and clamped `DFSimPkg` wrappers (`#54` & `#57`)

**Not trusted.** Reusable CKA-side building blocks for **`#54` (`SESS-ODF-4`, `B_cka2`/`B_cka3`)**
and **`#57` (`SESS-ODF-7`, `B_cka_u`)**, parameterized over arbitrary answer predicates `Ans`,
query codes `qc`, answer-cap `cap : ℕ`, and per-phase budgets `(xI, xS, xF)`:

* **§1. Exact `CKATag` `ValFitsW` & `Sat (ofCapAndNat K N)` facts** (`cka_cod_valFitsW`,
  `cka_cod_sat`): every `ckaTargetIface ℓ Pt` codomain is fixed-width (zero `.nat`/`.list`), so
  every answer fits `w` and `ofCapAndNat K N` whenever `512 ≤ K` and `64 ≤ w`.
* **§2. Generic & tight `CKATag` query-site `SessOK` certificates** for all 5 tags of
  `ckaPureAuxBundle.queryMacro` (`.send`, `.sendBad`, `.chall`, `.receive`, `.corr`), via
  `ChallSimDFQueryCerts.sessOK_callQueryVar`, plus **tight `sLayPtK`-exact** `XQ + 6` bounds
  (`343 * cap` for `.send`/`.sendBad`/`.chall`, `38 * cap` for `.receive`, **`369 * cap`** for
  `.corr`).
* **§3. Per-tag `ckaPureAuxBundle.queryMacro` call-site certificates**.
* **§5. Clamped `v1SessionRedsHaltedClamped` `DFSimPkg` reducers** (`B_cka2`, `B_cka3`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.CBC (Plain)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 CKATag Comp IdKey PtT Ty atomicFig8Ops atomicSessionOps atomicSig
  ckaTargetIface fig8SmCodecDF)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts

open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed_pos)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bool_len
  encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode_length_le)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl ckaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (ckaChalPrefix ckaChalSer
  ckaChalSer_bits_inr ckaDom_tyFlat encode_boolToParty flatTimeConst prefixedFlatSer
  prefixedFlatSer_time_le regQ_ge13)
open Computational.Proofs.WordRAM.Session.ChallSimDFQueryCerts (sessOK_callQueryVar)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (ckaSessQueryCode_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaToQ)
open Computational.Proofs.WordRAM.Session.KitDFSimBridge (DFSimPkg.of_kitTripleEx)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  clampDFRed_dfSimPkg dummyFig8SmDFRed_dfSimPkg layK_sLayPt_eq sLayPtK
  valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_B_cka_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf outerDFQinOf_hQin
  outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat)

/-! ## §1. Exact `CKATag` `ValFitsW` and `Sat (ofCapAndNat K N)` -/

section CodFacts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem aEnc_bv256_len (x : BitVec 256) : (aEnc ℓ Pt .bv256 x).length = 256 := encode_bitvec_len 256 x

omit [DecidableEq Pt] [Zero Pt] in
theorem cka_cod_valFitsW (hw : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (g : CKATag)
    (y : ((ckaTargetIface ℓ Pt).cod g).denote) : ValFitsW w (aEnc ℓ Pt) ((ckaTargetIface ℓ Pt).cod g) y := by
  have hpow : 512 < 2 ^ w := lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw)
  have hPtF : ∀ p : Pt, Fits w (aEnc ℓ Pt .pt p).length := fun p => lt_of_le_of_lt (hPt p) hpow
  have hBvF : ∀ x : BitVec 256, Fits w (aEnc ℓ Pt .bv256 x).length := fun x => by
    rw [aEnc_bv256_len]; exact lt_of_le_of_lt (by decide) hpow
  cases g with
  | send | sendBad | chall =>
    rcases y with _ | ⟨p, q⟩
    · trivial
    · exact ⟨hPtF p, hPtF q⟩
  | receive => rcases y with _ | _ <;> trivial
  | corr =>
    rcases y with _ | (p | x)
    · trivial
    · exact hPtF p
    · exact hBvF x

omit [DecidableEq Pt] [Zero Pt] in
theorem cka_cod_sat {K N : ℕ} (hK : 512 ≤ K) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (g : CKATag)
    (y : ((ckaTargetIface ℓ Pt).cod g).denote) : Sat (aEnc ℓ Pt) ((ckaTargetIface ℓ Pt).cod g)
      (ofCapAndNat K N ((ckaTargetIface ℓ Pt).cod g)) y := by
  have hPtS : ∀ p : Pt, Sat (aEnc ℓ Pt) PtT (ofCapAndNat K N PtT) p := fun p =>
    ⟨by change 1 ≤ K + 2; omega, (hPt p).trans hK⟩
  have hBvS : ∀ x : BitVec 256, Sat (aEnc ℓ Pt) BV256 (ofCapAndNat K N BV256) x := fun x =>
    ⟨by change 1 ≤ K + 2; omega, by change (aEnc ℓ Pt .bv256 x).length ≤ K; rw [aEnc_bv256_len]; omega⟩
  cases g with
  | send | sendBad | chall =>
    rcases y with _ | ⟨p, q⟩
    · trivial
    · exact ⟨hPtS p, hPtS q⟩
  | receive => rcases y with _ | _ <;> trivial
  | corr =>
    rcases y with _ | (p | x)
    · trivial
    · exact hPtS p
    · exact hBvS x

end CodFacts

/-! ## §2. Tight `sLayPtK`-exact `XQ + 6` bounds for `ckaSessQueryCode_tight` -/

section TightXQ

variable {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Exact `sLayPtK` constant for each `CKATag` codomain (`341`, `36`, `367`). -/
@[expose] def ckaCodLayK : CKATag → ℕ
  | .send | .sendBad | .chall => 341
  | .receive => 36
  | .corr => 367

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
theorem sLayPtK_ckaCod_eq (g : CKATag) :
    sLayPtK (ℓ := ℓ) (Pt := Pt) ((ckaTargetIface ℓ Pt).cod g) = ckaCodLayK g := by
  cases g <;> rfl

omit [DecidableEq Pt] [Zero Pt] in
/-- Exact query-domain bit-length bound for `(.inr (ckaToQ ℓ Pt g x))`. -/
theorem ckaToQ_enc_len_le (g : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g).denote) :
    (BitCodec.encode (.inr (ckaToQ ℓ Pt g x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length ≤
    match g with
    | .sendBad => 270
    | _ => 16 := by
  cases g with
  | send | chall | receive =>
    simp only [ckaToQ, encode_sum_inr_len, encode_sum_inl_len]
    rw [encode_boolToParty, encode_bool_len]; omega
  | corr =>
    simp only [ckaToQ, encode_sum_inr_len]
    rw [encode_boolToParty, encode_bool_len]; omega
  | sendBad =>
    rcases x with ⟨b, r⟩
    simp only [ckaToQ, encode_sum_inr_len, encode_sum_inl_len, encode_prod_len]
    rw [encode_boolToParty, encode_bool_len, encode_bitvec_len]; omega

/-- Sharp `sLayPtK`-exact `XQ + 6` bound for `ckaSessQueryCode_tight` challenger tags. -/
theorem ckaSessQueryCode_tight_chal_XQ_sharp (hw0 : 0 < w)
    (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote) :
    (ckaSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 cap).XQ (.inr (.inr g₀)) x + 6 ≤
      97 * (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length +
        ((ckaCodLayK g₀ + 2) * cap + w + 3000) := by
  let S0 := ckaChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true] g₀
  have hbits := ckaChalSer_bits_inr (ℓ := ℓ) (Pt := Pt) w regQ_ge13 g₀ x
  have ha := ckaCod_adm (ℓ := ℓ) (Pt := Pt) g₀
  have hSer : S0.time x ≤ 48 * (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + 1000 := by
    have ht := prefixedFlatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      ([true] ++ ckaChalPrefix g₀) ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀) x
    have hc : flatTimeConst ((ckaTargetIface ℓ Pt).dom g₀) [] ≤ 1000 := by
      have hn0 : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode []).length ≤ 1 := by
        simpa using navCode_length_le []
      have hnF : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode [false]).length ≤ 3 := by
        simpa using navCode_length_le [false]
      have hnT : (Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode [true]).length ≤ 3 := by
        simpa using navCode_length_le [true]
      cases g₀ <;> simp only [flatTimeConst, List.nil_append] <;> omega
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ ckaChalPrefix g₀)
      ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀)).time x ≤ _
    change (prefixedFlatSer (w := w) regQ_ge13 ([true] ++ ckaChalPrefix g₀)
      ((ckaTargetIface ℓ Pt).dom g₀) (ckaDom_tyFlat g₀)).bits x = _ at hbits
    rw [hbits] at ht
    exact ht.trans (Nat.add_le_add_left hc _)
  let codT := (ckaTargetIface ℓ Pt).cod g₀
  let L := sLayPt ℓ Pt codT (adm_noTbl _ ha)
  have hlayK : layK L = ckaCodLayK g₀ := by
    dsimp only [L]
    rw [layK_sLayPt_eq _ _ ha, sLayPtK_ckaCod_eq]
  have hndes : ndesTD L w cap ≤ (ckaCodLayK g₀ + 1) * cap + ckaCodLayK g₀ + 1 + w + 16 := by
    dsimp only [ndesTD]
    rw [hlayK, Nat.mul_succ]
    omega
  change 2 * (5 + S0.time x + 5) +
      ((BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) :
        (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length + cap) + 4 + ndesTD L w cap + 12 + 6 ≤ _
  have hcapR : (ckaCodLayK g₀ + 2) * cap = (ckaCodLayK g₀ + 1) * cap + cap :=
    Nat.succ_mul (ckaCodLayK g₀ + 1) cap
  have hKc : ckaCodLayK g₀ ≤ 367 := by cases g₀ <;> decide
  omega

/-- Closed `CKATag` `XQ + 6` bound (independent of `x`, parametric in `cap` and `w`). -/
@[expose] def ckaTagTightXQ (w cap : ℕ) : CKATag → ℕ
  | .send | .chall => 343 * cap + w + 5000
  | .sendBad => 343 * cap + w + 30000
  | .receive => 38 * cap + w + 5000
  | .corr => 369 * cap + w + 5000

theorem ckaSessQueryCode_tight_chal_le (hw0 : 0 < w) (g₀ : CKATag) (x : ((ckaTargetIface ℓ Pt).dom g₀).denote) :
    (ckaSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 cap).XQ (.inr (.inr g₀)) x + 6 ≤
      ckaTagTightXQ w cap g₀ := by
  have h1 := ckaSessQueryCode_tight_chal_XQ_sharp (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (cap := cap) hw0 g₀ x
  have h2 := ckaToQ_enc_len_le (ℓ := ℓ) (Pt := Pt) g₀ x
  let len : ℕ := (BitCodec.encode (.inr (ckaToQ ℓ Pt g₀ x) : (sessPrimSpec ℓ Pt + CkaG Pt).Domain)).length
  change _ ≤ 97 * len + ((ckaCodLayK g₀ + 2) * cap + w + 3000) at h1
  change len ≤ _ at h2
  cases g₀ <;>
    exact h1.trans (by dsimp only [ckaCodLayK, ckaTagTightXQ] at h2 ⊢; omega)

end TightXQ

/-! ## §3. Per-tag `ckaPureAuxBundle.queryMacro` call-site certificates -/

section QueryCerts

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "sEnc" => aEnc ℓ Pt

/-- Source signature of `ckaPureAuxBundle` (reducible abbreviation). -/
@[expose, reducible] def ckaSrcSig (ℓ : ℕ) (Pt : Type) :=
  CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
    Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

omit [Inhabited Pt] in
/-- Generic `callMacroAux` query-site certificate for all 5 `CKATag`s of `ckaPureAuxBundle`
(parametric in arbitrary `A`, `Wd`, and bound `Bq`). -/
theorem ckaQueryCert_gen {hw0 : 0 < w} (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0))}
    (Γ : List (Ty (ckaSrcSig ℓ Pt))) (g : CKATag) (capBits capNat : ℕ) (hK : 512 ≤ capBits)
    {Bq : ℕ} (hWq : ∀ x, Wd.q (.inr (.inr g)) x ≤ Bq) : SessOK w (sEnc) A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) hw0
        (callMacroAux (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ
          (Comp.query (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (I := withAtomicSmp (ckaTargetIface ℓ Pt)) g (.var .zero))))
      (fun _ y => Sat (sEnc) ((ckaTargetIface ℓ Pt).cod g)
        (ofCapAndNat capBits capNat ((ckaTargetIface ℓ Pt).cod g)) y) Bq :=
  sessOK_callQueryVar (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (hw0 := hw0)
    (enc := sEnc) (A := A) (Wd := Wd)
    (Computational.Proofs.SessionCostedFig8.Bundles.fSortCKA ℓ Pt) (.prod IdKey IdKey) Γ g
    (QPre := fun _ _ => True)
    (QPost := fun _ _ y => Sat (sEnc) ((ckaTargetIface ℓ Pt).cod g)
      (ofCapAndNat capBits capNat ((ckaTargetIface ℓ Pt).cod g)) y)
    (fun x _ _ => hWq x) (fun _ _ y _ _ => ⟨cka_cod_valFitsW hw64 hPt g y, cka_cod_sat hK hPt g y⟩)

end QueryCerts

/-! ## §5. Clamped `v1SessionRedsHaltedClamped` → `KitSessTriple` reducers (`#54` & `#57`) -/

section ClampedReducers

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ckaBase" =>
  sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
local notation "ckaReI" h:arg =>
  reSampI ckaBase (sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
    (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow h))
local notation "ckaBundle" =>
  ckaPureAuxBundle ℓ Pt C Dh encPt encT (idsOf idA idB) lam
    ((q + 1) * (maxForwardJumps + 1)) ($ᵗ (BitVec 256))
local notation "ckaAdapters" =>
  ckaDFToFig8Adapters ℓ Pt C Dh encPt encT (idsOf idA idB) lam

omit [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem cka_hQinVal (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (t : (Fig8DFG Pt ℓ).Domain) (ht : outerDFQinOf Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) := by
  have hQ := outerDFQinOf_hQin t ht
  exact valFitsW_qenc_of_natFieldsFit_and_fits t hQ.1
    (lt_of_le_of_lt hQ.2 (outerDF_qMaxFit hWin hℓ hW))

private noncomputable def dfSimPkg_B_cka_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Ans : AnsPred (ckaReI hWin)} (hfin : GsuppFiniteAll (ckaReI hWin) Ans)
    (qc : QueryCode ckaBase) {xDI xDS xDF : ℕ} (tL : Option ℕ) (t : ℕ) (htHi : t < qep + 1 + 2)
    (hPaperCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka tL t)
        Reach (outerDFQinOf Pt ℓ w n)
        (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        tL t) := by
  have hqVal := cka_hQinVal (Pt := Pt) hWin hℓ hW
  have hPaper : ∀ qep_c : ℕ, qep_c ≤ q + 4 → t < (qep_c + 1) + 2 →
      DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
        Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
        ((v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
          tL t) := fun qep_c hqep hlt => by
    have hOps := v1SessionRedsHaltedClamped_B_cka_redOps (Pt := Pt) (ℓ := ℓ)
      C K idA idB Dh encPt encT decT lam qep_c q tL t
    have hEqP : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep_c q).B_cka tL t =
        (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
          tL t := by
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hqep,
        v1SessionRedsHaltedRaw_eq]
    rw [hEqP] at hOps
    exact DFSimPkg.of_kitTripleEx hWin.1 hWin.2 hfin qc _ hOps hqVal (hPaperCore qep_c hqep hlt)
  rw [v1SessionRedsHaltedClamped_eq]
  by_cases hq : qep ≤ q + 4
  · rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam hq,
      v1SessionRedsHaltedRaw_eq]
    exact hPaper qep hq htHi
  · rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge hq)]
    dsimp only [clampSessionCostedReductions]
    refine clampDFRed_dfSimPkg hWin.1 hWin.2 (q + 4 + 1) _ _ tL t (fun hlt => ?_) ?_
    · rw [v1SessionRedsHaltedRaw_eq]
      exact hPaper (q + 4) le_rfl hlt
    · exact (dummyFig8SmDFRed_dfSimPkg hWin.1 hWin.2 C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) n q hfin qc (outerDFQinOf Pt ℓ w n) hqVal q).mono_bounds
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

/-- **Generic `DFSimPkg` for clamped `B_cka` at `(some (t - 2), t)` (`B_cka2`, `#54`)**:
discharges clamping (`qep ≤ q + 4` vs `q + 4 < qep`), `dummyFig8SmDFRed`, `guardRed` (`ℓ < 10^6`),
`RedOps`, and `hQinVal`. Parametric in `Ans`, `qc`, `(xDI, xDS, xDF)`. -/
noncomputable def dfSimPkg_B_cka2_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Ans : AnsPred (ckaReI hWin)} (hfin : GsuppFiniteAll (ckaReI hWin) Ans)
    (qc : QueryCode ckaBase) {xDI xDS xDF : ℕ} (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → 2 ≤ t → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed ckaBundle ckaAdapters
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t))
        Reach (outerDFQinOf Pt ℓ w n)
        (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 2)) t) := by
  have ht' := Finset.mem_Ico.1 ht
  refine dfSimPkg_B_cka_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ hW hfin qc
    (some (t - 2)) t ht'.2 fun qep_c hqep hlt => ?_
  have hc : 2 ≤ t ∧ some (t - 2) = some (t - 2) := ⟨ht'.1, rfl⟩
  have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
      (some (t - 2)) t =
      compilePureAuxRed ckaBundle ckaAdapters
        (CryptoGames.SM.Construction.redCKAAuthDFShiftedDir2PaperProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) (qep_c + 1) maxForwardJumps (t - 1) t) := by
    dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]
    split_ifs
    unfold Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic
    exact guardRed_pos hℓ _ _ _ _
  rw [heqR]
  exact hCore qep_c hqep ht'.1 hlt

/-- **Generic `DFSimPkg` for clamped `B_cka` at `(some (t - 3), t)` (`B_cka3`, `#54`)**. -/
noncomputable def dfSimPkg_B_cka3_of_kitTriple
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Ans : AnsPred (ckaReI hWin)} (hfin : GsuppFiniteAll (ckaReI hWin) Ans)
    (qc : QueryCode ckaBase) {xDI xDS xDF : ℕ} (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2))
    (hCore : ∀ qep_c : ℕ, qep_c ≤ q + 4 → 3 ≤ t → t < (qep_c + 1) + 2 →
      ∃ Reach, KitSessTriple hWin.1 hWin.2 hfin qc
        (compilePureAuxRed ckaBundle ckaAdapters
          (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg
            (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t))
        Reach (outerDFQinOf Pt ℓ w n)
        (fun qt r => Fig8DFRMatch qt r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        q xDI xDS xDF) :
    DFSimPkg C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      Ans qc (outerDFQinOf Pt ℓ w n) q xDI xDS xDF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_cka
        (some (t - 3)) t) := by
  have ht' := Finset.mem_Ico.1 ht
  have hne : ¬ (2 ≤ t ∧ some (t - 3) = some (t - 2)) := by intro h; simp at h; omega
  refine dfSimPkg_B_cka_of_kitTriple C K idA idB Dh encPt encT decT lam hWin hℓ hW hfin qc
    (some (t - 3)) t ht'.2 fun qep_c hqep hlt => ?_
  have hc : 3 ≤ t ∧ some (t - 3) = some (t - 3) := ⟨ht'.1, rfl⟩
  have heqR : (v1SessionRedsPaper (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep_c q).B_cka
      (some (t - 3)) t =
      compilePureAuxRed ckaBundle ckaAdapters
        (CryptoGames.SM.Construction.redCKAAuthDFShiftedPaperProg
          (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 (qep_c + 1) maxForwardJumps (t - 2) t) := by
    dsimp only [v1SessionRedsPaper, redCKAAuthDFCasePaperAtomicProg]
    split_ifs
    unfold Computational.Proofs.SessionCostedFig8.Bundles.compileCkaDFAtomic
    exact guardRed_pos hℓ _ _ _ _
  rw [heqR]
  exact hCore qep_c hqep ht'.1 hlt

end ClampedReducers

end Computational.Proofs.WordRAM.Session.OuterDFCkaQueryCerts
