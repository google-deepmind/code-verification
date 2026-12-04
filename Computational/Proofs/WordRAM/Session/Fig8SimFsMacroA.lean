/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.RedFS  -- proof-setup: allow-public-import redFsPolUni appears in exported fsEngineFits
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in exported PostOK
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK  -- proof-setup: allow-public-import EngineFits appears in exported fsEngineFits
public import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift  -- proof-setup: allow-public-import grpTag, optPtBitsLe, and pureOpSite appear in exported bounds
public import Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK  -- proof-setup: allow-public-import FsMsg, FsHdrCt, FsPs, FsSS, FsRS, FsΓ appear in exported caps and certs
public import Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts  -- proof-setup: allow-public-import fsReI appears in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8ProtoLen  -- proof-setup: allow-public-import optBytesLen appears in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fsQC appears in exported certs
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in exported out-bound bridges
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in exported fsCertAnsRe
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReE appears in exported certs
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported certs
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsAnsCap appears in exported arm-2 bound
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd appears in exported fsPrimQB
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap  -- proof-setup: allow-public-import sessOpByteCap appears in exported fsLocalRawCap
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps

/-!
# FS Privacy Simulation Base Caps, Out-Bounds, & Encryption/Simple Op Certs (`Session/Fig8SimFsMacroA`, SC3)

**Not trusted.** Part 1 of the modular `#48` (`redFSPriv`) / `#49` (`redFSPrivCoin`) simulation
suite:
- `§0` Generic `SessOK` / `PostOK` combinators (`SessOK.and_left_budget`, `SessOK.and_post`,
  `sessOK_with_envFits`).
- `§1` Concrete byte ceilings (`fsTrRawCap`, `fsLocalRawCap`, `fsMCap`, `fsWLen`, `fsMOutCap`,
  `FsChalMsgOK`), `fsEngineFits`, and `Fig8ROutBound` bridges for Arms 0, 1, 2 (`64 ≤ w ≤ 192`).
- `§2a` `fsPrimQB` / `fsPrimQB_eqs`, pure/group op bounds, simple `ckaOpMacro` certs, and
  `fs_opMacro_fsSend_sessOK`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM.Construction (redFsPolUni)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp Env IdKey Iface Ops PlainT PtT Sig Ty atomicPureOps atomicSessionOps
  atomicSig ckaStT fig8HdrT fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT fsaeadHeaderIface lpubOfV lpubT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_prod_length)
open Computational.Proofs.SessionCostedFig8.Bundles (fsPureAuxBundle)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_124 encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm2_some_eq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (fig8ROutBound_arm0_of_ctLen fig8ROutBound_arm1_accepted_none fig8ROutBound_arm1_rejected)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (EngineFits)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsSendExpr_fits_of_head)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8FsHooksSOK (FsΓ FsHdrCt FsLct FsMsg FsPs FsRS FsSS)
open Computational.Proofs.WordRAM.Session.Fig8FsQueryCerts (fsReI)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsChalQC_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd bytesEq_work_le
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok fits_const_le fsInitRecvExpr_ok
  fsInitSendExpr_ok lamIExpr_ok prngInitExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (fitsBytesHead_of_ramWidthOK
  primAnsOk_fs_opCap primQueryBnd_of_sessDynKit_opCap primQueryBnd_opCap_eqs sessOpByteCap
  sessOpByteCap_eq)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (sessOpAnsCap)

/-! ## §0. Generic `SessOK` & `PostOK` Combinators -/

section GenericCombinators

/-- Postcondition-only guarded-support judgment (zero `exprFitsW` or dynamic budget obligations). -/
@[expose] def PostOK (w : ℕ) {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
    ∀ y ∈ gsupp I A (wireEval cm ρ), Q ρ y

theorem SessOK.and_post {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P1 P2 : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q1 Q2 : Env Γ → t.denote → Prop} {B1 : ℕ}
    (h1 : SessOK w enc A W P1 cm Q1 B1)
    (h2 : PostOK w enc A (fun ρ => P1 ρ ∧ P2 ρ) cm Q2) :
    SessOK w enc A W (fun ρ => P1 ρ ∧ P2 ρ) cm (fun ρ y => Q1 ρ y ∧ Q2 ρ y) B1 where
  fits ρ hp hρ := h1.fits ρ hp.1 hρ
  post ρ hp hρ y hy := ⟨h1.post ρ hp.1 hρ y hy, h2 ρ hp hρ (h1.fits ρ hp.1 hρ) y hy⟩
  dyn ρ hp hρ := h1.dyn ρ hp.1 hρ


theorem sessOK_with_envFits {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : ∀ ρ₀, EnvFitsW w enc ρ₀ →
      SessOK w enc A W (fun ρ => ρ = ρ₀ ∧ P ρ) cm Q B) :
    SessOK w enc A W P cm Q B where
  fits ρ hp hρ := (h ρ hρ).fits ρ ⟨rfl, hp⟩ hρ
  post ρ hp hρ := (h ρ hρ).post ρ ⟨rfl, hp⟩ hρ
  dyn ρ hp hρ := (h ρ hρ).dyn ρ ⟨rfl, hp⟩ hρ

end GenericCombinators

/-! ## §1. Concrete Caps, Word-Fit Lemmas, & `Fig8ROutBound` Bridges (`64 ≤ w ≤ 192`) -/

section CapsAndOutBounds

/-- Honest in-transit / `fsTrans` raw wire ciphertext byte ceiling (`(48 * ℓ + 2 ^ 25) / 9`, `0 * n`). -/
@[expose] def fsTrRawCap (ℓ : ℕ) : ℕ := (48 * ℓ + 2 ^ 25) / 9

/-- Local `fsSend` raw wire ciphertext byte ceiling (`sessOpByteCap ℓ = 2 * ℓ + 1820`). -/
@[expose] def fsLocalRawCap (ℓ : ℕ) : ℕ := sessOpByteCap ℓ

/-- Honest input message `(pq, addr)` byte ceiling on `.tr` / `.ch` (`(28 * ℓ + 2 ^ 20) / 9`, `0 * n`). -/
@[expose] def fsMCap (ℓ : ℕ) : ℕ := (28 * ℓ + 2 ^ 20) / 9

/-- Adversarial wire ciphertext byte ceiling on `.dl` / `.ij` (`(2 * n) / 9 + 7 * ℓ + 2 ^ 19`). -/
@[expose] def fsWLen (ℓ n : ℕ) : ℕ := (2 * n) / 9 + 7 * ℓ + 2 ^ 19

/-- Decrypted / challenger output message `(pq, addr)` byte ceiling (`(2 * n + 64 * ℓ + 2 ^ 25) / 9`). -/
@[expose] def fsMOutCap (ℓ n : ℕ) : ℕ := (2 * n + 64 * ℓ + 2 ^ 25) / 9

/-- Joint byte-length predicate on accepted `.dl` / `.ij` messages (`≤ 2 * n + 64 * ℓ + 2 ^ 25`). -/
@[expose] def FsChalMsgOK (ℓ n : ℕ) (m : FsMsg ℓ) : Prop :=
  9 * m.1.2.1.length + (match m.1.2.2.2 with | none => 0 | some ad => 9 * ad.length + 1) ≤
    2 * n + 64 * ℓ + 2 ^ 25

theorem fsLocalRawCap_le_trRawCap (ℓ : ℕ) : fsLocalRawCap ℓ ≤ fsTrRawCap ℓ := by
  dsimp only [fsLocalRawCap, fsTrRawCap]
  rw [sessOpByteCap_eq]
  omega

theorem two_fsMCap_le_fsWLen (ℓ n : ℕ) : 2 * fsMCap ℓ ≤ fsWLen ℓ n + 8 := by
  dsimp only [fsMCap, fsWLen]
  omega

theorem fsRecMsgOK_of_wLen {ℓ n : ℕ} (m : FsMsg ℓ)
    (hm : m.1.2.1.length + optBytesLen m.1.2.2.2 ≤ fsWLen ℓ n + 8) :
    FsChalMsgOK ℓ n m := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  cases ad? with
  | none =>
      change pq.length + 0 ≤ (2 * n) / 9 + 7 * ℓ + 2 ^ 19 + 8 at hm
      change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25
      omega
  | some ad =>
      change pq.length + ad.length ≤ (2 * n) / 9 + 7 * ℓ + 2 ^ 19 + 8 at hm
      change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25
      omega

theorem fsChalMsgOK_bounds {ℓ n : ℕ} (m : FsMsg ℓ) (hm : FsChalMsgOK ℓ n m) :
    m.1.2.1.length ≤ fsMOutCap ℓ n ∧ optBytesLen m.1.2.2.2 ≤ fsMOutCap ℓ n := by
  rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
  cases ad? with
  | none =>
      change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
      change pq.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9 ∧ 0 ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9
      omega
  | some ad =>
      change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
      change pq.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9 ∧ ad.length ≤ (2 * n + 64 * ℓ + 2 ^ 25) / 9
      omega

theorem fsEngineFits {w q qep' i : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hqep : qep' ≤ q + 5) (hi : i < qep' + 2)
    {k : ℕ} (hk : k ≤ q) :
    EngineFits w (q + 1) (2 + 1) qep' k maxForwardJumps fsCapNat (redFsPolUni 1 i) where
  hw64 := hw64
  hL := fits_const_le hw64 (by omega)
  hk := fits_const_le hw64 (by omega)
  hEpΔ := fits_const_le hw64 (by omega)
  hMaxAcc := fits_const_le hw64 (by dsimp only [fsCapNat, maxForwardJumps]; omega)
  htStar := fits_const_le hw64 (by dsimp only [redFsPolUni]; omega)
  htL l hl := by
    dsimp only [redFsPolUni] at hl
    split_ifs at hl with hle
    injection hl with hl
    subst hl
    exact fits_const_le hw64 (by omega)

/-- Arm-0 `Fig8ROutBound` for any `hc = ((ep, t?), ct)` from `transmitEC` / `challEC`
(`ct.2.1.1.length ≤ fsTrRawCap ℓ` gives `9 * ct.length + 1083 ≤ 48 * ℓ + 2 ^ 26`). -/
theorem fig8ROutBound_arm0_fsPriv {ℓ w n q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hc : FsHdrCt Pt)
    (hep : hc.1.1 ≤ k + 1)
    (hidx : hc.2.1 ≤ fsCapNat + (2 * k + 1) + 1)
    (hraw : hc.2.2.1.1.length ≤ fsTrRawCap ℓ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some hc)) := by
  rcases hc with ⟨⟨ep, t?⟩, ⟨idx, ⟨⟨ct, tag⟩, salt⟩⟩⟩
  refine fig8ROutBound_arm0_of_ctLen t?
    (lt_of_le_of_lt hep (by omega))
    (lt_of_le_of_lt hidx (by dsimp only [fsCapNat]; omega))
    hPt ?_
  dsimp only [fsTrRawCap] at hraw
  omega

/-- Arm-1 `Fig8ROutBound` for any `rr` from `deliverEC` / `injectEC` under `ℓ < 10 ^ 6`. -/
theorem fig8ROutBound_arm1_fsPriv {ℓ w n q k : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (rr : Unit ⊕ (ℕ × ℕ × Option (FsMsg ℓ)))
    (hrr : ∀ t' i' mo', rr = .inr (t', i', mo') →
      t' ≤ k + 1 ∧ i' ≤ fsCapNat ∧ (∀ m', mo' = some m' → FsChalMsgOK ℓ n m')) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some rr))) := by
  rcases rr with ⟨⟩ | ⟨t', i', mo'⟩
  · exact fig8ROutBound_arm1_rejected w n q
  · obtain ⟨ht', hi', hmo⟩ := hrr t' i' mo' rfl
    have ht60 : t' < 2 ^ 60 := lt_of_le_of_lt ht' (by omega)
    have hi60 : i' < 2 ^ 60 := lt_of_le_of_lt hi' (by dsimp only [fsCapNat]; omega)
    cases mo' with
    | none => exact fig8ROutBound_arm1_accepted_none ht60 hi60
    | some m' =>
        rcases m' with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
        have hm := hmo _ rfl
        dsimp only [FsChalMsgOK] at hm
        dsimp only [Fig8ROutBound]
        rw [fig8SmRTSer_bits_arm1]
        change (true :: true :: (BitCodec.encode t' ++ (BitCodec.encode i' ++
            (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, ad?)))) ++
              BitCodec.encode pl))))).length ≤ _
        rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
          List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
        have h1 := encode_nat_len_le_124 ht60
        have h2 := encode_nat_len_le_124 hi60
        clear ht60 hi60
        cases ad? with
        | none =>
            change 9 * pq.length + 0 ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
            dsimp only
            omega
        | some ad =>
            change 9 * pq.length + (9 * ad.length + 1) ≤ 2 * n + 64 * ℓ + 2 ^ 25 at hm
            dsimp only
            omega

/-- Arm-2 `Fig8ROutBound` for `fsRevealC_priv_sessOK` output under **`w ≤ 192`** (uses `< 2 ^ 192`
from `Fits w` directly via `(k := 192)` — never requires `< 2 ^ 60` on `ri` or `sk` indices!). -/
theorem fig8ROutBound_arm2_fsPriv {ℓ w n q k iStar : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk : k ≤ q)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (ps : FsPs Pt)
    (hps :
      let (_p, (_rk, (vs?, (vrTbl, (_γv, (_cur?, tc)))))) := ps
      tc ≤ k ∧
      Fits w tc ∧
      (∀ m, tc < m → vrTbl m = none) ∧
      (∀ ss, vs? = some ss → ss.2 ≤ fsCapNat + 2 * k) ∧
      (∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
        Fits w ri ∧ ∀ e ∈ sk, Fits w e.1) ∧
      (∀ rs, vrTbl iStar = some rs →
        (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ fsAnsCap ℓ q n .cr ∨
          rs.2.2.length ≤ max (k * maxForwardJumps) ((q + 1) * (maxForwardJumps + 1) + maxForwardJumps)) ∧
      ((List.range (tc + 1)).map fun ep =>
        if ep = iStar then 0 else
          match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤
        k * maxForwardJumps) :
    (∀ m > ps.2.2.2.2.2.2, ps.2.2.2.1 m = none) ∧
      Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr (some ps))) := by
  rcases ps with ⟨p, rk, vs?, vrTbl, γv, cur?, tc⟩
  obtain ⟨htcK, _, hAbove, hvs, hFitAll, hStar, hSkOther⟩ := hps
  refine ⟨hAbove, ?_⟩
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvsLen : (BitCodec.encode (vs?.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt)))).length ≤ 381 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rw [Option.map_some, encode_option_some_len]
        rcases ss with ⟨ck, idx⟩
        rw [encode_fsSendStOfV_len_eq]
        have hi60 : idx < 2 ^ 60 :=
          lt_of_le_of_lt (hvs (ck, idx) rfl) (by dsimp only [fsCapNat]; omega)
        have := encode_nat_len_le_124 hi60
        clear hi60
        omega
  have hcka : (BitCodec.encode (ReductionDsl.ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen : (BitCodec.encode tc).length ≤ 124 :=
    encode_nat_len_le_124 (lt_of_le_of_lt htcK (by omega))
  let starCap : ℕ := 2 ^ 25 * (q + 3) + (645 + 645 * ((q + 1) * 25001 + 25000))
  have hRec192 : ∀ ep ≤ tc, ∀ rck ri sk, vrTbl ep = some (rck, (ri, sk)) →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) (rck, (ri, sk)))).length ≤
        645 + sk.length * 645 := by
    intro ep hep rck ri sk hrs
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) hw192
    obtain ⟨hriFit, hskFit⟩ := hFitAll ep hep rck ri sk hrs
    have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) (k := 192) rck ri sk
      (lt_of_lt_of_le hriFit hpow) (fun e he => lt_of_lt_of_le (hskFit e he) hpow)
    clear hpow hriFit hskFit
    omega
  have hStarEnc : ∀ ep ≤ tc, ep = iStar → ∀ rs, vrTbl ep = some rs →
      (BitCodec.encode (fsRecvStOfV (ℓ := ℓ) (Pt := Pt) rs)).length ≤ starCap := by
    intro ep hep heq rs hrs
    rcases rs with ⟨rck, ri, sk⟩
    have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
    rcases hStar (rck, (ri, sk)) (heq ▸ hrs) with hcr | hlen
    · rw [show fsAnsCap ℓ q n .cr = 2 ^ 25 * (fsQ q + 1) from rfl] at hcr
      clear hStar
      exact (hcr.trans (Nat.mul_le_mul_left _ (by omega))).trans (Nat.le_add_right _ _)
    · clear hStar
      have hrec := hRec192 ep hep rck ri sk hrs
      have hmax : sk.length ≤ (q + 1) * 25001 + 25000 := by
        dsimp only [maxForwardJumps] at hlen
        omega
      have hmul : sk.length * 645 ≤ ((q + 1) * 25001 + 25000) * 645 :=
        Nat.mul_le_mul_right 645 hmax
      dsimp only [starCap]
      omega
  have hVr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt))))).length ≤
      1 + 647 * (tc + 1) + starCap +
        645 * ((List.range (tc + 1)).map fun ep =>
          if ep = iStar then 0 else
            match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, ks.Nodup → (∀ ep ∈ ks, ep ≤ tc) →
        (((ks.map vrTbl).map (Option.map (fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length + (if iStar ∈ ks then starCap else 0) +
            645 * (ks.map fun ep =>
              if ep = iStar then 0 else
                match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum := by
      intro ks hnd hks
      induction ks with
      | nil => simp
      | cons ep tl ih =>
          rw [List.nodup_cons] at hnd
          have htl := ih hnd.2 (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.mem_cons]
          by_cases hepS : ep = iStar
          · subst hepS
            have hnot : ep ∉ tl := hnd.1
            simp only [hnot, ↓reduceIte, true_or] at htl ⊢
            cases hk0 : vrTbl ep with
            | none =>
                simp only [Option.map_none]
                rw [encode_option_none_len]
                omega
            | some rs =>
                simp only [Option.map_some]
                rw [encode_option_some_len]
                have hst := hStarEnc ep (hks ep List.mem_cons_self) rfl rs hk0
                omega
          · have hneq : (iStar = ep) = False := propext ⟨fun h => hepS h.symm, False.elim⟩
            simp only [hepS, ↓reduceIte, hneq, false_or]
            cases hk0 : vrTbl ep with
            | none =>
                simp only [Option.map_none]
                rw [encode_option_none_len]
                omega
            | some rs =>
                rcases rs with ⟨rck, ri, sk⟩
                simp only [Option.map_some]
                rw [encode_option_some_len]
                have hrec := hRec192 ep (hks ep List.mem_cons_self) rck ri sk hk0
                omega
    have h := haux (List.range (tc + 1)) List.nodup_range
      (fun ep hep => by rw [List.mem_range] at hep; omega)
    rw [List.length_range] at h
    have hif : (if iStar ∈ List.range (tc + 1) then starCap else 0) ≤ starCap := by
      split <;> omega
    omega
  have hSkLe : ((List.range (tc + 1)).map fun ep =>
      if ep = iStar then 0 else
        match vrTbl ep with | none => 0 | some (_, (_, sk)) => sk.length).sum ≤ q * 25000 :=
    hSkOther.trans (by dsimp only [maxForwardJumps]; exact Nat.mul_le_mul_right 25000 hk)
  have htcQ : tc ≤ q := htcK.trans hk
  dsimp only [starCap] at hVr
  omega

end CapsAndOutBounds

/-! ## §2. Concrete `ckaOpMacro`, `fsSampMacro`, & `fsQueryMacro` `SessOK` Certs on `fsQC` -/

section ConcreteMacroCerts

variable {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {B0 : ℕ}

abbrev fsCertAnsRe (ℓ w n q : ℕ) {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w) : AnsPred (fsReI ℓ w Pt C K Dh encPt encT decT lam hw0) :=
  fsCertAns (ℓ := ℓ) C K Dh encPt encT decT lam w n q

/-- Concrete `PrimQueryBnd` for `(sessDynKit hw64 hw192 RAMMacros.none hfin (fsQC …)).W`. -/
noncomputable def fsPrimQB (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W :=
  primQueryBnd_of_sessDynKit_opCap (fsaeadHeaderWireBij ℓ Pt) (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ)
    (fsChalQC_tight w (pos_of_ramWordWindow hWin) (fsAnsCap ℓ q n) fsCapNat) hWin.1 hWin.2 hfin
    (fun p => Nat.le_trans (hPt p) (by norm_num))

theorem fsPrimQB_eqs (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)))
    (qb : PrimQueryBnd C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W)
    (hqb : qb = fsPrimQB (n := n) (q := q) hWin hPt hfin) :
    qb.qPtEnc = 3164048 + w ∧
    qb.qHmac1 = 3114048 + w ∧
    qb.qDerive = 3144048 + w ∧
    qb.qAesEnc = 54812 * ℓ + 49234768 + w ∧
    qb.qSigEncBase = 54036 * ℓ + 49314768 + w ∧
    qb.qSigEncSlope = 873 ∧
    qb.qMacBase = 3164048 + w ∧
    qb.qMacSlope = 873 ∧
    qb.qAesDecBase = 54036 * ℓ + 49234768 + w ∧
    qb.qAesDecSlope = 873 ∧
    qb.qPtBase = 3089048 + w ∧
    qb.qPtLam = 3089048 + w ∧
    qb.qPtDh = 3189048 + w ∧
    qb.qExtractPrf = 3189048 + w ∧
    qb.qRootExpand = 3114048 + w ∧
    qb.qPtEq = 3239048 + w := by
  subst hqb
  unfold fsPrimQB
  have h := primQueryBnd_opCap_eqs (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (pos_of_ramWordWindow hWin)
    (fsChalQC_tight w (pos_of_ramWordWindow hWin) (fsAnsCap ℓ q n) fsCapNat) hWin.1 hWin.2 hfin
    (fun p => Nat.le_trans (hPt p) (by norm_num))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem fs_ptEq_le (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)))
    (p1 p2 : Pt) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W.q
      (grpTag C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) .ptEq) (p1, p2) ≤ 3250000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := (fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h := qb.ok_ptEq (p1, p2)
  clear hqb
  exact h.trans (by rw [heq]; omega)

theorem fs_pure_small_bounds (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    let Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ :=
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 200 * ℓ + 20000) ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 50000 := by
  dsimp only
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  clear hqb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (qb.ok_pure .u64Eq p).trans (by clear qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p
    exact (qb.ok_pure .bv256Eq p).trans (by clear qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p
    exact (qb.ok_pure .u32Eq p).trans (by clear qb; change 1377 * 1 + 1377 * 4 ≤ 10000; omega)
  · intro p
    exact (qb.ok_pure .plainEq p).trans (by
      clear qb
      change 1377 * (ℓ / 32 + 2) + 1377 * ((1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1) ≤ 200 * ℓ + 20000
      omega)
  · exact (qb.ok_pure (.bytesLit 32 []) ()).trans (by
      have hc1 : (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 := rfl
      have hs1 : compSz (ℓ := ℓ) (Pt := Pt) w (.bytesLit 32 []) () = 2 := by
        change 1 + ((List.length ([] : List (BitVec 8)) + 31) / 32 + 1) = 2; rfl
      rw [hc1, hs1]; clear! qb; omega)
  · exact (qb.ok_pure (.u64Lit 0#64) ()).trans (by clear qb; change 1377 * 2 + 1377 * 2 ≤ 50000; omega)
  · exact (qb.ok_pure (.bv256Lit 0#256) ()).trans (by clear qb; change 1377 * 2 + 1377 * 2 ≤ 50000; omega)

/-- Under `ℓ < 10 ^ 6`, `bytesEq` with left length `≤ fsTrRawCap ℓ` costs `≤ 200000000` (`0 * n`, `0 * ℓ`). -/
theorem fs_bytesEq_trRaw_le (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)))
    (x y : List (BitVec 8)) (hx : x.length ≤ fsTrRawCap ℓ) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W.f
      (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 200000000 := by
  have hw64 := hWin.1
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  clear hqb
  have h := bytesEq_work_le qb x y
  have hmin : min x.length y.length ≤ fsTrRawCap ℓ := (Nat.min_le_left _ _).trans hx
  have hdiv : min x.length y.length / w ≤ fsTrRawCap ℓ / 64 :=
    (Nat.div_le_div_right hmin).trans (Nat.div_le_div_left hw64 (by omega))
  dsimp only [fsTrRawCap, pureOpSite] at hdiv h ⊢
  omega

/-- Under `ℓ < 10 ^ 6`, `bytesEq` with right length `≤ fsMCap ℓ` costs `≤ 100000000` (`0 * n`, `0 * ℓ`). -/
theorem fs_bytesEq_mCap_le (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)))
    (x y : List (BitVec 8)) (hy : y.length ≤ fsMCap ℓ) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W.f
      (pureOpSite C K Dh encPt encT decT lam (.bytesEq 32 32)) (x, y) ≤ 100000000 := by
  have hw64 := hWin.1
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  clear hqb
  have h := bytesEq_work_le qb x y
  have hmin : min x.length y.length ≤ fsMCap ℓ := (Nat.min_le_right _ _).trans hy
  have hdiv : min x.length y.length / w ≤ fsMCap ℓ / 64 :=
    (Nat.div_le_div_right hmin).trans (Nat.div_le_div_left hw64 (by omega))
  dsimp only [fsMCap, pureOpSite] at hdiv h ⊢
  omega

/-! ### Simple `ckaOpMacro` certificates on `fsCertAns` & `fsQC` -/

theorem fs_opMacro_ckaInitA_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitA))
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
      6300000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (ckaInitAExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by decide)) qb (fun _ => True)).conseq
    (fun _ h => h)
    (fun _ g _ _ => by cases g with | inl p => exact hPt p | inr _ => trivial)
    (by
      have h1 : qb.qPtBase = 3089048 + w := heq.2.2.2.2.2.2.2.2.2.2.1
      have h2 : qb.qPtDh = 3189048 + w := heq.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [h1, h2]; clear! qb; omega)

theorem fs_opMacro_ckaInitB_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.ckaInitB))
      (fun _ (g : FsΓ Pt) => match g with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
      0 :=
  (ckaInitBExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    (fun _ => True)).conseq
    (fun _ h => h)
    (fun _ g _ _ => by cases g with | inl p => exact hPt p | inr _ => trivial)
    le_rfl

theorem fs_opMacro_ckaSend_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ : Env [.prod ckaStT BV256, .prod IdKey IdKey] =>
        match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.ckaSend))
      (fun _ (y : FsΓ Pt × Pt × Pt) =>
        (match y.1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
        (BitCodec.encode y.2.1).length ≤ 512 ∧ (BitCodec.encode y.2.2).length ≤ 512)
      9500000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (ckaSendExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by decide)) qb _).conseq
    (fun _ h => h)
    (fun _ y _ _ => ⟨by cases y.1 with | inl p => exact hPt p | inr _ => trivial,
      hPt y.2.1, hPt y.2.2⟩)
    (by
      rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, h1, _, h2, _, _, _⟩
      rw [h1, h2]; clear! qb; omega)

theorem fs_opMacro_ckaReceive_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ : Env [.prod ckaStT PtT, .prod IdKey IdKey] =>
        (match (envHd ρ).1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
        (BitCodec.encode (envHd ρ).2).length ≤ 512)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.ckaReceive))
      (fun _ (y : FsΓ Pt × Pt) =>
        (match y.1 with | .inl p => (BitCodec.encode p).length ≤ 512 | .inr _ => True) ∧
        (BitCodec.encode y.2).length ≤ 512)
      3200000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (ckaRecvExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by decide)) qb _).conseq
    (fun _ h => h)
    (fun _ y _ _ => ⟨by cases y.1 with | inl p => exact hPt p | inr _ => trivial, hPt y.2⟩)
    (by
      rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, h1, _, h2, _, _, _⟩
      rw [h1, h2]; clear! qb; omega)

theorem fs_opMacro_prngInit_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.prngInit))
      (fun _ _ => True) 0 :=
  prngInitExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) (fun _ => True)

theorem fs_opMacro_prngUp_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ : Env [.prod BV256 PtT, .prod IdKey IdKey] =>
        (BitCodec.encode (envHd ρ).2).length ≤ 512)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.prngUp))
      (fun _ _ => True) 6350000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (prngUpExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 qb _).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by
      rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩
      rw [h1, h2]; clear! qb; omega)

theorem fs_opMacro_fsInitSender_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitSender))
      (fun _ s => s.2 = 0) 0 :=
  fsInitSendExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun _ => True)

theorem fs_opMacro_fsInitReceiver_sessOK (hWin : RAMWordWindow w)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.fsInitReceiver))
      (fun _ rs => rs = (rs.1, (0, []))) 0 :=
  (fsInitRecvExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun _ => True)).conseq
    (fun _ h => h)
    (fun _ rs _ ⟨h1, h2⟩ => by rcases rs with ⟨_, _, _⟩; dsimp only at h1 h2; subst h1 h2; rfl)
    le_rfl

theorem fs_opMacro_lamI_sessOK (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun _ => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.lamI))
      (fun _ (ik : Pt) => (BitCodec.encode ik).length ≤ 512) 3100000 := by
  have hw192 := hWin.2
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (lamIExpr_ok (I := fsaeadHeaderIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by decide)) qb (fun _ => True)).conseq
    (fun _ h => h) (fun _ ik _ _ => hPt ik)
    (by
      rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, _⟩
      rw [h1]; clear! qb; omega)


/-- Concrete `CKAOp.fsSend` `SessOK` on `fsCertAns` & `fsQC` (`≤ 120000 * ℓ + 800000000`, `0 * n`). -/
theorem fs_opMacro_fsSend_sessOK (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hfin : GsuppFiniteAll (fsReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))) :
    SessOK w (aEnc ℓ Pt)
      (fsCertAnsRe ℓ w n q C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (sessDynKit hWin.1 hWin.2 RAMMacros.none hfin
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)).W
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
        pub.2.1.length ≤ fsMCap ℓ ∧ optBytesLen pub.2.2.2 ≤ fsMCap ℓ)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))).opMacro CKAOp.fsSend))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ fsLocalRawCap ℓ)
      (120000 * ℓ + 800000000) := by
  have hw0 := pos_of_ramWordWindow hWin
  have hw192 := hWin.2
  have hbc : fsLocalRawCap ℓ = 2 * ℓ + 1820 := sessOpByteCap_eq ℓ
  have hHead := fitsBytesHead_of_ramWidthOK hWin hℓ hW
    (byteCap := max (fsLocalRawCap ℓ + fsMCap ℓ + fsMCap ℓ) (fsLocalRawCap ℓ))
    (by dsimp only [fsMCap]; rw [hbc]; omega)
  generalize hqb : fsPrimQB (n := n) (q := q) hWin hPt hfin = qb
  have heq := fsPrimQB_eqs (n := n) (q := q) hWin hPt hfin qb hqb.symm
  clear hqb
  exact (fsSendExpr_fits_of_head (I := fsaeadHeaderIface ℓ Pt) (hw0 := hw0) hWin.1 hWin.2
    (fsLocalRawCap ℓ) (fsMCap ℓ) (fsMCap ℓ) (120000 * ℓ + 800000000)
    (primAnsOk_fs_opCap (ℓ := ℓ) (capNat := fsCapNat) C K Dh encPt encT decT lam hw0 (fsAnsCap ℓ q n))
    qb hHead (by
      rcases heq with ⟨hpt, hhmac, hder, haenc, hsbase, hsslope, _⟩
      rw [hpt, hhmac, hder, haenc, hsbase, hsslope, hbc]
      dsimp only [fsMCap]; clear! qb; omega)).conseq
    (fun _ h => h) (fun _ _ _ hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩) le_rfl

end ConcreteMacroCerts

end Computational.Proofs.WordRAM.Session.Fig8SimFsMacroA
