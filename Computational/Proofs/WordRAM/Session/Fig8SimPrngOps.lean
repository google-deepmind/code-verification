/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import BucketPRNGAuthDefs hooks and init appear in exported SessOK theorems
public import Computational.Proofs.ReductionDsl.SM.RedPRNG  -- proof-setup: allow-public-import RedPRNG hooks and init appear in exported SessOK theorems
public import Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK  -- proof-setup: allow-public-import adaptQVal appears in exported adaptQVal_qenc_bounds signature
public import Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers  -- proof-setup: allow-public-import Engine invariants and PureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK  -- proof-setup: allow-public-import PRNG hook budgets and prngPureAuxBundle helpers appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import Fig8SimPkg and SessAdvUnliftSimHoles target types for #45 and #46
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# PRNG Primitive, Sampler, Query, & Arithmetic `SessOK` Sub-Certificates
(`Session/Fig8SimPrngOps`, C7C-PF)

**Not trusted.** Generic `SessOK` combinators (`sessOK_withValFitsW`, `sessOK_le`), `prngBmax q`,
unconditional `Fig8Slice` word-width / `Fig8ROutBound` bridges, and closed concrete primitive op /
sampler / query / `fig8SplitIn` `SessOK` sub-certificates on `prngCertAns` / `prngQC` (`sessDynKit`)
for leaves **#45 (`redPRNGAuth`)** and **#46 (`redPRNGPriv`)**.

LEAVES: #45 (`redPRNGAuth`), #46 (`redPRNGPriv`).
-/
public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (PRNGTag prngIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Engine (Policy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G PrngG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp Env IdKey Iface Ops PlainT PtT Sig Ty atomicPureOps atomicSessionOps
  ckaStOfV ckaStT fig8HdrT fig8SmCodec fsRecvStOfV fsRecvStT fsSendStOfV fsSendStT lctOfV lctT
  lpubOfV lpubT prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8SimPrngOps

open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.Bundles (fSortCKA fig8SplitIn prngPureAuxBundle)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bv8_list_len
  encode_option_none_len encode_option_some_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.OuterDFCkaDFAdapters (encode_ckaStOfV_len_le encode_fsRecvStOfV_len_le encode_fsSendStOfV_len_eq encode_lctOfV_len_eq encode_lpubOfV_len_eq encode_nat_len_le_of_lt_pow encode_optRecv_list_len_eq encode_opt_pt_len_le fig8SmRTSer_bits_arm0_some_le_of_lct fig8SmRTSer_bits_arm2_some_eq fig8SplitIn_sessOK_sessDynKit)
open Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynFsOps (fsRecvExpr_fits_of_prim
  fsSendExpr_fits_of_prim)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8CkaAdaptersSOK (adaptQVal fig8ROutBound_arm0_of_le)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineHandlers (vrCostSum)
open Computational.Proofs.WordRAM.Session.Fig8CkaEngineSOK (CM EngineFits)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (grpTag optPtBitsLe pureOpSite)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmRTSer_bits_arm1)
open Computational.Proofs.WordRAM.Session.Fig8PrngHooksSOK (liftReC_eq_kitLiftC liftReE_eq_kitLiftE)
open Computational.Proofs.WordRAM.Session.Fig8PrngQueryCerts (prngCertAns_gsuppFiniteAll
  prngChalXQBound prngQueryMacro_sessOK_prngQC_opCap prngReI prngSampMacro_sessOK_prngQC_opCap
  toTargetPRNGTag)
open Computational.Proofs.WordRAM.Session.Fig8ProtoLen (optBytesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound
  fig8_valFitsW_qenc_of_natFieldsFit_and_fits)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (prngCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8QueryFit sessQueryMaxF8
  sessQueryMaxSlot sessQueryMaxSlot_fits_headroom48 sessSendMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (PrimQueryBnd bytesEq_work_le
  ckaInitAExpr_ok ckaInitBExpr_ok ckaRecvExpr_ok ckaSendExpr_ok eqPtExpr_ok fsInitRecvExpr_ok
  fsInitSendExpr_ok fsRecv_n_slope_exact lamIExpr_ok prngUpExpr_ok)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOpsOpCap (primAnsOk_prng_opCap
  primQueryBnd_of_sessDynKit_opCap primQueryBnd_prng_opCap)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (sessionRAMTimeMax_fits_headroom64)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap sessOpAnsCap)

/-! ## §0. Generic `SessOK` Combinators, `prngBmax`, & Unconditional `Fig8Slice` Arithmetic -/

section FoundationalCombinators

theorem SessOK.withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P cm Q B) :
    SessOK w enc A Wd P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B where
  fits := h.fits
  post ρ hp hρ y hy := ⟨h.post ρ hp hρ y hy, compFitsW_val w enc A cm ρ hρ (h.fits ρ hp hρ) y hy⟩
  dyn := h.dyn

/-- Non-dotted alias of `SessOK.withValFitsW` for explicit cross-module `open` imports. -/
theorem sessOK_withValFitsW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P cm Q B) :
    SessOK w enc A Wd P cm (fun ρ y => Q ρ y ∧ ValFitsW w enc t y) B :=
  SessOK.withValFitsW h


/-- Top-down budget weakening on `SessOK` preserving `P` and `Q` verbatim so expected types
(`Γ`, `t`, `P`, `cm`, `Q`) propagate directly into `h` before `hB` is elaborated. -/
theorem sessOK_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Wd : SiteD O I}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B₀ B : ℕ}
    (h : SessOK w enc A Wd P cm Q B₀) (hB : B₀ ≤ B) :
    SessOK w enc A Wd P cm Q B :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB


end FoundationalCombinators

section PrngCapsAndArithmetic

/-- Max skipped-key step count bound for `fsReceive B0` and `Bmax` in `EsInv` / `deliverEC` / `injectEC` (SAUD-9). -/
@[expose] def prngBmax (q : ℕ) : ℕ := (q + 1) * (maxForwardJumps + 1)

/-- Tight per-message `signalMsgEncode` / `aes256CbcEnc` byte-length cap (`2 * ℓ + 1820`). -/
@[expose] def prngRawCap (ℓ : ℕ) : ℕ := (18 * ℓ + 2 ^ 14) / 9

/-- Honest `.tr` / `.ch` message public-part byte-length cap (`sessSendMaxF8 ℓ / 9 = 4 * ℓ + 116508`,
`0 * n` slope!). -/
@[expose] def prngMCap (ℓ : ℕ) : ℕ := sessSendMaxF8 ℓ / 9

/-- Adversarial `.dl` / `.ij` wire ciphertext byte-length cap (`sessQueryMaxF8 ℓ n / 9`). -/
@[expose] def prngWLen (ℓ n : ℕ) : ℕ := sessQueryMaxF8 ℓ n / 9

/-- Decrypted `.dl` / `.ij` public-part byte-length cap (`prngWLen ℓ n + 8`). -/
@[expose] def prngMOutCap (ℓ n : ℕ) : ℕ := prngWLen ℓ n + 8

/-- Skipped-key list length cost function on compiled `RatchetReceiverState` values. -/
@[expose] def prngRsvCost {ℓ : ℕ} {Pt : Type}
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : ℕ :=
  rs.2.2.length

/-- Step-indexed sender state invariant (`ss.2 ≤ k`). -/
@[expose] def prngSsvOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (ss : (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  ss.2 ≤ k

/-- Step-indexed receiver state invariant: `lastIdx` stays bounded by
`k * (maxForwardJumps + 1)` (while individual skipped-key indices satisfy `< 2 ^ w ≤ 2 ^ 192`
directly via `ValFitsW w` from `SessOK.withValFitsW`). -/
@[expose] def prngRsvOK {ℓ : ℕ} {Pt : Type} (k : ℕ)
    (rs : (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  rs.2.1 ≤ k * (maxForwardJumps + 1)

/-- Decrypted `.dl` / `.ij` `(idx, mOut)` invariant (`idx ≤ prngBmax q` and additive conservation
`pq.length + optBytesLen ad? ≤ prngMOutCap ℓ n`). -/
@[expose] def prngRrMsgOK {Pt : Type} (q ℓ n : ℕ) (im : ℕ × CM ℓ Pt) : Prop :=
  im.1 ≤ prngBmax q ∧ im.2.1.2.1.length + optBytesLen im.2.1.2.2.2 ≤ prngMOutCap ℓ n

theorem prngBmax_eq (q : ℕ) : prngBmax q = (q + 1) * 25001 := rfl

theorem q_le_prngBmax (q : ℕ) : q ≤ prngBmax q := by
  rw [prngBmax_eq]; omega


/-- Unconditional `Fits w` headroom for `prngBmax q + 2 * maxForwardJumps + 100` across all
`64 ≤ w ≤ 192` (splits on `q + 2 < 2 ^ 24` vs `2 ^ 24 ≤ q + 2`). -/
theorem fits_prngBmax_head {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (prngBmax q + 2 * maxForwardJumps + 100) := by
  show prngBmax q + 2 * maxForwardJumps + 100 < 2 ^ w
  rw [prngBmax_eq]
  dsimp only [maxForwardJumps]
  by_cases hsmall : q + 2 < 2 ^ 24
  · have hlt64 : (q + 1) * 25001 + 2 * 25000 + 100 < 2 ^ 64 := by omega
    exact lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) hWin.1)
  · have h := sessionRAMTimeMax_fits_headroom64 hWin.1 hW
    have hbig : 2 ^ 24 ≤ q + 2 := Nat.le_of_not_lt hsmall
    have h1 : (q + 2) * 2 ^ 24 ≤ (q + 2) * (q + 2) := Nat.mul_le_mul_left (q + 2) hbig
    have h2 : (q + 1) * 25001 + 2 * 25000 + 100 < 2 ^ 48 * (q + 2) ^ 2 := by nlinarith
    exact lt_trans h2 (lt_of_le_of_lt (by omega : 2 ^ 48 * (q + 2) ^ 2 ≤
      2 ^ 50 * (q + 2) + 2 ^ 48 * (q + 2) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1)) h)

/-- Unconditional `EngineFits` instance for `#45` and `#46` whenever `qep' ≤ q + 5`, `k ≤ q`,
`π.tStar ≤ qep' + 2`, and `∀ l, π.tL = some l → l ≤ qep' + 2`. -/
theorem engineFits_of_prngSlice {ℓ w n qep q qep' k : ℕ} {π : Policy}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hqep' : qep' ≤ q + 5) (hk : k ≤ q)
    (htStar : π.tStar ≤ qep' + 2) (htL : ∀ l, π.tL = some l → l ≤ qep' + 2) :
    EngineFits w (q + 1) 3 qep' k maxForwardJumps (prngBmax q) π := by
  have hB := fits_prngBmax_head hWin hW
  have hB_eq := prngBmax_eq q
  have hq_le_B : q ≤ prngBmax q := q_le_prngBmax q
  have hmfj : maxForwardJumps = 25000 := rfl
  refine
    { hw64 := hWin.1
      hL := lt_of_le_of_lt (by omega) hB
      hk := lt_of_le_of_lt (by omega) hB
      hEpΔ := lt_of_le_of_lt (by omega) hB
      hMaxAcc := lt_of_le_of_lt (by omega) hB
      htStar := lt_of_le_of_lt (by omega) hB
      htL := fun l hl => lt_of_le_of_lt (by have := htL l hl; omega) hB }

/-- Word-width headroom for `Fig8CkaOpLift.fsSendExpr_sessOK` at `(prngRawCap ℓ, prngMCap ℓ)`. -/
theorem fits_prngSend_opLift {ℓ w : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (9 * prngRawCap ℓ + 1) ∧
    Fits w (opFitsK * w * (1 + ((prngRawCap ℓ + 31) / 32 + 1) + (w + 1) +
      ((prngRawCap ℓ + 31) / 32 + 1) + 4)) := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hraw : prngRawCap ℓ = 2 * ℓ + 1820 := by dsimp only [prngRawCap]; omega
  refine ⟨?_, ?_⟩
  · show 9 * prngRawCap ℓ + 1 < 2 ^ w
    exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hw64)
  · show opFitsK * w * (1 + ((prngRawCap ℓ + 31) / 32 + 1) + (w + 1) +
      ((prngRawCap ℓ + 31) / 32 + 1) + 4) < 2 ^ w
    dsimp only [opFitsK]
    have hk : 1 + ((prngRawCap ℓ + 31) / 32 + 1) + (w + 1) +
        ((prngRawCap ℓ + 31) / 32 + 1) + 4 ≤ 200000 := by omega
    have hmul : 16 * w * (1 + ((prngRawCap ℓ + 31) / 32 + 1) + (w + 1) +
        ((prngRawCap ℓ + 31) / 32 + 1) + 4) ≤ 16 * 192 * 200000 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 16 hw192) hk
    exact lt_of_le_of_lt hmul
      (lt_of_lt_of_le (by norm_num : 16 * 192 * 200000 < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) hw64))

/-- Word-width headroom bundle for `fsRecvExpr_sessOK`, `eqEExpr_sessOK_asym`, and
`eqMExpr_sessOK_asym` at `(prngRawCap ℓ, prngMCap ℓ, prngWLen ℓ n, prngMOutCap ℓ n)`. -/
theorem fits_prngRecv_and_eq {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (8 * ℓ) ∧
    Fits w (9 * (prngWLen ℓ n + 8) + 1) ∧
    Fits w (opFitsK * w * (2 * ((prngWLen ℓ n + 8 + 31) / 32 + 1) + 8)) ∧
    Fits w (opFitsK * w * (4 * ((prngWLen ℓ n + 8 + 31) / 32 + 1) + 20)) ∧
    Fits w (opFitsK * w * (1 + ((prngWLen ℓ n + 8 + 31) / 32 + 1) +
      ((prngWLen ℓ n + 8 + 31) / 32 + 1) + 1 + 1)) ∧
    Fits w (opFitsK * w * (1 + ((prngRawCap ℓ + 31) / 32 + 1) +
      ((prngWLen ℓ n + 31) / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + 2 * (ℓ / 32 + 1) + 2)) ∧
    Fits w (opFitsK * w * (1 + ((prngMOutCap ℓ n + 31) / 32 + 1) +
      ((prngMCap ℓ + 31) / 32 + 1) + 2)) := by
  have hslot := sessQueryMaxSlot_fits_headroom48 hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  have h9w : 9 * prngWLen ℓ n ≤ 2 * n + 36 * ℓ + 2 ^ 22 := by
    dsimp only [prngWLen, sessQueryMaxF8]; omega
  have hraw : prngRawCap ℓ = 2 * ℓ + 1820 := by dsimp only [prngRawCap]; omega
  have hmcap : prngMCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [prngMCap, sessSendMaxF8]; omega
  have hmout : prngMOutCap ℓ n = prngWLen ℓ n + 8 := rfl
  have hbound : ∀ K : ℕ, K ≤ 64 * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) →
      Fits w (opFitsK * w * K) := fun K hK => by
    show opFitsK * w * K < 2 ^ w
    have h1 : 16 * w * K ≤ 1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
      nlinarith
    exact lt_of_le_of_lt (by dsimp only [opFitsK]; exact h1) hslot
  refine ⟨?_, ?_, hbound _ ?_, hbound _ ?_, hbound _ ?_, hbound _ ?_, hbound _ ?_, hbound _ ?_⟩
  · show 8 * ℓ < 2 ^ w
    exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) hw64)
  · show 9 * (prngWLen ℓ n + 8) + 1 < 2 ^ w
    have hle : 9 * (prngWLen ℓ n + 8) + 1 ≤
        1024 * w * (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) := by
      dsimp only [sessQueryMaxSlot]
      have hw1 : 1 ≤ 1024 * w := by omega
      nlinarith
    exact lt_of_le_of_lt hle hslot
  all_goals
    dsimp only [sessQueryMaxSlot]
    omega

/-- `fig8QinOf Pt ℓ w n` implies `ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t)`. -/
theorem fig8QinOf_valFitsW {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ t, fig8QinOf Pt ℓ w n t →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  intro t ht
  obtain ⟨hnf, hlen⟩ := fig8QinOf_hQin t ht
  have hfitQ : Fits w (sessQueryMaxF8 ℓ n) :=
    Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8_hQMaxFit hWin hℓ hW
  exact fig8_valFitsW_qenc_of_natFieldsFit_and_fits t hnf (lt_of_le_of_lt hlen hfitQ)

/-- Wire-query payload extraction: `fig8QinOf Pt ℓ w n t` projects through
`adaptQVal ((fig8SmCodec ℓ Pt).qenc t)` into `prngMCap ℓ` on `.tr`/`.ch` (`0 * n` slope!) and
`(optPtBitsLe 512, prngWLen ℓ n)` on `.dl`/`.ij`. -/
theorem adaptQVal_qenc_bounds {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t : (Fig8G Pt ℓ).Domain) (ht : fig8QinOf Pt ℓ w n t) :
    match adaptQVal ((fig8SmCodec ℓ Pt).qenc t) with
    | .inl (.inl (.inl (.inl x))) =>
        (x.2.1.1.2.1.length ≤ prngMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ prngMCap ℓ) ∧ True
    | .inl (.inl (.inl (.inr x))) =>
        (x.2.1.1.2.1.length ≤ prngMCap ℓ ∧ optBytesLen x.2.1.1.2.2.2 ≤ prngMCap ℓ) ∧
        (x.2.2.1.1.2.1.length ≤ prngMCap ℓ ∧ optBytesLen x.2.2.1.1.2.2.2 ≤ prngMCap ℓ) ∧ True
    | .inl (.inl (.inr x)) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ prngWLen ℓ n
    | .inl (.inr x) => optPtBitsLe 512 x.2.1.2 ∧ x.2.2.2.1.1.length ≤ prngWLen ℓ n
    | .inr _ => True := by
  have hfit := ht.2
  have hptOpt : ∀ o : Option Pt, optPtBitsLe 512 o := by
    intro o; cases o with | none => trivial | some p => exact hPt p
  rcases t with (((⟨p, m, r⟩ | ⟨p, m0, m1, r⟩) | ⟨p, hdr, ct⟩) | ⟨p, hdr, ct⟩) | p
  · dsimp only [fig8QueryFit] at hfit
    rcases m with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
    have henc : 9 * (pq.length + optBytesLen ad?) ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inl (p, ((⟨pn, pq, salt, ad?⟩, pl), r))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change 9 * (pq.length + optBytesLen ad?) ≤
        (false :: false :: false :: false ::
          (BitCodec.encode p ++ (((BitCodec.encode pn ++ (BitCodec.encode pq ++
            (BitCodec.encode salt ++ BitCodec.encode ad?))) ++ BitCodec.encode pl) ++
              BitCodec.encode r))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      cases ad? with
      | none => rw [encode_option_none_len]; dsimp only [optBytesLen]; omega
      | some ad => rw [encode_option_some_len, encode_bv8_list_len]; dsimp only [optBytesLen]; omega
    have hsum : pq.length + optBytesLen ad? ≤ prngMCap ℓ := by dsimp only [prngMCap]; omega
    change (pq.length ≤ prngMCap ℓ ∧ optBytesLen ad? ≤ prngMCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, trivial⟩
  · dsimp only [fig8QueryFit] at hfit
    rcases m0 with ⟨⟨pn0, pq0, salt0, ad0?⟩, pl0⟩
    rcases m1 with ⟨⟨pn1, pq1, salt1, ad1?⟩, pl1⟩
    have henc : 9 * (pq0.length + optBytesLen ad0?) + 9 * (pq1.length + optBytesLen ad1?) ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr
          (p, ((⟨pn0, pq0, salt0, ad0?⟩, pl0), ((⟨pn1, pq1, salt1, ad1?⟩, pl1), r)))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change _ ≤
        (false :: false :: false :: true ::
          (BitCodec.encode p ++ ((((BitCodec.encode pn0 ++ (BitCodec.encode pq0 ++
            (BitCodec.encode salt0 ++ BitCodec.encode ad0?))) ++ BitCodec.encode pl0) ++
            (((BitCodec.encode pn1 ++ (BitCodec.encode pq1 ++
              (BitCodec.encode salt1 ++ BitCodec.encode ad1?))) ++ BitCodec.encode pl1) ++
                BitCodec.encode r))))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      cases ad0? <;> cases ad1? <;>
        simp only [encode_option_none_len, encode_option_some_len, encode_bv8_list_len, optBytesLen] <;>
        omega
    have h0 : pq0.length + optBytesLen ad0? ≤ prngMCap ℓ := by dsimp only [prngMCap]; omega
    have h1 : pq1.length + optBytesLen ad1? ≤ prngMCap ℓ := by dsimp only [prngMCap]; omega
    change (pq0.length ≤ prngMCap ℓ ∧ optBytesLen ad0? ≤ prngMCap ℓ) ∧
      (pq1.length ≤ prngMCap ℓ ∧ optBytesLen ad1? ≤ prngMCap ℓ) ∧ True
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
  · dsimp only [fig8QueryFit] at hfit
    rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : 9 * ser.length ≤
        (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p, (hdr, (idx, ⟨⟨ser, tag⟩, salt⟩))))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change 9 * ser.length ≤
        (false :: false :: true ::
          (BitCodec.encode p ++ (BitCodec.encode hdr ++
            (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
              BitCodec.encode salt))))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      omega
    refine ⟨hptOpt hdr.2, ?_⟩
    dsimp only [ReductionDsl.fig8CtV, ReductionDsl.lctV, ReductionDsl.wireSaltCtV, prngWLen]
    omega
  · dsimp only [fig8QueryFit] at hfit
    rcases ct with ⟨idx, ⟨ser, tag⟩, salt⟩
    have henc : 9 * ser.length ≤
        (BitCodec.encode (Sum.inl (Sum.inr (p, (hdr, (idx, ⟨⟨ser, tag⟩, salt⟩)))) :
          (Fig8G Pt ℓ).Domain)).length := by
      change 9 * ser.length ≤
        (false :: true ::
          (BitCodec.encode p ++ (BitCodec.encode hdr ++
            (BitCodec.encode idx ++ ((BitCodec.encode ser ++ BitCodec.encode tag) ++
              BitCodec.encode salt))))).length
      simp only [List.length_cons, List.length_append, encode_bv8_list_len]
      omega
    refine ⟨hptOpt hdr.2, ?_⟩
    dsimp only [ReductionDsl.fig8CtV, ReductionDsl.lctV, ReductionDsl.wireSaltCtV, prngWLen]
    omega
  · exact trivial

/-! ### `k = 192` (`< 2 ^ 192`) `Fig8ROutBound` Bridges (Unconditional via `ValFitsW w` + `w ≤ 192`!) -/

private theorem prngRawCap_eq (ℓ : ℕ) : prngRawCap ℓ = 2 * ℓ + 1820 := by
  dsimp only [prngRawCap]; omega

private theorem arm0_lt192_arith (ℓ : ℕ) :
    9 * (2 * ℓ + 1820) + 710 + (2 * 192 + 512 + 6) ≤ 48 * ℓ + 2 ^ 26 := by
  have h26 : (2 ^ 26 : ℕ) = 67108864 := by norm_num
  rw [h26]; omega

/-- Arm 0 `Fig8ROutBound` under `< 2 ^ 192` nat bounds (directly from `ValFitsW w` + `w ≤ 192`,
zero `< 2 ^ 60` assumption!). -/
theorem fig8ROutBound_arm0_lt192 {ℓ w n q ep : ℕ} {Pt : Type} [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (t? : Option Pt) (lc : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (hep : ep < 2 ^ 192) (hi : lc.1 < 2 ^ 192) (hlen : lc.2.1.1.length ≤ prngRawCap ℓ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl (some ((ep, t?), lc))) := by
  rcases lc with ⟨i, ⟨ct, tag⟩, salt⟩
  dsimp only at hi hlen
  apply fig8ROutBound_arm0_of_le
  have hlc : (BitCodec.encode (lctOfV (ℓ := ℓ) (Pt := Pt) (i, ((ct, tag), salt)))).length ≤
      9 * prngRawCap ℓ + 710 := by
    rw [encode_lctOfV_len_eq]
    have hi192 := encode_nat_len_le_of_lt_pow hi
    omega
  have h0 := fig8SmRTSer_bits_arm0_some_le_of_lct (ℓ := ℓ) (Pt := Pt) w t? hep hPt hlc
  rw [prngRawCap_eq ℓ] at h0
  exact h0.trans (arm0_lt192_arith ℓ)

/-- Arm 1 `Fig8ROutBound` on accepted `.inr (ep, (i, mo'))` under `< 2 ^ 192` nat bounds and
additive conservation `pq.length + optBytesLen ad? ≤ prngMOutCap ℓ n`. -/
theorem fig8ROutBound_arm1_accepted_lt192 {ℓ w n q ep i : ℕ} {Pt : Type} [BitCodec Pt]
    (mo' : Option (CM ℓ Pt))
    (hep : ep < 2 ^ 192) (hi : i < 2 ^ 192)
    (hm : ∀ m', mo' = some m' → m'.1.2.1.length + optBytesLen m'.1.2.2.2 ≤ prngMOutCap ℓ n) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl (some (.inr (ep, (i, mo')))))) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm1]
  have hepL := encode_nat_len_le_of_lt_pow hep
  have hiL := encode_nat_len_le_of_lt_pow hi
  cases mo' with
  | none =>
      change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++ [false]))).length ≤ _
      rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
        List.length_singleton]
      have hc : 2 + (388 + (388 + 1)) ≤ 2 ^ 26 := by norm_num
      omega
  | some m' =>
      rcases m' with ⟨⟨pn, pq, salt, ad?⟩, pl⟩
      have hsum : pq.length + optBytesLen ad? ≤ prngWLen ℓ n + 8 := hm _ rfl
      change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode i ++
          (true :: (BitCodec.encode (lpubOfV (ℓ := ℓ) (Pt := Pt) (pn, (pq, (salt, ad?)))) ++
            BitCodec.encode pl))))).length ≤ _
      rw [List.length_cons, List.length_cons, List.length_append, List.length_append,
        List.length_cons, List.length_append, encode_lpubOfV_len_eq, encode_plain_len]
      have h9w : 9 * prngWLen ℓ n ≤ 2 * n + 36 * ℓ + 2 ^ 22 := by
        dsimp only [prngWLen, sessQueryMaxF8]; omega
      have hc : 2 ^ 22 + 9 * 8 + 1500 ≤ 2 ^ 26 := by norm_num
      cases ad? <;> (dsimp only [optBytesLen] at hsum ⊢; omega)

/-- Arm 2 `Fig8ROutBound` under `< 2 ^ 192` nat bounds (directly from `ValFitsW w` + `w ≤ 192`!)
and `vrCostSum prngRsvCost tc vrTbl ≤ (q + 2) * 50000` (`647` fixed bits/epoch + `645`
bits/skipped-key, `8×` below `2 ^ 28 * (q + 2)`!). -/
theorem fig8ROutBound_arm2_lt192 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    {p : Bool} {rk : BitVec 256}
    {vs? : Option (fsSendStT (ℓ := ℓ) (Pt := Pt)).denote}
    {vrTbl : ℕ → Option (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote}
    {γv : (ckaStT (ℓ := ℓ) (Pt := Pt)).denote} {cur? : Option Pt} {tc : ℕ}
    (hPt : ∀ x : Pt, (BitCodec.encode x).length ≤ 512)
    (hvs : ∀ ss, vs? = some ss → ss.2 < 2 ^ 192)
    (htcBound : tc ≤ 2 * q + 4)
    (htc192 : tc < 2 ^ 192)
    (hNat : ∀ k ≤ tc, ∀ rck ri sk, vrTbl k = some (rck, (ri, sk)) →
      ri < 2 ^ 192 ∧ ∀ e ∈ sk, e.1 < 2 ^ 192)
    (hSkSum : vrCostSum prngRsvCost tc vrTbl ≤ (q + 2) * 50000) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q
      (.inr (.inr (some (p, (rk, (vs?, (vrTbl, (γv, (cur?, tc))))))))) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm2_some_eq]
  have hvsLen : (BitCodec.encode (vs?.map fsSendStOfV)).length ≤ 645 := by
    cases vs? with
    | none => rw [Option.map_none, encode_option_none_len]; omega
    | some ss =>
        rw [Option.map_some, encode_option_some_len]
        rcases ss with ⟨ck, idx⟩
        rw [encode_fsSendStOfV_len_eq]
        have hi := encode_nat_len_le_of_lt_pow (show idx < 2 ^ 192 from hvs (ck, idx) rfl)
        omega
  have hcka : (BitCodec.encode (ckaStOfV γv)).length ≤ 513 :=
    (encode_ckaStOfV_len_le (ℓ := ℓ) hPt γv).trans (by norm_num)
  have hcur : (BitCodec.encode cur?).length ≤ 513 := encode_opt_pt_len_le hPt cur?
  have htcLen := encode_nat_len_le_of_lt_pow htc192
  have hvr : (BitCodec.encode (((List.range (tc + 1)).map vrTbl).map
      (Option.map fsRecvStOfV))).length ≤
      1 + 647 * (tc + 1) + 645 * vrCostSum prngRsvCost tc vrTbl := by
    rw [encode_optRecv_list_len_eq]
    have haux : ∀ ks : List ℕ, (∀ k ∈ ks, k ≤ tc) →
        (((ks.map vrTbl).map (Option.map fsRecvStOfV)).map
            fun o => 1 + (BitCodec.encode o).length).sum ≤
          647 * ks.length +
            645 * (ks.map fun k => match vrTbl k with | none => 0 | some rs => rs.2.2.length).sum := by
      intro ks hks
      induction ks with
      | nil => simp
      | cons k tl ih =>
          have htl := ih (fun x hx => hks x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          cases hk : vrTbl k with
          | none =>
              simp only [Option.map_none]
              rw [encode_option_none_len]; omega
          | some rs =>
              rcases rs with ⟨rck, ri, sk⟩
              simp only [Option.map_some]
              rw [encode_option_some_len]
              obtain ⟨hri, hsk⟩ := hNat k (hks k List.mem_cons_self) rck ri sk hk
              have hrec := encode_fsRecvStOfV_len_le (ℓ := ℓ) (Pt := Pt) rck ri sk hri hsk
              omega
    have h := haux (List.range (tc + 1)) (fun k hk => by rw [List.mem_range] at hk; omega)
    have hEq : ((List.range (tc + 1)).map
        fun k => match vrTbl k with | none => 0 | some rs => rs.2.2.length).sum =
        vrCostSum prngRsvCost tc vrTbl := by
      dsimp only [vrCostSum, prngRsvCost]
      congr 1
      apply List.map_congr_left
      intro k _
      cases vrTbl k <;> rfl
    rw [List.length_range, hEq] at h
    omega
  have h1 : 647 * (tc + 1) ≤ 647 * (2 * q + 5) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 645 * vrCostSum prngRsvCost tc vrTbl ≤ 645 * ((q + 2) * 50000) :=
    Nat.mul_le_mul_left _ hSkSum
  have hc : 647 * 2 + 645 * 50000 ≤ 2 ^ 28 := by norm_num
  have hc0 : 1 + 1 + 256 + 645 + (1 + 647 * 5 + 645 * 100000) + 513 + 513 + 388 ≤ 2 ^ 28 * 2 := by
    norm_num
  omega

end PrngCapsAndArithmetic

/-! ## §1. Closed Concrete Primitive Op, Sampler, Query, & `fig8SplitIn` `SessOK` Sub-Certificates
(`prngCertAns` / `prngQC`, Req 2) -/

section PrngPrimitiveSubCerts

/-- `prngCertAns` typed directly on `prngReI` (`AnsPred` is `@[expose]`, so definitionally equal to
`prngCertAns`, while keeping `reSampI` syntactic for instant unification in `SessOK` combinators). -/
abbrev prngReAns {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    AnsPred (prngReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  prngCertAns (ℓ := ℓ) C K Dh encPt encT decT lam

/-- Concrete `sessDynKit` `SiteD` table for `prngTargetIface ℓ Pt` and `prngQC` at `RAMMacros.none`. -/
@[expose] noncomputable def prngSiteD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (prngReI ℓ w Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin)) :=
  (sessDynKit hWin.1 hWin.2 RAMMacros.none
    (prngCertAns_gsuppFiniteAll hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)))
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W

private noncomputable def prngQB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    PrimQueryBnd C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) :=
  primQueryBnd_prng_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (pos_of_ramWordWindow hWin) hWin.1 hWin.2
    (A := prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
    (prngCertAns_gsuppFiniteAll hLawfulPt
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)))
    (fun p => (hPt p).trans (by norm_num))

private theorem prngQB_eqs {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {qb : PrimQueryBnd C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (pos_of_ramWordWindow hWin) (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)}
    (hqbEq : qb = prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam) :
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
    qb.qPtEq = 3239048 + w ∧
    qb.qSamplePt = 3089048 + w := by
  subst hqbEq
  dsimp only [prngQB, primQueryBnd_prng_opCap, primQueryBnd_of_sessDynKit_opCap, sessOpAnsCap]
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Closed `fsSend` dynamic site budget on `prngSiteD` (`0 * n` slope!). -/
@[expose] def prngFsSendBudget (ℓ : ℕ) : ℕ := 130000 * ℓ + 350000000

/-- Closed `fsReceive B0` dynamic site budget on `prngSiteD` (`490 * n ≤ 500 * n ≤ 600 * n` slope!). -/
@[expose] def prngFsRecvBudget (ℓ n : ℕ) : ℕ := 500 * n + 80000 * ℓ + 200000000000


/-- Concrete **`fig8SplitIn` `SessOK`** on `prngCertAns` / `prngQC` (`B = 560000`). -/
theorem fig8SplitIn_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) {P : Env [.unit] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam))
      (fun _ y => y = ((), (idOf .A, idOf .B))) 560000 := by
  rw [liftReE_eq_kitLiftE]
  exact (fig8SplitIn_sessOK_sessDynKit C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
    hWin.1 hWin.2 RAMMacros.none idOf (prngCertAns_gsuppFiniteAll hLawfulPt _)
    (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).conseq
    (fun _ _ => trivial) (fun _ _ _ h => h) le_rfl

/-! ### Closed Concrete `CKASamp` & `PRNGTag` Sub-Certificates -/

private theorem prngSampMacro_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (s : CKASamp)
    {P : Env [mapTy (fSortCKA ℓ Pt)
      ((prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) sampBV).smp.sDom s),
      .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro s))
      (fun _ _ => True) (match s with | .i => 154800 | _ => 6) := by
  rw [liftReC_eq_kitLiftC]
  have hw192 := hWin.2
  exact (prngSampMacro_sessOK_prngQC_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hWin.1 hWin.2 RAMMacros.none hLawfulPt hPt idOf B0 sampBV (K_b := 512) (N_b := 0) le_rfl s).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) (by cases s <;> dsimp only <;> omega)

theorem prngSamp_k_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro .k))
      (fun _ _ => True) 6 :=
  prngSampMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .k

theorem prngSamp_bit_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro .bit))
      (fun _ _ => True) 6 :=
  prngSampMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .bit

theorem prngSamp_kc_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro .kc))
      (fun _ _ => True) 6 :=
  prngSampMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .kc

theorem prngSamp_ccoins_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).sampMacro .ccoins))
      (fun _ _ => True) 6 :=
  prngSampMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .ccoins

private theorem prngQueryMacro_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : PRNGTag)
    {P : Env [mapTy (fSortCKA ℓ Pt)
      ((prngIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) sampBV).dom g),
      .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro g))
      (fun _ _ => True) 800000 := by
  rw [liftReC_eq_kitLiftC]
  have hw192 := hWin.2
  exact (prngQueryMacro_sessOK_prngQC_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hWin.1 hWin.2 RAMMacros.none hLawfulPt hPt idOf B0 sampBV (K_b := 256) (N_b := 0) le_rfl g).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (by cases g <;> dsimp only [toTargetPRNGTag, prngChalXQBound, ckaPrngAnsCap] <;> omega)

theorem prngQuery_process_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.opt PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .process))
      (fun _ _ => True) 800000 :=
  prngQueryMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .process

theorem prngQuery_challPrng_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.opt PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .challPrng))
      (fun _ _ => True) 800000 :=
  prngQueryMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .challPrng

theorem prngQuery_challPrf_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .challPrf))
      (fun _ _ => True) 800000 :=
  prngQueryMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .challPrf

theorem prngQuery_corr_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).queryMacro .corr))
      (fun _ _ => True) 800000 :=
  prngQueryMacro_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV .corr

/-! ### Closed Concrete `CKAOp` Sub-Certificates & Engine Site Helpers -/

theorem prngSiteD_pure_lit_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let Wd := prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bytesLit 32 [])) () ≤ 50000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.u64Lit 0#64)) () ≤ 10000 ∧
    Wd.f (pureOpSite C K Dh encPt encT decT lam (.bv256Lit 0#256)) () ≤ 10000 ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u32Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .u64Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .bv256Eq) p ≤ 10000) ∧
    (∀ p, Wd.f (pureOpSite C K Dh encPt encT decT lam .plainEq) p ≤ 130 * ℓ + 10000) ∧
    (∀ p q : Pt, Wd.q (grpTag C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) .ptEq) (p, q) ≤
      3250000) := by
  dsimp only
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have hq := (prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear hqb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p q => (qb.ok_ptEq (p, q)).trans (by rw [hq]; omega)⟩
  · exact (qb.ok_pure (.bytesLit 32 []) ()).trans (by
      rw [show (atomicPureOps ℓ Pt).cost (.bytesLit 32 []) = 32 from rfl,
        show compSz (ℓ := ℓ) (Pt := Pt) w (.bytesLit 32 []) () = 2 from by
          simp only [compSz, Ops.ioW, ReductionDsl.AtomicPureOp.eval, Ty.io, ReductionDsl.AtomicSort.io, List.length_nil]]
      clear! qb; omega)
  · exact (qb.ok_pure (.u64Lit 0#64) ()).trans (by clear! qb; change 1377 * 2 + 1377 * 2 ≤ 10000; omega)
  · exact (qb.ok_pure (.bv256Lit 0#256) ()).trans (by clear! qb; change 1377 * 2 + 1377 * 2 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .u32Eq p).trans (by clear! qb; change 1377 * 1 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .u64Eq p).trans (by clear! qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .bv256Eq p).trans (by clear! qb; change 1377 * 2 + 1377 * 4 ≤ 10000; omega)
  · intro p; exact (qb.ok_pure .plainEq p).trans (by
      clear! qb; change 1377 * (ℓ / 32 + 2) + 1377 * ((1 + (ℓ / 32 + 1) + (ℓ / 32 + 1)) + 1) ≤ 130 * ℓ + 10000; omega)

theorem prngSiteD_bytesEq_ser_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x y : List (BitVec 8)) (hx : x.length ≤ prngRawCap ℓ) :
    (prngSiteD (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam).f
      (pureOpSite (ℓ := ℓ) C K Dh encPt encT decT lam (.bytesEq 32 32))
      ((x, y) : List (BitVec 8) × List (BitVec 8)) ≤ 44 * ℓ + 130000 := by
  have hb := bytesEq_work_le (prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam) x y
  have hdiv : min x.length y.length / w ≤ prngRawCap ℓ / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_left _ _).trans hx)).trans (Nat.div_le_div_left hWin.1 (by decide))
  have hraw : prngRawCap ℓ = 2 * ℓ + 1820 := by dsimp only [prngRawCap]; omega
  exact hb.trans (by omega)

theorem prngSiteD_bytesEq_msg_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (x y : List (BitVec 8)) (hy : y.length ≤ prngMCap ℓ) :
    (prngSiteD (ℓ := ℓ) hWin hLawfulPt C K Dh encPt encT decT lam).f
      (pureOpSite (ℓ := ℓ) C K Dh encPt encT decT lam (.bytesEq 32 32))
      ((x, y) : List (BitVec 8) × List (BitVec 8)) ≤ 87 * ℓ + 2600000 := by
  have hb := bytesEq_work_le (prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam) x y
  have hdiv : min x.length y.length / w ≤ prngMCap ℓ / 64 :=
    (Nat.div_le_div_right ((Nat.min_le_right _ _).trans hy)).trans (Nat.div_le_div_left hWin.1 (by decide))
  have hmcap : prngMCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [prngMCap, sessSendMaxF8]; omega
  exact hb.trans (by omega)

theorem ckaOp_ckaInitA_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [BV256, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .ckaInitA))
      (fun _ _ => True) 6500000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (ckaInitAExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by norm_num)) qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, h1, _, h2, _⟩; rw [h1, h2]; clear! qb; omega)

theorem ckaOp_ckaInitB_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [BV256, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .ckaInitB))
      (fun _ _ => True) 0 :=
  ckaInitBExpr_ok P

theorem ckaOp_ckaSend_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.prod ckaStT BV256, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .ckaSend))
      (fun _ _ => True) 9600000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (ckaSendExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by norm_num)) qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, h1, _, h2, _⟩; rw [h1, h2]; clear! qb; omega)

theorem ckaOp_ckaReceive_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.prod ckaStT PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .ckaReceive))
      (fun _ _ => True) 3200000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (ckaRecvExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by norm_num)) qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, h1, _, h2, _⟩; rw [h1, h2]; clear! qb; omega)

theorem ckaOp_prngUp_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.prod BV256 PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .prngUp))
      (fun _ _ => True) 6400000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (prngUpExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩; rw [h1, h2]; clear! qb; omega)

theorem ckaOp_fsInitSender_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [BV256, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .fsInitSender))
      (fun _ s => s.2 = 0) 0 :=
  fsInitSendExpr_ok hWin.1 P

theorem ckaOp_fsInitReceiver_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [BV256, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .fsInitReceiver))
      (fun _ s => s.2.1 = 0 ∧ s.2.2 = []) 0 :=
  fsInitRecvExpr_ok hWin.1 P

theorem ckaOp_lamI_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.unit, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .lamI))
      (fun _ _ => True) 3100000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (lamIExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin)
    hWin.1 (fun p => (hPt p).trans (by norm_num)) qb P).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, h1, _⟩; rw [h1]; clear! qb; omega)

theorem ckaOp_eqT_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.prod PtT PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .eqT))
      (fun _ _ => True) 3250000 := by
  have hw192 := hWin.2
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact (eqPtExpr_ok (I := prngTargetIface ℓ Pt) (hw0 := pos_of_ramWordWindow hWin) qb P).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial)
    (by rcases heq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩; rw [h1]; clear! qb; omega)

theorem ckaOp_eqI_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {P : Env [.prod PtT PtT, .prod IdKey IdKey] → Prop} :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam) P
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .eqI))
      (fun _ _ => True) 3250000 :=
  ckaOp_eqT_sessOK_prngQC hWin hLawfulPt hPt C K Dh encPt encT decT idOf lam B0 sampBV

/-- **Op 13/16 (`CKAOp.fsSend`)** closed `SessOK` on `prngCertAns` / `prngQC` across all `64 ≤ w ≤ 192`. -/
theorem ckaOp_fsSend_sessOK_prngQC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (sampBV : ProbComp (BitVec 256)) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env [.prod fsSendStT (.prod fig8HdrT (.prod lpubT PlainT)), .prod IdKey IdKey] =>
        let (ss, hdr, pub, _) := envHd ρ
        Fits w (ss.2 + 1) ∧ optPtBitsLe 512 hdr.2 ∧
        pub.2.1.length ≤ prngMCap ℓ ∧ optBytesLen pub.2.2.2 ≤ prngMCap ℓ)
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 sampBV).opMacro .fsSend))
      (fun ρ res =>
        res.1.2 = (envHd ρ).1.2 + 1 ∧ res.2.1 = (envHd ρ).1.2 + 1 ∧
        res.2.2.1.1.length ≤ prngRawCap ℓ ∧ res.2.2.2 = (envHd ρ).2.2.1.2.2.1)
      (prngFsSendBudget ℓ) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  obtain ⟨hRawFits, hIoBytes⟩ := fits_prngSend_opLift hWin hℓ
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact fsSendExpr_fits_of_prim (I := prngTargetIface ℓ Pt) (hw0 := hw0) hWin.1 hWin.2
    (prngRawCap ℓ) (prngMCap ℓ) (prngMCap ℓ) (prngFsSendBudget ℓ)
    (primAnsOk_prng_opCap (ℓ := ℓ) (w := w) (capChal := ckaPrngAnsCap) C K Dh encPt encT decT lam hw0)
    qb hRawFits hIoBytes (by
      rcases heq with ⟨hpt, hhmac, hder, haenc, hsbase, hsslope, _⟩
      rw [hpt, hhmac, hder, haenc, hsbase, hsslope, prngRawCap_eq]
      have hmcap : prngMCap ℓ ≤ 4 * ℓ + 116509 := by dsimp only [prngMCap, sessSendMaxF8]; omega
      dsimp only [prngFsSendBudget]; clear! qb; omega)

/-- **Op 14/16 (`CKAOp.fsReceive (prngBmax q)`)** closed `SessOK` on `prngCertAns` / `prngQC`
across all `64 ≤ w ≤ 192` (`≤ 490 * n ≤ 500 * n ≤ 600 * n` slope). -/
theorem ckaOp_fsReceive_sessOK_prngQC {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (sampBV : ProbComp (BitVec 256)) :
    SessOK w (aEnc ℓ Pt) (prngReAns (ℓ := ℓ) hWin C K Dh encPt encT decT lam)
      (prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam)
      (fun ρ : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] =>
        let (rs, hdr, (_, wsc)) := envHd ρ
        Fits w (rs.2.1 + maxForwardJumps + 1) ∧ Fits w (prngBmax q + maxForwardJumps) ∧
        wsc.1.1.length ≤ prngWLen ℓ n ∧ optPtBitsLe 512 hdr.2)
      (liftReE C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) (pos_of_ramWordWindow hWin)
        ((prngPureAuxBundle ℓ Pt C Dh encPt encT idOf lam (prngBmax q) sampBV).opMacro
          (.fsReceive (prngBmax q))))
      (fun ρ res => ∀ rs' i' pub m, res = some (rs', (i', (pub, m))) →
        rs'.2.1 ≤ (envHd ρ).1.2.1 + maxForwardJumps + 1 ∧
        rs'.2.2.length ≤ min (prngBmax q) (envHd ρ).1.2.2.length + maxForwardJumps ∧
        i' ≤ prngBmax q ∧
        pub.2.1.length + optBytesLen pub.2.2.2 ≤ (envHd ρ).2.2.2.1.1.length + 8)
      (prngFsRecvBudget ℓ n) := by
  have hw0 := pos_of_ramWordWindow hWin; have hw192 := hWin.2
  have hB0Head := fits_prngBmax_head hWin hW
  obtain ⟨hℓFit, hWLenFit, hIoApp, hIoParse, hIoBytesEq, _⟩ := fits_prngRecv_and_eq hWin hℓ hW
  generalize hqb : prngQB (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam = qb
  have heq := prngQB_eqs (ℓ := ℓ) hWin hLawfulPt hPt C K Dh encPt encT decT lam hqb.symm; clear hqb
  exact fsRecvExpr_fits_of_prim (I := prngTargetIface ℓ Pt) (hw0 := hw0) hWin.1 hWin.2
    (prngBmax q) (prngBmax q) (prngWLen ℓ n) (prngFsRecvBudget ℓ n) qb
    (lt_of_le_of_lt (by omega) hB0Head) (lt_of_le_of_lt (by dsimp only [maxForwardJumps]; omega) hB0Head)
    (lt_of_le_of_lt (by omega) hB0Head) hℓFit hWLenFit hIoApp hIoParse hIoBytesEq (by
      rcases heq with ⟨hpt, hhmac, hder, _, _, _, hmacB, hmacS, hadecB, hadecS, _⟩
      rw [hpt, hhmac, hder, hmacB, hmacS, hadecB, hadecS]; clear! qb
      have hSlope :
          1377 * (10 * (prngWLen ℓ n / 32)) + 1377 * ((prngWLen ℓ n + 8) / w) +
            (873 + max 873 873) * (prngWLen ℓ n + 8) ≤
            489 * (n + 18 * ℓ + 2 ^ 21) + 15000 :=
        fsRecv_n_slope_exact hWin.1 (by dsimp only [prngWLen, sessQueryMaxF8]; omega)
      have hmaxPt : max 155000 (3164048 + w) = 3164048 + w := Nat.max_eq_right (by omega)
      rw [hmaxPt]
      dsimp only [prngFsRecvBudget]
      have hL32 : 1377 * (2 * (ℓ / 32)) ≤ 2754 * ℓ := by omega
      omega)

end PrngPrimitiveSubCerts

theorem prngSiteD_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    (sessDynKit hWin.1 hWin.2 RAMMacros.none
      (prngCertAns_gsuppFiniteAll hLawfulPt
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
          (pos_of_ramWordWindow hWin)))
      (prngQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))).W =
    prngSiteD hWin hLawfulPt C K Dh encPt encT decT lam := rfl

attribute [local irreducible] prngSiteD prngQB

end Computational.Proofs.WordRAM.Session.Fig8SimPrngOps
