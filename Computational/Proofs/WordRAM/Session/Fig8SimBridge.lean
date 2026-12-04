/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch, fig8SmCodecCode, fig8SmRTSer, and fig8SmRSerCode appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8TightCodecs  -- proof-setup: allow-public-import fig8SmRTSerBound appears in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import sessAdvSimHoles_of_redHolesRB and SessAdvUnliftSimHoles appear in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB and nativeRC appear in exported theorems
import Computational.Proofs.MainSecurity.BitCodecProofs

/-!
# `Fig8SimBridge`: Shared `Fig8G` Simulation Package & `SessAdvUnliftSimHoles` Bridge

**Not trusted.** The `Fig8G` (`fig8SmCodec`) analogue of the `Fig8DFG` `DFSimPkg` bridge. All ten
`Fig8UnliftSimHoles` fields (`challSim`, `privRedB`, `redCKAAuth`, `redPRNGAuth`, `redFSAuth`,
`redCKAPriv`, `redCKAPrivU`, `redPRNGPriv`, `redFSPriv`, `redFSPrivCoin`) share the game
`gameOf (Fig8G Pt ℓ)` and the codec `fig8SmCodec ℓ Pt`, so one package closes them all:

* **§1 `Fig8ROutBound`** (per-arm bit-length bound on `(fig8SmRTSer w).bits`), the canonical tight
  `fig8StepTD` / `fig8StepTS` budgets, and the `192 * n` split-arm `SerNatOKP`
  (`fig8SmRSerCode_serNatOKP_outBound'`).
* **§2 `Fig8SimPkg`**: `Reach`, `qinVal`, `reachVal`, `reachInit`, `reachStep`, `fitsInit`,
  `fitsStep`, `fitsFin`, `xInit`, `xStep`, `xFin`, `outMatch` for a `fig8ToSessOps` reduction `R₀`.
  `mono_bounds` and the `if`/`guardRed` combinators are also here.
* **§3 Bridge** `fig8SimPkg_to_natCodecHolesRB` → `fig8SimPkg_to_sessAdvSimHoles`, on
  `fig8SmCodecCode` + `nativeRC`. It uses `fig8SmCodecCode_step_desOK_tight` (`67 * |encode t|`)
  and `fig8SmRSerCode_serNatOKP_split` (`192 * n`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G advWire gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros RAMProgram
  packBits)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (CostedReduction Iface Sig Ty atomicFig8Ops atomicSessionOps atomicSig
  fig8SmCodec lpubOfV lpubT PlainT smRrDec)

namespace Computational.Proofs.WordRAM.Session.Fig8SimBridge

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (SessRedParams fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessBaseExtCodeC sessPureExtCode
  sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (SessAdvUnliftSimHoles)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch assoc5Val
  assoc5Val_fig8SmQLOfQ fig8RMatch_inl_none fig8SmCodecCode fig8SmQL fig8SmQLOfQ fig8SmQL_adm
  fig8SmQL_layEnc fig8SmR_decR_eq_rdec fig8SmRSerCode fig8SmRSerLen fig8SmRTSer
  fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none fig8SmSer_bool_serNatOKP
  fig8SmSer_unit_serNatOKP natLeavesFit_fig8SmQLOfQ nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK phaseDesCode_unit_desOK valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight
  fig8SmRSerCode_serNatOKP_split fig8SmRTSerBound)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessAdvSimHoles_of_redHolesRB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)

/-! ## §1. `Fig8ROutBound`, Tight Budgets, & `192 * n` Split-Arm `SerNatOKP` -/

section OutputBounds

theorem fig8RMatch_inr_inl_none {ℓ : ℕ} {Pt : Type} (q : (Fig8G Pt ℓ).Domain) :
    Fig8RMatch q (.inr (.inl none)) := Or.inr (Or.inl rfl)

theorem fig8RMatch_inr_inr_none {ℓ : ℕ} {Pt : Type} (q : (Fig8G Pt ℓ).Domain) :
    Fig8RMatch q (.inr (.inr none)) := Or.inr (Or.inr (Or.inl rfl))

/-- Per-arm bit-length bound on `(fig8SmRTSer w).bits r` for `Fig8G` responses:
* arm 0 (`.ch`/`.ch2`, `Option Fig8C`): `≤ 48 * ℓ + 2 ^ 26` (`0 * n`),
* arm 1 (`.dl`/`.ij`, `Option (SM.RecvResult …)`): `≤ 2 * n + 48 * ℓ + 2 ^ 26`,
* arm 2 (`.cr`, `Option PartyState`): `≤ 48 * ℓ + 2 ^ 28 * (q + 2)` (`0 * n`). -/
@[expose] def Fig8ROutBound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    (fig8SmCodec ℓ Pt).R.denote → Prop
  | .inl ct? =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl ct?)).length ≤ 48 * ℓ + 2 ^ 26
  | .inr (.inl rr?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl rr?))).length ≤
        2 * n + 48 * ℓ + 2 ^ 26
  | .inr (.inr st?) =>
      ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr st?))).length ≤
        48 * ℓ + 2 ^ 28 * (q + 2)

theorem Fig8ROutBound.bits_length_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodec ℓ Pt).R.denote} (h : Fig8ROutBound w n q r) :
    ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r).length ≤
      2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) := by
  match r, h with
  | .inl _, h => exact h.trans (by omega)
  | .inr (.inl _), h => exact h.trans (by omega)
  | .inr (.inr _), h => exact h.trans (by omega)

/-- Canonical tight step-deserialization budget (`67 * sessQueryMaxF8 ℓ n + w + 2200`) for
`fig8SmCodecCode`. -/
@[expose] def fig8StepTD (ℓ w n : ℕ) : ℕ :=
  67 * sessQueryMaxF8 ℓ n + w + 2200

/-- Canonical tight step-serialization budget (`192 * n + …`) for `fig8SmCodecCode` under
`Fig8ROutBound`. -/
@[expose] def fig8StepTS (ℓ w n q : ℕ) : ℕ :=
  192 * n +
    2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) +
    96 * (48 * ℓ + 2 ^ 26) + 2048

theorem Fig8ROutBound.tSerBound_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w n q : ℕ}
    {r : (fig8SmCodec ℓ Pt).R.denote} (h : Fig8ROutBound w n q r) :
    fig8SmRTSerBound (ℓ := ℓ) (Pt := Pt) w r ≤ fig8StepTS ℓ w n q := by
  match r, h with
  | .inl _, h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inl _), h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left 48 h
      omega
  | .inr (.inr _), h =>
      dsimp only [fig8SmRTSerBound, fig8StepTS]
      have hm := Nat.mul_le_mul_left (9 * w + 160) h
      have hd : 2 * (9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2)) =
          2 * ((9 * w + 160) * (48 * ℓ + 2 ^ 28 * (q + 2))) := Nat.mul_assoc _ _ _
      omega

theorem fig8ROutBound_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inl none) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_inl_none]
  simp only [List.length_cons, List.length_nil]
  omega

theorem fig8ROutBound_inr_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inl none)) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm1]
  have h1 : (BitCodec.encode (Option.map
      (smRrDec (msgT := .prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
        fun (pv, m) => (lpubOfV pv, m)) none)).length = 1 := rfl
  rw [h1]
  omega

theorem fig8ROutBound_inr_inr_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] (w n q : ℕ) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q (.inr (.inr none)) := by
  dsimp only [Fig8ROutBound]
  rw [fig8SmRTSer_bits_arm2]
  have h1 : (BitCodec.encode (Option.map
      (ReductionDsl.fig8StOfV (ℓ := ℓ) (Pt := Pt)) none)).length = 1 := rfl
  rw [h1]
  omega

/-- **`192 * n`-slope `SerNatOKP` for `fig8SmRSerCode`** under `Fig8ROutBound`, delegating to
`Fig8TightCodecs.fig8SmRSerCode_serNatOKP_split`. -/
theorem fig8SmRSerCode_serNatOKP_outBound' {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w n q : ℕ} (hw : 0 < w) {M : RAMMacros}
    {p : RAMProgram Computational.Proofs.WordRAM.Compile.Interface.numRegs} {o HB Hmax tS : ℕ}
    {P : (fig8SmCodec ℓ Pt).R.denote → Prop}
    {Extra : RAMCfg Computational.Proofs.WordRAM.Compile.Interface.numRegs → Prop}
    (hOut : ∀ r, P r → Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
    (htS : fig8StepTS ℓ w n q ≤ tS)
    (hc : BlockAt p o (fig8SmRSerCode (ℓ := ℓ) (Pt := Pt) w o)) :
    SerNatOKP (spec := spec) w M (aEnc ℓ Pt) p o (fig8SmRSerLen (ℓ := ℓ) (Pt := Pt) w)
      HB Hmax tS (fig8SmCodec ℓ Pt).R P Extra
      (fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) :=
  fig8SmRSerCode_serNatOKP_split (spec := spec) hw
    (fun r hr => (hOut r hr).tSerBound_le.trans htS) hc

end OutputBounds

/-! ## §2. `Fig8SimPkg` & Combinators -/

section SimPkg

private theorem valFitsW_assoc5Val {S : Sig} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {t0 t1 t2 t3 t4 : Ty S}
    (v : (Ty.sum (Ty.sum (Ty.sum (Ty.sum t0 t1) t2) t3) t4).denote)
    (h : ValFitsW w enc (.sum (.sum (.sum (.sum t0 t1) t2) t3) t4) v) :
    ValFitsW w enc (.sum t0 (.sum t1 (.sum t2 (.sum t3 t4)))) (assoc5Val v) := by
  rcases v with (((q0 | q1) | q2) | q3) | q4 <;> exact h

/-- `ValFitsW w` on `(fig8SmCodec ℓ Pt).qenc t` from `natFieldsFit w` and `Fits w |encode t|`. -/
theorem fig8_valFitsW_qenc_of_natFieldsFit_and_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (t : (Fig8G Pt ℓ).Domain)
    (hnf : natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t)
    (hfit : Fits w (BitCodec.encode t).length) :
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) := by
  have hlay := fig8SmQL_layEnc (ℓ := ℓ) (Pt := Pt) t
  have h0 : ValFitsW w (aEnc ℓ Pt) (fig8SmQL ℓ Pt) (fig8SmQLOfQ t) :=
    valFitsW_of_natLeavesFit_and_len (fig8SmQL ℓ Pt) (adm_noTbl _ fig8SmQL_adm)
      (fig8SmQLOfQ t) (natLeavesFit_fig8SmQLOfQ t hnf) (by rwa [hlay])
  rw [← assoc5Val_fig8SmQLOfQ t]
  exact valFitsW_assoc5Val (fig8SmQLOfQ t) h0

/-- Complete simulation package for a `fig8ToSessOps` `Fig8G` reduction `R₀`. -/
structure Fig8SimPkg {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Q_in : (Fig8G Pt ℓ).Domain → Prop)
    (qFuel xI xS xF : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) where
  Reach : ℕ → R₀.σ.denote → Prop
  qinVal : ∀ t, Q_in t →
    ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t)
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  reachInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons () .nil)), Reach qFuel v.2
  reachStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k s, k < qFuel → Reach (k + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Reach k v.2
  fitsInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons () .nil)
  fitsStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
  fitsFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))
  xInit :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.init X ∧ X (.cons () .nil) ≤ xI
  xStep :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.handle X ∧
      ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
        ValFitsW w (aEnc ℓ Pt) R₀.σ s →
        ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
        X (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS
  xFin :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∃ X, CompXB Ans E_sess EC_re R_re.finish X ∧
      ∀ k s (b : Bool), k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s →
        X (.cons s (.cons b .nil)) ≤ xF
  outMatch :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    ∀ k t s, k < qFuel → Q_in t → Reach (k + 1) s →
      ValFitsW w (aEnc ℓ Pt) R₀.σ s →
      ValFitsW w (aEnc ℓ Pt) (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) →
      ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1

/-- Monotonicity of `Fig8SimPkg` in `(xI, xS, xF)`. -/
def Fig8SimPkg.mono_bounds {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} {hw0 : 0 < w} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {qFuel xI xS xF xI' xS' xF' : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF R₀)
    (hxI : xI ≤ xI') (hxS : xS ≤ xS') (hxF : xF ≤ xF') :
    Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI' xS' xF' R₀ where
  Reach := pkg.Reach
  qinVal := pkg.qinVal
  reachVal := pkg.reachVal
  reachInit := pkg.reachInit
  reachStep := pkg.reachStep
  fitsInit := pkg.fitsInit
  fitsStep := pkg.fitsStep
  fitsFin := pkg.fitsFin
  xInit :=
    let ⟨X, hX, hb⟩ := pkg.xInit
    ⟨X, hX, hb.trans hxI⟩
  xStep :=
    let ⟨X, hX, hb⟩ := pkg.xStep
    ⟨X, hX, fun k t s hk ht hR hs hq => (hb k t s hk ht hR hs hq).trans hxS⟩
  xFin :=
    let ⟨X, hX, hb⟩ := pkg.xFin
    ⟨X, hX, fun k s b hk hR hs => (hb k s b hk hR hs).trans hxF⟩
  outMatch := pkg.outMatch

/-- `if c then base else dummy` combinator for `Fig8SimPkg` (covers every
`clampFig8CostedReds` arm). -/
def Fig8SimPkg.ite (c : Prop) [Decidable c]
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} {hw0 : 0 < w} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ}
    {Rt Re : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (ht : c → Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF Rt)
    (he : ¬c → Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF Re) :
    Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF
      (if c then Rt else Re) := by
  split_ifs with hc
  · exact ht hc
  · exact he hc

/-- `guardRed P realR .unit (.inl .none) (.bool false)` combinator for `Fig8SimPkg` (the
dummy-branch package is supplied by the caller). -/
def Fig8SimPkg.guardRed (P : Prop) [Decidable P]
    {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {w : ℕ} {hw0 : 0 < w} {n q : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    {qFuel xI xS xF : ℕ}
    (realR : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hReal : P → Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF
      realR)
    (hDummy : ¬P → Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF
      (dummyRed (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (I := withAtomicSmp I)
        (G := Fig8G Pt ℓ) (C := fig8SmCodec ℓ Pt) (rIn := .unit) (aOut := .bool)
        .unit (.inl .none) (.bool false))) :
    Fig8SimPkg C K Dh encPt encT decT lam I w hw0 n q Ans qc Q_in qFuel xI xS xF
      (guardRed P realR .unit (.inl .none) (.bool false)) := by
  unfold Computational.Proofs.ReductionDsl.MacroLift.guardRed
  split_ifs with hP
  · exact hReal hP
  · exact hDummy hP

end SimPkg

/-! ## §3. Generic `Fig8SimPkg → NatCodecHolesRB → SessAdvUnliftSimHoles` Bridge -/

section Bridge

/-- **Generic `Fig8SimPkg → NatCodecHolesRB` assembly** on `fig8SmCodecCode` + `nativeRC`. -/
theorem fig8SimPkg_to_natCodecHolesRB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let cc := fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) () ()).withBridge (wireBridgeT J_re))
      pkg.Reach () qFuel := by
  intro hw0 J f J_re BR E_sess EC_re R_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  have hccTS : cc.tS = tS := rfl
  obtain ⟨XI, hXI, hbI⟩ := pkg.xInit
  obtain ⟨XS, hXS, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF, hbF⟩ := pkg.xFin
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2200 ≤ tD := by dsimp only [fig8StepTD] at htD; omega
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := pkg.fitsInit
      fitsStep := fun k t _ s hk ht _ hR =>
        pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
      fitsFin := fun k _ s b hk _ hR =>
        pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
      reachInit := pkg.reachInit
      reachStep := pkg.reachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_unit_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD (by omega)
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode ())
      rw [encode_unit_length] at hpk
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
          encode_unit_length]
        exact Nat.two_pow_pos w
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step
          R_re.handle) 0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hfit : Fits w (BitCodec.encode t).length :=
            lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode t).length + w + 2098 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [fig8StepTD] at htD
            omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, MainSecurity.nativeGameCodecR, nativeGameCodec,
          MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w :=
        Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge,
          encode_bool_length]
        omega
      · simp only [advWire, nativeWire, MainSecurity.TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen .unit + 5)))
  · intro k t s hk ht hR
    have hs := pkg.reachVal (k + 1) s (by omega) hR
    have hqv := pkg.qinVal t ht
    refine ⟨fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => pkg.outMatch k t s hk ht hR hs hqv v hv,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      exact fig8SmR_decR_eq_rdec hLawfulPt w t v.1 (pkg.outMatch k t s hk ht hR hs hqv v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
      fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) hw0 (by omega)
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

/-- **Generic `Fig8SimPkg → SessAdvUnliftSimHoles` assembly** for any `fig8ToSessOps` `Fig8G`
reduction compiled with `p : SessRedParams` whose `p.B = 35`, `p.E = sessPureExtCode …`,
`p.EC = sessBaseExtCodeC w hw0 qc`, and `p.rc = nativeRC … (fig8SmCodecCode …) FB HB dst xI xS xF`. -/
theorem fig8SimPkg_to_sessAdvSimHoles {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    (AdvOK : OracleComp (unifSpec + Fig8G Pt ℓ) Bool → Prop)
    {Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (hp :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      let cc := fig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
      p.B = 35 ∧ p.E = E_sess ∧ reSampEC f p.EC = EC_re ∧
        p.rc = nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF R₀)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT R₀))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hPrimA : ∀ g' x' y,
      (∀ g₀, g' ≠ .inr (.inr g₀)) →
      sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) hI (18 * ℓ + 2 ^ 23) g' x' y →
      Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hAdv : ∀ X, AdvOK X →
      IsQueryBoundP X (fun q => q.isRight = true) qFuel ∧ AllGameQueries Q_in X) :
    SessAdvUnliftSimHoles WFit hI (gameOf (Fig8G Pt ℓ)) w qFuel AdvOK p
      (fig8ToSessOps K decT R₀) := by
  let hw0 : 0 < w := by omega
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hpB, hpE, hpEC, hprc⟩ := hp
  have hNat := fig8SimPkg_to_natCodecHolesRB hw64 hw192 hLawfulPt hPt hI R₀ pkg hGen hQin
    hQMaxFit htD htS_min htS hLay hWidth hΔ
  have hRB := hNat.toRB (by decide) (by omega)
  exact sessAdvSimHoles_of_redHolesRB hI (gameOf (Fig8G Pt ℓ)) hw64 hw192 AdvOK p hpB
    (fig8ToSessOps K decT R₀) Ans Q_in
    (fun k snap s => InvN w (aEnc ℓ Pt) HB Δ qFuel R₀.σ k snap s) pkg.Reach
    (by
      dsimp only
      rw [hpB, hpE, hpEC, hprc]
      exact hRB)
    hPrimA hPt512 hChDflt hChWFit hAdv

end Bridge

end Computational.Proofs.WordRAM.Session.Fig8SimBridge
