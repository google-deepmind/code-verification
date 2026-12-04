/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported sessSpqrExtCode static/dynamic bound theorems
public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase  -- proof-setup: allow-public-import sessPhaseCodecCode, smRTFitsTS, smQTagLay, and leftTagTD appear in sessPhaseCodec_natHoles_cap
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported TblBnd/DynKit/compReq/compLen theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SOKD, sessGateHooks, and sessBigL appear in dynX_sessSpqr_le_of_sokd
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.IntermediateSpecs.Session.NativeCodecs

/-!
# `n`-Independent `SessG` Phase Codec Wrapper, `Fig8DFG` Sim Glue, and `sessSpqrExtCode` `TblBnd` Kit (`OuterDFPhaseCap`)

**Not trusted.** Provides three shared infrastructure pieces closing `OuterDFSlice`:

1. **`n`-independent `SessG ℓ` phase-codec wrapper (`smRTFitsTS`, `sessPhaseCodec_natHoles_cap`) (§1)**:
   eliminates `w * Hmax` (`O(w * n)`) from `tS` on `sessPhaseCodecCode` by exposing `smRTFitsTS ℓ Pt tS q`
   as `P_out` in `NatCodecHolesRB.serStep` (`0 * n` slope on `tS`, so `Fits w (Hmax HB Δ q + tS)` holds at
   `w = 64`).
2. **`Fig8DFG` simulation glue complementing `SessLiftSOK` (§2)**:
   * `df_gsuppFiniteAll_of_wire_cr` & `df_gsuppFiniteAll`: `GsuppFiniteAll` on
     `reSampI (sessBaseIface … (fig8SmIfaceDF ℓ Pt)) f` for any `A` implying `fig8DFChalAnsA w cap capNat`.
   * `dfDefault_chalAns`: `fig8DFChalAnsA w cap capNat (.inr (.inr g₀)) x' ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default)`.
3. **`sessSpqrExtCode` `TblBnd` static & dynamic bounds (§3)**:
   for any `extraTbl : InlineTbl (atomicPureOps ℓ Pt)` satisfying
   `TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)` (e.g. `N = 65536`), proves
   `sessSpqrExtCode_opTableOKSize`, `sessSpqrDynKit`, `sitesOK_true`, `dynX_sessSpqr_le_of_sokd`,
   `sessSpqrExtCode_extR`, `sessSpqrExtCode_extL`, `sessSpqrExtCode_extWOp`,
   `sessSpqr_compReq_le_nodes`, `sessSpqr_compReq_le_dslCompSize`,
   `sessSpqr_compLen_le_nodes`, `sessSpqr_compLen_le_dslCompSize`,
   `sessSpqr_compilePhase_caps`, and `sessSpqr_compileRedB_descBits_lt_two_pow_48`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG SessG gameOf)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  TransducerWireSpec nativeWire packBits ramProgramBits wordsFor)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Env Expr GameCodec Iface Ops SMTagDF Sig Ty
  atomicPureOps atomicSessionOps atomicSig bits e2eSessionCodec fig8SmIfaceDF fig8StOfV smQenc)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_bool
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod
  lawfulBitCodec_sum lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp ExprOps
  compSize_le_two_dslCompSize compileCodec_descBits_op_lt_two_pow_63_192
  compileCodec_descBits_op_lt_two_pow_64_192 compilePhase_caps_op dslCompSize dslRedSize redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR compReq_le_nodes bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR
  withInlineE_extWOp withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr compSize numRegs regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz
  loopBase_extR')
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_libsignalMsgPublicPart
  lawful_party lawful_sessCod lawful_via)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.DesCost (tagK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps
  gsuppFiniteAll_of_injOn_sessWireAnsA sessBaseExtCodeC_extLC sessBaseExtCodeC_extRC
  sessBaseExtCodeC_extWC sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8DFChalAnsA)
open Computational.Proofs.WordRAM.Session.Fig8Compile (reSampEC sessBaseIface sessBaseWireBij
  sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (primAddAnsBits reSampEC_sessBaseExtCodeC_eq
  reSampQC sessBaseExtCodeC sessPureOpSz sessPureOpW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesOK boolPhaseSerNatOKP
  leftTagTD nativeWire_decodeOut_encode sessPhaseCodecCode smQTagLay smQT_phaseDesOK smRT_decR
  smRT_serNatOKP unitPhaseDesOK unitPhaseSerNatOKP)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (dynX_sess_le_of_sokd sessBigL sessGateHooks)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser nativeRC)

namespace Computational.Proofs.WordRAM.Session.OuterDFPhaseCap

/-! ## §1. `n`-Independent `SessG ℓ` Phase-Codec Wrapper (`0 * n` slope on `tS`) -/

section SessPhaseCap

/-- Per-`(q, v)` step-budget guard for `smRTSerCode` (`rfl` alias of
`OuterDFNativeKitPhase.smRTFitsTS`). -/
abbrev smRTFitsTS := Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase.smRTFitsTS

/-- **All 6 codec obligations (`desInit`, `desStep`, `desFin`, `serInit`, `serStep`, `serFin`) of
`SpkExtCode.NatCodecHolesRB` for `sessPhaseCodecCode` at caller-chosen `tS` (`142 ≤ tS`)!**

Unlike `sessPhaseCodec_natHoles`, `tS` has **zero dependence on `Hmax` (`0 * n` slope)** because
`serStep` guards `SerNatOKP` by `smRTFitsTS ℓ Pt tS q` (discharged on reachable `handle` outputs in
`gsupp` via `SOKD`), so `Fits w (Hmax HB Δ qFuel + tS)` holds cleanly at `w = 64`! -/
theorem sessPhaseCodec_natHoles_cap {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] {w : ℕ} (hw3 : 3 ≤ w) (M : RAMMacros)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (SessG ℓ) (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool)
    (FB HB dst xI xS xF Δ qFuel qCap tS : ℕ) (htSb : 142 ≤ tS)
    (ws : TransducerWireSpec (SessG ℓ) (wireSpec I) T Unit Unit Bool Bool) (hwsIn : ws.cIn = nativeWire ())
    (_hwsAIn : ws.cAIn = nativeWire ()) (hwsAOut : ws.cAOut = nativeWire false)
    (hwsOut : ws.cOut = nativeWire false) (hwsGame : ws.game = gameOf (SessG ℓ))
    (hlI : (compileComp w E EC R.init [1] dst (1 + (sessPhaseCodecCode ℓ Pt w (by omega) FB
        (4 + max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap)) tS).desLen .unit + 5)).length =
      compLen E EC R.init)
    (hlS : (compileComp w E EC R.handle [0, 1] dst ((sessPhaseCodecCode ℓ Pt w (by omega) FB
        (4 + max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap)) tS).desLen
        (e2eSessionCodec ℓ Pt).Q + 5)).length =
      compLen E EC R.handle)
    (hlF : (compileComp w E EC R.finish [0, 1] dst ((sessPhaseCodecCode ℓ Pt w (by omega) FB
        (4 + max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap)) tS).desLen .bool + 5)).length =
      compLen E EC R.finish)
    (hFB : FB + 1 < HB) (hHBq : 1 + wordsFor w qCap ≤ HB) (hfQ : Fits w (qCap + 4)) :
    let hw0 : 0 < w := by omega
    let tD := 4 + max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap)
    let cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    let Q_in : (SessG ℓ).Domain → Prop := fun q => (BitCodec.encode q).length ≤ qCap
    (∃ InD : List Bool → Unit → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init) 1 (cc.desLen .unit) HB cc.tD .unit InD ∧
      InD (ws.cIn.encode ()) () ∧ InOK w HB (ws.cIn.encode ())) ∧
    (∃ InD : List Bool → (e2eSessionCodec ℓ Pt).Q.denote → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.step R.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q)
        HB cc.tD (e2eSessionCodec ℓ Pt).Q InD ∧
      ∀ q, Q_in q → InD (ws.game.encQ q) ((e2eSessionCodec ℓ Pt).qenc q) ∧
        InOK w HB (ws.game.encQ q)) ∧
    (∃ InD : List Bool → Bool → Prop, DesOK (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.fin R.finish) 0 (cc.desLen .bool) HB cc.tD .bool InD ∧
      ∀ b, InD (ws.cAOut.encode b) b ∧ InOK w HB (ws.cAOut.encode b)) ∧
    (∃ Out : List Bool → Unit → Prop, SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R.init)
        (1 + cc.desLen .unit + 5 + compLen E EC R.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ qFuel) cc.tS .unit (fun _ => True) (fun _ => True) Out ∧
      ∀ bs r, Out bs r → ws.cAIn.decodeOut bs = r) ∧
    (∀ (q : (SessG ℓ).Domain), ∃ Out : List Bool → (e2eSessionCodec ℓ Pt).R.denote → Prop,
        SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt) (compilePhase w E EC rc.step R.handle)
          (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC R.handle + 7 + 2)
          (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ qFuel) cc.tS
          (e2eSessionCodec ℓ Pt).R (smRTFitsTS ℓ Pt tS q)
          (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
            (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc q) (c.data.mem (FB + 1)))
          Out ∧
        ∀ bs v, Out bs v → ws.game.decR q bs = (e2eSessionCodec ℓ Pt).rdec q v) ∧
    (∃ (P_out : Bool → Prop) (Out : List Bool → Bool → Prop), (∀ v, P_out v) ∧
      SerNatOKP (spec := wireSpec I) w M (aEnc ℓ Pt) (compilePhase w E EC rc.fin R.finish)
        (cc.desLen .bool + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ qFuel) cc.tS .bool P_out (fun _ => True) Out ∧
      ∀ bs v, Out bs v → ws.cOut.decodeOut bs = v) := by
  dsimp only
  set hw0 : 0 < w := by omega
  set tD := 4 + max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap)
  set cc := sessPhaseCodecCode ℓ Pt w hw0 FB tD tS
  set rc := nativeRC E EC R cc FB HB dst xI xS xF
  have htD_b : w + 72 ≤ tD := by
    have : w + 72 ≤ max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap) := le_max_left _ _
    omega
  have htD_q : 4 + leftTagTD (smQTagLay ℓ Pt) w qCap ≤ tD := by
    have : leftTagTD (smQTagLay ℓ Pt) w qCap ≤ max (w + 72) (leftTagTD (smQTagLay ℓ Pt) w qCap) := le_max_right _ _
    omega
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hwf1 : wordsFor w 1 = 1 := by
    simp [wordsFor, show w ≠ 0 by omega, show 1 + w - 1 = w by omega, Nat.div_self hw0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun bs v => bs = [] ∧ v = (), unitPhaseDesOK hw0 hPt M _ 1 HB tD (by omega)
        (blockAt_initN_des w E EC R cc FB HB dst xI xS xF),
      ⟨by rw [hwsIn]; rfl, rfl⟩, ?_⟩
    rw [hwsIn]
    refine ⟨Nat.two_pow_pos w, ?_⟩
    show (packBits w []).length + 1 ≤ HB
    rw [packBits_length hw0]; simp [hwf0]; omega
  · refine ⟨fun bs v => ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        (BitCodec.encode q).length ≤ qCap,
      smQT_phaseDesOK hw3 hPt M _ 0 HB tD
        (fun bs v => ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
          (BitCodec.encode q).length ≤ qCap)
        (fun bs v ⟨q, hbs, hv, hle⟩ => ⟨q, hbs, hv,
          fits_mono (show bs.length + 4 ≤ qCap + 4 by rw [hbs]; omega) hfQ, by
            have hmono : leftTagTD (smQTagLay ℓ Pt) w bs.length ≤
                leftTagTD (smQTagLay ℓ Pt) w qCap := by
              unfold leftTagTD
              have := Nat.mul_le_mul_left (tagK (smQTagLay ℓ Pt) + 1)
                (show bs.length + 1 ≤ qCap + 1 by rw [hbs]; omega)
              omega
            omega⟩)
        (by omega) (blockAt_stepN_des w E EC R cc FB HB dst xI xS xF),
      fun q hq => ⟨⟨q, by rw [hwsGame]; rfl, rfl, hq⟩, ?_⟩⟩
    rw [hwsGame]
    have hle : wordsFor w (BitCodec.encode q).length ≤ wordsFor w qCap := by
      unfold wordsFor
      simp only [show w ≠ 0 by omega, ↓reduceIte]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fits_mono (show (BitCodec.encode q).length ≤ qCap + 4 by omega) hfQ, ?_⟩
    show (packBits w (BitCodec.encode q)).length + 1 ≤ HB
    rw [packBits_length hw0]; omega
  · refine ⟨fun bs b => bs = [b], boolPhaseDesOK hw0 hPt M _ 0 HB tD htD_b
        (blockAt_finN_des w E EC R cc FB HB dst xI xS xF),
      fun b => ⟨by rw [hwsAOut]; rfl, ?_⟩⟩
    rw [hwsAOut]
    refine ⟨Nat.one_lt_two_pow (by omega), ?_⟩
    show (packBits w [b]).length + 1 ≤ HB
    rw [packBits_length hw0, List.length_singleton, hwf1]; omega
  · refine ⟨fun bs _ => bs = [], unitPhaseSerNatOKP hw0 (by show 20 ≤ tS; omega)
        (blockAt_initN_ser w E EC R cc FB HB dst xI xS xF hlI),
      fun _ _ _ => rfl⟩
  · intro q
    refine ⟨fun bs v => bs = (OracleRangeCodec.codec (G := SessG ℓ) q).encode ((e2eSessionCodec ℓ Pt).rdec q v),
      smRT_serNatOKP hw3 FB _ HB (Hmax HB Δ qFuel) tS hFB q (blockAt_stepN_ser w E EC R cc FB HB dst xI xS xF hlS),
      fun bs v hbs => by rw [hbs, hwsGame]; exact smRT_decR q v⟩
  · refine ⟨fun _ => True, fun bs b => bs = [b], fun _ => trivial, boolPhaseSerNatOKP hw0 htSb
        (blockAt_finN_ser w E EC R cc FB HB dst xI xS xF hlF),
      fun bs b hbs => by
        rw [hbs, hwsOut]
        exact (nativeWire_decodeOut_encode lawfulBitCodec_bool false b).1⟩

end SessPhaseCap

/-! ## §2. `Fig8DFG` Simulation Glue (`df_gsuppFiniteAll`, `dfDefault_chalAns`) -/

section Fig8DFSimGlue

private theorem encode_inj_of_lawful {α : Type} [BitCodec α] (hL : LawfulBitCodec α) :
    Function.Injective (BitCodec.encode (α := α)) := fun a₁ a₂ heq => by
  have h1 := hL a₁ []
  have h2 := hL a₂ []
  rw [List.append_nil] at h1 h2
  rw [heq, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

private def psToTuple {Γ T Sig SS RS : Type} :
    CryptoGames.SM.Construction.PartyState Γ T Sig SS RS →
      CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ
  | ⟨p, rk, vS, vR, γ, cur, tc⟩ => (p, rk, vS, (List.range (tc + 1)).map vR, γ, cur, tc)

private theorem partyState_encode_injOn {Γ T Sig SS RS : Type} [BitCodec Γ] [BitCodec T]
    [BitCodec Sig] [BitCodec SS] [BitCodec RS]
    (hΓ : LawfulBitCodec Γ) (hT : LawfulBitCodec T) (hSig : LawfulBitCodec Sig)
    (hSS : LawfulBitCodec SS) (hRS : LawfulBitCodec RS)
    {s₁ s₂ : CryptoGames.SM.Construction.PartyState Γ T Sig SS RS}
    (hv₁ : ∀ k > s₁.tcur, s₁.vR k = none) (hv₂ : ∀ k > s₂.tcur, s₂.vR k = none)
    (heq : BitCodec.encode s₁ = BitCodec.encode s₂) : s₁ = s₂ := by
  have hL : LawfulBitCodec (CryptoGames.Party × Sig × Option SS × List (Option RS) × Γ × Option T × ℕ) :=
    lawfulBitCodec_prod lawful_party (lawfulBitCodec_prod hSig (lawfulBitCodec_prod (lawfulBitCodec_option hSS)
        (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_option hRS)) (lawfulBitCodec_prod hΓ
            (lawfulBitCodec_prod (lawfulBitCodec_option hT) lawfulBitCodec_nat)))))
  cases s₁ with
  | mk p₁ rk₁ vS₁ vR₁ γ₁ cur₁ tc₁ =>
  cases s₂ with
  | mk p₂ rk₂ vS₂ vR₂ γ₂ cur₂ tc₂ =>
  change BitCodec.encode (psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩) =
    BitCodec.encode (psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩) at heq
  have hTup : psToTuple ⟨p₁, rk₁, vS₁, vR₁, γ₁, cur₁, tc₁⟩ = psToTuple ⟨p₂, rk₂, vS₂, vR₂, γ₂, cur₂, tc₂⟩ :=
    encode_inj_of_lawful hL heq
  dsimp only [psToTuple] at hTup hv₁ hv₂
  injection hTup with hp hrest
  injection hrest with hrk hrest
  injection hrest with hvS hrest
  injection hrest with hmap hrest
  injection hrest with hγ hrest
  injection hrest with hcur htc
  subst hp hrk hvS hγ hcur htc
  congr 1
  funext k
  by_cases hk : k ≤ tc₁
  · have hg := congrArg (fun l : List (Option RS) => l[k]?) hmap
    simpa [List.getElem?_range (show k < tc₁ + 1 by omega)] using hg
  · rw [hv₁ k (by omega), hv₂ k (by omega)]

private theorem sessBase_toQ_inl_is_prim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (g₁ : _) (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inl g₁) x' = .inl pq := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem sessBase_toQ_smp_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (g₂ : _)
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    (sessBaseWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).toQ (.inr (.inl g₂)) x' = .inl ⟨.samplePt, ()⟩ := by
  rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · exact nomatch h
  · rfl

/-- Closed `GsuppFiniteAll` on `reSampI (sessBaseIface … (fig8SmIfaceDF ℓ Pt)) f` for any `A`
implying `sessWireAnsA (fig8SmDFWireBij ℓ Pt) capMax` and `vR`-support truncation on `.cr`
(6-tag `Fig8DFG` analogue of `SessLiftSOK.f8_gsuppFiniteAll_of_wire_cr`). -/
theorem df_gsuppFiniteAll_of_wire_cr {ℓ capMax : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    (hWire : ∀ g x y, A g x y → Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (fig8SmDFWireBij ℓ Pt) capMax g x y)
    (hCr : ∀ x y s, A (.inr (.inr .cr)) x y →
      (fig8SmDFWireBij ℓ Pt).ansFwd .cr x y = some s → ∀ k > s.tcur, s.vR k = none) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      A := by
  refine gsuppFiniteAll_of_injOn_sessWireAnsA (fig8SmDFWireBij ℓ Pt) f hWire ?_
  intro g x B y₁ hy₁ y₂ hy₂ heq
  dsimp only at heq
  have hPrimInj : ∀ (q : (sessPrimSpec ℓ Pt + Fig8DFG Pt ℓ).Domain) (pq : SessPrimQuery ℓ Pt), q = .inl pq →
      Function.Injective (primAddAnsBits (ℓ := ℓ) (Pt := Pt) q) := by
    rintro _ pq rfl a₁ a₂ h
    exact encode_inj_of_lawful (lawful_sessCod ℓ Pt hLawfulPt pq.1) h
  have hb₁ := B.back_fwd g x y₁
  have hb₂ := B.back_fwd g x y₂
  suffices hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ by rw [← hb₁, ← hb₂, hfwd]
  rcases g with o | (s | g₀)
  · obtain ⟨pq, hpq⟩ := sessBase_toQ_inl_is_prim (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) o x
    exact hPrimInj (B.toQ (.inl o) x) pq hpq heq
  · exact hPrimInj (B.toQ (.inr (.inl s)) x) ⟨.samplePt, ()⟩
      (sessBase_toQ_smp_eq (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) s x) heq
  · have hFig8C : LawfulBitCodec (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt) :=
      lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_option hLawfulPt))
        (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_prod
            (lawfulBitCodec_prod (lawfulBitCodec_list (lawfulBitCodec_bitVec 8)) (lawfulBitCodec_bitVec 64))
            (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8))))
    have hSmRr : LawfulBitCodec
        (CryptoGames.SM.RecvResult (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × Plain ℓ)) := by
      delta MainSecurity.instBitCodecSMRecvResult
      exact lawful_via
        (lawfulBitCodec_option (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_prod lawfulBitCodec_nat
              (lawfulBitCodec_option (lawfulBitCodec_prod lawful_libsignalMsgPublicPart
                  (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))))
        (fun x => by cases x <;> rfl)
    have hCkaSt : LawfulBitCodec (CryptoGames.CKA.DDH.State (BitVec 256) Pt) := by
      delta MainSecurity.instBitCodecDDHState
      exact lawful_via (lawfulBitCodec_sum hLawfulPt (lawfulBitCodec_bitVec 256))
        (fun x => by cases x <;> rfl)
    have hFsSend : LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetSenderState
      exact lawful_via (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat) (fun _ => rfl)
    have hFsRecv : LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
      delta MainSecurity.instBitCodecRatchetReceiverState
      exact lawful_via
        (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod lawfulBitCodec_nat
            (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256)))))
        (fun _ => rfl)
    cases g₀ with
    | tr | ch =>
        exact encode_inj_of_lawful (lawfulBitCodec_option hFig8C) heq
    | dl | ij | df =>
        exact encode_inj_of_lawful (lawfulBitCodec_option hSmRr) heq
    | cr =>
        change BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₁) =
          BitCodec.encode (Option.map (fig8StOfV (ℓ := ℓ) (Pt := Pt)) y₂) at heq
        cases y₁ with
        | none =>
            cases y₂ with
            | none => rfl
            | some v₂ => cases heq
        | some v₁ =>
            cases y₂ with
            | none => cases heq
            | some v₂ =>
                change true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₁) =
                  true :: BitCodec.encode (fig8StOfV (ℓ := ℓ) (Pt := Pt) v₂) at heq
                injection heq with _ hs
                exact congrArg some (partyState_encode_injOn hCkaSt hLawfulPt
                  (lawfulBitCodec_bitVec 256) hFsSend hFsRecv
                  (hCr x (some v₁) _ hy₁ rfl) (hCr x (some v₂) _ hy₂ rfl) hs)

/-- Closed `GsuppFiniteAll` on `reSampI (sessBaseIface … (fig8SmIfaceDF ℓ Pt)) f` for any `A`
implying `fig8DFChalAnsA w cap capNat` (6-tag `Fig8DFG` analogue of `SessLiftSOK.f8_gsuppFiniteAll`). -/
theorem df_gsuppFiniteAll {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    {A : AnsPred (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))}
    (hImp : ∀ g x y, A g x y →
      fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) w cap capNat g x y) :
    GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      A :=
  df_gsuppFiniteAll_of_wire_cr (capMax := cap) hLawfulPt f
    (fun g x y hy => by
      have h := hImp g x y hy
      rcases g with o | (s | g₀)
      · exact h
      · exact h
      · cases g₀ <;> exact h.1)
    (fun x y s hy ha => (hImp (.inr (.inr .cr)) x y hy).2.2.2 s ha)

/-- Default challenger answer `default : (Fig8DFG Pt ℓ).Range _` satisfies `fig8DFChalAnsA`
(`1 ≤ cap`, in particular `16 ≤ cap`; 6-tag analogue of `SessLiftSOK.f8Default_chalAns`). -/
theorem dfDefault_chalAns {ℓ w cap capNat : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} (hcap : 1 ≤ cap) (g₀ : SMTagDF)
    (x' : ((fig8SmIfaceDF ℓ Pt).dom g₀).denote) :
    fig8DFChalAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) w cap capNat (.inr (.inr g₀)) x'
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default) := by
  have hfb : (fig8SmDFWireBij ℓ Pt).ansFwd g₀ x' ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default) = default :=
    (fig8SmDFWireBij ℓ Pt).fwd_back g₀ x' default
  have hlen : Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
      (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (fig8SmDFWireBij ℓ Pt) cap (.inr (.inr g₀)) x'
      ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default) := by
    change ((OracleRangeCodec.codec (G := Fig8DFG Pt ℓ) _).encode ((fig8SmDFWireBij ℓ Pt).ansFwd g₀ x'
        ((fig8SmDFWireBij ℓ Pt).ansBack g₀ x' default))).length ≤ cap
    rw [hfb]
    cases g₀ <;> exact hcap
  cases g₀ with
  | tr | ch | dl | ij | df => exact ⟨hlen, trivial, trivial⟩
  | cr =>
      refine ⟨hlen, trivial, trivial, fun yps hyps => ?_⟩
      rw [hfb] at hyps
      cases hyps

end Fig8DFSimGlue

/-! ## §3. `sessSpqrExtCode` `TblBnd` Static & Dynamic Bounds -/

section SessSpqrExtBounds

private theorem withInlineE_orElse {S : Sig} {O : Ops S} (E : ExtCode O) (t₁ t₂ : InlineTbl O) :
    withInlineE E (t₁.orElse t₂) = withInlineE (withInlineE E t₂) t₁ := by
  cases E
  dsimp only [withInlineE, InlineTbl.orElse]
  congr 1 <;> (funext o; cases t₁ o <;> rfl)

theorem exprOps_true {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => exprOps_true a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b
  | _, _, .tget a b | _, _, .letE a b => ⟨exprOps_true a, exprOps_true b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c =>
      ⟨exprOps_true a, exprOps_true b, exprOps_true c⟩

theorem exprCalls_true {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) : ExprCalls (fun _ _ => True) e ρ :=
  exprCalls_of_exprOps e ρ (exprOps_true e)

/-- `SitesOK A (fun _ _ => True) cm ρ` holds unconditionally for every `cm` and `ρ`. -/
theorem sitesOK_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨sitesOK_true A c ρ, fun x _ => sitesOK_true A k (.cons x ρ)⟩
  | _, _, .ite _ c d, ρ => ⟨trivial, fun _ => sitesOK_true A c ρ, fun _ => sitesOK_true A d ρ⟩
  | _, _, .caseOpt e n s, ρ => by
      refine ⟨trivial, ?_⟩
      cases e.eval ρ with
      | none => exact sitesOK_true A n ρ
      | some v => exact sitesOK_true A s (.cons v ρ)
  | _, _, .caseSum e l r, ρ => by
      refine ⟨trivial, ?_⟩
      cases e.eval ρ with
      | inl va => exact sitesOK_true A l (.cons va ρ)
      | inr vb => exact sitesOK_true A r (.cons vb ρ)
  | _, _, .iter _ _ body, _ => ⟨trivial, fun _ _ a _ => sitesOK_true A body (.cons a _)⟩
  | _, _, .findM _ _ p, _ | _, _, .anyM _ _ p, _ | _, _, .mapM _ _ p, _ =>
      ⟨trivial, fun x _ => sitesOK_true A p (.cons x _)⟩
  | _, _, .consumeFirstM _ _ p _, _ => ⟨trivial, fun x _ => ⟨sitesOK_true A p (.cons x _), trivial⟩⟩
  | _, _, .foldM _ _ _ f, _ =>
      ⟨trivial, trivial, fun _ _ x _ acc _ => sitesOK_true A f (.cons x (.cons acc _))⟩

/-- **Unconditional `OpTableOKSize` on `(fun _ => True)` for `sessSpqrExtCode`** whenever
`extraTbl` satisfies `TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)` (`64 ≤ w`, any `N`,
e.g. `N = 65536`). -/
theorem sessSpqrExtCode_opTableOKSize {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hBnd : TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)) :
    OpTableOKSize (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl).opX (fun _ => True) 1377 1377
      (sessPureOpSz ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w) := by
  have hBase : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1377 1377
      (compSz ℓ Pt w) := fun _ _ _ => Nat.zero_le _
  have hExtra := withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt)) extraTbl hBase
    (hBnd.mono (fun _ _ => Nat.zero_le _) le_rfl le_rfl (fun _ => le_rfl))
  have hExtraAll : OpTableOKSize (withInlineE (loopBase (atomicPureOps ℓ Pt)) extraTbl).opX
      (fun _ => True) 1377 1377 (compSz ℓ Pt w) :=
    fun o _ x => hExtra o (Or.inr trivial) x
  have hMF := withInlineE_opTableOKSize (withInlineE (loopBase (atomicPureOps ℓ Pt)) extraTbl)
    (compMFTbl ℓ Pt w) hExtraAll (compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl)
  have hPure : OpTableOKSize (inlineE ((compMFTbl ℓ Pt w).orElse extraTbl)).opX
      (fun _ => True) 1377 1377 (compSz ℓ Pt w) := by
    intro o _ x
    change (withInlineE (loopBase (atomicPureOps ℓ Pt)) ((compMFTbl ℓ Pt w).orElse extraTbl)).opX o x ≤ _
    rw [withInlineE_orElse]
    exact hMF o (Or.inr trivial) x
  rintro ((((o₁ | _) | _) | _) | _) _ x
  · exact hPure o₁ trivial x
  all_goals exact Nat.zero_le _

/-- **Concrete `AtomicT1.DynKit` for `sessSpqrExtCode`** (`64 ≤ w ≤ 192`, any `M : RAMMacros`),
with trivial site guard `Pe := fun _ _ => True` (discharged unconditionally by `sitesOK_true`) and
`(sessSpqrDynKit …).W = (sessDynKit …).W` definitionally (`rfl`)! -/
@[expose] noncomputable def sessSpqrDynKit {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hBnd : TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)) :
    DynKit w M (aEnc ℓ Pt) A (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))
        (sessBaseExtCodeC w (by omega) qc)) :=
  DynKit.ofSize
    (Computational.Proofs.WordRAM.Session.OuterDFSimRedOps.sessSpqrExtCode_extOKOn_false extraTbl (by omega)) hfin
    (sessSpqrExtCode_opTableOKSize hw64 C K Dh encPt encT decT lam extraTbl hBnd) (fun _ _ => 6)
    (fun g x => qc.XQ g x + 6) (fun _ _ => True) (fun e ρ _ => exprCalls_true e ρ) (fun s' _ e ρ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      change (atomicSampCodeR w hw0 rfl).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) w hw0 rfl).XS
            s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w hw0) rfl s' (e.eval ρ)
      omega)
    (fun g _ _ _ _ => by
      let hw0 : 0 < w := by omega
      rw [reSampEC_sessBaseExtCodeC_eq w hw0 qc]
      exact le_rfl)

/-- **Static `dynX` bound on `sessSpqrDynKit` from `SOKD` at `sessGateHooks w L G Nb K H`**
(definitionally identical `SiteD` to `sessDynKit`, reusing `dynX_sess_le_of_sokd` directly!). -/
theorem dynX_sessSpqr_le_of_sokd {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) A)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (hBnd : TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt))
    (L G Nb K : ℕ) (wq : (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).Tag → ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)) (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) Γ t)
    (ε : AEnv Γ) (U : Shp t) (hD : SOKD w (aEnc ℓ Pt) A (sessGateHooks w L G Nb K H) PG ε cm U)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) : dynX A (sessSpqrDynKit hw64 hw192 M hfin qc extraTbl hBnd).W cm ρ ≤
      compSum (sessBigL (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
        C K_ml Dh encPt encT decT lam L G Nb K wq) cm :=
  dynX_sess_le_of_sokd hw64 hw192 M hfin qc L G Nb K wq H hH PG hq cm ε U hD ρ hρ

end SessSpqrExtBounds

end Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
