/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.Phase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# `init`, `chDone`, and `done` (`finish`) Strong Closers for `Auth.shcr` (`PqCanonAuthShcrStrongInitCdRes`)

Untrusted proof module (`std3` axioms only). Proves the `init`, `reachInit`, `cd`, `reachCD`, and
`done` (`finish`) components of `AuShcrStrongPhasesQ` together with their `touched < canonSpace`
and canonical output-decodability companions `auShcr_tInit`, `auShcr_tCD`, and `auShcr_tDone`
for `close_au_shcr_chainHonest_at`:

* **`auShcr_init` / `auShcr_init_both` / `auShcr_tInit`:** Proved unconditionally across **all**
  `n` (including Exact Regime B `w = 192, n = 2 ^ 130` with constant `shcrXI = 10 ^ 9`) by pairing
  the exact `64`-slope + `wordsFor` native deserializer bound on `pbPairLay 1568 3168`
  (`≤ 65 * (nIO + 1) + nIO / 64 + 30000`) with `shcr_exactX_init_le_G`
  (`≤ 5 * (nIO + 1) - nIO / 64 + 10 ^ 9`), whose sum matches `shcrTDI + shcrXI` identically while
  `natInitPC`'s instruction stream is independent of `(xMax, tD)`.
* **`auShcr_reachInit`:** Combines `canonAuShcr_stInv_init` with
  `gsupp_shcrClampPhase1_init_stKeyBounds`.
* **`auShcr_cd` / `auShcr_cd_gen` / `auShcr_reachCD` / `auShcr_tCD`:** Combines
  `natCD_phaseOKG_and_touched_at`, `canonAuShcr_chCD_eq`, `pbSer_time_le`,
  `shcr_exactX_cd_eq_zero`, and `canonAuShcr_fitsCD`.
* **`auShcr_done` / `auShcr_fin_gen` / `auShcr_tDone`:** Combines
  `natFin2_phaseOKG_and_touched_at`, `canonAuShcr_finish_mem`, `pbSer_time_le`,
  `shcr_xFin_clamped_bits_ec`, and `canonAuShcr_fitsFin`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes

open _root_.MainSecurity (BitCodec Fits RAMCfg RAMInstr RAMMacros RAMProgram RAMSnapshot packBits
  ramRunPhase wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ops PB Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame shcrWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOK_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compQFit desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline FrameRepr
  Repr ValFitsW gsupp numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (DesPre InOK LayoutOK Repr_valFitsW desStore_facts
  desStore_spec det_post fits_mono loadCfg pairLoadCode pairLoadCode_exec pairLoadCode_safe
  ramLoad_eq regC regLen regOut regSt regT regX stStoreCode writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (shcrAH_phases_le)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable SafeAll exec execs straight_spec)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT NSerIT ndes_desFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (DesFOKNT.toDesOKT
  desSerOKV_touched_where initDesStore_prefix_spec_touched pairNatSerSuf_suffix_spec_touched
  pbSer_t unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (emptySnap_touched_lt ramLoad_touched_lt)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT GenOKCHT)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_bytes)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (ansBridgeReSamp pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuShcrR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiWidthOfUnboundedSide (fits_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrChPre (canonAuShcr_chCD_eq
  canonAuShcr_finish_mem)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDs (canonAuShcrNatRC2_ec
  canonAuShcrNatRC2_eq_ec shcr_layoutOK_of_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX (ShcrPauseKeyBounds
  ShcrStKeyBounds pbytesEqCost qBits2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrDynX2 (ShcrBitsEC clampPairCost
  gsupp_shcrClampPhase1_init_stKeyBounds shcrFinishBitsIterCost shcr_xFin_clamped_bits_ec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFits (canonAuShcr_fitsCD
  canonAuShcr_fitsFin canonAuShcr_fitsInit canonAuShcr_stInv_init)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrFitsBase (ShcrFitsStInv shcrBA
  shcrLKey)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrHoles (shcrFB shcrHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (auShcrAns auShcrArm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongDefs (AuShcrWidthHyps auShcrHB
  auShcrHm auShcrHpD auShcrHpD_add_fin_le_hm auShcrHpInit auShcrHp₁ auShcrHp₁_le_hm auShcrInvD
  auShcrInv₁ auShcrReachD auShcrReach₁ auShcrReach₂ auShcr_hw0 authKindCounts_one_le
  authKindCounts_zero_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrXB (compXB_exactX_pqAuthPrimG
  shcrInitClampBound shcr_exactX_cd_eq_zero shcr_exactX_init_le_G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels authAnsCap
  canonAuShcrNatRC2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK2HT canonAuShcrG_redGenOK2HT
  natCD_phaseOKG_and_touched_at natFin2_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanonHm
  pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO pqxdhRAMTimeMin)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd)
open Computational.Proofs.WordRAM.Native.DesI (ndesBase)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay desPrologueN keep_regSt layConst
  laySlope ndesPhaseCode ndesSlopeTD nwRegs_regC_rZ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.Layout (Frame Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_bool layW_fin2Pair layW_pbPair natCdPC
  natDesLen natFin2PC natInitPC natRC2 natSerHalt_spec natSerSuf unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (boolLay bool_layEnc bool_layOK fin2PairLay
  fin2Pair_layEnc fin2Pair_layOK nativeWire_bytes_decodeOut pbPairLay pbPair_layEnc pbPair_layOK
  pbPqLay pbSer pbSer_bits pbSer_time_le unitSer unitSer_bits valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)

variable {S : Setup} {b : QueryBudget} {w n : ℕ}

/-! ## 1. Custom Exact-Budget `natInitPC` `PhaseOKG ∧ (touched < B)` Closer -/

section CustomInitCloser

variable {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T_sp : OracleSpec ι} {I : Iface S_sig T_sp}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Pointwise `DesOKT` for `ndesPhaseCode` from raw `(ndes w enc hw L hL).alloc + .time`
without going through `ndesSlopeTD`'s loose `wordsFor w len ≤ len` (`67`-slope) relaxation. -/
private theorem ndesPhase_desOKT_point {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S_sig.Base) → S_sig.den b → List Bool) (Pprog : RAMProgram numRegs)
    (o HB tD : Nat) {Qt : Ty S_sig} (L : Lay Qt) (hL : LayW w L)
    (bs : List Bool) (q : Qt.denote)
    (hCost : (ndes w enc hw L hL).alloc q + (ndes w enc hw L hL).time q + bs.length + w + 20 ≤ tD)
    (hEnc : bs = layEnc enc L q) (hOK : LayOK enc L q) (hFit : ValFitsW w enc Qt q)
    (hblk : BlockAt Pprog o (ndesPhaseCode w enc hw L hL o)) :
    DesOKT (spec := wireSpec I) w M enc Pprog o (natDesLen enc hw L hL) HB tD Qt
      (fun bs' q' => bs' = bs ∧ q' = q) := by
  obtain ⟨hpro, hbody⟩ := blockAt_app hblk (rfl : desPrologueN.length = 4)
  have hFOKNT : DesFOKNT (spec := wireSpec I) w M enc Pprog (o + 4)
      (8 + (ndes w enc hw L hL).len + 1) HB regC rZ regT regX (fun i => i = regSt) Qt
      (fun m => (ndes w enc hw L hL).alloc q + (ndes w enc hw L hL).time q + m + w + 16)
      (fun bs' q' => bs' = bs ∧ q' = q) :=
    ndes_desFOKNT L hL hw M Pprog (o + 4) HB regC rZ regT regX (fun i => i = regSt) _
      (fun bs' q' => bs' = bs ∧ q' = q) nwRegs_regC_rZ regX_ne_regHp keep_regSt
      (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hEnc, hq ▸ hOK, hq ▸ hFit, hq ▸ le_rfl⟩) hbody
  have hDOKT := DesFOKNT.toDesOKT (T := tD) hpro hFOKNT rfl
    (fun _ _ ⟨hb, _⟩ => by subst hb; omega)
  simpa only [natDesLen, show 4 + (8 + (ndes w enc hw L hL).len + 1) =
    13 + (ndes w enc hw L hL).len by omega] using hDOKT

private theorem natDesSerOK_initVR_point {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (FB HB dst room hp_init Hm xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S_sig} (LX : Lay Xt) (hLX : LayW w LX)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → At.denote → Prop) (Pser : At.denote → Prop)
    (G : (Ty.prod At σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (hCost : (ndes w enc hw LX hLX).alloc x + (ndes w enc hw LX hLX).time x +
      bs.length + w + 20 ≤ tD)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SA.bits v.1) v.1) :
    DesSerOKV I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        RelO p.1 z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) G := by
  set pc := natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst with hpcDef
  set P := phaseProg pc body with hPdef
  set lD := natDesLen enc hw LX hLX with hlD
  obtain ⟨-, hWH⟩ := hW
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hload := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
  set c0 := loadCfg w (RAMSnapshot.empty numRegs) bs
  have h0 : BlockAt P 0 ([.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
        (natSerSuf SA (1 + lD + 5 + lB + 7) ++ [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, natInitPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have h0' := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0' (o' := 1 + lD) (by simp [hlD, natDesLen])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + lB + 7) (by simp [pairLoadCode])
  have hDes := (ndesPhase_desOKT_point (I := I) hw M enc P 1 HB tD LX hLX bs x
    hCost hxEnc hxOK hxFit h0'.left).1
  obtain ⟨gD, hD⟩ := hDes bs x ⟨rfl, rfl⟩
  have hP1 := straight_spec (spec := wireSpec I) w M P [.const regHp HB] 0 h0.left
  have hP1' : BlockSpec (spec := wireSpec I) w M P 0 1 (fun c => c = c0)
      (fun c c' => c' = execs [.const regHp HB] c) 1
      (fun c => pure (some (execs [.const regHp HB] c))) :=
    block_mono hP1 (fun _ _ _ => ⟨hHBf, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  set cA := execs [RAMInstr.const regHp HB] c0
  have hA1 : cA.data.regs regHp = HB := by
    simp [cA, exec, MainSecurity.RAMData.set, Function.update]
  have hA2 : cA.data.mem = c0.data.mem := by simp [cA, exec, MainSecurity.RAMData.set]
  have hDpre : DesPre w HB tD bs cA := by
    refine ⟨fun i hi => by rw [hA2]; exact writeWords_input_lt _ bs w i hi, hin.2, hHB0,
      by omega, ?_⟩
    rw [hA1]; exact fits_mono (by omega) hWH
  have hP2 := desStore_spec w M enc P 1 lD FB HB tD Xt bs x hD h1.left
    (fits_mono (by omega) hFm)
  have hP0 := det_seq (o := 0) (la := 1) hP1' hP2 (by rintro c - rfl - -; exact hDpre)
  have hlenP : 1 + (lD + 5) = 1 + lD + 5 := by omega
  rw [hlenP] at hP0
  obtain ⟨-, -, -, hPpost, -⟩ := det_post hP0 (c := c0) rfl rfl
  set cD := gD cA
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, -, -, f7, -⟩ :=
    desStore_facts w enc FB HB tD Xt x cA hPpost (by omega)
  rw [hA1] at f3 f4
  have hframe : FramePre w enc (.cons x .nil : Env [Xt]) [1] HB dst room tB c1 := by
    have e1 : c1.data.regs regFp = FB := f1
    have e2 : c1.data.regs regHp = cD.data.regs regHp := f2
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons x .nil) [1] ∧ (∀ o ∈ [1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons x .nil)
    rw [e1, e2]
    refine ⟨⟨f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono (by omega) hFm,
      ⟨Repr_valFitsW w enc _ _ _ Xt x _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (pairLoadCode dst) (1 + lD + 5 + lB) h3.left
  have hlen7 : (pairLoadCode dst).length = 7 := rfl
  rw [hlen7] at hL1
  obtain ⟨tSH', hw', gH, _, hH⟩ :=
    natSerHalt_spec (spec := wireSpec I) hw M enc P (1 + lD + 5 + lB + 7) HB Hm tS SA Pser
      (fun bs' a => bs' = SA.bits a) htS (fun _ _ => rfl) h4.left
  let FD : (At.prod σ).denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc (At.prod σ) HB dst room tB c1 v c' ∧ G v
  have hFD : ∀ v c', FD v c' →
      c'.data.regs regHp ≤ hp_init ∧
      SafeAll w (pairLoadCode dst) c' ∧
      Computational.Proofs.WordRAM.Native.PqPhaseCodec.NatSerHaltPre w enc HB Hm tS At v.1
        (execs (pairLoadCode dst) c') ∧
      Repr w enc HB (c'.data.regs regHp) c'.data.mem σ v.2
        ((execs (pairLoadCode dst) c').data.regs regSt) ∧ HB ≤ c'.data.regs regHp := by
    rintro v c' ⟨⟨d1, d2, d3, d4, -⟩, -⟩
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨-, -, _, x3, x4⟩ := d4
    obtain ⟨e1, e2, e3, -, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨by omega, ?_, ⟨?_, by rw [e3]; omega, by rw [e3]; omega, hWH⟩, ?_, by omega⟩
    · refine pairLoadCode_safe w dst c' (fits_mono (by omega) hFm) ?_ ?_
      · rw [d1]; exact fits_mono (by omega) hFm
      · rw [d1]; exact fits_mono (by omega) hFm
    · rw [e1, e3, e5, d1]; exact x3
    · rw [e2, d1]; exact x4
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FD v c)
      (fun c _ h => (hFD h.choose c h.choose_spec).2.1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hv⟩ - -
    exact ⟨v.1, hPG v hv.2, (hFD v c hv).2.2.1⟩)
  have hpl : pc.pre.length = 1 + lD + 5 := by
    simp [hpcDef, natInitPC, hlD, stStoreCode]; omega
  have hsl : pc.suf.length = 7 + (natSerSuf SA (1 + lD + 5 + lB + 7)).length := by
    simp [hpcDef, natInitPC, hlD, pairLoadCode]; omega
  refine ⟨c0, 1 + (tD + 5), 7 + tSH', hw',
    fun c => execs (stStoreCode FB) (gD (execs [.const regHp HB] c)),
    fun c => gH (execs (pairLoadCode dst) c), HB, fun c => ∃ v, FD v c, hload, le_rfl,
    by simp [hpcDef, natInitPC]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP0 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) (by omega)
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hv hg
    rw [hpl] at hpc
    have hv' : FD v c' := ⟨frameDiscipline_mono hv htm, hg⟩
    obtain ⟨hbound, -, hSH, hSt, hHB'⟩ := hFD v c' hv'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, -, o5, o6, o7⟩ := hHpost v.1 (hPG v hg) hSH
    obtain ⟨-, -, e3, -, e5⟩ := pairLoadCode_exec dst c'
    refine ⟨⟨v, hv'⟩, o2, o7, ?_, ?_⟩
    · dsimp only [pc, natInitPC]
      rw [o1]; exact hOut v hg
    · dsimp only [pc, natInitPC]
      simp only [NatInvAt, haltSnap]
      rw [o3, e3, o5]
      refine ⟨hHB', hbound, hHm, ?_⟩
      exact Repr_stable w enc (fun a _ ha => by rw [o6 a (by rw [e3]; exact ha), e5]) σ v.2 _ hSt

private theorem natInit_phaseOKG_and_touched_point
    {B w : ℕ} (hw : 0 < w) (M : RAMMacros) (enc : (b : S_sig.Base) → S_sig.den b → List Bool)
    (Ans : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (FB HB dst room hp_init Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S_sig} (LX : Lay Xt) (hLX : LayW w LX)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA)
    (cm : Comp O I [Xt] (.prod At σ))
    {F_time : Env [Xt] → ℕ}
    (hg : GenOKCFHT (wireAnsPred Ans) w M enc Ans (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) F_time cm)
    (hreq : compReq E EC cm ≤ room)
    (dec : List Bool → At.denote)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (hCost : (ndes w enc hw LX hLX).alloc x + (ndes w enc hw LX hLX).time x +
      bs.length + w + 20 ≤ tD)
    (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a)
    (htB : F_time (.cons x .nil) ≤ tB)
    (hfuel : (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tPre + tB +
      (natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w enc Ans cm (.cons x .nil)) :
    let pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst
    PhaseOKG w M enc Ans (compilePhase w E EC pc cm) fuel (RAMSnapshot.empty numRegs) bs cm
      (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec I) w M (compilePhase w E EC pc cm) fuel
          (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natInitPC hw FB HB room xMax (compLen E EC cm) tD tS LX hLX SA dst with hpcDef
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hdsV := natDesSerOK_initVR_point (I := I) (σ := σ) hw M enc FB HB dst room hp_init
    Hm xMax (compLen E EC cm) tB tD tS LX hLX SA _ hlB
    (fun bs' a => dec bs' = a) (fun _ => True) (fun _ => True) (fun _ _ => trivial)
    hW hL hΔ hHm bs hin hxEnc hxOK hxFit hCost (fun a _ => htS a) (fun v _ => hOut v.1)
  have hds := desSerOKG_of_desSerOK (Ans := Ans) (cm := cm) (desSerOK_of_V hdsV)
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq _ bs (.cons x .nil) htB hfuel id _ hds hfits,
    ?_⟩
  intro out c_end
  obtain ⟨-, time, htb, okHT⟩ := hg
  set body := compileComp w E EC cm pc.offs pc.dst pc.pre.length
  set Pprog := phaseProg pc body with hPdef
  set lD := natDesLen enc hw LX hLX with hlD
  have hWH := hW.2
  have hdst := hL.1
  have hHB0 := hL.2.1
  have hFB := hL.2.2
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hHBf : Fits w HB := fits_mono (by omega) hFm
  have hDS_tch := natDesSerOK_initVR_point (I := I) (σ := σ) hw M enc FB HB dst room hp_init
    Hm xMax (compLen E EC cm) tB tD tS LX hLX SA body hlB (fun _ _ => True) (fun _ => True)
    (fun v => v ∈ gsupp I Ans (wireEval cm (.cons x .nil))) (fun _ _ => trivial)
    hW hL hΔ hHm bs hin hxEnc hxOK hxFit hCost (fun a _ => htS a) (fun _ _ => trivial)
  have h0 : BlockAt Pprog 0 ([.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++
        (natSerSuf SA (1 + lD + 5 + compLen E EC cm + 7) ++ [.halt regOut regLen])))))) := by
    rw [hPdef, hpcDef]; simp only [phaseProg, natInitPC, hlD, List.append_assoc]
    exact blockAt_whole _
  have h0' := blockAt_cons_right h0 (o' := 1) (by simp)
  have h1 := blockAt_cons_right h0' (o' := 1 + lD) (by simp [hlD, natDesLen])
  have h2 := blockAt_cons_right h1 (o' := 1 + lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := 1 + lD + 5 + compLen E EC cm) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := 1 + lD + 5 + compLen E EC cm + 7) (by simp [pairLoadCode])
  have hDesT := ndesPhase_desOKT_point (I := I) hw M enc Pprog 1 HB tD LX hLX bs x
    hCost hxEnc hxOK hxFit h0'.left
  have hpl : pc.pre.length = 1 + lD + 5 := by simp [hpcDef, natInitPC, hlD, stStoreCode]; omega
  have hsl : pc.suf.length = 7 + (natSerSuf SA (1 + lD + 5 + compLen E EC cm + 7)).length := by
    simp [hpcDef, natInitPC, hlD, pairLoadCode]; omega
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length body := blockAt_append _ _ _
  exact desSerOKV_touched_where (wireAnsPred Ans) (B := B) hlB hDS_tch (fun _ hv => hv)
    ((htb _).trans htB) hfits (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq hblk)
    (fun c₀ hload => ramLoad_touched_lt hload (emptySnap_touched_lt _ B)
      (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm)
    (FB := FB)
    (fun c₀ hload => by
      have hload0 := ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf
      rw [hload0, Option.some.injEq] at hload; subst hload
      have hDpre : DesPre w HB tD bs
          (exec (.const regHp HB) (loadCfg w (RAMSnapshot.empty numRegs) bs)) :=
        ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0,
          by simp [exec, MainSecurity.RAMData.set, Function.update],
          by simp [exec, MainSecurity.RAMData.set, Function.update]; exact fits_mono (by omega) hWH⟩
      exact initDesStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl h0.left hHBf
        hDesT h1.left (by omega) ⟨rfl, rfl⟩ hDpre (by omega) (by omega))
    (by
      rw [hpl]
      exact pairNatSerSuf_suffix_spec_touched (spec := wireSpec I) (M := M) (σ := σ)
        hw SA hSA hsl hB (fun _ => True) (fun a _ => htS a) h3.left h4.left)
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ _ => by
      have hpcDst : pc.dst = dst := by rw [hpcDef]; rfl
      have htb_x := htb (.cons x .nil)
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, v, trivial,
        by rw [d1, ← hpcDst]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4,
        by omega, hWH⟩)
    fuel

end CustomInitCloser

/-! ## 2. `Auth.shcr` Arithmetic, Codec, `RedGenOK2HT`, and `CompXB` Helpers -/

section Helpers

@[expose] def sentinelDecBytes (cap : ℕ) (bs : List Bool) : Bytes :=
  match BitCodec.decode (α := Bytes) bs with
  | some (x, _) => x
  | none => List.replicate (cap + 1) 0

theorem sentinelDecBytes_encode (cap : ℕ) (x : Bytes) :
    sentinelDecBytes cap (BitCodec.encode x) = x := by
  unfold sentinelDecBytes
  have h := lawful_bytes x []
  rw [List.append_nil] at h
  rw [h]

theorem sentinelDecBytes_decode_some {cap : ℕ} {bs : List Bool} {c : Bytes}
    (hdec : sentinelDecBytes cap bs = c) (hlen : c.length ≤ cap) :
    ∃ c' tail, BitCodec.decode (α := Bytes) bs = some (c', tail) := by
  unfold sentinelDecBytes at hdec
  cases hd : BitCodec.decode (α := Bytes) bs with
  | none =>
    rw [hd] at hdec
    have hrep : (List.replicate (cap + 1) (0 : UInt8)).length = c.length :=
      congrArg List.length hdec
    rw [List.length_replicate] at hrep
    omega
  | some p =>
    exact ⟨p.1, p.2, rfl⟩

theorem snap_touched_lt_max (C : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max C (snap.touched.sup id + 1) :=
  fun _ ha =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

theorem auShcr_hw8 {w : ℕ} (hw : 64 ≤ w) : 8 ≤ w := by omega

private theorem wordsFor_le_div64_add_one {w m : ℕ} (hw64 : 64 ≤ w) :
    wordsFor w m ≤ m / 64 + 1 := by
  have hw0 : 0 < w := by omega
  unfold wordsFor
  simp only [Nat.ne_of_gt hw0, ↓reduceIte]
  have hlt : m + w - 1 < (m / 64 + 2) * w := by
    have hd := Nat.div_add_mod m 64
    have hm := Nat.mod_lt m (by decide : 0 < 64)
    have hmul : 64 * (m / 64) ≤ w * (m / 64) := Nat.mul_le_mul_right _ hw64
    calc m + w - 1
        = 64 * (m / 64) + m % 64 + w - 1 := by omega
      _ < w * (m / 64) + w + w := by omega
      _ = (m / 64 + 2) * w := by ring
  exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))

theorem auShcr_inOK_of_le (h : AuShcrWidthHyps S b w n) (bs : List Bool)
    (hbs : bs.length ≤ authNIO n + 1) :
    InOK w (shcrHB w n) bs := by
  have hw0 : 0 < w := h.hw0
  have hw64 := h.hw64
  have hfitMax : Fits w (authNIO n + 1) :=
    fits_of_ramWidthOK h.hwOK (v := authNIO n + 1) (by
      have hmul : 2 * (authNIO n + 1) ≤
          (2 * pqxdhRAMTimeMin S b (b.q_ro + b.q_roRoot) (authNIO n) + authNIO n + 1) *
            (w + 1) := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul (by omega) (by omega)
      omega)
  refine ⟨fits_mono hbs hfitMax, ?_⟩
  rw [packBits_length hw0]
  have hwf : wordsFor w bs.length ≤ wordsFor w (authNIO n) + 1 := by
    have hdiv : (bs.length + w - 1) / w ≤ ((authNIO n + w - 1) + w) / w :=
      Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hw0] at hdiv
    simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte]
    exact hdiv
  dsimp only [shcrHB, shcrFB]
  omega

private theorem boolLay_ndesSlopeTD_le {w : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD boolLay w 1 ≤ 30000 := by
  have hs : laySlope boolLay + 2 ≤ 20 := by decide
  have hc : layConst boolLay ≤ 500 := by decide
  unfold ndesSlopeTD; omega

private theorem fin2Pair_pbPair_ndesSlopeTD_le {w n len : ℕ} (hw192 : w ≤ 192)
    (hlen : len ≤ authNIO n + 1) :
    ndesSlopeTD (fin2PairLay (pbPairLay 32 1568)) w len ≤ 70 * (authNIO n + 1) + 30000 := by
  have hs : laySlope (fin2PairLay (pbPairLay 32 1568)) + 2 ≤ 70 := by decide
  have hc : layConst (fin2PairLay (pbPairLay 32 1568)) ≤ 5000 := by decide
  have hm : (laySlope (fin2PairLay (pbPairLay 32 1568)) + 2) * len ≤ 70 * (authNIO n + 1) :=
    Nat.mul_le_mul hs hlen
  unfold ndesSlopeTD; omega

theorem genOKCHT_to_CFHT {S₀ : Sig} {O₀ : Ops S₀} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {J : Iface S₀ T₀}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {P : ∀ q : (wireSpec J).Domain, (wireSpec J).Range q → Prop}
    {w₀ B₀ : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen}
    {len req : ℕ} {X : Env Γ → ℕ} {cm : Comp O₀ J Γ t}
    (h : GenOKCHT P w₀ M enc A B₀ g len req X cm) :
    GenOKCFHT P w₀ M enc A g len req (fun ρ => B₀ * cm.cost + X ρ) cm := h

theorem auShcr_compXB_phase {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ u) :
    CompXB (I := kiPrJ w hw0) (auShcrAns w hw0) (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) cm
      (exactX (I := kiPrJ w hw0) (auShcrAns w hw0) (pqAuthEMF w)
        (pqECNatAuthPrimG w hw0 authAnsCap) cm) :=
  compXB_exactX_pqAuthPrimG (pqBaseSampFn w hw0) (auAuthPrimCapG authAnsCap) (pqAuthEMF w)
    (pqECNatAuthPrimG w hw0 authAnsCap) cm

theorem auShcr_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    @RedGenOK2HT _ _ _ _ (kiPrJ w (auShcr_hw0 hw64))
      (kiPrWS w (auShcr_hw0 hw64)).domCodec (kiPrWS w (auShcr_hw0 hw64)).pairCodec
      _ _ _ _ _ _ _ _ _ 35 w RAMMacros.none sEnc
      (auShcrAns w (auShcr_hw0 hw64)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (auShcr_hw0 hw64) authAnsCap)
      (canonAuShcrR2 S b w (auShcr_hw0 hw64)) :=
  canonAuShcrG_redGenOK2HT S b hw64 hw192

private theorem auShcr_bitsEC {w : ℕ} (hw : 64 ≤ w) :
    ShcrBitsEC hw (auAuthPrimCapG authAnsCap)
      (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap) where
  samp_le s x := (pqECNatReSampG_sampX (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw)
    (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp =
      pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) s x).le
  query_le g x := pqECNatReSampG_queryX_bits_le (B := pqAuthPrimAnsBridge) w (auShcr_hw0 hw)
    (pqBaseSampFn w (auShcr_hw0 hw))
    (rfl : (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 hw))).smp =
      pqSampR w (auShcr_hw0 hw))
    (pqAuthPrimQuerySer (auShcr_hw0 hw)) (auAuthPrimCapG authAnsCap) g x

private theorem shcrTSI_le_tsMax (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTSI ≤ pqCanonTSMax (authNIO n) := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; omega

private theorem shcrTSC_le_tsMax (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTSC ≤ pqCanonTSMax (authNIO n) := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; omega

private theorem shcrTSF_le_tsMax (S : Setup) (b : QueryBudget) (n : ℕ) :
    (canonAuthHeadlineFuels S b n).shcrTSF ≤ pqCanonTSMax (authNIO n) := by
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels, pqCanonTSMax]; omega

private theorem compReq_auCapG_eq (w : ℕ) (hw0 : 0 < w) (m cap : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t),
      compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 m) cm =
        compReq (pqAuthEMF w) (pqECNatAuthPrim w hw0 cap) cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [compReq, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compReq, ih1, ih2]; rfl
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compReq, ih]; rfl

private theorem auShcr_layoutOK_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).init) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (auShcr_hw0 hw) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (auShcr_hw0 hw)).1.2)

private theorem auShcr_layoutOK_cd (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).chDone) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (auShcr_hw0 hw) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (auShcr_hw0 hw)).2.2.1.2)

private theorem auShcr_layoutOK_fin (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    LayoutOK (shcrFB w n) (shcrHB w n) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (auShcr_hw0 hw) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 hw)).finish) :=
  shcr_layoutOK_of_le w n _
    ((compReq_auCapG_eq w (auShcr_hw0 hw) authAnsCap authAnsCap _).trans_le
      (shcrAH_phases_le (cap := authAnsCap) S b tightWidths hw (auShcr_hw0 hw)).2.2.2.2.2.2)

section Arm2TUnfold

attribute [local irreducible] canonAuShcrR2

private theorem auShcr_arm2T_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := auShcr_hw0 hw
    let hw8 := auShcr_hw8 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let pc := natInitPC hw0 (shcrFB w n) (shcrHB w n)
      (compReq (pqAuthEMF w) EC Rd.init) F.shcrXI
      (compLen (pqAuthEMF w) EC Rd.init) F.shcrTDI F.shcrTSI
      (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168) (unitSer w []) 3
    let T := auShcrArm2T S b hw n
    T.initP = compilePhase w (pqAuthEMF w) EC pc Rd.init ∧
    T.tInit = pc.tPre + (35 * Rd.init.cost + F.shcrXI) + pc.tSuf + 1 := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  exact ⟨rfl, rfl⟩

private theorem auShcr_arm2T_cd (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := auShcr_hw0 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let pc := natCdPC hw0 (shcrFB w n)
      (compReq (pqAuthEMF w) EC Rd.chDone) F.shcrXC
      (compLen (pqAuthEMF w) EC Rd.chDone) F.shcrTDC F.shcrTSC
      boolLay (layW_bool w) (pbSer w 1568 []) 3
    let T := auShcrArm2T S b hw n
    T.chDoneP = compilePhase w (pqAuthEMF w) EC pc Rd.chDone ∧
    T.tCD = pc.tPre + (35 * Rd.chDone.cost + F.shcrXC) + pc.tSuf + 1 := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  exact ⟨rfl, rfl⟩

private theorem auShcr_arm2T_fin (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := auShcr_hw0 hw
    let hw8 := auShcr_hw8 hw
    let F := canonAuthHeadlineFuels S b n
    let Rd := canonAuShcrR2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let pc := natFin2PC hw0 (shcrFB w n)
      (compReq (pqAuthEMF w) EC Rd.finish) F.shcrXF
      (compLen (pqAuthEMF w) EC Rd.finish) F.shcrTDF F.shcrTSF
      (fin2PairLay (pbPairLay 32 1568)) (layW_fin2Pair (layW_pbPair hw8 32 1568))
      (pbSer w 1568 []) 3
    let T := auShcrArm2T S b hw n
    T.finishP = compilePhase w (pqAuthEMF w) EC pc Rd.finish ∧
    T.tFin = pc.tPre + (35 * Rd.finish.cost + F.shcrXF) + pc.tSuf + 1 := by
  dsimp only [auShcrArm2T]
  rw [canonAuShcrNatRC2_eq_ec S b hw n (canonAuthHeadlineFuels S b n)]
  exact ⟨rfl, rfl⟩

end Arm2TUnfold

private abbrev auShcrInitTD (n : ℕ) : ℕ :=
  65 * (authNIO n + 1) + authNIO n / 64 + 30000

private abbrev auShcrInitXMax (n : ℕ) : ℕ :=
  5 * (authNIO n + 1) - authNIO n / 64 + 1000000000

private theorem auShcrInitTD_add_xMax (S : Setup) (b : QueryBudget) (n : ℕ) :
    auShcrInitTD n + auShcrInitXMax n =
      (canonAuthHeadlineFuels S b n).shcrTDI + (canonAuthHeadlineFuels S b n).shcrXI := by
  have hdiv : authNIO n / 64 ≤ 5 * (authNIO n + 1) := by omega
  dsimp only [auShcrInitTD, auShcrInitXMax, canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

private theorem pbPair_1568_3168_ndes_cost_le {w n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (x : Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ authNIO n) :
    let hw0 := auShcr_hw0 hw64
    let hw8 := auShcr_hw8 hw64
    (ndes w sEnc hw0 (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168)).alloc x +
      (ndes w sEnc hw0 (pbPairLay 1568 3168) (layW_pbPair hw8 1568 3168)).time x +
      (BitCodec.encode x).length + w + 20 ≤ auShcrInitTD n := by
  dsimp only
  have hlen : (BitCodec.encode x).length =
      (BitCodec.encode x.1).length + (BitCodec.encode x.2).length := by
    rw [← pbPair_layEnc 1568 3168 x]
    simp only [pbPairLay, pbPqLay, pbLay, layEnc, List.length_append]
    rfl
  have hw1 := wordsFor_le_div64_add_one (w := w) (m := (BitCodec.encode x.1).length) hw64
  have hw2 := wordsFor_le_div64_add_one (w := w) (m := (BitCodec.encode x.2).length) hw64
  have hfsz : Frame.size (.listFixed 8) ≤ 10 := by decide
  have hd_sum : (BitCodec.encode x.1).length / 64 + (BitCodec.encode x.2).length / 64 ≤
      authNIO n / 64 := by
    have h1 := Nat.mul_div_le (BitCodec.encode x.1).length 64
    have h2 := Nat.mul_div_le (BitCodec.encode x.2).length 64
    have h3 : 64 * ((BitCodec.encode x.1).length / 64 + (BitCodec.encode x.2).length / 64) ≤
        authNIO n := by omega
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr (by rw [Nat.mul_comm]; exact h3)
  simp only [pbPairLay, pbPqLay, pbLay, ndes, ndesProd, ndesBase]
  change (3 + (1 + wordsFor w (BitCodec.encode x.1).length) +
      (1 + wordsFor w (BitCodec.encode x.2).length)) +
    (6 + (((64 * ((BitCodec.encode x.1).length + Frame.size (.listFixed 8)) + 16) + 1) +
      (1 + (((64 * ((BitCodec.encode x.2).length + Frame.size (.listFixed 8)) + 16) + 1) + 2)))) +
    (BitCodec.encode x).length + w + 20 ≤ auShcrInitTD n
  unfold auShcrInitTD
  omega

private theorem auShcr_exactX_init_le_xMax (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (x : Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ authNIO n) :
    exactX (I := kiPrJ w (auShcr_hw0 hw64)) (auShcrAns w (auShcr_hw0 hw64)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (auShcr_hw0 hw64) authAnsCap)
      (canonAuShcrR2 S b w (auShcr_hw0 hw64)).init (.cons x .nil) ≤ auShcrInitXMax n := by
  refine (shcr_exactX_init_le_G S b hw64 (auShcrAns w (auShcr_hw0 hw64))
    (auAuthPrimCapG authAnsCap) x le_rfl le_rfl).trans ?_
  have hlen : 9 * (x.1.length + x.2.length) + 2 ≤ authNIO n := by
    have henc : (BitCodec.encode x).length = 9 * x.1.length + 1 + (9 * x.2.length + 1) := by
      rw [← pbPair_layEnc 1568 3168 x]
      simp only [pbPairLay, pbPqLay, pbLay, layEnc, List.length_append]
      change (BitCodec.encode x.1).length + (BitCodec.encode x.2).length = _
      rw [bytes_encode_length, bytes_encode_length]
    omega
  set q1 := (x.1.length + 31) / 32
  set q2 := (x.2.length + 31) / 32
  have hq1 : 32 * q1 ≤ x.1.length + 31 := Nat.mul_div_le (x.1.length + 31) 32
  have hq2 : 32 * q2 ≤ x.2.length + 31 := Nat.mul_div_le (x.2.length + 31) 32
  have hq64 : 64 * (authNIO n / 64) ≤ authNIO n := Nat.mul_div_le (authNIO n) 64
  unfold shcrInitClampBound auShcrInitXMax
  omega

private theorem auShcrHp₁_zero (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) (n : ℕ) :
    auShcrHp₁ S b hw0 n (authKindCounts b 0 - authKindCounts b 0)
      (authKindCounts b 1 - authKindCounts b 1) = auShcrHpInit S b hw0 n := by
  rw [Nat.sub_self, Nat.sub_self]; dsimp only [auShcrHp₁]; omega

private theorem auShcrHp₁_step_cd_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (n : ℕ) (rem : Fin 2 → ℕ) :
    auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1) +
      ((canonAuthHeadlineFuels S b n).shcrTDC +
        (35 * (canonAuShcrR2 S b w hw0).chDone.cost +
          (canonAuthHeadlineFuels S b n).shcrXC)) ≤
      auShcrHpD S b hw0 n := by
  have hm0 : (authKindCounts b 0 - rem 0) * PqCanonAuthShcrStrongDefs.auShcrDelta S b n 0 ≤
      authKindCounts b 0 * PqCanonAuthShcrStrongDefs.auShcrDelta S b n 0 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hm1 : (authKindCounts b 1 - rem 1) * PqCanonAuthShcrStrongDefs.auShcrDelta S b n 1 ≤
      authKindCounts b 1 * PqCanonAuthShcrStrongDefs.auShcrDelta S b n 1 :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  dsimp only [auShcrHpD, auShcrHp₁]
  generalize (canonAuthHeadlineFuels S b n).shcrTDC +
    (35 * (canonAuShcrR2 S b w hw0).chDone.cost +
      (canonAuthHeadlineFuels S b n).shcrXC) = C
  omega

private theorem auShcr_pbSer_time_cd_le (S : Setup) (b : QueryBudget) (w n : ℕ)
    {c' : Bytes} (hc' : c'.length ≤ 29127) :
    5 + (pbSer w 1568 []).time c' + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSC := by
  have ht := pbSer_time_le w 1568 c'
  rw [bytes_encode_length] at ht
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

private theorem auShcr_pbSer_time_fin_le (S : Setup) (b : QueryBudget) (w n : ℕ)
    {o : Bytes} (ho : o.length ≤ max 1568 (n / 9)) :
    5 + (pbSer w 1568 []).time o + 5 ≤ (canonAuthHeadlineFuels S b n).shcrTSF := by
  have ht := pbSer_time_le w 1568 o
  rw [bytes_encode_length] at ht
  have hn_io : n ≤ authNIO n := authNIO_ge_n n
  have hmin_io : 2 ^ 20 ≤ authNIO n := Nat.le_max_right _ _
  have hmul : 9 * o.length ≤ authNIO n := by
    rcases le_max_iff.mp ho with h1 | h2
    · omega
    · have h9 : 9 * (n / 9) ≤ n := Nat.mul_div_le n 9
      omega
  dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
  omega

private theorem natInitPC_compilePhase_eq {w : ℕ} (hw0 : 0 < w)
    (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (FB HB room xMax₁ xMax₂ tD₁ tD₂ tS : ℕ)
    {Xt At σ : Ty pqAtomicSig} (LX : Lay Xt) (hLX : LayW w LX)
    (SA : NSerI w sEnc regLen At [])
    (cm : Comp pqAtomicOps (kiPrJ w hw0) [Xt] (.prod At σ)) :
    compilePhase w E EC (natInitPC hw0 FB HB room xMax₁ (compLen E EC cm) tD₁ tS LX hLX SA 3) cm =
      compilePhase w E EC (natInitPC hw0 FB HB room xMax₂ (compLen E EC cm) tD₂ tS LX hLX SA 3) cm :=
  rfl

private theorem auShcr_compXB_fin (S : Setup) (b : QueryBudget) {w n nQ : ℕ}
    (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) (hnQ_n : nQ ≤ n)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 hw64)).σ.denote)
    (hKey : ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1)
    (c : Bool) (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    ∃ X, CompXB (I := kiPrJ w (auShcr_hw0 hw64)) (auShcrAns w (auShcr_hw0 hw64)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 hw64) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 hw64)).finish X ∧
      X (.cons s (.cons c (.cons x₂ .nil))) ≤ (canonAuthHeadlineFuels S b n).shcrXF := by
  have hlen : 9 * (x₂.1.length + x₂.2.length) + 2 ≤ n + 2 ^ 20 := by
    have henc : ((shcrWire (authGame S)).cIn₂.encode x₂).length =
        9 * x₂.1.length + 1 + (9 * x₂.2.length + 1) := by
      change (BitCodec.encode x₂).length = _
      rw [← pbPair_layEnc 32 1568 x₂]
      simp only [pbPairLay, pbPqLay, pbLay, layEnc, List.length_append]
      change (BitCodec.encode x₂.1).length + (BitCodec.encode x₂.2).length = _
      rw [bytes_encode_length, bytes_encode_length]
    have hnio : authNIO n ≤ n + 2 ^ 20 := by unfold authNIO; omega
    omega
  have hBnd : clampPairCost 32 1568 x₂.1.length x₂.2.length +
      min (AuthKindFuels.ofBudget S b).K_on s.1.2.2.2.2.2.2.1.length *
        shcrFinishBitsIterCost w ((auAuthPrimCapG authAnsCap) (.inl .kemDecaps))
          29127 (n / 9) 32 1568 29127 ≤
      (canonAuthHeadlineFuels S b n).shcrXF := by
    have hcapDec : (auAuthPrimCapG authAnsCap) (.inl .kemDecaps) = 2 ^ 17 := rfl
    rw [hcapDec]
    have hKon : (AuthKindFuels.ofBudget S b).K_on = authKindCounts b 0 :=
      AuthKindFuels.K_on_eq_M_on S b
    have hmin_le : min (AuthKindFuels.ofBudget S b).K_on s.1.2.2.2.2.2.2.1.length ≤
        authKindCounts b 0 := (Nat.min_le_left _ _).trans hKon.le
    set q1 := (x₂.1.length + 31) / 32
    set q2 := (x₂.2.length + 31) / 32
    have hq1 : 32 * q1 ≤ x₂.1.length + 31 := Nat.mul_div_le (x₂.1.length + 31) 32
    have hq2 : 32 * q2 ≤ x₂.2.length + 31 := Nat.mul_div_le (x₂.2.length + 31) 32
    have hClamp : clampPairCost 32 1568 x₂.1.length x₂.2.length ≤ 5 * (n + 1) + 15000000 := by
      unfold clampPairCost
      change (1377 * (32 + 32) + 1377 * (q1 + (32 + 31) / 32 + 2)) +
        (1377 * (1568 + 1568) + 1377 * (q2 + (1568 + 31) / 32 + 2)) ≤ _
      omega
    have hIter : shcrFinishBitsIterCost w (2 ^ 17) 29127 (n / 9) 32 1568 29127 ≤
        49 * (n + 1) + 32000000 := by
      have hd32 : 32 / w = 0 := Nat.div_eq_of_lt (by omega)
      have hd1568 : 1568 / w ≤ 24 := (Nat.div_le_div_left hw64 (by decide)).trans (by decide)
      have hd29127 : 29127 / w ≤ 455 := (Nat.div_le_div_left hw64 (by decide)).trans (by decide)
      have h9 : 9 * (n / 9) ≤ n := Nat.mul_div_le n 9
      unfold shcrFinishBitsIterCost qBits2 pbytesEqCost
      rw [hd32]
      omega
    have hMul : min (AuthKindFuels.ofBudget S b).K_on s.1.2.2.2.2.2.2.1.length *
        shcrFinishBitsIterCost w (2 ^ 17) 29127 (n / 9) 32 1568 29127 ≤
        authKindCounts b 0 * (49 * (n + 1) + 32000000) :=
      Nat.mul_le_mul hmin_le hIter
    have hQuad : authKindCounts b 0 ≤ authKindCounts b 0 * (authKindCounts b 0 + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [canonAuthHeadlineFuels, canonAuthNatFuels]
    nlinarith [hClamp, hMul, hQuad]
  obtain ⟨X, hXB, hXle⟩ := shcr_xFin_clamped_bits_ec S b hw64 (auAuthPrimCapG authAnsCap)
    (pqECNatAuthPrimG w (auShcr_hw0 hw64) authAnsCap) (auShcr_bitsEC hw64) hBnd
  exact ⟨X, hXB, hXle s c x₂ hKey.tsk_ok
    (fun r hr => (hKey.rr_ok r hr).trans (Nat.div_le_div_right hnQ_n))
    le_rfl hKey.tpk_ok le_rfl le_rfl⟩

end Helpers

/-! ## 3. Generic Per-Phase Closers (`init`, `cd`, `fin`) without `nQ ≤ 2 ^ 20` -/

set_option linter.style.haveILetI false in
/-- **`init` (`PhaseOKG ∧ touched < canonSpace`)** for `canonAuShcrR2` at general `(w, n)`
(unconditional in `n`, zero `nQ` dependency). -/
theorem auShcr_init_both (h : AuShcrWidthHyps S b w n) (x : Bytes × Bytes)
    (hx : ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
      T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)
      (canonAuShcrR2 S b w hw0).init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs)
          (q : Unit × (canonAuShcrR2 S b w hw0).σ.denote) =>
        (shcrWire (authGame S)).cAIn.decodeOut p.1 = q.1 ∧
          auShcrInv₁ S b hw0 n b.q_total (authKindCounts b) p.2 q.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.initP T.tInit
          (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)) →
      ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hT := auShcr_arm2T_init S b h.hw64 n
  dsimp only at hT ⊢
  rw [hT.1, hT.2]
  set Rd := canonAuShcrR2 S b w hw0
  set EC := pqECNatAuthPrimG w hw0 authAnsCap
  set F := canonAuthHeadlineFuels S b n
  set pc' := natInitPC hw0 (shcrFB w n) (shcrHB w n)
    (compReq (pqAuthEMF w) EC Rd.init) (auShcrInitXMax n)
    (compLen (pqAuthEMF w) EC Rd.init) (auShcrInitTD n) F.shcrTSI
    (pbPairLay 1568 3168) (layW_pbPair (auShcr_hw8 h.hw64) 1568 3168) (unitSer w []) 3
  have hProgEq := natInitPC_compilePhase_eq hw0 (pqAuthEMF w) EC
    (shcrFB w n) (shcrHB w n) (compReq (pqAuthEMF w) EC Rd.init)
    F.shcrXI (auShcrInitXMax n) F.shcrTDI (auShcrInitTD n) F.shcrTSI
    (pbPairLay 1568 3168) (layW_pbPair (auShcr_hw8 h.hw64) 1568 3168) (unitSer w []) Rd.init
  rw [hProgEq]
  have hSum := auShcrInitTD_add_xMax S b n
  have hFuelEq : pc'.tPre + (35 * Rd.init.cost + auShcrInitXMax n) + pc'.tSuf + 1 =
      (natInitPC hw0 (shcrFB w n) (shcrHB w n)
        (compReq (pqAuthEMF w) EC Rd.init) F.shcrXI
        (compLen (pqAuthEMF w) EC Rd.init) F.shcrTDI F.shcrTSI
        (pbPairLay 1568 3168) (layW_pbPair (auShcr_hw8 h.hw64) 1568 3168) (unitSer w []) 3).tPre +
      (35 * Rd.init.cost + F.shcrXI) +
      (natInitPC hw0 (shcrFB w n) (shcrHB w n)
        (compReq (pqAuthEMF w) EC Rd.init) F.shcrXI
        (compLen (pqAuthEMF w) EC Rd.init) F.shcrTDI F.shcrTSI
        (pbPairLay 1568 3168) (layW_pbPair (auShcr_hw8 h.hw64) 1568 3168) (unitSer w []) 3).tSuf +
      1 := by
    dsimp only [pc', natInitPC, F]
    omega
  have hΔ : shcrHB w n + (auShcrInitTD n + (35 * Rd.init.cost + auShcrInitXMax n)) ≤
      auShcrHpInit S b hw0 n := by
    have hHB : shcrHB w n = auShcrHB w n := rfl
    rw [hHB]
    dsimp only [auShcrHpInit, Rd]
    omega
  have hg := genOKCHT_to_CFHT (J := kiPrJ w hw0) ((auShcr_redGenOK2HT S b h.hw64 h.hw192).init
    (auShcr_compXB_phase hw0 Rd.init))
  have hin := auShcr_inOK_of_le h ((shcrWire (authGame S)).cIn₁.encode x)
    (hx.trans (Nat.le_succ _))
  have htS_le := shcrTSI_le_tsMax S b n
  have hHp0 := auShcrHp₁_zero S b hw0 n
  have hHm := auShcrHp₁_le_hm S b (n := n) hw0 h.q192
    (Nat.sub_le (authKindCounts b 0) (authKindCounts b 0))
    (Nat.sub_le (authKindCounts b 1) (authKindCounts b 1))
  rw [hHp0] at hHm
  have hfits := canonAuShcr_fitsInit h.hw64 h.hw192 h.hS h.hwOK x hx
  have hboth := natInit_phaseOKG_and_touched_point (I := kiPrJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) hw0 RAMMacros.none sEnc
    (auShcrAns w hw0) (pqAuthEMF w) EC
    (shcrFB w n) (shcrHB w n) 3 (compReq (pqAuthEMF w) EC Rd.init)
    (auShcrHpInit S b hw0 n) (auShcrHm S b n) (auShcrInitXMax n)
    (35 * Rd.init.cost + auShcrInitXMax n) (auShcrInitTD n) F.shcrTSI
    _
    (pqCanonHm_add_ts_le S b htS_le)
    (pbPairLay 1568 3168) (layW_pbPair (auShcr_hw8 h.hw64) 1568 3168)
    (unitSer w []) (unitSer_t w []) Rd.init hg le_rfl
    (shcrWire (authGame S)).cAIn.decodeOut
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (auShcr_layoutOK_init S b h.hw64 n)
    hΔ hHm
    ((shcrWire (authGame S)).cIn₁.encode x) hin
    (pbPair_layEnc 1568 3168 x).symm (pbPair_layOK 1568 3168 x)
    (valFitsW_of_noNatList sEnc (pbPairLay 1568 3168) rfl x
      (by rw [pbPair_layEnc]; exact hin.1))
    (pbPair_1568_3168_ndes_cost_le h.hw64 h.hw192 x hx)
    (fun a => unitSer_tS_le w a)
    (fun a => by rw [unitSer_bits])
    (Nat.add_le_add_left (auShcr_exactX_init_le_xMax S b h.hw64 x hx) _)
    (le_of_eq hFuelEq) hfits
  exact ⟨phaseOKG_rel_mono
    (fun _ _ ⟨hd, hN⟩ => ⟨hd, le_rfl, le_rfl, by rwa [hHp0]⟩) hboth.1,
    hboth.2⟩

set_option linter.style.haveILetI false in
/-- Generic `chDone` (`PhaseOKG ∧ touched < B`) closer at arbitrary decoder `dec` and `nQ : ℕ`. -/
private theorem auShcr_cd_gen {nQ B : ℕ} (h : AuShcrWidthHyps S b w n)
    (hB : canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) ≤ B)
    (dec : List Bool → Bytes)
    (hOut : ∀ c', c'.length ≤ 29127 → dec ((pbSer w 1568 []).bits c') = c')
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hInv : auShcrInv₁ S b (auShcr_hw0 h.hw64) n k rem snap s)
    (hRch : auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ k rem s)
    (htch0 : ∀ a ∈ snap.touched, a < B) (c : Bool) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
      T.chDoneP T.tCD snap ((shcrWire (authGame S)).cAOut.encode c)
      (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons c .nil)) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) =>
        dec p.1 = c' ∧ auShcrInvD S b hw0 n c p.2 s) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.chDoneP T.tCD
          snap ((shcrWire (authGame S)).cAOut.encode c)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hT := auShcr_arm2T_cd S b h.hw64 n
  dsimp only at hT ⊢
  rw [hT.1, hT.2]
  obtain ⟨_, _, hNInv⟩ := hInv
  obtain ⟨_, _, _, hsFits, hKey⟩ := hRch
  have hg := genOKCHT_to_CFHT (J := kiPrJ w hw0) ((auShcr_redGenOK2HT S b h.hw64 h.hw192).chDone
    (auShcr_compXB_phase hw0 (canonAuShcrR2 S b w hw0).chDone))
  have hc0 : authKindCounts b 0 - rem 0 ≤ min b.q_on b.q_total + 1 :=
    (Nat.sub_le _ _).trans (Nat.le_succ _)
  have hc1 : authKindCounts b 1 - rem 1 ≤ b.q_total :=
    (Nat.sub_le _ _).trans (Nat.min_le_right _ _)
  have hfits := canonAuShcr_fitsCD h.hw64 h.hw192 h.hS h.hwOK hc0 hc1 s c hsFits
  have hlen : ∀ c' ∈ gsupp (kiPrJ w hw0) (auShcrAns w hw0)
      (wireEval (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons c .nil))),
      c'.length ≤ 29127 := by
    intro c' hc'
    rw [canonAuShcr_chCD_eq S b hw0 (auShcrAns w hw0) s c c' hc']
    exact hKey.tpk_ok
  have hcLen : ((shcrWire (authGame S)).cAOut.encode c).length = 1 := by cases c <;> rfl
  have hin := auShcr_inOK_of_le h ((shcrWire (authGame S)).cAOut.encode c)
    (by rw [hcLen]; exact Nat.le_add_left 1 (authNIO n))
  have htS_le := shcrTSC_le_tsMax S b n
  exact natCD_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B)
    hw0 RAMMacros.none sEnc
    (auShcrAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (shcrFB w n) (shcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).chDone)
    (auShcrHp₁ S b hw0 n (authKindCounts b 0 - rem 0) (authKindCounts b 1 - rem 1))
    (auShcrHpD S b hw0 n) (auShcrHm S b n)
    (canonAuthHeadlineFuels S b n).shcrXC
    (35 * (canonAuShcrR2 S b w hw0).chDone.cost + (canonAuthHeadlineFuels S b n).shcrXC)
    (canonAuthHeadlineFuels S b n).shcrTDC (canonAuthHeadlineFuels S b n).shcrTSC
    _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    boolLay (layW_bool w) rfl (pbSer w 1568 []) (pbSer_t w 1568 [])
    (canonAuShcrR2 S b w hw0).chDone hg le_rfl
    dec (fun c' => c'.length ≤ 29127) hlen
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (auShcr_layoutOK_cd S b h.hw64 n)
    (auShcrHp₁_step_cd_le S b hw0 n rem)
    (le_trans (Nat.le_add_right _ _) (auShcrHpD_add_fin_le_hm S b hw0 h.q192))
    (fun _ hc' => auShcr_pbSer_time_cd_le S b w n hc')
    hOut snap htch0 hNInv ((shcrWire (authGame S)).cAOut.encode c) hin
    (bool_layEnc c).symm (bool_layOK c)
    (valFitsW_of_noNatList sEnc boolLay rfl c (by rw [bool_layEnc]; exact hin.1))
    (by rw [hcLen]; exact boolLay_ndesSlopeTD_le h.hw192)
    (by rw [shcr_exactX_cd_eq_zero]; omega)
    le_rfl hfits

/-- Combined state-invariant and key-bounds precondition for `finish` (`done` and `postFin`),
packaged before making `canonAuShcrR2` locally irreducible. -/
@[expose] def AuShcrFinSt (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (n nQ : ℕ)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 hw64)).σ.denote) : Prop :=
  (∃ c0 ≤ min b.q_on b.q_total + 1, ∃ c1 ≤ b.q_total,
    ShcrFitsStInv S b n shcrBA (shcrLKey n) c0 c1 s) ∧
  ShcrStKeyBounds 14563 29127 29127 (max (nQ / 9) 87411) (max (nQ / 9) 14563) (nQ / 9) s.1

theorem AuShcrFinSt.of_reachD {nQ : ℕ} {c : Bool} {hw64 : 64 ≤ w}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 hw64)).σ.denote}
    (hR : auShcrReachD S b (auShcr_hw0 hw64) n nQ c s) :
    AuShcrFinSt S b hw64 n nQ s := by
  rcases hR with ⟨⟨c0, c1, hc0, hc1, hsFits⟩, hKey⟩
  exact ⟨⟨c0, hc0.trans (Nat.le_succ _), c1, hc1.trans (Nat.min_le_right _ _), hsFits⟩, hKey⟩

theorem AuShcrFinSt.of_reach₂ {nQ k : ℕ} {x₂0 : Bytes × Bytes} {rem : Fin 2 → ℕ} {hw64 : 64 ≤ w}
    {s : (canonAuShcrR2 S b w (auShcr_hw0 hw64)).σ.denote}
    (hR : auShcrReach₂ S b (auShcr_hw0 hw64) n nQ x₂0 k rem s) :
    AuShcrFinSt S b hw64 n nQ s :=
  ⟨⟨authKindCounts b 0 - rem 0 + 1,
    Nat.add_le_add_right ((Nat.sub_le _ _).trans (authKindCounts_zero_le b)) 1,
    authKindCounts b 1 - rem 1,
    (Nat.sub_le _ _).trans (authKindCounts_one_le b), hR.2.2.2.1⟩, hR.2.2.2.2⟩

attribute [local irreducible] compFitsW in
private theorem auShcr_fitsFin_of_finSt {nQ : ℕ} (h : AuShcrWidthHyps S b w n)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hFin : AuShcrFinSt S b h.hw64 n nQ s)
    (c : Bool) (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    compFitsW (I := kiPrJ w (auShcr_hw0 h.hw64)) w sEnc (auShcrAns w (auShcr_hw0 h.hw64))
      (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) := by
  rcases hFin.1 with ⟨c0, hc0, c1, hc1, hsFits⟩
  exact canonAuShcr_fitsFin h.hw64 h.hw192 h.hS h.hwOK hc0 hc1 s c x₂ hsFits hx₂

attribute [local irreducible] gsupp wireEval in
theorem auShcr_len_of_finSt {nQ : ℕ} (h : AuShcrWidthHyps S b w n) (hnQ_n : nQ ≤ n)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hFin : AuShcrFinSt S b h.hw64 n nQ s)
    (c : Bool) (x₂ : Bytes × Bytes) :
    ∀ o ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
      (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish
        (.cons s (.cons c (.cons x₂ .nil)))),
      o.length ≤ max 1568 (n / 9) := by
  intro o ho
  have ho' : o ∈ gsupp (reSampI pqAuthPrimIface (pqBaseSampFn w (auShcr_hw0 h.hw64)))
      (auShcrAns w (auShcr_hw0 h.hw64))
      (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish
        (.cons s (.cons c (.cons x₂ .nil)))) := ho
  rcases canonAuShcr_finish_mem S b (auShcr_hw0 h.hw64) (auShcrAns w (auShcr_hw0 h.hw64))
      s c x₂ o ho' with ho_eq | ⟨r, hr, ho_eq⟩
  · rw [ho_eq]; exact (List.length_take_le 1568 x₂.2).trans (le_max_left _ _)
  · rw [ho_eq]; exact ((hFin.2.rr_ok r hr).trans (Nat.div_le_div_right hnQ_n)).trans (le_max_right _ _)

private theorem auShcr_compXB_of_finSt {nQ : ℕ} (h : AuShcrWidthHyps S b w n) (hnQ_n : nQ ≤ n)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hFin : AuShcrFinSt S b h.hw64 n nQ s)
    (c : Bool) (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    ∃ X, CompXB (I := kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (auShcr_hw0 h.hw64) authAnsCap)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish X ∧
      X (.cons s (.cons c (.cons x₂ .nil))) ≤ (canonAuthHeadlineFuels S b n).shcrXF :=
  auShcr_compXB_fin S b h.hw64 h.hw192 hnQ_n s hFin.2 c x₂ hx₂

attribute [local irreducible] canonAuShcrR2 in
set_option linter.style.haveILetI false in
/-- Generic `finish` (`PhaseOKG ∧ touched < B`) closer covering both `done` (`auShcrInvD` /
`auShcrReachD` via `AuShcrFinSt.of_reachD`) and `postFin` (`auShcrInv₂` / `auShcrReach₂` via
`AuShcrFinSt.of_reach₂`) for any `nQ ≤ n` (zero `nQ ≤ 2 ^ 20` hypothesis!). -/
theorem auShcr_fin_gen {nQ hp_cur B : ℕ} (h : AuShcrWidthHyps S b w n)
    (hnQ_n : nQ ≤ n)
    (hB : canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) ≤ B)
    (dec : List Bool → Bytes)
    (hOut : ∀ o, o.length ≤ max 1568 (n / 9) → dec ((pbSer w 1568 []).bits o) = o)
    (hΔ : hp_cur + ((canonAuthHeadlineFuels S b n).shcrTDF +
      (35 * (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish.cost +
        (canonAuthHeadlineFuels S b n).shcrXF)) ≤ auShcrHm S b n)
    (c : Bool) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (hNInv : NatInvAt w sEnc (auShcrHB w n) hp_cur (auShcrHm S b n)
      (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ snap s)
    (hFin : AuShcrFinSt S b h.hw64 n nQ s)
    (htch0 : ∀ a ∈ snap.touched, a < B)
    (x₂ : Bytes × Bytes)
    (hx₂ : ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
      T.finishP T.tFin snap
      ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)
      (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) => dec p.1 = o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.finishP T.tFin snap
          ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)) →
      ∀ a ∈ c_end.touched, a < B) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  have hT := auShcr_arm2T_fin S b h.hw64 n
  dsimp only at hT ⊢
  rw [hT.1, hT.2]
  obtain ⟨Xfin, hXBfin, hXleFin⟩ := auShcr_compXB_of_finSt h hnQ_n s hFin c x₂ hx₂
  have hg := genOKCHT_to_CFHT (J := kiPrJ w hw0)
    ((auShcr_redGenOK2HT S b h.hw64 h.hw192).finish hXBfin)
  have hfits := auShcr_fitsFin_of_finSt h s hFin c x₂ hx₂
  have hlen := auShcr_len_of_finSt h hnQ_n s hFin c x₂
  let bs := (shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂
  have hcLen : ((shcrWire (authGame S)).cAOut.encode c).length = 1 := by cases c <;> rfl
  have hbsLen : bs.length ≤ authNIO n + 1 := by
    dsimp only [bs]
    rw [List.length_append, hcLen, Nat.add_comm]
    exact Nat.add_le_add_right hx₂ 1
  have hin := auShcr_inOK_of_le h bs hbsLen
  have hbyEnc : bs = layEnc sEnc (fin2PairLay (pbPairLay 32 1568)) (c, x₂) := by
    rw [fin2Pair_layEnc, pbPair_layEnc]; rfl
  have htS_le := shcrTSF_le_tsMax S b n
  exact natFin2_phaseOKG_and_touched_at (I := kiPrJ w hw0) (B := B)
    hw0 RAMMacros.none sEnc
    (auShcrAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
    (shcrFB w n) (shcrHB w n) 3
    (compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuShcrR2 S b w hw0).finish)
    hp_cur (auShcrHm S b n)
    (canonAuthHeadlineFuels S b n).shcrXF
    (35 * (canonAuShcrR2 S b w hw0).finish.cost + (canonAuthHeadlineFuels S b n).shcrXF)
    (canonAuthHeadlineFuels S b n).shcrTDF (canonAuthHeadlineFuels S b n).shcrTSF
    _
    ((pqCanonHm_add_ts_le S b htS_le).trans hB)
    (fin2PairLay (pbPairLay 32 1568))
    (layW_fin2Pair (layW_pbPair (auShcr_hw8 h.hw64) 32 1568)) rfl
    (pbSer w 1568 []) (pbSer_t w 1568 []) (canonAuShcrR2 S b w hw0).finish
    hg le_rfl dec (fun o => o.length ≤ max 1568 (n / 9)) hlen
    (pqCanonHm_natWidthAt_of_ramWidthOK hw0 htS_le h.hwOK)
    (auShcr_layoutOK_fin S b h.hw64 n) (by decide) hΔ
    (fun _ ho => auShcr_pbSer_time_fin_le S b w n ho)
    hOut snap htch0 hNInv bs hin hbyEnc
    (fin2Pair_layOK (pbPairLay 32 1568) (pbPair_layOK 32 1568 x₂))
    (valFitsW_of_noNatList sEnc (fin2PairLay (pbPairLay 32 1568)) rfl (c, x₂)
      (by rw [← hbyEnc]; exact hin.1))
    (fin2Pair_pbPair_ndesSlopeTD_le h.hw192 hbsLen)
    (Nat.add_le_add_left hXleFin _)
    le_rfl hfits

/-! ## 4. Exact `AuShcrStrongPhasesQ` Closers (`init`, `reachInit`, `cd`, `reachCD`, `done`) -/

set_option linter.style.haveILetI false in
theorem auShcr_init (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.initP T.tInit (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).init (.cons x .nil) id
        (fun (p : List Bool × RAMSnapshot numRegs)
            (q : Unit × (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote) =>
          (shcrWire (authGame S)).cAIn.decodeOut p.1 = q.1 ∧
            auShcrInv₁ S b (auShcr_hw0 h.hw64) n b.q_total (authKindCounts b) p.2 q.2) :=
  fun x hx => (auShcr_init_both h x hx).1

theorem auShcr_reachInit (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).init (.cons x .nil)),
        auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ b.q_total (authKindCounts b) v.2 := by
  intro x _ v hv
  refine ⟨le_rfl, le_rfl, le_rfl, ?_, ?_⟩
  · rw [Nat.sub_self, Nat.sub_self]
    exact canonAuShcr_stInv_init h.hw64 h.hw192 h.hS h.hwOK x hv
  · exact gsupp_shcrClampPhase1_init_stKeyBounds (auShcr_hw0 h.hw64) (auAuthPrimCapG authAnsCap)
      S b x (by decide : 1568 ≤ 29127) (by decide : 3168 ≤ 29127) hv

set_option linter.style.haveILetI false in
theorem auShcr_cd (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ k rem snap s, auShcrInv₁ S b (auShcr_hw0 h.hw64) n k rem snap s →
      auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ k rem s → ∀ c : Bool,
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.chDoneP T.tCD snap ((shcrWire (authGame S)).cAOut.encode c)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).chDone (.cons s (.cons c .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (c' : Bytes) =>
          (shcrWire (authGame S)).cCh.decodeOut p.1 = c' ∧
            auShcrInvD S b (auShcr_hw0 h.hw64) n c p.2 s) :=
  fun k rem snap s hI hR c =>
    (auShcr_cd_gen h (Nat.le_max_left _ _) (shcrWire (authGame S)).cCh.decodeOut
      (fun c' _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ c')
      k rem snap s hI hR (snap_touched_lt_max _ snap) c).1

theorem auShcr_reachCD (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    ∀ k rem s (c : Bool), auShcrReach₁ S b (auShcr_hw0 h.hw64) n nQ k rem s →
      ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
        (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).chDone (.cons s (.cons c .nil))),
        auShcrReachD S b (auShcr_hw0 h.hw64) n nQ c s :=
  fun _ rem _ _ hR _ _ =>
    ⟨⟨authKindCounts b 0 - rem 0, authKindCounts b 1 - rem 1,
      Nat.sub_le _ _, Nat.sub_le _ _, hR.2.2.2.1⟩, hR.2.2.2.2⟩

attribute [local irreducible] canonAuShcrR2 in
set_option linter.style.haveILetI false in
theorem auShcr_done (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) :
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).domCodec
    letI := (kiPrWS w (auShcr_hw0 h.hw64)).pairCodec
    let T := auShcrArm2T S b h.hw64 n
    ∀ c snap s, auShcrInvD S b (auShcr_hw0 h.hw64) n c snap s →
      auShcrReachD S b (auShcr_hw0 h.hw64) n nQ c s → ∀ x₂ : Bytes × Bytes,
      ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w (auShcr_hw0 h.hw64))
        T.finishP T.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c ++ (shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish (.cons s (.cons c (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          (shcrWire (authGame S)).cOut.decodeOut p.1 = o) :=
  fun c snap s hI hR x₂ hx₂ =>
    (auShcr_fin_gen h hnQ_n (Nat.le_max_left _ _) (shcrWire (authGame S)).cOut.decodeOut
      (fun o _ => by rw [pbSer_bits]; exact nativeWire_bytes_decodeOut _ o)
      (auShcrHpD_add_fin_le_hm S b (auShcr_hw0 h.hw64) h.q192)
      c snap s hI (AuShcrFinSt.of_reachD hR) (snap_touched_lt_max _ snap) x₂ hx₂).1

/-! ## 5. Touched-Address & Output-Decodability Companions (`tInit`, `tCD`, `tDone`) -/

set_option linter.style.haveILetI false in
/-- **`AuShcrTouchedQ.tInit`**: `touched < canonSpace` on `init`. -/
theorem auShcr_tInit (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ x, ((shcrWire (authGame S)).cIn₁.encode x).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.initP T2.tInit
            (RAMSnapshot.empty numRegs) ((shcrWire (authGame S)).cIn₁.encode x)) →
        ∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n) :=
  fun x hx => (auShcr_init_both h x hx).2

set_option linter.style.haveILetI false in
/-- **`AuShcrTouchedQ.tCD`**: `touched < canonSpace` and `cCh.decode` witness on `chDone`. -/
theorem auShcr_tCD (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (_hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ k rem snap s, auShcrInv₁ S b hw0 n k rem snap s →
      auShcrReach₁ S b hw0 n nQ k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ∀ c₀ : Bool, ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.chDoneP T2.tCD
            snap ((shcrWire (authGame S)).cAOut.encode c₀)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ c' tail, (shcrWire (authGame S)).cCh.decode out = some (c', tail) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  dsimp only
  intro k rem snap s hI hR hT c₀ _ out c_end ho
  have hBoth := auShcr_cd_gen h le_rfl (sentinelDecBytes 29127)
    (fun c' _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode 29127 c')
    k rem snap s hI hR hT c₀
  refine ⟨hBoth.2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auShcrAns w hw0) (fun _ _ => True)
      _ _ snap _ (canonAuShcrR2 S b w hw0).chDone (.cons s (.cons c₀ .nil)) id _ hBoth.1
      (compQFit_true (auShcrAns w hw0) _ _) (wireAnsPred (auShcrAns w hw0))
      (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  have hv_eq := canonAuShcr_chCD_eq S b hw0 (auShcrAns w hw0) s c₀ v hv
  exact sentinelDecBytes_decode_some hrel.1 (hv_eq ▸ hR.2.2.2.2.tpk_ok)

attribute [local irreducible] canonAuShcrR2 in
set_option linter.style.haveILetI false in
theorem auShcr_tDone_aux (h : AuShcrWidthHyps S b w n)
    (c₀ : Bool) (snap : RAMSnapshot numRegs)
    (s : (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).σ.denote)
    (x₂ : Bytes × Bytes)
    (hBoth :
      let hw0 := auShcr_hw0 h.hw64
      letI := (kiPrWS w hw0).domCodec
      letI := (kiPrWS w hw0).pairCodec
      let T := auShcrArm2T S b h.hw64 n
      PhaseOKG w RAMMacros.none sEnc (auShcrAns w hw0)
        T.finishP T.tFin snap
        ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode x₂)
        (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons x₂ .nil))) id
        (fun (p : List Bool × RAMSnapshot numRegs) (o : Bytes) =>
          sentinelDecBytes (max 1568 (n / 9)) p.1 = o) ∧
      (∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T.finishP T.tFin snap
            ((shcrWire (authGame S)).cAOut.encode c₀ ++ (shcrWire (authGame S)).cIn₂.encode x₂)) →
        ∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)))
    (hlen : ∀ v ∈ gsupp (kiPrJ w (auShcr_hw0 h.hw64)) (auShcrAns w (auShcr_hw0 h.hw64))
      (wireEval (canonAuShcrR2 S b w (auShcr_hw0 h.hw64)).finish
        (.cons s (.cons c₀ (.cons x₂ .nil)))),
      v.length ≤ max 1568 (n / 9))
    {out : List Bool} {c_end : RAMCfg numRegs}
    (ho :
      let hw0 := auShcr_hw0 h.hw64
      letI := (kiPrWS w hw0).domCodec
      letI := (kiPrWS w hw0).pairCodec
      let T2 := auShcrArm2T S b h.hw64 n
      some (out, c_end) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.finishP T2.tFin
          snap ((shcrWire (authGame S)).cAOut.encode c₀ ++
            (shcrWire (authGame S)).cIn₂.encode x₂))) :
    (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
      ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail) := by
  let hw0 := auShcr_hw0 h.hw64
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  dsimp only at hBoth ho
  refine ⟨hBoth.2 ho, ?_⟩
  obtain ⟨out', c', hsome, -, -, v, -, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc (auShcrAns w hw0) (fun _ _ => True)
      _ _ snap _ (canonAuShcrR2 S b w hw0).finish (.cons s (.cons c₀ (.cons x₂ .nil))) id _ hBoth.1
      (compQFit_true (auShcrAns w hw0) _ _) (wireAnsPred (auShcrAns w hw0))
      (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  exact sentinelDecBytes_decode_some hrel (hlen v hv)

attribute [local irreducible] canonAuShcrR2 in
set_option linter.style.haveILetI false in
/-- **`AuShcrTouchedQ.tDone`**: `touched < canonSpace` and `cOut.decode` witness on `done`. -/
theorem auShcr_tDone (h : AuShcrWidthHyps S b w n) {nQ : ℕ}
    (_hnQ : nQ ≤ 2 ^ 20) (hnQ_n : nQ ≤ n) :
    let hw0 := auShcr_hw0 h.hw64
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    let T2 := auShcrArm2T S b h.hw64 n
    ∀ c₀ snap s, auShcrInvD S b hw0 n c₀ snap s →
      auShcrReachD S b hw0 n nQ c₀ s →
      (∀ a ∈ snap.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) →
      ((shcrWire (authGame S)).cAOut.encode c₀).length ≤ nQ →
      ∀ x₂ : Bytes × Bytes, ((shcrWire (authGame S)).cIn₂.encode x₂).length ≤ authNIO n →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportWhere (wireAnsPred (auShcrAns w hw0))
          (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none T2.finishP T2.tFin
            snap ((shcrWire (authGame S)).cAOut.encode c₀ ++
              (shcrWire (authGame S)).cIn₂.encode x₂)) →
        (∀ a ∈ c.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)) ∧
          ∃ o' tail, (shcrWire (authGame S)).cOut.decode out = some (o', tail) :=
  fun c₀ snap s hI hR hT _ x₂ hx₂ _ _ ho =>
    let hFin := AuShcrFinSt.of_reachD hR
    auShcr_tDone_aux h c₀ snap s x₂
      (auShcr_fin_gen h hnQ_n le_rfl (sentinelDecBytes (max 1568 (n / 9)))
        (fun o _ => by rw [pbSer_bits]; exact sentinelDecBytes_encode (max 1568 (n / 9)) o)
        (auShcrHpD_add_fin_le_hm S b (auShcr_hw0 h.hw64) h.q192)
        c₀ snap s hI hFin hT x₂ hx₂)
      (auShcr_len_of_finSt h hnQ_n s hFin c₀ x₂)
      ho

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrStrongInitCdRes
