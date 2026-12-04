/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Native  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Queries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsCodeDefs  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: native phase codecs, `RAMPhaseHaltsStepAt`, and 1-stage / 2-stage phase wrappers (`NativePhase`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.NativePhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMSnapshot RAMInstr RAMBinOp
  Fits wordsFor wordBits packBits unpackWords writeWords ramLoad ramRunPhase ShortAnsAt)
open _root_.ReductionDsl (Sig SigCodec Ty Env Ops Comp Iface atomicSig pqAtomicSig PB bundleT
  hdrT drKeyT keyIndRT dhSecretsT)
open _root_.SignalPqxdh (Setup Bytes authMaxWireLen)
open _root_.SignalPqxdh.Costed (preKeyMsgT authRT)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr FrameDiscipline
  ValFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec AgreeOn
  Repr_transfer Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc haltOut)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesPre DesPost
  SerHaltPre SerHaltPost serPreCode serPostCode serPreCode_exec serPreCode_safe serPostCode_exec
  stStoreCode stStoreCode_safe desStore_spec desStore_facts pairLoadCode pairLoadCode_exec
  pairLoadCode_safe finLoadCode finLoadCode_exec finLoadCode_safe wordsFor_mul blockSpec_choose
  det_post InvN Hmax WidthOK LayoutOK InOK fits_mono loadCfg ramLoad_eq writeWords_input_lt
  writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC
  blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (serHalt_spec_serOKP DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV shift1Code cdLoadCode
  cdLoadCode_exec cdLoadCode_safe resGlue resGlue_exec resGlue_safe finGlue finGlue_exec
  finGlue_safe preLoadCode preLoadCode_exec preLoadCode_safe splitCode store3Code upd2_apply
  upd3_apply serShift1Halt_spec_serOKP cdPC resPC fin2PC prePC Inv1N Inv2N InvPN)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (prePCw)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rONE rZ rWR navFrom
  navFrom_append navIn_append navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwCode)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN NSerPre NSerI nwSerCode wrConstSeq_length)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD ndesInnerTD
  ndesInnerTD_add_four desPrologueN nwRegs_regC_rZ regX_ne_regHp keep_regSt ndesPhaseCode
  ndes_slope_cost DesFOKN.toDesOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13 nserConst nserBranch
  nserBranchCode nserBranchBits unitSer boolSer pbSer pbPairSer pbTripleSer idxFlatArm keyIndRSer
  authRSer preSumSer tyFlat_pb2 tyFlat_bundle tyFlat_hdr tyFlat_drKey tyFlat_pkm tyFlat_auth6
  tyFlat_auth8)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK NatSerHaltPre
  unpackWords_writeWords_packBits natSerSuf natSerSuf_length natDesLen ndesPhaseCode_len_natDesLen
  natInitPC natHandlePC natFinishPC natCdPC natResPC natFin2PC natPrePC natDesSerOK_initVR
  natDesSerOK_finishVR natDesSerOK_cdVR natDesSerOK_fin2VR)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst flatSer_bits flatSer_time_le
  tyFlat_noTbl sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatPre SerNatPost SerNatOKP initPCN
  handlePCN finishPCN)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN resPCN fin2PCN prePCN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow BlockTouched BlockExitsTouched blockExitsTouched_of_det
  blockExitsTouched_of_blockSpec touchedBelow_of_blockSpec
  simple_blockExitsTouched blockExitsTouched_seq_of_left repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT SerOKPT SerOKT
  serHalt_blockTouched serShift1Halt_blockTouched DetBT detBT_straight detBT_seq detBT_ite_true
  detBT_ite_false)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT blockTouched_after_navSer
  wrConstSeq_detBT nserPrefixed_t nserSum_t nwSer_serFOKT DesFOKNT ndes_desFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (pqFlatSer_t sessFlatSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (emptySnap_touched_lt ramLoad_touched_lt
  pairLoadCode_isSimpleAll finLoadCode_isSimpleAll pairLoadCode_instrsTouchedBelow
  finLoadCode_instrsTouchedBelow desStore_blockTouched initDesStore_blockTouched
  phase_compOKGHT_touched_where ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched)

/-! ## 1. `_root_.MainSecurity.ramRunHaltsAt` & `RAMPhaseHaltsStepAt` bridge -/

section MainHaltsBridge

private theorem nativeRamRunHaltsAt_iff_main {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (p : RAMProgram r) (maxTime Q S : Nat)
    (ansBudget : spec.Domain → Nat)
    (memOK : Finset Nat → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ∀ (fuel : Nat) (c : RAMCfg r),
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt spec w p maxTime Q S
        ansBudget memOK post fuel c ↔
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _ => Iff.rfl
  | fuel + 1, c => by
      simp only [Computational.Proofs.WordRAM.Link.NativePhaseReloc.ramRunHaltsAt,
        _root_.MainSecurity.ramRunHaltsAt]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun st =>
          imp_congr_right fun _ => ?_
      cases st with
      | fault => exact Iff.rfl
      | next c' => exact nativeRamRunHaltsAt_iff_main spec w p maxTime Q S ansBudget memOK post fuel c'
      | halt _ _ => exact Iff.rfl

theorem ramRunHaltsAt_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : Nat} {p : RAMProgram r}
    {ansBudget : spec.Domain → Nat} {memOK : Finset Nat → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop}
    (himp : ∀ out snap, post out snap → post' out snap) :
    ∀ {fuel : Nat} {c : RAMCfg r},
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c →
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post' fuel c
  | 0, _, h => h
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, hst⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hm => by
        have hs := hst st hm
        cases st with
        | fault => exact hs
        | next _ => exact ramRunHaltsAt_mono_post spec himp hs
        | halt _ _ => exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, himp _ _ hs.2.2.2.2⟩⟩

theorem ramPhaseHaltsAt_to_ramPhaseHaltsStepAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S B bankSize : Nat} {ansW : spec.Domain → Nat}
    {p : RAMProgram r} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hw : 0 < w)
    (hNE : Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hB : B ≤ bankSize)
    (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) →
      ∀ a ∈ c_end.touched, a < B) :
    _root_.MainSecurity.RAMPhaseHaltsStepAt spec w p T Q S ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs := by
  obtain ⟨c₀, hload, _, _, hrun⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched spec hw hNE hB hHalts hTch
  exact ⟨c₀, hload, ramRunHaltsAt_mono_post spec (fun _ _ h => h.1)
    ((nativeRamRunHaltsAt_iff_main spec w p T Q S ansW (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => (post out snap' ∧ ∀ a ∈ snap'.touched, a < B) ∧
        1 + wordsFor w out.length ≤ T) T c₀).1 hrun)⟩

end MainHaltsBridge

/-! ## 2. Generic `PhaseCode` parametric touched splitter (`desSerOKV_touched_where`) -/

section GenericPhaseSplitter

private theorem blockSpec_pure_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : Nat} {M : RAMMacros} {p : RAMProgram r} {o len t₁ t₂ : Nat}
    {Pre₁ Pre₂ : RAMCfg r → Prop} {Post₁ Post₂ : RAMCfg r → RAMCfg r → Prop}
    {g₁ g₂ : RAMCfg r → RAMCfg r} {c : RAMCfg r}
    (h₁ : BlockSpec (spec := spec) w M p o len Pre₁ Post₁ t₁ (fun d => pure (some (g₁ d))))
    (h₂ : BlockSpec (spec := spec) w M p o len Pre₂ Post₂ t₂ (fun d => pure (some (g₂ d))))
    (hpc : c.pc = o) (hp₁ : Pre₁ c) (hp₂ : Pre₂ c) : g₁ c = g₂ c := by
  have eq_pure : (pure (some (g₁ c)) : OracleComp (unifSpec + spec) (Option (RAMCfg r))) =
      pure (some (g₂ c)) :=
    (h₁.run c ⟨hpc, hp₁⟩ _ (le_max_left _ _)).symm.trans (h₂.run c ⟨hpc, hp₂⟩ _ (le_max_right _ _))
  simpa using (show some (g₁ c) ∈ support (pure (some (g₂ c)) :
    OracleComp (unifSpec + spec) (Option (RAMCfg r))) by rw [← eq_pure]; simp)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem desSerOKV_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {pc : PhaseCode} {body : RAMProgram numRegs} {lB tB : Nat}
    (hlB : body.length = lB)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {G : t.denote → Prop}
    (hDS : DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G)
    (hG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), G v)
    {time : Env Γ → Nat} (htime : time ρ ≤ tB)
    (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room
      time)
    (hc₀_tch : ∀ c₀, ramLoad w snap bs = some c₀ → ∀ a ∈ c₀.touched, a < B)
    {PostP₀ : RAMCfg numRegs → Prop} {FB : Nat}
    (hP' : ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length
          (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length
          (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧
        (gP' c₀).data.regs regFp = FB ∧
        PostP₀ (gP' c₀))
    {PreS' : RAMCfg numRegs → Prop}
    (hS' : ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB)
        pc.suf.length PreS' (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB)
        pc.suf.length PreS' (fun _ => B) ∧
      ∀ c₂, c₂.pc = pc.pre.length + lB → PreS' c₂ →
        (gS' c₂).data.regs pc.ptr + wordsFor w ((gS' c₂).data.regs pc.len) ≤ B)
    (hPreS' : ∀ hb c₁ v c₂,
      c₁.data.regs regFp = FB →
      c₁.data.regs regHp + tB ≤ B →
      PostP₀ c₁ →
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB c₁ →
      c₂.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) c₁ v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS' c₂)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨c₀, _, tS_ds, _, gP, gS, hb, PreS, hload, _, _, hP, hFP, hS, htail⟩ := hDS
  obtain ⟨_, gP', hP_sp, hPT, hhpB', hfpB', hpostP'⟩ := hP' c₀ hload
  obtain ⟨_, gS', hS_sp, hST', hS_halt⟩ := hS'
  have hgP_eq : gP c₀ = gP' c₀ := blockSpec_pure_eq hP hP_sp (ramLoad_pc hload) rfl rfl
  have hhalt : (phaseProg pc body)[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlB, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]
  intro out c_end hm
  exact phase_compOKGHT_touched_where P w M enc Ans (phaseProg pc body) fuel B snap bs cm ρ
    hload (hc₀_tch c₀ hload) hP hPT (FramePre.mono_head hFP htime) hfits (by rw [hgP_eq]; omega) hok
    (block_mono hS (Pre' := fun c => PreS c ∧ PreS' c) (fun _ _ h => h.1) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (hST'.mono (fun _ _ h => h.2) (fun _ _ _ => le_rfl)) hhalt
    (fun v c₂ hpc₂ hd hv => by
      have hp1 : PreS c₂ := (htail (time ρ) htime v c₂ hpc₂ hd (hG v hv)).1
      have hp2 : PreS' c₂ := hPreS' hb (gP c₀) v c₂ (hgP_eq ▸ hfpB') (hgP_eq ▸ hhpB')
        (hgP_eq ▸ hpostP') hFP hpc₂ hd hv
      exact ⟨⟨hp1, hp2⟩, by rw [blockSpec_pure_eq hS hS_sp hpc₂ hp1 hp2]; exact hS_halt c₂ hpc₂ hp2⟩)
    hm

theorem desSerOKG_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {pc : PhaseCode} {body : RAMProgram numRegs} {lB tB : Nat}
    (hlB : body.length = lB)
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans pc (phaseProg pc body) lB tB snap bs cm ρ m Rel)
    {time : Env Γ → Nat} (htime : time ρ ≤ tB)
    (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room
      time)
    (hc₀_tch : ∀ c₀, ramLoad w snap bs = some c₀ → ∀ a ∈ c₀.touched, a < B)
    {PostP₀ : RAMCfg numRegs → Prop} {FB : Nat}
    (hP' : ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length
          (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M (phaseProg pc body) 0 pc.pre.length
          (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧
        (gP' c₀).data.regs regFp = FB ∧
        PostP₀ (gP' c₀))
    {PreS' : RAMCfg numRegs → Prop}
    (hS' : ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB)
        pc.suf.length PreS' (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := wireSpec I) w M (phaseProg pc body) (pc.pre.length + lB)
        pc.suf.length PreS' (fun _ => B) ∧
      ∀ c₂, c₂.pc = pc.pre.length + lB → PreS' c₂ →
        (gS' c₂).data.regs pc.ptr + wordsFor w ((gS' c₂).data.regs pc.len) ≤ B)
    (hPreS' : ∀ hb c₁ v c₂,
      c₁.data.regs regFp = FB →
      c₁.data.regs regHp + tB ≤ B →
      PostP₀ c₁ →
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB c₁ →
      c₂.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) c₁ v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) →
      PreS' c₂)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  desSerOKV_touched_where P hlB hDS (fun _ hv => hv) htime hfits hok hc₀_tch hP' hS' hPreS' fuel

end GenericPhaseSplitter

/-! ## 3. 2-Stage Glue, `SerNatOKPT`, & Serialize-and-Halt Touched Lemmas -/

section Glue2Stage

@[simp] theorem resGlue_isSimpleAll (FB : Nat) : isSimpleAll (resGlue FB) = true := rfl

theorem cdLoadCode_instrsTouchedBelow (dst B : Nat) (c : RAMCfg numRegs)
    (hfp : c.data.regs regFp < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (cdLoadCode dst) c := by
  simp [cdLoadCode, finLoadCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
    Function.update, RAMBinOp.eval, regFp, regSt, regC, regX] at hfp hd ⊢; omega

theorem resGlue_instrsTouchedBelow (FB B : Nat) (c : RAMCfg numRegs)
    (hst : c.data.regs regSt + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (resGlue FB) c := by
  simp [resGlue, splitCode, store3Code, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
    Function.update, RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen] at hst hFB ⊢; omega

theorem finGlue_instrsTouchedBelow (FB B : Nat) (c : RAMCfg numRegs)
    (hx : c.data.regs regX + 1 < B) (hFB : FB + 2 < B) :
    InstrsTouchedBelow B (finGlue FB) c := by
  simp [finGlue, splitCode, store3Code, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
    Function.update, RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen] at hx hFB ⊢; omega

private theorem preLoadCode_instrsTouchedBelow (dst B : Nat) (c : RAMCfg numRegs)
    (hd : c.data.regs regFp + dst < B)
    (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B (preLoadCode dst) c := by
  simp [preLoadCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen] at hd hp hq hhp ⊢; omega

theorem desStore_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = lD + 5)
    {Qt : Ty S} {InD : List Bool → Qt.denote → Prop} {bs : List Bool} {q : Qt.denote}
    {c₀ : RAMCfg numRegs} (hpc0 : c₀.pc = 0)
    (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Qt InD)
    (hst : BlockAt p lD (stStoreCode FB))
    (hFB_fit : Fits w (FB + 1)) (hFB : FB + 2 ≤ HB) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c₀)
    (hHm : c₀.data.regs regHp + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP'
        (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧
      (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB ((gP' c₀).data.regs regHp) (gP' c₀).data.mem Qt q
          ((gP' c₀).data.mem (FB + 1))) := by
  subst hlP
  have hSpec0 := desStore_spec w M enc p 0 lD FB HB tD Qt bs q (hDes.1 bs q hq).choose_spec
    (by simpa using hst) hFB_fit
  obtain ⟨_, hpost, -⟩ := det_post hSpec0 hpc0 hDpre
  obtain ⟨f1, f2, f3, f4, _, _, f7, _⟩ := desStore_facts w enc FB HB tD Qt q c₀ hpost (by omega)
  exact ⟨tD + 5, fun c => execs (stStoreCode FB) ((hDes.1 bs q hq).choose c),
    block_mono hSpec0 (fun c _ h => h ▸ hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl,
    (desStore_blockTouched hDes (by simpa using hst) hFB hq).mono
      (fun c _ h => h ▸ hDpre) (fun c _ h => by subst h; omega),
    by dsimp only; rw [f2]; omega, f1,
    ⟨by dsimp only; rw [f2]; have := hDpre.2.2.2.1; omega,
      by dsimp only; rw [f2]; omega, by dsimp only; rw [f2]; exact f7⟩⟩

theorem initDesStore_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = 1 + lD + 5)
    {Xt : Ty S} {InD : List Bool → Xt.denote → Prop} {bs : List Bool} {x : Xt.denote}
    {c₀ : RAMCfg numRegs} (hpc0 : c₀.pc = 0)
    (hhp : BlockAt p 0 [.const regHp HB]) (hHB_fit : Fits w HB)
    (hDes : DesOKT (spec := spec) w M enc p 1 lD HB tD Xt InD)
    (hst : BlockAt p (1 + lD) (stStoreCode FB))
    (hFB : FB + 2 ≤ HB) (hx : InD bs x)
    (hDpre : DesPre w HB tD bs (exec (.const regHp HB) c₀))
    (hHm : HB + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP'
        (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧
      (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  have h1 := block_mono (straight_spec (spec := spec) w M p [.const regHp HB] 0 hhp)
    (Pre' := fun c => c = c₀) (fun _ _ _ => ⟨hHB_fit, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  have hDS := desStore_spec w M enc p 1 lD FB HB tD Xt bs x (hDes.1 bs x hx).choose_spec
    (by simpa using hst) (fits_mono (by omega) hHB_fit)
  have hPref := det_seq (o := 0) (la := 1) h1 hDS (by rintro c - rfl - h'; rw [h']; exact hDpre)
  have hT := (initDesStore_blockTouched (o := 0) hhp hHB_fit (by simpa using hDes)
    (by simpa using hst) hFB hx).mono (Pre' := fun c => c = c₀) (B' := fun _ => B)
    (fun c _ h => h ▸ hDpre) (fun _ _ _ => by omega)
  obtain ⟨_, hDSpost, -⟩ := det_post hDS (by simp [exec, hpc0]) hDpre
  obtain ⟨f1, f2, f3, f4, -⟩ := desStore_facts w enc FB HB tD Xt x (exec (.const regHp HB) c₀) hDSpost (by omega)
  have hHpI : (exec (.const regHp HB) c₀).data.regs regHp = HB := by simp [exec, RAMData.set, Function.update]
  rw [hHpI] at f3 f4
  have hlP' : 1 + (lD + 5) = lP := by omega
  rw [hlP'] at hPref hT
  exact ⟨1 + (tD + 5), fun c => execs (stStoreCode FB) ((hDes.1 bs x hx).choose (exec (.const regHp HB) c)),
    block_mono hPref (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hT, by dsimp only; rw [f2]; omega, f1, ⟨by dsimp only; rw [f2]; omega, by dsimp only; rw [f2]; omega⟩⟩

private theorem desGlue_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {lP lD lG FB HB Hm tD tB B : Nat} (hlP : lP = lD + lG)
    {Yt : Ty S} {InD : List Bool → Yt.denote → Prop} {bs : List Bool} {y : Yt.denote}
    {c₀ : RAMCfg numRegs} (hpc0 : c₀.pc = 0)
    (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Yt InD)
    (glue : List (RAMInstr numRegs)) (hlenG : glue.length = lG) (hsimp : isSimpleAll glue = true)
    (hglue : BlockAt p lD glue) {PreG : RAMCfg numRegs → Prop}
    (hsafe : ∀ cD, PreG cD → SafeAll w glue cD)
    (htch : ∀ cD, PreG cD → InstrsTouchedBelow B glue cD)
    (hmid : ∀ cD, DesPost w enc HB tD Yt y c₀ cD → PreG cD)
    (hexec : ∀ cD, (execs glue cD).data.regs regFp = FB ∧ (execs glue cD).data.regs regHp = cD.data.regs regHp)
    (hy : InD bs y) (hDpre : DesPre w HB tD bs c₀)
    (hHm : c₀.data.regs regHp + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP'
        (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  subst hlP
  have hHB_c0 : HB ≤ c₀.data.regs regHp := hDpre.2.2.2.1
  obtain ⟨gD, hSD⟩ := hDes.1 bs y hy
  have hSD0 : BlockSpec (spec := spec) w M p 0 lD (fun c => c = c₀) (DesPost w enc HB tD Yt y) tD
      (fun c => pure (some (gD c))) :=
    block_mono hSD (fun c _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hTD0 : BlockTouched (spec := spec) w M p 0 lD (fun c => c = c₀) (fun _ => B) :=
    (hDes.2 bs y hy).mono (fun c _ h => h ▸ hDpre) (fun c _ h => by subst h; omega)
  have hG := straight_spec (spec := spec) w M p glue (0 + lD) (by simpa using hglue); rw [hlenG] at hG
  have hSpec := det_seq (o := 0) hSD0
    (block_mono hG (Pre' := PreG) (fun cD _ hg => hsafe cD hg) (fun _ _ _ _ _ h => h) le_rfl)
    (by rintro c - rfl - hd; exact hmid _ hd)
  have hT := (blockExitsTouched_seq_of_left hSD0 hTD0
    (by simpa [hlenG] using simple_blockExitsTouched glue (by simpa using hglue) hsimp (fun cD _ hg => htch cD hg))
    (fun _ _ _ => le_rfl) (by rintro c _ _ rfl _ hd; exact ⟨hmid _ hd, le_rfl⟩)).toBlockTouched
  obtain ⟨_, _, hD1, hD2, _, _⟩ := det_post hSD0 hpc0 rfl
  obtain ⟨e1, e2⟩ := hexec (gD c₀)
  exact ⟨tD + lG, fun c => execs glue (gD c),
    block_mono hSpec (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hT, by dsimp only; rw [e2]; omega, e1, ⟨by dsimp only; rw [e2]; omega, by dsimp only; rw [e2]; omega⟩⟩

theorem desResGlue_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = lD + 11)
    {Yt : Ty S} {InD : List Bool → Yt.denote → Prop} {bs : List Bool} {y : Yt.denote}
    {c₀ : RAMCfg numRegs} (hpc0 : c₀.pc = 0)
    (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Yt InD)
    (hres : BlockAt p lD (resGlue FB))
    (hFB_fit : Fits w (FB + 2)) (hSt_fit : Fits w (c₀.data.regs regSt + 1))
    (hSt_lt : c₀.data.regs regSt + 1 < Hm) (hFB : FB + 3 ≤ HB) (hy : InD bs y)
    (hDpre : DesPre w HB tD bs c₀)
    (hHm : c₀.data.regs regHp + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP'
        (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) :=
  desGlue_prefix_spec_touched hlP hpc0 hDes (resGlue FB) rfl (resGlue_isSimpleAll FB) hres
    (PreG := fun cD => cD.data.regs regSt = c₀.data.regs regSt)
    (fun cD hst => resGlue_safe w FB cD hFB_fit (hst ▸ hSt_fit))
    (fun cD hst => resGlue_instrsTouchedBelow FB B cD (by rw [hst]; omega) (by have := hDpre.2.2.2.1; omega))
    (fun _ ⟨_, _, _, _, hst⟩ => hst) (fun cD => let ⟨e1, e2, _⟩ := resGlue_exec FB cD; ⟨e1, e2⟩)
    hy hDpre hHm hB

/-! ### 3a. Generic suffix composition & `natSerSuf` / `SerNatOKPT` -/

private theorem serKeepN_of_lt13 {r : Fin numRegs} (h : SerKeepN regLen r := by
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩) :
    SerKeepN regLen r := h

private theorem serPre_ser_haltT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o lS tS' B : Nat} {V : Type}
    (PreV Pre2 : V → RAMCfg numRegs → Prop) {Post2 : V → RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hpre : BlockAt p o serPreCode)
    (hspec : ∀ v, ∃ gS : RAMCfg numRegs → RAMCfg numRegs, BlockSpec (spec := spec) w M p (o + 2) lS (Pre2 v) (Post2 v) tS' (fun c => pure (some (gS c))))
    (htch : ∀ v, BlockTouched (spec := spec) w M p (o + 2) lS (Pre2 v) (fun _ => B))
    (hstep : ∀ v c, PreV v c → Pre2 v (execs serPreCode c))
    (hpost : ∀ v c c'', PreV v c → Post2 v (execs serPreCode c) c'' →
      c''.data.regs regOut + wordsFor w (c''.data.regs regLen) ≤ B) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (2 + lS) (fun c => ∃ v, PreV v c)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (2 + lS) (fun c => ∃ v, PreV v c) (fun _ => B) := by
  have hS1 : ∀ P : RAMCfg numRegs → Prop, BlockSpec (spec := spec) w M p o 2 P
      (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) := fun P =>
    block_mono (straight_spec (spec := spec) w M p serPreCode o hpre)
      (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
  obtain ⟨gH, hgH⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p)
      (V := V) (o := o) (len := 2 + lS) (t := 2 + tS') (Pre := PreV)
      (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
      (fun v => let ⟨_, hS⟩ := hspec v
        ⟨_, block_mono (det_seq (hS1 (PreV v)) hS (by rintro c - hc - -; exact hstep v c hc))
          (fun _ _ h => h) (by rintro c c'' - hc - ⟨-, -, hp2⟩; exact hpost v c c'' hc hp2) le_rfl⟩)
  have hT1 : BlockTouched (spec := spec) w M p o 2 (fun c => ∃ v, PreV v c) (fun _ => B) :=
    (simple_blockExitsTouched serPreCode hpre rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) lS (fun d => ∃ v, Pre2 v d) (fun _ => B) := by
    intro T' d c' hpc ⟨v, hv⟩ hm
    obtain ⟨_, hS⟩ := hspec v
    exact blockExitsTouched_of_blockSpec hS
      (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hS (htch v) hpc₁ hpreB hc₂) T' d c' hpc hv hm
  exact ⟨2 + tS', gH, block_mono hgH (fun _ _ h => h) (fun _ _ _ ⟨v, hv⟩ _ hp => hp v hv) le_rfl,
    (blockExitsTouched_seq_of_left (hS1 _) hT1 hT2 (fun _ _ _ => le_rfl)
      (by rintro c _ _ ⟨v, hv⟩ _ h'; rw [h']; exact ⟨⟨v, hstep v c hv⟩, le_rfl⟩)).toBlockTouched⟩

private theorem natSerHaltT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o Hm tS B : Nat) (hB : Hm + tS ≤ B)
    {St : Ty S} (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0)
    (Pser : St.denote → Prop)
    (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS)
    (hblk : BlockAt p o (natSerSuf S0 o)) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (natSerSuf S0 o).length
        (fun c => ∃ u, Pser u ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
          0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ True)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (natSerSuf S0 o).length
        (fun c => ∃ u, Pser u ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
          0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ True)
        (fun _ => B) := by
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 2) 0 regX
    (blockAt_cons_right hblk (by simp [serPreCode]))
  have hlenEq : (natSerSuf S0 o).length = 2 + (5 + S0.len + 5) := by rw [natSerSuf_length]; omega
  obtain ⟨tSH', gH, hsp, ht⟩ := serPre_ser_haltT (spec := spec) (w := w) (M := M) (p := p) (B := B)
    (V := { u : St.denote // Pser u }) (tS' := tS)
    (PreV := fun up c => Repr w enc 0 (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ True)
    (Pre2 := fun up d => SerFPre w enc 0 regX regC (5 + S0.time up.1 + 5) St up.1 d ∧ d.data.regs regC ≤ Hm)
    (Post2 := fun up => Computational.Proofs.WordRAM.Compile.Codec.SerFPost regC regLen (SerKeepN regLen)
      ((fun v => 5 + S0.time v + 5) up.1) (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) up.1)
    hblk.left
    (fun ⟨u, huP⟩ => let ⟨gS, hS⟩ := hFOKT.1 u; ⟨gS, block_mono hS (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (htS u huP)⟩)
    (fun ⟨u, huP⟩ => (hFOKT.2 u).mono (fun _ _ h => h.1) (fun _ _ ⟨_, hC⟩ => by dsimp only; have := htS u huP; omega))
    (fun ⟨u, huP⟩ c ⟨hr, _, hH, hF, _⟩ => by
      obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c; have := htS u huP
      exact ⟨⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], by dsimp only; rw [e2]; exact fits_mono (by omega) hF⟩, by rw [e2]; exact hH⟩)
    (fun ⟨u, huP⟩ c c'' ⟨_, _, hH, _, _⟩ ⟨ws, ⟨hws, hlenR⟩, hwsL, _, _, _, _, hKeep⟩ => by
      obtain ⟨e1, _, _, _, _, _, _⟩ := serPreCode_exec c
      have hwf : wordsFor w (S0.bits u).length = (packBits w (S0.bits u)).length := (packBits_length hw (S0.bits u)).symm
      dsimp only at hws hwsL; subst hws; have := htS u huP
      rw [hKeep regOut serKeepN_of_lt13, e1, hlenR, hwf]; omega)
  exact ⟨tSH', gH, hlenEq ▸ block_mono hsp (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ _ _ h => h) le_rfl,
    hlenEq ▸ ht.mono (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ => le_rfl)⟩

theorem glue_suf_spec_touched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o lS lG lH tH B : Nat}
    (hlS : lS = lG + lH) (glueL : List (RAMInstr numRegs)) (hlG : glueL.length = lG)
    (hsimp : isSimpleAll glueL = true) (hgL : BlockAt p o glueL)
    {PreL PreH : RAMCfg numRegs → Prop} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hsafe : ∀ c, PreL c → SafeAll w glueL c ∧ InstrsTouchedBelow B glueL c ∧ PreH (execs glueL c))
    (hH_sp : BlockSpec (spec := spec) w M p (o + lG) lH PreH
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH
      (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + lG) lH PreH (fun _ => B)) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS PreL (fun _ _ => True) tS'
        (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS PreL (fun _ => B) ∧
      ∀ c₂, c₂.pc = o → PreL c₂ →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  subst hlS
  have hL0 := straight_spec (spec := spec) w M p glueL o hgL; rw [hlG] at hL0
  have hL : BlockSpec (spec := spec) w M p o lG PreL (fun c c' => c' = execs glueL c) lG
      (fun c => pure (some (execs glueL c))) :=
    block_mono hL0 (fun c _ hc => (hsafe c hc).1) (fun _ _ _ _ _ h => h) le_rfl
  have hTL : BlockTouched (spec := spec) w M p o lG PreL (fun _ => B) := by
    simpa [hlG] using (simple_blockExitsTouched glueL hgL hsimp (fun c _ hc => (hsafe c hc).2.1)).toBlockTouched
  have hSfx := det_seq hL hH_sp (by rintro c - hc - h'; rw [h']; exact (hsafe c hc).2.2)
  have hTH_ex : BlockExitsTouched (spec := spec) w M p (o + lG) lH PreH (fun _ => B) :=
    blockExitsTouched_of_det hH_sp
      (fun c hpc hc => hH_tch (c.time + tH) c (gH c) ⟨hpc, hc⟩ (by rw [hH_sp.run c ⟨hpc, hc⟩ _ le_rfl]; simp))
  exact ⟨lG + tH, fun c => gH (execs glueL c),
    block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    (blockExitsTouched_seq_of_left hL hTL hTH_ex (fun _ _ _ => le_rfl)
      (by rintro c _ _ hc _ h'; rw [h']; exact ⟨(hsafe c hc).2.2, le_rfl⟩)).toBlockTouched,
    fun c₂ hpc₂ hc₂ => (det_post hSfx hpc₂ hc₂).2.2.2⟩

/-- Strip state / pause payload from a 2-stage `handlePre` output sum. -/
private def stripPreSum {S : Sig} {Rt Ct π σ : Ty S} :
    (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → (Ty.sum Rt Ct).denote
  | .inl (r, _) => .inl r
  | .inr (ch, _) => .inr ch

private theorem preLoadCode_sum_repr {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {dst : Nat} {Rt Ct π σ : Ty S} {c : RAMCfg numRegs}
    (hpos : 0 < c.data.regs regHp)
    {v : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote}
    (hr : Repr w enc 0 (c.data.regs regHp) c.data.mem
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) v (c.data.mem (c.data.regs regFp + dst))) :
    c.data.mem (c.data.regs regFp + dst) + 2 ≤ c.data.regs regHp ∧
    c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 2 ≤ c.data.regs regHp ∧
    Repr w enc 0 ((execs (preLoadCode dst) c).data.regs regHp)
      (execs (preLoadCode dst) c).data.mem (.sum Rt Ct) (stripPreSum v)
      ((execs (preLoadCode dst) c).data.regs regX) := by
  obtain ⟨e1, _, e3, _, e5⟩ := preLoadCode_exec dst c
  obtain ⟨w0, w1, w2⟩ := upd2_apply c.data.mem
    (c.data.mem (c.data.mem (c.data.regs regFp + dst)))
    (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1))) (c.data.regs regHp)
  have hag : AgreeOn 0 (c.data.regs regHp) c.data.mem (execs (preLoadCode dst) c).data.mem :=
    fun a _ ha => by rw [e5]; exact w2 a ha
  rcases v with ⟨r, _⟩ | ⟨ch, _, _⟩ <;>
  · obtain ⟨_, _, hpH, htag, _, _, hqH, hR, _⟩ := hr
    exact ⟨hpH, hqH, by
      rw [e1, e3]; refine ⟨hpos, Nat.zero_le _, le_rfl, by rw [e5, w0]; exact htag, ?_⟩
      rw [e5, w1]; exact Repr_transfer w enc hag (by omega) _ _ _ hR⟩

/-- Unified suffix load-glue combinator (`pairLoad`, `finLoad`, `cdLoad`, `preLoad`) over ANY
halt-window spec `hH` (both `natSerHaltT_spec` and `serNatHaltT_spec`). -/
private abbrev HaltPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (Hm tS : Nat) (St : Ty S) (Pser : St.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (c : RAMCfg numRegs) : Prop :=
  ∃ u, Pser u ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
    0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c

private theorem pairLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS lH tH dst Hm tS B : Nat} {Rt σ : Ty S}
    {Pser : Rt.denote → Prop} {Extra PreE : RAMCfg numRegs → Prop} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hlS : lS = 7 + lH) (hB : Hm + tS ≤ B) (hld : BlockAt p o (pairLoadCode dst))
    (hExtra : ∀ c, PreE c → Extra (execs (pairLoadCode dst) c))
    (hH_sp : BlockSpec (spec := spec) w M p (o + 7) lH (HaltPre w enc Hm tS Rt Pser Extra)
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + 7) lH (HaltPre w enc Hm tS Rt Pser Extra) (fun _ => B)) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧ PreE c ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧ PreE c ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (Fits w dst ∧ c₂.data.regs regFp + dst ≤ Hm ∧ c₂.data.regs regFp + dst < B ∧ PreE c₂ ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c₂.data.regs regHp) c₂.data.mem (.prod Rt σ) v (c₂.data.mem (c₂.data.regs regFp + dst)) ∧
            c₂.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  refine glue_suf_spec_touched hlS (pairLoadCode dst) rfl (pairLoadCode_isSimpleAll dst) hld
    (fun c ⟨hd1, hd2, hdB, hE, v, hvP, hr, hhp, hF⟩ => ?_) hH_sp hH_tch
  have hpb := repr_prod_bounds hr
  obtain ⟨e1, _, e3, _, e5⟩ := pairLoadCode_exec dst c
  exact ⟨pairLoadCode_safe w dst c hd1 (fits_mono (by omega) hF) (fits_mono (by omega) hF),
    pairLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
    ⟨v.1, hvP, by rw [e1, e3, e5]; exact hpb.2.2.2.1, Nat.zero_le _, by rw [e3]; exact hhp, hF, hExtra c hE⟩⟩

private theorem finOrCdLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS lH tH dst Hm tS B : Nat} (isCd : Bool)
    {Ot : Ty S} {Pser : Ot.denote → Prop} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hlS : lS = (if isCd then 4 else 3) + lH)
    (hld : BlockAt p o (if isCd then cdLoadCode dst else finLoadCode dst))
    (hH_sp : BlockSpec (spec := spec) w M p (o + (if isCd then 4 else 3)) lH
      (HaltPre w enc Hm tS Ot Pser (fun _ => True))
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + (if isCd then 4 else 3)) lH
      (HaltPre w enc Hm tS Ot Pser (fun _ => True)) (fun _ => B)) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
          ∃ v : Ot.denote, Pser v ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem Ot v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
          ∃ v : Ot.denote, Pser v ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem Ot v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (Fits w dst ∧ c₂.data.regs regFp + dst ≤ Hm ∧ c₂.data.regs regFp + dst < B ∧
          ∃ v : Ot.denote, Pser v ∧
            Repr w enc 0 (c₂.data.regs regHp) c₂.data.mem Ot v (c₂.data.mem (c₂.data.regs regFp + dst)) ∧
            c₂.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  cases isCd
  · refine glue_suf_spec_touched hlS (finLoadCode dst) rfl (finLoadCode_isSimpleAll dst) hld
      (fun c ⟨hd1, hd2, hdB, v, hvP, hr, hhp, hF⟩ => by
        obtain ⟨e1, _, e3, _, e5⟩ := finLoadCode_exec dst c
        exact ⟨finLoadCode_safe w dst c hd1 (fits_mono (by omega) hF),
          finLoadCode_instrsTouchedBelow dst B c (by omega),
          ⟨v, hvP, by rw [e1, e3, e5]; exact hr, Nat.zero_le _, by rw [e3]; exact hhp, hF, trivial⟩⟩)
      hH_sp hH_tch
  · refine glue_suf_spec_touched hlS (cdLoadCode dst) rfl rfl hld
      (fun c ⟨hd1, hd2, hdB, v, hvP, hr, hhp, hF⟩ => by
        obtain ⟨e1, _, e3, _, e5⟩ := cdLoadCode_exec dst c
        exact ⟨cdLoadCode_safe w dst c hd1 (fits_mono (by omega) hF),
          cdLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
          ⟨v, hvP, by rw [e1, e3, e5]; exact hr, Nat.zero_le _, by rw [e3]; exact hhp, hF, trivial⟩⟩)
      hH_sp hH_tch

private theorem preLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS lH tH dst Hm tS B : Nat} {Rt Ct π σ : Ty S}
    {Pser : (Ty.sum Rt Ct).denote → Prop} {gH : RAMCfg numRegs → RAMCfg numRegs}
    (hlS : lS = 15 + lH) (hB : Hm + tS ≤ B) (hld : BlockAt p o (preLoadCode dst))
    (hH_sp : BlockSpec (spec := spec) w M p (o + 15) lH
      (HaltPre w enc Hm tS (.sum Rt Ct) Pser (fun _ => True))
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + 15) lH
      (HaltPre w enc Hm tS (.sum Rt Ct) Pser (fun _ => True)) (fun _ => B)) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
          0 < c.data.regs regHp ∧
          ∃ v : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote, Pser (stripPreSum v) ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem
              (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp + 2 ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
          0 < c.data.regs regHp ∧
          ∃ v : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote, Pser (stripPreSum v) ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem
              (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) v (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp + 2 ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (Fits w dst ∧ c₂.data.regs regFp + dst ≤ Hm ∧ c₂.data.regs regFp + dst < B ∧
          0 < c₂.data.regs regHp ∧
          ∃ v : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote, Pser (stripPreSum v) ∧
            Repr w enc 0 (c₂.data.regs regHp) c₂.data.mem
              (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) v (c₂.data.mem (c₂.data.regs regFp + dst)) ∧
            c₂.data.regs regHp + 2 ≤ Hm ∧ Fits w (Hm + tS)) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  refine glue_suf_spec_touched hlS (preLoadCode dst) rfl rfl hld
    (fun c ⟨hd1, hd2, hdB, hpos, v, hvP, hr, hhp2, hF⟩ => ?_) hH_sp hH_tch
  obtain ⟨hpH, hqH, hr'⟩ := preLoadCode_sum_repr hpos hr
  obtain ⟨_, _, e3, _, _⟩ := preLoadCode_exec dst c
  exact ⟨preLoadCode_safe w dst c hd1 (fits_mono (by omega) hF) (by omega) (by omega) (fits_mono (by omega) hF),
    preLoadCode_instrsTouchedBelow dst B c (by omega) (by omega) (by omega) (by omega),
    ⟨stripPreSum v, hvP, hr', Nat.zero_le _, by rw [e3]; exact hhp2, hF, trivial⟩⟩

theorem pairNatSerSuf_suffix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS dst Hm tS B : Nat}
    {Rt σ : Ty S} (S0 : NSerI w enc regLen Rt []) (hS0 : NSerIT S0)
    (hlS : lS = 7 + (natSerSuf S0 (o + 7)).length)
    (hB : Hm + tS ≤ B) (Pser : Rt.denote → Prop)
    (htS : ∀ r, Pser r → 5 + S0.time r + 5 ≤ tS)
    (hld : BlockAt p o (pairLoadCode dst))
    (hser : BlockAt p (o + 7) (natSerSuf S0 (o + 7))) :
    ∃ (tS' : Nat) (gS' : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
              (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
      BlockTouched (spec := spec) w M p o lS
        (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
              (c.data.mem (c.data.regs regFp + dst)) ∧
            c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS))
        (fun _ => B) ∧
      ∀ c₂, c₂.pc = o →
        (Fits w dst ∧ c₂.data.regs regFp + dst ≤ Hm ∧
          ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
            Repr w enc 0 (c₂.data.regs regHp) c₂.data.mem (.prod Rt σ) v
              (c₂.data.mem (c₂.data.regs regFp + dst)) ∧
            c₂.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) →
        (gS' c₂).data.regs regOut + wordsFor w ((gS' c₂).data.regs regLen) ≤ B := by
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltT_spec (spec := spec) hw M enc p (o + 7) Hm tS B hB S0 hS0 Pser htS hser
  obtain ⟨tS', gS', h1, h2, h3⟩ := pairLoad_suf (σ := σ) (PreE := fun _ => True) hlS hB hld (fun _ _ => trivial) hH_sp hH_tch
  have himp : ∀ c : RAMCfg numRegs, (Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
      ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
        (c.data.mem (c.data.regs regFp + dst)) ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) →
      (Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧ True ∧
      ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v
        (c.data.mem (c.data.regs regFp + dst)) ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) := by
    rintro c ⟨a, b, v, hv, hr, hh, hf⟩; have := htS v.1 hv; exact ⟨a, b, by omega, trivial, v, hv, hr, hh, hf⟩
  exact ⟨tS', gS', block_mono h1 (fun c _ h => himp c h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    h2.mono (fun c _ h => himp c h) (fun _ _ _ => le_rfl), fun c₂ hpc h => h3 c₂ hpc (himp c₂ h)⟩

/-! ### 3b. Session bit-exact `SerNatOKPT` (`SpkExtCode` & `FsCodeDefs`) -/

@[expose] def SerNatOKPT {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len HB Hmax tS : Nat) (t : Ty S)
    (P : t.denote → Prop) (Extra : RAMCfg numRegs → Prop)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    (∀ v : t.denote, P v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c c' => SerNatPost w hw Out v c c' ∧ c'.data.regs regOut = c.data.regs regOut)
        tS' (fun c => pure (some (g c)))) ∧
    ∀ v : t.denote, P v →
      BlockTouched (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c => c.data.regs regHp + tS)

theorem SerNatOKPT.toSerNatOKP {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o len HB Hmax tS : Nat} {t : Ty S}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → t.denote → Prop}
    (h : SerNatOKPT (spec := spec) w M enc p o len HB Hmax tS t P Extra Out) :
    SerNatOKP (spec := spec) w M enc p o len HB Hmax tS t P Extra Out := by
  obtain ⟨tS', hw, hsum, h1, _⟩ := h
  exact ⟨tS', hw, hsum, fun v hv => let ⟨g, hg⟩ := h1 v hv
    ⟨g, block_mono hg (fun _ _ hp => hp) (fun _ _ _ _ _ hp => hp.1) le_rfl⟩⟩

theorem serNatOKPT_of_nwSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (S0 : NSerI w enc regLen t []) (hS0 : NSerIT S0)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS)
    (hc : BlockAt p o (nwSerCode S0 regX o)) :
    SerNatOKPT (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra
      (fun bs v => bs = S0.bits v) := by
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S0 hS0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨g, hg⟩ := hFOKT.1 v; have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
    refine ⟨g, hg.mono (fun c ⟨hpc, hR, _, hC, _, hHmax, hFit, _⟩ => ⟨hpc, hR, by omega, fits_mono (by dsimp only; omega) hFit⟩) ?_ hvB⟩
    rintro c c' ⟨_, _, hOut, hC, _, hHmax, hFit, _⟩ ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
    have hKOut := hK regOut serKeepN_of_lt13; subst hws
    have hpkLen := packBits_length hw (S0.bits v); dsimp only at hwlen; rw [hpkLen] at hwlen
    exact ⟨hpc', ⟨by simp only [haltOut]; rw [hmem, hKOut, hOut, hC, hlen]; exact unpackWords_writeWords_packBits hw _ _ _,
      by rw [hKOut, hOut, hlen]; exact fits_mono (by omega) hFit, by rw [hlen]; omega,
      hHp, hK regFp serKeepN_of_lt13, hK regSt serKeepN_of_lt13,
      fun a ha => by rw [hmem, hC, writeWords_below _ _ _ ha]⟩, hKOut⟩
  · have := htS v hvP
    exact (hFOKT.2 v).mono (fun c _ ⟨hR, _, hC, _, hHmax, hFit, _⟩ => ⟨hR, by omega, fits_mono (by dsimp only; omega) hFit⟩)
      (fun c _ ⟨_, _, hC, _, _, _, _⟩ => by dsimp only; rw [hC]; omega)

theorem serNatOKPT_of_flatSer {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} (hw : 0 < w) {M : RAMMacros}
    (t : Ty (atomicSig ℓ Pt)) (hf : Computational.Proofs.WordRAM.Native.SessQuerySer.tyFlat t = true)
    {p : RAMProgram numRegs} {o HB Hmax tS : Nat}
    {P : t.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v →
      2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length + flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o
      (nwSerCode (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer
        (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []) regX o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (5 + (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer
        (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []).len + 5)
      HB Hmax tS t P Extra
      (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  simpa only [flatSer_bits] using serNatOKPT_of_nwSerCode (spec := spec) (M := M) (Extra := Extra) hw
    (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [])
    (sessFlatSer_t regLen_ge13 t hf []) (P := P) (tS := tS) (HB := HB) (Hmax := Hmax)
    (fun v hv => by
      have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [] v
      rw [flatSer_bits] at ht; have := htS v hv; omega) hc

private theorem serNatHaltT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {o lS Hm tS B : Nat} (hB : Hm + tS ≤ B)
    {St : Ty S} {Pser : St.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → St.denote → Prop}
    (hExtra : ∀ c, Extra c → Extra (execs serPreCode c))
    (hpre : BlockAt p o serPreCode)
    (hser : SerNatOKPT (spec := spec) w M enc p (o + 2) lS 0 Hm tS St Pser Extra Out) :
    ∃ (tSH' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      BlockSpec (spec := spec) w M p o (2 + lS) (HaltPre w enc Hm tS St Pser Extra)
        (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH'
        (fun c => pure (some (gH c))) ∧
      BlockTouched (spec := spec) w M p o (2 + lS) (HaltPre w enc Hm tS St Pser Extra) (fun _ => B) := by
  obtain ⟨tS', hw', hsum, hser_sp, hser_tch⟩ := hser
  obtain ⟨tSH', gH, hsp, ht⟩ := serPre_ser_haltT (spec := spec) (w := w) (M := M) (p := p) (B := B)
    (V := { u : St.denote // Pser u }) (tS' := tS')
    (PreV := fun up c => Repr w enc 0 (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
    (Pre2 := fun up d => SerNatPre w enc 0 Hm tS St up.1 Extra d)
    (Post2 := fun up c c' => SerNatPost w hw' Out up.1 c c' ∧ c'.data.regs regOut = c.data.regs regOut) hpre
    (fun ⟨u, huP⟩ => hser_sp u huP)
    (fun ⟨u, huP⟩ => (hser_tch u huP).mono (fun _ _ h => h) (fun d _ h => by have := h.2.2.2.2.1; omega))
    (fun ⟨_, _⟩ c ⟨hr, hb, hH, hF, hEx⟩ => by
      obtain ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
      exact ⟨by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3], by rw [e3]; exact hb,
        by rw [e3]; exact hH, hF, hExtra c hEx⟩)
    (fun ⟨_, _⟩ c c'' ⟨_, _, hH, _, _⟩ ⟨⟨_, _, hWords, _, _, _, _⟩, hOutEq⟩ => by
      obtain ⟨e1, _, _, _, _, _, _⟩ := serPreCode_exec c; rw [hOutEq, e1]; omega)
  exact ⟨tSH', gH,
    block_mono hsp (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ _ _ h => h) le_rfl,
    ht.mono (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ => le_rfl)⟩

end Glue2Stage

/-! ## 4. Native `DesSlope` (`ndesPhase_desOKT`) & `PqPhaseLaySer` `NSerIT` Instances -/

section DesSlopeAndLaySer

@[simp] theorem desPrologueN_isSimpleAll : isSimpleAll desPrologueN = true := rfl

theorem desPrologueN_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) (h0 : 0 < B) :
    InstrsTouchedBelow B desPrologueN c := by
  simp [desPrologueN, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update, regC, regT, rZ]; exact h0

theorem DesFOKNT.toDesOKT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (hpro : BlockAt p o desPrologueN)
    (h : DesFOKNT (spec := spec) w M enc p (o + 4) len HB regC rZ regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → 4 + tD bs.length ≤ T) :
    DesOKT (spec := spec) w M enc p o (4 + len) HB T t In := by
  refine ⟨DesFOKN.toDesOK hpro h.1 hst hT, fun bs v hin => ?_⟩
  have hTb := hT bs v hin
  have hS1 := block_mono (straight_spec (spec := spec) w M p desPrologueN o hpro) (Pre' := DesPre w HB T bs)
    (fun c _ hc => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc.2.2.2.2
      simp +decide [desPrologueN, SafeAll, Safe, fits_mono (Nat.zero_le 1) h1, h1])
    (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 4 (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
    simpa [show desPrologueN.length = 4 from rfl] using
      (simple_blockExitsTouched desPrologueN hpro desPrologueN_isSimpleAll
        (fun c _ hc => desPrologueN_instrsTouchedBelow _ c (by have := hc.2.2.1; have := hc.2.2.2.1; omega))).toBlockTouched
  obtain ⟨g2, hg2⟩ := h.1 [] bs v hin
  have hT2 := blockExitsTouched_of_det hg2
    (fun d hpc hd => (h.2 [] bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩
      (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hm, hpk, h0, hHB, hF⟩ _ h'; rw [h']
  obtain ⟨hC, hTr, hZ0, hHp, -, hmem⟩ := Computational.Proofs.WordRAM.Native.DesSlope.desPrologueN_exec c
  refine ⟨⟨hZ0, by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => by
      simp only [List.nil_append] at hk ⊢; rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
      simp [List.getElem?_eq_getElem hk],
    by simp only [List.nil_append]; rw [hC, hHp]; omega, h0, by rw [hHp]; exact hHB,
    by rw [hHp]; exact fits_mono (by omega) hF⟩, by rw [hHp]; omega⟩

theorem ndesPhase_desOKT {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      ndesSlopeTD L w bs.length ≤ T)
    (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    DesOKT (spec := spec) w M enc p o (natDesLen enc hw L hL) HB T t In := by
  obtain ⟨hpro, hbody⟩ := blockAt_app hc (rfl : desPrologueN.length = 4)
  have hFOKNT := ndes_desFOKNT (spec := spec) L hL hw M p (o + 4) HB regC rZ regT regX
    (fun i => i = regSt) (ndesInnerTD L w) In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs v hv => by
      obtain ⟨rfl, hl, hvf, _⟩ := hIn bs v hv
      have hcst := ndes_slope_cost (enc := enc) hw L hL hn v
      exact ⟨rfl, hl, hvf, by unfold ndesInnerTD; nlinarith [hcst]⟩) hbody
  simpa only [natDesLen, show 4 + (8 + (ndes w enc hw L hL).len + 1) = 13 + (ndes w enc hw L hL).len by omega] using
    DesFOKNT.toDesOKT (T := T) hpro hFOKNT rfl (fun bs v hv => by rw [ndesInnerTD_add_four]; exact (hIn bs v hv).2.2.2)

theorem nserConst_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (t : Ty S) (bs : List Bool) (π : List Bool) :
    NSerIT (nserConst (w := w) (enc := enc) h13 t bs π) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨_, h1⟩ := wrConstSeq_detBT (spec := spec) (w := w) (M := M) (p := p) lenR h13 bs acc o hc
  exact (h1.mono (fun _ hc' => hc'.wrPre) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl).toBlockTouched

theorem nserBranch_t {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {lenR : Fin numRegs} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : NSerI w enc lenR t (π ++ [true])} {B : NSerI w enc lenR u (π ++ [true])}
    (hA : NSerIT A) (hB : NSerIT B) : NSerIT (nserBranch h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app (show BlockAt p o (nserBranchCode π A B o) from hc) rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode π).length)
    ([RAMInstr.load rT rX] ++ iteC (.eq rT rZ) (o + (navCode π).length + 1) (fun o' => B.code o') (fun o' => A.code o')) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : Nat := (nserBranchBits A B v).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [RAMInstr.load rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL (fun _ _ => by simp [SafeAll, Safe])
    (fun c ⟨hc', hX⟩ => by have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
                           have := hc'.hpLeC; simp [InstrsTouchedBelow, InstrTouchedBelow, hX]; omega)) (rfl : _ = 1)
  have hFinish : ∀ {tB : Nat} {gI : RAMCfg numRegs → RAMCfg numRegs},
      DetBT (spec := spec) w M p _ (B.len + 2 + A.len)
        (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        gI (fun _ _ => True) tB (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) →
      BlockTouched (spec := spec) w M p o (nserBranch h13 A B).len (NSerPre w enc lenR hb H R (.sum t u) v π acc mBits)
        (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) := fun hI =>
    blockTouched_after_navSer h13 hnav (by
      simpa [nserBranch, mBits] using (detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ =>
        ⟨⟨⟨hc'.wrPre.wpos, by simp [exec, hc'.wrPre.one], by simp [exec, hc'.wrPre.zero], by simp [exec, hc'.wrPre.wr],
           by simpa [exec] using hc'.wrPre.words, by simp [exec, lenR_ne h13 (i := rT) (by decide)]; exact hc'.wrPre.len,
           by simpa [exec] using hc'.wrPre.fit⟩,
          by simp [exec, hc'.root], by simpa [exec] using hc'.hpLeC, by simpa [exec] using hc'.navIn,
          by simpa [exec] using hc'.repr⟩, by simp [exec, hX]⟩)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ => by simp [exec])).toBlockExitsTouched)
  cases v with
  | inl a =>
      obtain ⟨_, h2⟩ := hA.detBT (spec := spec) M p _ hb H R a acc hT
      exact hFinish (DetBT.len_eq (detBT_ite_true (.eq rT rZ) hbr hj (DetBT.len_eq (h2.mono
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inl a) π acc (A.bits a).length) (Q' := fun _ _ => True)
        (fun c hc' => by obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr; exact ⟨hc'.wrPre, hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl) (A.code_length _).symm)
        (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp [A.code_length, B.code_length]))
  | inr b =>
      obtain ⟨_, h2⟩ := hB.detBT (spec := spec) M p _ hb H R b acc hE
      exact hFinish (DetBT.len_eq (detBT_ite_false (.eq rT rZ) hbr hj (DetBT.len_eq (h2.mono
        (Pre' := NSerPre w enc lenR hb H R (.sum t u) (.inr b) π acc (B.bits b).length) (Q' := fun _ _ => True)
        (fun c hc' => by obtain ⟨_, _, hxH, _, hr⟩ := hc'.repr; exact ⟨hc'.wrPre, hc'.root, hc'.hpLeC,
          navIn_append _ _ _ _ true hc'.navIn (by simp; omega), by rw [navFrom_append]; simpa using hr⟩)
        (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl) (B.code_length _).symm)
        (fun c _ ⟨hc', hT0⟩ => by simp [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp [A.code_length, B.code_length]))

private theorem idxFlatArm_t (w idx : Nat) (t : Ty pqAtomicSig)
    (ht : Computational.Proofs.WordRAM.DslBitCodecProofs.tyFlat t) (π : List Bool) :
    NSerIT (idxFlatArm w idx t ht (π := π)) :=
  nserPrefixed_t regLen_ge13 (BitCodec.encode idx) (pqFlatSer_t regLen_ge13 t ht π)

theorem unitSer_t (w : Nat) (π : List Bool := []) : NSerIT (unitSer w π) := pqFlatSer_t regLen_ge13 .unit trivial π
theorem boolSer_t (w : Nat) (π : List Bool := []) : NSerIT (boolSer w π) := pqFlatSer_t regLen_ge13 .bool trivial π
theorem pbSer_t (w : Nat) (k : ℕ+) (π : List Bool := []) : NSerIT (pbSer w k π) := pqFlatSer_t regLen_ge13 (PB k) trivial π
theorem pbPairSer_t (w : Nat) (a b : ℕ+) (π : List Bool := []) : NSerIT (pbPairSer w a b π) := pqFlatSer_t regLen_ge13 (.prod (PB a) (PB b)) ⟨trivial, trivial⟩ π
theorem pbTripleSer_t (w : Nat) (a b c : ℕ+) (π : List Bool := []) : NSerIT (pbTripleSer w a b c π) := pqFlatSer_t regLen_ge13 (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ π

theorem keyIndRSer_t (w : Nat) (π : List Bool := []) : NSerIT (keyIndRSer w π) := by
  unfold keyIndRSer
  repeat (refine nserBranch_t regLen_ge13 ?_ ?_; first | exact idxFlatArm_t _ _ _ _ _ | exact nserConst_t regLen_ge13 _ _ _)
  exact idxFlatArm_t _ _ _ _ _

theorem authRSer_t (w : Nat) (π : List Bool := []) : NSerIT (authRSer w π) := by
  unfold authRSer
  repeat (refine nserBranch_t regLen_ge13 ?_ ?_; exact idxFlatArm_t _ _ _ _ _)
  exact nserConst_t regLen_ge13 _ _ _

end DesSlopeAndLaySer

/-! ## 5. Unified Native & Session Phase Touched Engines (`nat*PC` & `*PCN`) -/

section PhaseEngines

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem blockAt_phase5 {p a b body ld ser tail : RAMProgram numRegs} {la lb lB lL : Nat}
    (h0 : BlockAt p 0 (a ++ (b ++ (body ++ (ld ++ (ser ++ tail))))))
    (ha : a.length = la) (hb : b.length = lb) (hB : body.length = lB) (hl : ld.length = lL) :
    BlockAt p 0 a ∧ BlockAt p la b ∧ BlockAt p (la + lb + lB) ld ∧ BlockAt p (la + lb + lB + lL) ser := by
  have h1 := blockAt_cons_right h0 (o' := la) (by omega)
  have h2 := blockAt_cons_right h1 (o' := la + lb) (by omega)
  have h3 := blockAt_cons_right h2 (o' := la + lb + lB) (by omega)
  have h4 := blockAt_cons_right h3 (o' := la + lb + lB + lL) (by omega)
  exact ⟨h0.left, h1.left, h3.left, h4.left⟩

private theorem blockAt_phase6 {p c0 a b body ld ser tail : RAMProgram numRegs} {lc la lb lB lL : Nat}
    (h0 : BlockAt p 0 (c0 ++ (a ++ (b ++ (body ++ (ld ++ (ser ++ tail)))))))
    (hc : c0.length = lc) (ha : a.length = la) (hb : b.length = lb) (hB : body.length = lB) (hl : ld.length = lL) :
    BlockAt p 0 c0 ∧ BlockAt p lc a ∧ BlockAt p (lc + la) b ∧
    BlockAt p (lc + la + lb + lB) ld ∧ BlockAt p (lc + la + lb + lB + lL) ser := by
  have h1 := blockAt_cons_right h0 (o' := lc) (by omega)
  have h2 := blockAt_cons_right h1 (o' := lc + la) (by omega)
  have h3 := blockAt_cons_right h2 (o' := lc + la + lb) (by omega)
  have h4 := blockAt_cons_right h3 (o' := lc + la + lb + lB) (by omega)
  have h5 := blockAt_cons_right h4 (o' := lc + la + lb + lB + lL) (by omega)
  exact ⟨h0.left, h1.left, h2.left, h4.left, h5.left⟩

private theorem ndesPhase_desOKT_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Pprog : RAMProgram numRegs) (o HB tD : Nat)
    {Qt : Ty S} (L : Lay Qt) (hL : LayW w L) (hn : NoListLay L = true)
    (bs : List Bool) (q : Qt.denote) (htD : ndesSlopeTD L w bs.length ≤ tD)
    (hEnc : bs = layEnc enc L q) (hOK : LayOK enc L q) (hFit : ValFitsW w enc Qt q)
    (hblk : BlockAt Pprog o (ndesPhaseCode w enc hw L hL o)) :
    DesOKT (spec := wireSpec I) w M enc Pprog o (natDesLen enc hw L hL) HB tD Qt
      (fun bs' q' => bs' = bs ∧ q' = q) :=
  ndesPhase_desOKT (spec := wireSpec I) L hL hn hw M Pprog o HB tD _
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hEnc, hq ▸ hOK, hq ▸ hFit, hb ▸ htD⟩) hblk

private theorem desPre_of_load {w HB Hm tD tS : Nat} {snap : RAMSnapshot numRegs} {bs : List Bool}
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hΔ : snap.data.regs regHp + tD ≤ Hm) :
    DesPre w HB tD bs (loadCfg w snap bs) :=
  ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hHp,
    fits_mono (by show snap.data.regs regHp + tD ≤ Hm + tS; omega) hWH⟩

private theorem initDesStore_prefix_load {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Pprog : RAMProgram numRegs} {lP lD FB HB Hm tD tB tS : Nat}
    {Xt : Ty S} {InD : List Bool → Xt.denote → Prop} {bs : List Bool} {x : Xt.denote}
    (hpl : lP = 1 + lD + 5) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS))
    (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hin : InOK w HB bs) (hx : InD bs x)
    (hΔ : HB + tD + tB ≤ Hm) (hhp : BlockAt Pprog 0 [.const regHp HB])
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 1 lD HB tD Xt InD)
    (hst : BlockAt Pprog (1 + lD) (stStoreCode FB)) :
    ∀ c₀, ramLoad w (RAMSnapshot.empty numRegs) bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
        (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  intro c₀ hload; have hHBf : Fits w HB := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf, Option.some.injEq] at hload; subst hload
  exact initDesStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hhp hHBf hDes hst hFB hx
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0,
      by simp [exec, MainSecurity.RAMData.set, Function.update],
      by simp [exec, MainSecurity.RAMData.set, Function.update]; exact fits_mono (by omega) hWH⟩ hΔ (by omega)

private theorem desStore_prefix_load {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Pprog : RAMProgram numRegs} {lP lD FB HB Hm tD tB tS : Nat}
    {Qt : Ty S} {InD : List Bool → Qt.denote → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool} {q : Qt.denote}
    (hpl : lP = lD + 5) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS))
    (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hq : InD bs q) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Qt InD)
    (hst : BlockAt Pprog lD (stStoreCode FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
        (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm ∧
          Repr w enc HB ((gP' c₀).data.regs regHp) (gP' c₀).data.mem Qt q ((gP' c₀).data.mem (FB + 1))) := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes hst
    (fits_mono (by omega) hFm) hFB hq (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

private theorem desStore_prefix_load_sub2 {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Pprog : RAMProgram numRegs} {lP lD FB HB Hm tD tB tS : Nat}
    {Qt : Ty S} {InD : List Bool → Qt.denote → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool} {q : Qt.denote}
    (hpl : lP = lD + 5) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS))
    (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hq : InD bs q) (hΔ : snap.data.regs regHp + tD + tB + 2 ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Qt InD)
    (hst : BlockAt Pprog lD (stStoreCode FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
        (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB + 2 ≤ Hm) := fun c₀ hload =>
  let ⟨tP', gP', hsp, htch, _, hfp, hHB', hHm1, _⟩ :=
    desStore_prefix_load (I := I) (B := B) (Hm := Hm - 2) (tD := tD) (tB := tB) (tS := tS + 2)
      hpl (by omega) (fits_mono (by omega) hWH) hHB0 hFB hHp hin hq (by omega) hDes hst c₀ hload
  ⟨tP', gP', hsp, htch, by omega, hfp, hHB', by omega⟩

private theorem desResGlue_prefix_load {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Pprog : RAMProgram numRegs} {lP lD FB HB Hm tD tB tS : Nat}
    {Yt : Ty S} {InD : List Bool → Yt.denote → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool} {y : Yt.denote}
    (hpl : lP = lD + 11) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS))
    (hHB0 : 0 < HB) (hFB : FB + 3 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hSt_lt : snap.data.regs regSt + 1 < Hm) (hin : InOK w HB bs) (hy : InD bs y)
    (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Yt InD)
    (hres : BlockAt Pprog lD (resGlue FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
        (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desResGlue_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes hres
    (fits_mono (by omega) hFm) (fits_mono (by show snap.data.regs regSt + 1 ≤ Hm; omega) hFm)
    hSt_lt hFB hy (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

private theorem desFinGlue_prefix_load {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {Pprog : RAMProgram numRegs} {lP lD FB HB Hm tD tB tS : Nat}
    {Bt Yt : Ty S} {InD : List Bool → (Ty.prod Bt Yt).denote → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {byv : (Ty.prod Bt Yt).denote}
    (hpl : lP = lD + 11) (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS))
    (hHB0 : 0 < HB) (hFB : FB + 3 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hby : InD bs byv) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD (.prod Bt Yt) InD)
    (hfin : BlockAt Pprog lD (finGlue FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      ∃ (tP' : Nat) (gP' : RAMCfg numRegs → RAMCfg numRegs),
        BlockSpec (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
        BlockTouched (spec := wireSpec I) w M Pprog 0 lP (fun c => c = c₀) (fun _ => B) ∧
        (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
        (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desGlue_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes (finGlue FB) rfl rfl hfin
    (PreG := fun cD => cD.data.regs regX + 2 ≤ Hm)
    (fun cD hx => finGlue_safe w FB cD (fits_mono (by omega) hFm) (fits_mono (by omega) hFm))
    (fun cD hx => finGlue_instrsTouchedBelow FB B cD (by omega) (by omega))
    (fun _ ⟨hr, _, hD2, _, _⟩ => by
      change _ ≤ snap.data.regs regHp + tD at hD2
      have := (repr_prod_bounds hr).2.2.1; omega)
    (fun cD => let ⟨e1, e2, _, _⟩ := finGlue_exec FB cD; ⟨e1, e2⟩)
    hby (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

/-! ### 5.1 Generic-ceiling `nat*PC_touched_core` (shared by `NativePhase` & `NatInvAt`) -/

theorem natInitPC_touched_core (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ)) {x : Xt.denote} {Pser : At.denote → Prop} {bs : List Bool}
    {β : Type} {m : (Ty.prod At σ).denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons x .nil))))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hΔ : HB + tD + tB ≤ Hm)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD) {time : Env [Xt] → Nat} (htime : time (.cons x .nil) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons x .nil))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
      (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst).pre.length lB cm [1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst with hpcDef
  set lD := natDesLen enc hw LX hLX with hlD
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, b1, b2, b3, b4⟩ := blockAt_phase6
    (show BlockAt (phaseProg pc body) 0 ([.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SA (1 + lD + 5 + lB + 7) ++ [.halt regOut regLen])))))) by
      rw [hpcDef]; simp only [phaseProg, natInitPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (lc := 1) (la := lD) (lb := 5) (lB := lB) (lL := 7) rfl (by simp [hlD, natDesLen]) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = 1 + lD + 5 := by simp [hpcDef, natInitPC, hlD, stStoreCode]; omega
  have hsl : pc.suf.length = 7 + (natSerSuf SA (1 + lD + 5 + lB + 7)).length := by simp [hpcDef, natInitPC, hlD, pairLoadCode]; omega
  have hSuf := pairNatSerSuf_suffix_spec_touched (spec := wireSpec I) (M := M) (σ := σ) hw SA hSA hsl hB Pser htS b3 b4
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload (emptySnap_touched_lt _ B) (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (initDesStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hin ⟨rfl, rfl⟩ hΔ b0
      (ndesPhase_desOKT_at (I := I) hw M enc _ 1 HB tD LX hLX hnX bs x htD hxEnc hxOK hxFit b1) b2)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem natHandlePC_touched_core (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {s : σ.denote} {q : Qt.denote} {Pser : Rt.denote → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {β : Type} {m : (Ty.prod Rt σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB
      snap bs (.prod Rt σ) (.cons s (.cons q .nil)) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil)))))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hHp : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body)
      (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst with hpcDef
  set lD := natDesLen enc hw LQ hLQ with hlD
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SR (lD + 5 + lB + 7) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natHandlePC, hlD, List.append_assoc]; exact blockAt_whole _)
    (la := lD) (lb := 5) (lB := lB) (lL := 7) (by simp [hlD, natDesLen]) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natHandlePC, hlD, stStoreCode]
  have hsl : pc.suf.length = 7 + (natSerSuf SR (lD + 5 + lB + 7)).length := by simp [hpcDef, natHandlePC, hlD, pairLoadCode]; omega
  have hSuf := pairNatSerSuf_suffix_spec_touched (spec := wireSpec I) (M := M) (σ := σ) hw SR hSR hsl hB Pser htS b3 b4
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Qt q (c₁.data.mem (FB + 1))) (FB := FB)
    (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp hin ⟨rfl, rfl⟩ hΔ
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LQ hLQ hnQ bs q htD hqEnc hqOK hqFit b0) b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem natFinOrCdPC_touched_core (isCd : Bool)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} {Pser : Ot.denote → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {β : Type} {m : Ot.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc
      (if isCd then natCdPC hw FB room xMax lB tD tS LB hLB SO dst else natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (if isCd then natCdPC hw FB room xMax lB tD tS LB hLB SO dst else natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body)
      lB tB snap bs Ot (.cons s (.cons b .nil)) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil)))))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hHp : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (if isCd then natCdPC hw FB room xMax lB tD tS LB hLB SO dst else natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body)
      (if isCd then natCdPC hw FB room xMax lB tD tS LB hLB SO dst else natFinishPC hw FB room xMax lB tD tS LB hLB SO dst).pre.length
      lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (if isCd then natCdPC hw FB room xMax lB tD tS LB hLB SO dst else natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body)
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set lD := natDesLen enc hw LB hLB with hlD
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  cases isCd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDS hok ⊢
    set pc := natFinishPC hw FB room xMax lB tD tS LB hLB SO dst with hpcDef
    obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
      (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LB hLB 0 ++ (stStoreCode FB ++ (body ++
        (finLoadCode dst ++ (natSerSuf SO (lD + 5 + lB + 3) ++ [.halt regOut regLen]))))) by
        rw [hpcDef]; simp only [phaseProg, natFinishPC, hlD, List.append_assoc]; exact blockAt_whole _)
      (la := lD) (lb := 5) (lB := lB) (lL := 3) (by simp [hlD, natDesLen]) (by simp [stStoreCode]) hlB (by simp [finLoadCode])
    have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natFinishPC, hlD, stStoreCode]
    obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SO hSO Pser htS b4
    have hSuf := finOrCdLoad_suf (lS := pc.suf.length) false (by simp [hpcDef, natFinishPC, hlD, finLoadCode]; omega) b3 hH_sp hH_tch
    rw [← hpl] at hSuf
    exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
      (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
      (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Bt b (c₁.data.mem (FB + 1))) (FB := FB)
      (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp hin ⟨rfl, rfl⟩ hΔ
        (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LB hLB hnB bs b htD hbEnc hbOK hbFit b0) b1)
      hSuf
      (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv => by
        have := htS v (hPG v hv)
        exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, v, hPG v hv,
          by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel
  · simp only [↓reduceIte] at hDS hok ⊢
    set pc := natCdPC hw FB room xMax lB tD tS LB hLB SO dst with hpcDef
    obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
      (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LB hLB 0 ++ (stStoreCode FB ++ (body ++
        (cdLoadCode dst ++ (natSerSuf SO (lD + 5 + lB + 4) ++ [.halt regOut regLen]))))) by
        rw [hpcDef]; simp only [phaseProg, natCdPC, hlD, List.append_assoc]; exact blockAt_whole _)
      (la := lD) (lb := 5) (lB := lB) (lL := 4) (by simp [hlD, natDesLen]) (by simp [stStoreCode]) hlB (by simp [cdLoadCode, finLoadCode])
    have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natCdPC, hlD, stStoreCode]
    obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SO hSO Pser htS b4
    have hSuf := finOrCdLoad_suf (lS := pc.suf.length) true (by simp [hpcDef, natCdPC, hlD, cdLoadCode, finLoadCode]; omega) b3 hH_sp hH_tch
    rw [← hpl] at hSuf
    exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
      (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
      (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Bt b (c₁.data.mem (FB + 1))) (FB := FB)
      (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp hin ⟨rfl, rfl⟩ hΔ
        (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LB hLB hnB bs b htD hbEnc hbOK hbFit b0) b1)
      hSuf
      (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv => by
        have := htS v (hPG v hv)
        exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, v, hPG v hv,
          by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem natResPC_touched_core (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ)) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    {Pser : Rt.denote → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.prod Rt σ).denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc (natResPC hw FB room xMax lB tD tS LY hLY SR dst)
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) lB tB
      snap bs (.prod Rt σ) (.cons s (.cons pv (.cons y .nil))) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil))))))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hHp : HB ≤ snap.data.regs regHp) (hSt_lt : snap.data.regs regSt + 1 < Hm)
    (hΔ : snap.data.regs regHp + tD + tB ≤ Hm) (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD)
    {time : Env [σ, π, Yt] → Nat} (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body)
      (natResPC hw FB room xMax lB tD tS LY hLY SR dst).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := natResPC hw FB room xMax lB tD tS LY hLY SR dst with hpcDef
  set lD := natDesLen enc hw LY hLY with hlD
  obtain ⟨_, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LY hLY 0 ++
      (resGlue FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SR (lD + 11 + lB + 7) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natResPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (la := lD) (lb := 11) (lB := lB) (lL := 7) (by simp [hlD, natDesLen]) (by simp [resGlue, splitCode, store3Code]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = lD + 11 := by simp [hpcDef, natResPC, hlD, resGlue, splitCode, store3Code]
  have hsl : pc.suf.length = 7 + (natSerSuf SR (lD + 11 + lB + 7)).length := by simp [hpcDef, natResPC, hlD, pairLoadCode]; omega
  have hSuf := pairNatSerSuf_suffix_spec_touched (spec := wireSpec I) (M := M) (σ := σ) hw SR hSR hsl hB Pser htS b3 b4
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (desResGlue_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp hSt_lt hin ⟨rfl, rfl⟩ hΔ
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LY hLY hnY bs y htD hyEnc hyOK hyFit b0) b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem natFin2PC_touched_core (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    {Pser : Ot.denote → Prop} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB
      snap bs Ot (.cons s (.cons b (.cons y .nil))) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil))))))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hHp : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y)) (htD : ndesSlopeTD LBY w bs.length ≤ tD)
    {time : Env [σ, Bt, Yt] → Nat} (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body)
      (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst with hpcDef
  set lD := natDesLen enc hw LBY hLBY with hlD
  obtain ⟨_, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LBY hLBY 0 ++
      (finGlue FB ++ (body ++ (finLoadCode dst ++ (natSerSuf SO (lD + 11 + lB + 3) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natFin2PC, hlD, List.append_assoc]; exact blockAt_whole _)
    (la := lD) (lb := 11) (lB := lB) (lL := 3) (by simp [hlD, natDesLen]) (by simp [finGlue, splitCode, store3Code]) hlB (by simp [finLoadCode])
  have hpl : pc.pre.length = lD + 11 := by simp [hpcDef, natFin2PC, hlD, finGlue, splitCode, store3Code]
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SO hSO Pser htS b4
  have hSuf := finOrCdLoad_suf (lS := pc.suf.length) false (by simp [hpcDef, natFin2PC, hlD, finLoadCode]; omega) b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (desFinGlue_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp hin ⟨rfl, rfl⟩ hΔ
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LBY hLBY hnBY bs (b, y) htD hbyEnc hbyOK hbyFit b0) b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv => by
      have := htS v (hPG v hv)
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem natPrePC_touched_core (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {FB HB dst room Hm xMax lB tB tD tS : Nat} (hB : Hm + tS ≤ B)
    {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (hrSer : NSerIT rSer)
    (chSer : NSerI w enc regLen Ct [true]) (hchSer : NSerIT chSer)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ))))
    {s : σ.denote} {q : Qt.denote} {Pser : (Ty.sum Rt Ct).denote → Prop}
    {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKV I w M enc (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst)
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) lB tB
      snap bs (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil)) m Rel
      (fun v => v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil)))))
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inr c))
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room)
    (hHp : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + tD + tB + 2 ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body)
      (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst with hpcDef
  set lD := natDesLen enc hw LQ hLQ with hlD
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (preLoadCode dst ++
        (natSerSuf (preSumSer rSer chSer) (lD + 5 + lB + 15) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natPrePC, hlD, List.append_assoc]; exact blockAt_whole _)
    (la := lD) (lb := 5) (lB := lB) (lL := 15) (by simp [hlD, natDesLen]) (by simp [stStoreCode]) hlB (by simp [preLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natPrePC, hlD, stStoreCode]
  have htS_sum : ∀ u, Pser u → 5 + (preSumSer rSer chSer).time u + 5 ≤ tS := by
    rintro (r | c) hu <;> [have := htSL r hu; have := htSR c hu] <;>
      (have hn0 : (navCode ([] : List Bool)).length = 1 := rfl
       dsimp only [preSumSer, Computational.Proofs.WordRAM.Native.SerI.nserSum]; rw [hn0]; omega)
  obtain ⟨_, _, hH_sp, hH_tch⟩ := natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB
    (preSumSer rSer chSer) (nserSum_t regLen_ge13 hrSer hchSer) Pser htS_sum b4
  have hSuf := preLoad_suf (lS := pc.suf.length) (π := π) (σ := σ) (by simp [hpcDef, natPrePC, hlD, preLoadCode]; omega) hB b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKV_touched_where P (B := B) hlB hDS (fun _ hv => hv) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB + 2 ≤ Hm) (FB := FB)
    (desStore_prefix_load_sub2 (I := I) hpl hB hWH hHB0 (by omega) hHp hin ⟨rfl, rfl⟩ hΔ
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LQ hLQ hnQ bs q htD hqEnc hqOK hqFit b0) b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1⟩ _ _ ⟨d1, d2, d3, d4, _⟩ hv => by
      have hpv : Pser (stripPreSum v) := by cases v with | inl rs => exact hPGL rs.1 rs.2 hv | inr cps => exact hPGR cps.1 cps.2.1 cps.2.2 hv
      have := htS_sum _ hpv
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, by omega, v, hpv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

/-! ### 5.2 `Native.PqPhaseCodec` wrappers (used by `CompGamePhase`) -/

theorem natInitPC_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ)) {x : Xt.denote} (Pser : At.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS) (bs : List Bool) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD)
    {time : Env [Xt] → Nat} (htime : time (.cons x .nil) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons x .nil))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
      (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst).pre.length lB cm [1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natInitPC_touched_core P hw hB LX hLX hnX SA hSA body hlB cm
    (natDesSerOK_initVR (I := I) hw M enc FB HB dst room Δ Q xMax lB tB tD tS LX hLX hnX SA body
      hlB (fun _ _ => True) Pser _ hPG hW hL hΔ (x := x) (fun _ hb => by rw [hb, ← hxEnc]; exact htD)
      htS (fun _ _ => trivial) bs hin hxEnc hxOK hxFit)
    hPG hW.2 hL (by have : Δ ≤ (Q + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega); simp only [Hmax]; omega)
    htS hin hxEnc hxOK hxFit htD htime hfits hok fuel

theorem natFinishPC_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) {k : Nat} (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w enc HB Δ Q σ k snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body)
      (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natFinOrCdPC_touched_core false P hw hB LB hLB hnB SO hSO body hlB cm
    (natDesSerOK_finishVR (I := I) hw M enc FB HB dst room Δ Q xMax lB tB tD tS LB hLB hnB SO body
      hlB (fun _ _ => True) Pser _ hPG hW hL hΔ htS (fun _ _ => trivial) k hkQ snap s hinv bs hin
      hbEnc hbOK hbFit htD)
    hPG hW.2 hL hinv.1
    (by have : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have := hinv.2.1; simp only [Hmax]; omega)
    htS hsnap_tch hin hbEnc hbOK hbFit htD htime hfits hok fuel

theorem natCdPC_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (hSC : NSerIT SC)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) {s : σ.denote} {b : Bt.denote} (Pser : Ct.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS) {k k' : Nat} (hk : k' < k) (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w enc HB Δ Q σ k snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body)
      (natCdPC hw FB room xMax lB tD tS LB hLB SC dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natFinOrCdPC_touched_core true P hw hB LB hLB hnB SC hSC body hlB cm
    (natDesSerOK_cdVR (I := I) hw M enc FB HB dst room Δ Q xMax lB tB tD tS LB hLB hnB SC body
      hlB (fun _ _ => True) Pser _ hPG hW hL hΔ htS (fun _ _ => trivial) k k' hk hkQ snap s hinv bs hin
      hbEnc hbOK hbFit htD)
    hPG hW.2 hL hinv.1
    (by have : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have := hinv.2.1; simp only [Hmax]; omega)
    htS hsnap_tch hin hbEnc hbOK hbFit htD htime hfits hok fuel

theorem natFin2PC_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room Δ Q xMax lB tB tD tS : Nat)
    (hB : Hmax HB Δ Q + tS ≤ B)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) {s : σ.denote} {b : Bt.denote} {y : Yt.denote} (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthOK w HB Δ Q tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst) (hΔ : tD + tB ≤ Δ)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) {k : Nat} (hkQ : k ≤ Q)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w enc HB Δ Q σ k snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y)) (htD : ndesSlopeTD LBY w bs.length ≤ tD)
    {time : Env [σ, Bt, Yt] → Nat} (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body)
      (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natFin2PC_touched_core P hw hB LBY hLBY hnBY SO hSO body hlB cm
    (natDesSerOK_fin2VR (I := I) hw M enc FB HB dst room Δ Q xMax lB tB tD tS LBY hLBY hnBY SO body
      hlB (fun _ _ => True) Pser _ hPG hW hL hdst hΔ htS (fun _ _ => trivial) k hkQ snap s hinv bs hin
      hbyEnc hbyOK hbyFit htD)
    hPG hW.2 hL hdst hinv.1
    (by have : (Q - k + 1) * Δ + Δ ≤ (Q + 2) * Δ := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        have := hinv.2.1; simp only [Hmax]; omega)
    htS hsnap_tch hin hbyEnc hbyOK hbyFit htD htime hfits hok fuel

/-! ### 5.3 `Session.SpkExtCode` (`nativeRC`) & `Session.FsCodeDefs` (`nativeRC2`) -/

theorem initPCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Xt At : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ))
    {x : Xt.denote} {bs : List Bool} {β : Type} {m : (Ty.prod At σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOK I w M enc (initPCN cc FB HB dst room xMax lB Xt At)
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil) m Rel)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room) (hΔ : HB + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Xt.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) 1 (cc.desLen Xt) HB cc.tD Xt InD)
    {Pser : At.denote → Prop} {Out : List Bool → At.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
      (1 + cc.desLen Xt + 5 + lB + 7 + 2) (cc.serLen At) 0 Hm cc.tS At Pser (fun _ => True) Out)
    {time : Env [Xt] → Nat} (htime : time (.cons x .nil) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons x .nil))
    (hok : CompOKGHT P w M enc Ans (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
      (initPCN cc FB HB dst room xMax lB Xt At).pre.length lB cm [1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := initPCN cc FB HB dst room xMax lB Xt At with hpcDef
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨b0, _, b2, b3, b4⟩ := blockAt_phase6
    (show BlockAt (phaseProg pc body) 0 ([.const regHp HB] ++ (cc.des Xt 1 ++ (stStoreCode FB ++
      (body ++ (pairLoadCode dst ++ ((serPreCode ++ cc.ser At (1 + cc.desLen Xt + 5 + lB + 7 + 2)) ++ [.halt regOut regLen])))))) by
      rw [hpcDef]; simp only [phaseProg, initPCN, List.append_assoc]; exact blockAt_whole _)
    (lc := 1) (la := cc.desLen Xt) (lb := 5) (lB := lB) (lL := 7) rfl (cc.des_length Xt 1) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = 1 + cc.desLen Xt + 5 := by simp [hpcDef, initPCN, cc.des_length, stStoreCode]; omega
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
  have hSuf := pairLoad_suf (lS := pc.suf.length) (σ := σ) (PreE := fun _ => True)
    (by simp [hpcDef, initPCN, cc.ser_length, pairLoadCode, serPreCode]; omega) hB b3 (fun _ _ => trivial) hH_sp hH_tch
  rw [← hpl] at hSuf
  have hDSV : DesSerOKV I w M enc pc (phaseProg pc body) lB tB (RAMSnapshot.empty numRegs) bs (.prod At σ)
      (.cons x .nil) m Rel (fun _ => True) := by
    obtain ⟨c0, tP, tS_d, hw_d, gP, gS, hb, PreS, h1', h2', h3', h4', h5', h6', h7'⟩ := hDS
    exact ⟨c0, tP, tS_d, hw_d, gP, gS, hb, PreS, h1', h2', h3', h4', h5', h6', fun tm htm v c' hpc hd _ => h7' tm htm v c' hpc hd⟩
  exact desSerOKV_touched_where P (B := B) hlB hDSV (fun _ _ => trivial) htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload (emptySnap_touched_lt _ B) (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (initDesStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hin hx hΔ b0 hDes b2)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, trivial, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem handlePCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Qt Rt : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {s : σ.denote} {q : Qt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.prod Rt σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (handlePCN cc FB dst room xMax lB Qt Rt)
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) lB tB
      snap bs cm (.cons s (.cons q .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Qt.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    {Pser : Rt.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Rt.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7 + 2) (cc.serLen Rt) 0 Hm cc.tS Rt Pser Extra Out)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (handlePCN cc FB dst room xMax lB Qt Rt).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := handlePCN cc FB dst room xMax lB Qt Rt with hpcDef
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++
      (pairLoadCode dst ++ ((serPreCode ++ cc.ser Rt (cc.desLen Qt + 5 + lB + 7 + 2)) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, handlePCN, List.append_assoc]; exact blockAt_whole _)
    (la := cc.desLen Qt) (lb := 5) (lB := lB) (lL := 7) (cc.des_length Qt 0) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = cc.desLen Qt + 5 := by simp [hpcDef, handlePCN, cc.des_length, stStoreCode]
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB hExtra_pre b4.left hser
  have hSuf := pairLoad_suf (lS := pc.suf.length) (σ := σ)
    (PreE := fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) ∧ HB ≤ c.data.regs regHp)
    (by simp [hpcDef, handlePCN, cc.ser_length, pairLoadCode, serPreCode]; omega) hB b3
    (fun c h => hExtra_load c h.1 h.2) hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
      Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Qt q (c₁.data.mem (FB + 1))) (FB := FB)
    (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hq hΔ hDes b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1, hq1⟩ _ _ ⟨d1, d2, d3, d4, d5⟩ hv => by
      have hag : AgreeOn HB (c₁.data.regs regHp) c₁.data.mem c₂.data.mem :=
        fun a ha1 ha2 => d5 a ha2 (Or.inr (by rw [hfp]; simp only [hpcDef, handlePCN]; omega))
      have hFB1_eq : c₂.data.mem (FB + 1) = c₁.data.mem (FB + 1) :=
        d5 (FB + 1) (by omega) (Or.inl (by rw [hfp]; simp only [hpcDef, handlePCN]; omega))
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB,
        ⟨by rw [hFB1_eq]; exact Repr_transfer w enc hag d2 Qt q _ hq1, by omega⟩, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

private theorem finOrCdPCN_core (isCd : Bool)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat) (hB : Hm + cc.tS ≤ B)
    {σ Bt Ot : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB) (cm : Comp O I [σ, Bt] Ot)
    {s : σ.denote} {b : Bt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans
      (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
      lB tB snap bs cm (.cons s (.cons b .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Bt.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
      0 (cc.desLen Bt) HB cc.tD Bt InD)
    {Pser : Ot.denote → Prop} {Out : List Bool → Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + (if isCd then 4 else 3) + 2) (cc.serLen Ot) 0 Hm cc.tS Ot Pser (fun _ => True) Out)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
      (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot).pre.length
      lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  cases isCd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDS hDes hser hok ⊢
    set pc := finishPCN cc FB dst room xMax lB Bt Ot with hpcDef
    obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
      (show BlockAt (phaseProg pc body) 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++
        (finLoadCode dst ++ ((serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 3 + 2)) ++ [.halt regOut regLen]))))) by
        rw [hpcDef]; simp only [phaseProg, finishPCN, List.append_assoc]; exact blockAt_whole _)
      (la := cc.desLen Bt) (lb := 5) (lB := lB) (lL := 3) (cc.des_length Bt 0) (by simp [stStoreCode]) hlB (by simp [finLoadCode])
    have hpl : pc.pre.length = cc.desLen Bt + 5 := by simp [hpcDef, finishPCN, cc.des_length, stStoreCode]
    obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
    have hSuf := finOrCdLoad_suf (lS := pc.suf.length) false (by simp [hpcDef, finishPCN, cc.ser_length, finLoadCode, serPreCode]; omega) b3 hH_sp hH_tch
    rw [← hpl] at hSuf
    exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
      (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
      (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Bt b (c₁.data.mem (FB + 1))) (FB := FB)
      (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hb_in hΔ hDes b1)
      hSuf
      (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
        ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, v, hPG v hv,
          by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel
  · simp only [↓reduceIte] at hDS hDes hser hok ⊢
    set pc := cdPCN cc FB dst room xMax lB Bt Ot with hpcDef
    obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
      (show BlockAt (phaseProg pc body) 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++
        (cdLoadCode dst ++ ((serPreCode ++ cc.ser Ot (cc.desLen Bt + 5 + lB + 4 + 2)) ++ [.halt regOut regLen]))))) by
        rw [hpcDef]; simp only [phaseProg, cdPCN, List.append_assoc]; exact blockAt_whole _)
      (la := cc.desLen Bt) (lb := 5) (lB := lB) (lL := 4) (cc.des_length Bt 0) (by simp [stStoreCode]) hlB (by simp [cdLoadCode, finLoadCode])
    have hpl : pc.pre.length = cc.desLen Bt + 5 := by simp [hpcDef, cdPCN, cc.des_length, stStoreCode]
    obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
    have hSuf := finOrCdLoad_suf (lS := pc.suf.length) true (by simp [hpcDef, cdPCN, cc.ser_length, cdLoadCode, finLoadCode, serPreCode]; omega) b3 hH_sp hH_tch
    rw [← hpl] at hSuf
    exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
      (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
      (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Bt b (c₁.data.mem (FB + 1))) (FB := FB)
      (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hb_in hΔ hDes b1)
      hSuf
      (fun hb c₁ v c₂ hfp _ ⟨_, hHm1, _⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
        ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, v, hPG v hv,
          by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem finishPCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Bt Ot : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot)
    {s : σ.denote} {b : Bt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (finishPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) lB tB
      snap bs cm (.cons s (.cons b .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Bt.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    {Pser : Ot.denote → Prop} {Out : List Bool → Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) 0 Hm cc.tS Ot Pser (fun _ => True) Out)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (finishPCN cc FB dst room xMax lB Bt Ot).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  finOrCdPCN_core false P cc FB HB dst room Hm xMax lB tB hB body hlB cm hDS hsnap_tch hWH hL
    hHp_snap hΔ hin hb_in hDes hPG hser htime hfits hok fuel hdstB

theorem cdPCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Bt Ct : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct)
    {s : σ.denote} {b : Bt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : Ct.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (cdPCN cc FB dst room xMax lB Bt Ct)
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) lB tB
      snap bs cm (.cons s (.cons b .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Bt.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    {Pser : Ct.denote → Prop} {Out : List Bool → Ct.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body)
      (cc.desLen Bt + 5 + lB + 4 + 2) (cc.serLen Ct) 0 Hm cc.tS Ct Pser (fun _ => True) Out)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body)
      (cdPCN cc FB dst room xMax lB Bt Ct).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  finOrCdPCN_core true P cc FB HB dst room Hm xMax lB tB hB body hlB cm hDS hsnap_tch hWH hL
    hHp_snap hΔ hin hb_in hDes hPG hser htime hfits hok fuel hdstB

theorem resPCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ π Yt Rt : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ))
    {pv : π.denote} {s : σ.denote} {y : Yt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.prod Rt σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (resPCN cc FB dst room xMax lB Yt Rt)
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) lB tB
      snap bs cm (.cons s (.cons pv (.cons y .nil))) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hSt_lt : snap.data.regs regSt + 1 < Hm)
    (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Yt.denote → Prop} (hy : InD bs y)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) 0 (cc.desLen Yt) HB cc.tD Yt InD)
    {Pser : Rt.denote → Prop} {Out : List Bool → Rt.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body)
      (cc.desLen Yt + 11 + lB + 7 + 2) (cc.serLen Rt) 0 Hm cc.tS Rt Pser (fun _ => True) Out)
    {time : Env [σ, π, Yt] → Nat} (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body)
      (resPCN cc FB dst room xMax lB Yt Rt).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := resPCN cc FB dst room xMax lB Yt Rt with hpcDef
  obtain ⟨_, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (cc.des Yt 0 ++ (resGlue FB ++ (body ++
      (pairLoadCode dst ++ ((serPreCode ++ cc.ser Rt (cc.desLen Yt + 11 + lB + 7 + 2)) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, resPCN, List.append_assoc]; exact blockAt_whole _)
    (la := cc.desLen Yt) (lb := 11) (lB := lB) (lL := 7) (cc.des_length Yt 0) (by simp [resGlue, splitCode, store3Code]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = cc.desLen Yt + 11 := by simp [hpcDef, resPCN, cc.des_length, resGlue, splitCode, store3Code]
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
  have hSuf := pairLoad_suf (lS := pc.suf.length) (σ := σ) (PreE := fun _ => True)
    (by simp [hpcDef, resPCN, cc.ser_length, pairLoadCode, serPreCode]; omega) hB b3 (fun _ _ => trivial) hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (desResGlue_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hSt_lt hin hy hΔ hDes b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, trivial, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem fin2PCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ Bt Yt Ot : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot)
    {s : σ.denote} {b : Bt.denote} {y : Yt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (fin2PCN cc FB dst room xMax lB Bt Yt Ot)
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) lB tB
      snap bs cm (.cons s (.cons b (.cons y .nil))) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → (Ty.prod Bt Yt).denote → Prop} (hby : InD bs (b, y))
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) 0
      (cc.desLen (.prod Bt Yt)) HB cc.tD (.prod Bt Yt) InD)
    {Pser : Ot.denote → Prop} {Out : List Bool → Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body)
      (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) (cc.serLen Ot) 0 Hm cc.tS Ot Pser (fun _ => True) Out)
    {time : Env [σ, Bt, Yt] → Nat} (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body)
      (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := fin2PCN cc FB dst room xMax lB Bt Yt Ot with hpcDef
  obtain ⟨_, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (cc.des (.prod Bt Yt) 0 ++ (finGlue FB ++ (body ++
      (finLoadCode dst ++ ((serPreCode ++ cc.ser Ot (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2)) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, fin2PCN, List.append_assoc]; exact blockAt_whole _)
    (la := cc.desLen (.prod Bt Yt)) (lb := 11) (lB := lB) (lL := 3) (cc.des_length _ 0) (by simp [finGlue, splitCode, store3Code]) hlB (by simp [finLoadCode])
  have hpl : pc.pre.length = cc.desLen (.prod Bt Yt) + 11 := by simp [hpcDef, fin2PCN, cc.des_length, finGlue, splitCode, store3Code]
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
  have hSuf := finOrCdLoad_suf (lS := pc.suf.length) false (by simp [hpcDef, fin2PCN, cc.ser_length, finLoadCode, serPreCode]; omega) b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) (FB := FB)
    (desFinGlue_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hby hΔ hDes b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨_, hHm1⟩ _ _ ⟨d1, _, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, v, hPG v hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

theorem prePCN_touched_where
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat)
    (hB : Hm + cc.tS ≤ B)
    {σ π Qt Rt Ct : Ty S} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ))))
    {s : σ.denote} {q : Qt.denote} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {β : Type} {m : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (prePCN cc FB dst room xMax lB Qt Rt Ct)
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) lB tB
      snap bs cm (.cons s (.cons q .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB + 2 ≤ Hm)
    (hin : InOK w HB bs)
    {InD : List Bool → Qt.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    {Pser : (Ty.sum Rt Ct).denote → Prop} {Out : List Bool → (Ty.sum Rt Ct).denote → Prop}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inr c))
    (hser : SerNatOKPT (spec := wireSpec I) w M enc
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) 0 Hm cc.tS (.sum Rt Ct) Pser (fun _ => True) Out)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body)
      (prePCN cc FB dst room xMax lB Qt Rt Ct).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  set pc := prePCN cc FB dst room xMax lB Qt Rt Ct with hpcDef
  obtain ⟨hdst, hHB0, hFB⟩ := hL; have hFm : Fits w Hm := fits_mono (by omega) hWH
  obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5
    (show BlockAt (phaseProg pc body) 0 (cc.des Qt 0 ++ (stStoreCode FB ++ (body ++
      (preLoadCode dst ++ ((serPreCode ++ cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2)) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, prePCN, List.append_assoc]; exact blockAt_whole _)
    (la := cc.desLen Qt) (lb := 5) (lB := lB) (lL := 15) (cc.des_length Qt 0) (by simp [stStoreCode]) hlB (by simp [preLoadCode])
  have hpl : pc.pre.length = cc.desLen Qt + 5 := by simp [hpcDef, prePCN, cc.des_length, stStoreCode]
  obtain ⟨_, _, hH_sp, hH_tch⟩ := serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser
  have hSuf := preLoad_suf (lS := pc.suf.length) (π := π) (σ := σ) (by simp [hpcDef, prePCN, cc.ser_length, preLoadCode, serPreCode]; omega) hB b3 hH_sp hH_tch
  rw [← hpl] at hSuf
  exact desSerOKG_touched_where P (B := B) hlB hDS htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega))
    (PostP₀ := fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB + 2 ≤ Hm) (FB := FB)
    (desStore_prefix_load_sub2 (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hq hΔ hDes b1)
    hSuf
    (fun hb c₁ v c₂ hfp _ ⟨hHB1, hHm1⟩ _ _ ⟨d1, d2, d3, d4, _⟩ hv =>
      ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, by omega, v,
        by cases v with | inl rs => exact hPGL rs.1 rs.2 hv | inr cps => exact hPGR cps.1 cps.2.1 cps.2.2 hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel

end PhaseEngines

end Computational.Proofs.WordRAM.Compile.Touched.NativePhase
