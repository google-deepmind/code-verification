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
import Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges

/-! # Touched-address sidecar: native phase codecs, `CodecBundle` bridges, and 1/2-stage wrappers -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.NativePhase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMSnapshot RAMInstr RAMBinOp
  Fits wordsFor packBits ramLoad ramRunPhase ShortAnsAt)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface atomicSig pqAtomicSig PB)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr FrameDiscipline
  ValFitsW wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec AgreeOn
  Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPre)
open Computational.Proofs.WordRAM.Compile.QueryG (writeWords_below)
open Computational.Proofs.WordRAM.Compile.PhaseSim (ramLoad_pc haltOut)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regLen regSt DesPre DesPost
  serPreCode serPreCode_exec serPreCode_safe stStoreCode desStore_spec desStore_facts
  pairLoadCode pairLoadCode_exec pairLoadCode_safe finLoadCode finLoadCode_exec finLoadCode_safe
  blockSpec_choose det_post LayoutOK InOK fits_mono loadCfg ramLoad_eq writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV cdLoadCode cdLoadCode_exec
  cdLoadCode_safe resGlue resGlue_exec resGlue_safe finGlue finGlue_exec finGlue_safe preLoadCode
  preLoadCode_exec preLoadCode_safe splitCode store3Code upd2_apply)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rT rZ rC navFrom navFrom_append
  navIn_append navCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.BitsWr (lenR_ne)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN NSerPre NSerI nwSerCode nserUnit nserBool
  nserBase nserProd)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD ndesInnerTD
  ndesInnerTD_add_four desPrologueN nwRegs_regC_rZ regX_ne_regHp keep_regSt ndesPhaseCode
  ndes_slope_cost DesFOKN.toDesOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pqBaseCodec unitSchema boolSchema
  pbPqSchema pbPairSchema pbTripleSchema unitBundle boolBundle pbPqBundle pbPairBundle pbTripleBundle
  pbPq_layOK regLen_ge13 nserConst nserBranch nserBranchCode nserBranchBits unitSer boolSer pbSer
  pbPairSer pbTripleSer idxFlatArm keyIndRSer authRSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (unpackWords_writeWords_packBits natSerSuf
  natSerSuf_length natDesLen LayIn)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst flatSer_bits flatSer_time_le
  tyFlat_noTbl sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatPre SerNatPost SerNatOKP initPCN
  handlePCN finishPCN)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN resPCN fin2PCN prePCN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow BlockTouched BlockExitsTouched blockExitsTouched_of_det
  blockExitsTouched_of_blockSpec touchedBelow_of_blockSpec simple_blockExitsTouched
  blockExitsTouched_seq_of_left repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT DetBT detBT_straight detBT_seq
  detBT_ite_true detBT_ite_false)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT blockTouched_after_navSer
  wrConstSeq_detBT nserPrefixed_t nwSer_serFOKT DesFOKNT ndes_desFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (pqFlatSer_t sessFlatSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (emptySnap_touched_lt ramLoad_touched_lt
  pairLoadCode_isSimpleAll finLoadCode_isSimpleAll pairLoadCode_instrsTouchedBelow
  finLoadCode_instrsTouchedBelow desStore_blockTouched initDesStore_blockTouched
  phase_compOKGHT_touched_where ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (WireSchema compileSerCode)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Sound (CodecBundle)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Bridges (bundle_toTouchedNativeNSerIT)

local notation "RIs" => List (RAMInstr numRegs)
local notation "RCfg" => RAMCfg numRegs
local notation "RProg" => RAMProgram numRegs
local notation "RSnap" => RAMSnapshot numRegs
local notation "pqEnc" => sEnc (S := pqAtomicSig)
set_option quotPrecheck false in
local notation "EncFn" S => (b : Sig.Base S) → Sig.den S b → List Bool
set_option quotPrecheck false in
local notation "WDom" I => Σ g : Iface.Tag I, Ty.denote (Iface.dom I g)
set_option quotPrecheck false in
local notation "WPair" I => Σ q : WDom I, OracleSpec.Range (wireSpec I) q

/-! ## 1. `_root_.MainSecurity.ramRunHaltsAt` & `RAMPhaseHaltsStepAt` bridge -/

section MainHaltsBridge
private theorem nativeRamRunHaltsAt_iff_main {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} (w : Nat)
    (p : RAMProgram r) (maxTime Q S : Nat) (ansBudget : spec.Domain → Nat)
    (memOK : Finset Nat → Prop) (post : List Bool → RAMSnapshot r → Prop) :
    ∀ (fuel : Nat) (c : RAMCfg r),
      Link.NativePhaseReloc.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c ↔
      _root_.MainSecurity.ramRunHaltsAt spec w p maxTime Q S ansBudget memOK post fuel c
  | 0, _ => Iff.rfl
  | fuel + 1, c => by
      simp only [Link.NativePhaseReloc.ramRunHaltsAt, _root_.MainSecurity.ramRunHaltsAt]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun st =>
          imp_congr_right fun _ => ?_
      cases st with
      | next c' => exact nativeRamRunHaltsAt_iff_main spec w p maxTime Q S ansBudget memOK post fuel c'
      | fault | halt _ _ => exact Iff.rfl

theorem ramRunHaltsAt_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : Nat} {p : RAMProgram r} {ansBudget : spec.Domain → Nat}
    {memOK : Finset Nat → Prop} {post post' : List Bool → RAMSnapshot r → Prop}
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
    {snap : RAMSnapshot r} {bs : List Bool} (hw : 0 < w)
    (hNE : Link.NativePhaseReloc.ShortAnsNonemptyAt spec ansW)
    (hB : B ≤ bankSize) (hHalts : RAMPhaseHaltsAt spec w RAMMacros.none p T Q S ansW post snap bs)
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt spec ansW)
        (ramRunPhase (spec := spec) w RAMMacros.none p T snap bs) → ∀ a ∈ c_end.touched, a < B) :
    _root_.MainSecurity.RAMPhaseHaltsStepAt spec w p T Q S ansW
      (fun s => ∀ a ∈ s, a < bankSize)
      (fun out snap' => post out snap' ∧ ∀ a ∈ snap'.touched, a < B) snap bs :=
  let ⟨c₀, hload, _, _, hrun⟩ :=
    ramPhaseHaltsAt_to_ramRunHaltsAt_of_touched spec hw hNE hB hHalts hTch
  ⟨c₀, hload, ramRunHaltsAt_mono_post spec (fun _ _ h => h.1)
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
  have eq_pure : (pure (some (g₁ c)) : OracleComp (unifSpec + spec) (Option (RAMCfg r))) = pure (some (g₂ c)) :=
    (h₁.run c ⟨hpc, hp₁⟩ _ (le_max_left _ _)).symm.trans (h₂.run c ⟨hpc, hp₂⟩ _ (le_max_right _ _))
  have hm : some (g₁ c) ∈ support (pure (some (g₂ c)) : OracleComp (unifSpec + spec) (Option (RAMCfg r))) := by
    rw [← eq_pure]; exact (mem_support_pure_iff _ _).2 rfl
  exact Option.some.inj ((mem_support_pure_iff _ _).1 hm)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (WDom I)] [BitCodec (WPair I)]

abbrev PrefSpec {w : Nat} (M : RAMMacros) (p : RProg) (lP tB B FB : Nat) (PostP₀ : RCfg → Prop)
    (c₀ : RCfg) : Prop :=
  ∃ (tP' : Nat) (gP' : RCfg → RCfg),
    BlockSpec (spec := wireSpec I) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
    BlockTouched (spec := wireSpec I) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
    (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧ PostP₀ (gP' c₀)

abbrev SufSpec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (M : RAMMacros) (p : RProg)
    (o lS B : Nat) (ptrR lenR : Fin numRegs) (Pre : RCfg → Prop) : Prop :=
  ∃ (tS' : Nat) (gS' : RCfg → RCfg),
    BlockSpec (spec := spec) w M p o lS Pre (fun _ _ => True) tS' (fun c => pure (some (gS' c))) ∧
    BlockTouched (spec := spec) w M p o lS Pre (fun _ => B) ∧
    ∀ c₂, c₂.pc = o → Pre c₂ → (gS' c₂).data.regs ptrR + wordsFor w ((gS' c₂).data.regs lenR) ≤ B

theorem desSerOKV_touched_where (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I} {pc : PhaseCode} {body : RProg}
    {lB tB : Nat} (hlB : body.length = lB) {snap : RSnap} {bs : List Bool} {Γ : List (Ty S)}
    {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RSnap → β → Prop} {G : t.denote → Prop}
    (hDS : DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G)
    (hG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), G v) {time : Env Γ → Nat} (htime : time ρ ≤ tB)
    (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time)
    (hc₀_tch : ∀ c₀, ramLoad w snap bs = some c₀ → ∀ a ∈ c₀.touched, a < B)
    {PostP₀ : RCfg → Prop} {FB : Nat}
    (hP' : ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M (phaseProg pc body) pc.pre.length tB B FB PostP₀ c₀)
    {PreS' : RCfg → Prop}
    (hS' : SufSpec (spec := wireSpec I) (w := w) M (phaseProg pc body) (pc.pre.length + lB)
      pc.suf.length B pc.ptr pc.len PreS')
    (hPreS' : ∀ hb c₁ v c₂, c₁.data.regs regFp = FB → c₁.data.regs regHp + tB ≤ B → PostP₀ c₁ →
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB c₁ → c₂.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) c₁ v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) → PreS' c₂) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨c₀, _, _, _, gP, gS, hb, PreS, hload, _, _, hP, hFP, hS, htail⟩ := hDS
  obtain ⟨_, gP', hP_sp, hPT, hhpB', hfpB', hpostP'⟩ := hP' c₀ hload
  obtain ⟨_, gS', hS_sp, hST', hS_halt⟩ := hS'
  have hgP_eq : gP c₀ = gP' c₀ := blockSpec_pure_eq hP hP_sp (ramLoad_pc hload) rfl rfl
  have hhalt : (phaseProg pc body)[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    rw [show pc.pre.length + lB + pc.suf.length - pc.pre.length - body.length - pc.suf.length = 0 by omega]; rfl
  intro out c_end hm
  exact phase_compOKGHT_touched_where P w M enc Ans (phaseProg pc body) fuel B snap bs cm ρ
    hload (hc₀_tch c₀ hload) hP hPT (FramePre.mono_head hFP htime) hfits (by rw [hgP_eq]; omega) hok
    (block_mono hS (Pre' := fun c => PreS c ∧ PreS' c) (fun _ _ h => h.1) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (hST'.mono (fun _ _ h => h.2) (fun _ _ _ => le_rfl)) hhalt
    (fun v c₂ hpc₂ hd hv =>
      let hp1 := (htail (time ρ) htime v c₂ hpc₂ hd (hG v hv)).1
      let hp2 := hPreS' hb (gP c₀) v c₂ (hgP_eq ▸ hfpB') (hgP_eq ▸ hhpB') (hgP_eq ▸ hpostP') hFP hpc₂ hd hv
      ⟨⟨hp1, hp2⟩, by rw [blockSpec_pure_eq hS hS_sp hpc₂ hp1 hp2]; exact hS_halt c₂ hpc₂ hp2⟩) hm

theorem desSerOKG_touched_where (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I} {pc : PhaseCode} {body : RProg}
    {lB tB : Nat} (hlB : body.length = lB) {snap : RSnap} {bs : List Bool} {Γ : List (Ty S)}
    {t : Ty S} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans pc (phaseProg pc body) lB tB snap bs cm ρ m Rel)
    {time : Env Γ → Nat} (htime : time ρ ≤ tB) (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time)
    (hc₀_tch : ∀ c₀, ramLoad w snap bs = some c₀ → ∀ a ∈ c₀.touched, a < B)
    {PostP₀ : RCfg → Prop} {FB : Nat}
    (hP' : ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M (phaseProg pc body) pc.pre.length tB B FB PostP₀ c₀)
    {PreS' : RCfg → Prop}
    (hS' : SufSpec (spec := wireSpec I) (w := w) M (phaseProg pc body) (pc.pre.length + lB)
      pc.suf.length B pc.ptr pc.len PreS')
    (hPreS' : ∀ hb c₁ v c₂, c₁.data.regs regFp = FB → c₁.data.regs regHp + tB ≤ B → PostP₀ c₁ →
      FramePre w enc ρ pc.offs hb pc.dst pc.room tB c₁ → c₂.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room (time ρ) c₁ v c₂ →
      v ∈ gsupp I Ans (wireEval cm ρ) → PreS' c₂) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  desSerOKV_touched_where P hlB hDS (fun _ hv => hv) htime hfits hok hc₀_tch hP' hS' hPreS' fuel
end GenericPhaseSplitter

/-! ## 3. 2-Stage Glue, `SerNatOKPT`, & Serialize-and-Halt Touched Lemmas -/

section Glue2Stage
theorem cdLoadCode_instrsTouchedBelow (dst B : Nat) (c : RCfg)
    (hfp : c.data.regs regFp < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (cdLoadCode dst) c := by
  simp only [cdLoadCode, finLoadCode, List.cons_append, List.nil_append, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regSt, regC, regX,
    Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and] at hfp hd ⊢; omega

theorem resGlue_instrsTouchedBelow (FB B : Nat) (c : RCfg)
    (hst : c.data.regs regSt + 1 < B) (hFB : FB + 2 < B) : InstrsTouchedBelow B (resGlue FB) c := by
  simp only [resGlue, splitCode, store3Code, List.cons_append, List.nil_append, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regSt, regX,
    regC, regT, regOut, regLen, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and] at hst hFB ⊢; omega

theorem finGlue_instrsTouchedBelow (FB B : Nat) (c : RCfg)
    (hx : c.data.regs regX + 1 < B) (hFB : FB + 2 < B) : InstrsTouchedBelow B (finGlue FB) c := by
  simp only [finGlue, splitCode, store3Code, List.cons_append, List.nil_append, InstrsTouchedBelow,
    InstrTouchedBelow, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regSt, regX,
    regC, regT, regOut, regLen, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and] at hx hFB ⊢; omega

private theorem preLoadCode_instrsTouchedBelow (dst B : Nat) (c : RCfg)
    (hd : c.data.regs regFp + dst < B) (hp : c.data.mem (c.data.regs regFp + dst) + 1 < B)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1 < B)
    (hhp : c.data.regs regHp + 1 < B) : InstrsTouchedBelow B (preLoadCode dst) c := by
  simp only [preLoadCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen, Fin.mk.injEq,
    Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and] at hd hp hq hhp ⊢; omega

theorem desStore_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : EncFn S} {p : RProg} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = lD + 5) {Qt : Ty S}
    {InD : List Bool → Qt.denote → Prop} {bs : List Bool} {q : Qt.denote} {c₀ : RCfg}
    (hpc0 : c₀.pc = 0) (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Qt InD)
    (hst : BlockAt p lD (stStoreCode FB)) (hFB_fit : Fits w (FB + 1)) (hFB : FB + 2 ≤ HB)
    (hq : InD bs q) (hDpre : DesPre w HB tD bs c₀) (hHm : c₀.data.regs regHp + tD + tB ≤ Hm)
    (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RCfg → RCfg),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm ∧
        Repr w enc HB ((gP' c₀).data.regs regHp) (gP' c₀).data.mem Qt q ((gP' c₀).data.mem (FB + 1))) := by
  subst hlP
  have hst0 : BlockAt p (0 + lD) (stStoreCode FB) := by rw [Nat.zero_add]; exact hst
  have hSpec0 := desStore_spec w M enc p 0 lD FB HB tD Qt bs q (hDes.1 bs q hq).choose_spec hst0 hFB_fit
  obtain ⟨_, hpost, -⟩ := det_post hSpec0 hpc0 hDpre
  obtain ⟨f1, f2, f3, f4, _, _, f7, _⟩ := desStore_facts w enc FB HB tD Qt q c₀ hpost (by omega)
  exact ⟨tD + 5, fun c => execs (stStoreCode FB) ((hDes.1 bs q hq).choose c),
    block_mono hSpec0 (fun _ _ h => h ▸ hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl,
    (desStore_blockTouched hDes hst0 hFB hq).mono (fun _ _ h => h ▸ hDpre) (fun _ _ h => by subst h; omega),
    by dsimp only; rw [f2]; omega, f1,
    ⟨by dsimp only; rw [f2]; have := hDpre.2.2.2.1; omega, by dsimp only; rw [f2]; omega, by dsimp only; rw [f2]; exact f7⟩⟩

theorem initDesStore_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : EncFn S} {p : RProg} {lP lD FB HB Hm tD tB B : Nat} (hlP : lP = 1 + lD + 5) {Xt : Ty S}
    {InD : List Bool → Xt.denote → Prop} {bs : List Bool} {x : Xt.denote} {c₀ : RCfg}
    (hpc0 : c₀.pc = 0) (hhp : BlockAt p 0 [.const regHp HB]) (hHB_fit : Fits w HB)
    (hDes : DesOKT (spec := spec) w M enc p 1 lD HB tD Xt InD)
    (hst : BlockAt p (1 + lD) (stStoreCode FB)) (hFB : FB + 2 ≤ HB) (hx : InD bs x)
    (hDpre : DesPre w HB tD bs (exec (.const regHp HB) c₀)) (hHm : HB + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RCfg → RCfg),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  have h1 := block_mono (straight_spec (spec := spec) w M p [.const regHp HB] 0 hhp)
    (Pre' := fun c => c = c₀) (fun _ _ _ => ⟨hHB_fit, trivial⟩) (fun _ _ _ _ _ h => h) le_rfl
  have hDS := desStore_spec w M enc p 1 lD FB HB tD Xt bs x (hDes.1 bs x hx).choose_spec hst (fits_mono (by omega) hHB_fit)
  have hPref := det_seq (o := 0) (la := 1) h1 hDS (by rintro c - rfl - h'; rw [h']; exact hDpre)
  have hT := (initDesStore_blockTouched (o := 0) hhp hHB_fit (by rw [Nat.zero_add]; exact hDes)
    (by rw [Nat.zero_add]; exact hst) hFB hx).mono (Pre' := fun c => c = c₀) (B' := fun _ => B)
    (fun _ _ h => h ▸ hDpre) (fun _ _ _ => by omega)
  obtain ⟨_, hDSpost, -⟩ := det_post hDS (by simp only [exec, hpc0]) hDpre
  obtain ⟨f1, f2, f3, f4, -⟩ := desStore_facts w enc FB HB tD Xt x (exec (.const regHp HB) c₀) hDSpost (by omega)
  rw [show (exec (.const regHp HB) c₀).data.regs regHp = HB by simp only [exec, RAMData.set, Function.update_self]] at f3 f4
  rw [show 1 + (lD + 5) = lP by omega] at hPref hT
  exact ⟨1 + (tD + 5), fun c => execs (stStoreCode FB) ((hDes.1 bs x hx).choose (exec (.const regHp HB) c)),
    block_mono hPref (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hT, by dsimp only; rw [f2]; omega, f1, ⟨by dsimp only; rw [f2]; omega, by dsimp only; rw [f2]; omega⟩⟩

private theorem desGlue_prefix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
    {enc : EncFn S} {p : RProg} {lP lD lG FB HB Hm tD tB B : Nat} (hlP : lP = lD + lG) {Yt : Ty S}
    {InD : List Bool → Yt.denote → Prop} {bs : List Bool} {y : Yt.denote} {c₀ : RCfg}
    (hpc0 : c₀.pc = 0) (hDes : DesOKT (spec := spec) w M enc p 0 lD HB tD Yt InD)
    (glue : RIs) (hlenG : glue.length = lG) (hsimp : isSimpleAll glue = true)
    (hglue : BlockAt p lD glue) {PreG : RCfg → Prop} (hsafe : ∀ cD, PreG cD → SafeAll w glue cD)
    (htch : ∀ cD, PreG cD → InstrsTouchedBelow B glue cD) (hmid : ∀ cD, DesPost w enc HB tD Yt y c₀ cD → PreG cD)
    (hexec : ∀ cD, (execs glue cD).data.regs regFp = FB ∧ (execs glue cD).data.regs regHp = cD.data.regs regHp)
    (hy : InD bs y) (hDpre : DesPre w HB tD bs c₀) (hHm : c₀.data.regs regHp + tD + tB ≤ Hm) (hB : Hm ≤ B) :
    ∃ (tP' : Nat) (gP' : RCfg → RCfg),
      BlockSpec (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ _ => True) tP' (fun c => pure (some (gP' c))) ∧
      BlockTouched (spec := spec) w M p 0 lP (fun c => c = c₀) (fun _ => B) ∧
      (gP' c₀).data.regs regHp + tB ≤ B ∧ (gP' c₀).data.regs regFp = FB ∧
      (HB ≤ (gP' c₀).data.regs regHp ∧ (gP' c₀).data.regs regHp + tB ≤ Hm) := by
  subst hlP; have hHB_c0 := hDpre.2.2.2.1; obtain ⟨gD, hSD⟩ := hDes.1 bs y hy
  have hSD0 := block_mono hSD (Pre' := fun c => c = c₀) (fun _ _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl
  have hTD0 := (hDes.2 bs y hy).mono (Pre' := fun c => c = c₀) (B' := fun _ => B) (fun _ _ h => h ▸ hDpre) (fun _ _ h => by subst h; omega)
  have hg0 : BlockAt p (0 + lD) glue := by rw [Nat.zero_add]; exact hglue
  have hG := straight_spec (spec := spec) w M p glue (0 + lD) hg0; rw [hlenG] at hG
  have hSpec := det_seq (o := 0) hSD0 (block_mono hG (Pre' := PreG) (fun cD _ hg => hsafe cD hg) (fun _ _ _ _ _ h => h) le_rfl)
    (by rintro c - rfl - hd; exact hmid _ hd)
  have hT := (blockExitsTouched_seq_of_left hSD0 hTD0
    (hlenG ▸ simple_blockExitsTouched glue hg0 hsimp (fun cD _ hg => htch cD hg))
    (fun _ _ _ => le_rfl) (by rintro c _ _ rfl _ hd; exact ⟨hmid _ hd, le_rfl⟩)).toBlockTouched
  obtain ⟨_, _, hD1, hD2, _, _⟩ := det_post hSD0 hpc0 rfl; obtain ⟨e1, e2⟩ := hexec (gD c₀)
  exact ⟨tD + lG, fun c => execs glue (gD c), block_mono hSpec (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    hT, by dsimp only; rw [e2]; omega, e1, ⟨by dsimp only; rw [e2]; omega, by dsimp only; rw [e2]; omega⟩⟩

private theorem serKeepN_of_lt13 {r : Fin numRegs} (h : SerKeepN regLen r := by
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩) : SerKeepN regLen r := h

abbrev HaltPre {S : Sig} (w : Nat) (enc : EncFn S) (Hm tS : Nat) (St : Ty S)
    (Pser : St.denote → Prop) (Extra : RCfg → Prop) (c : RCfg) : Prop :=
  ∃ u, Pser u ∧ Repr w enc 0 (c.data.regs regHp) c.data.mem St u (c.data.regs regX) ∧
    0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c

abbrev HaltSpec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (M : RAMMacros) (p : RProg)
    (o lH B : Nat) (Pre : RCfg → Prop) : Prop :=
  ∃ (tSH' : Nat) (gH : RCfg → RCfg),
    BlockSpec (spec := spec) w M p o lH Pre
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tSH' (fun c => pure (some (gH c))) ∧
    BlockTouched (spec := spec) w M p o lH Pre (fun _ => B)

private theorem serPre_ser_haltT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RProg} {o lS tS' B : Nat} {V : Type}
    (PreV Pre2 : V → RCfg → Prop) {Post2 : V → RCfg → RCfg → Prop} (hpre : BlockAt p o serPreCode)
    (hspec : ∀ v, ∃ gS : RCfg → RCfg, BlockSpec (spec := spec) w M p (o + 2) lS (Pre2 v) (Post2 v) tS' (fun c => pure (some (gS c))))
    (htch : ∀ v, BlockTouched (spec := spec) w M p (o + 2) lS (Pre2 v) (fun _ => B))
    (hstep : ∀ v c, PreV v c → Pre2 v (execs serPreCode c))
    (hpost : ∀ v c c'', PreV v c → Post2 v (execs serPreCode c) c'' →
      c''.data.regs regOut + wordsFor w (c''.data.regs regLen) ≤ B) :
    HaltSpec (spec := spec) (w := w) M p o (2 + lS) B (fun c => ∃ v, PreV v c) := by
  have hS1 : ∀ P : RCfg → Prop, BlockSpec (spec := spec) w M p o 2 P
      (fun c c' => c' = execs serPreCode c) 2 (fun c => pure (some (execs serPreCode c))) := fun _ =>
    block_mono (straight_spec (spec := spec) w M p serPreCode o hpre) (fun c _ _ => serPreCode_safe w c) (fun _ _ _ _ _ h => h) le_rfl
  obtain ⟨gH, hgH⟩ := blockSpec_choose (spec := spec) (w := w) (M := M) (p := p) (V := V)
    (o := o) (len := 2 + lS) (t := 2 + tS') (Pre := PreV)
    (Post := fun _ _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B)
    (fun v => let ⟨_, hS⟩ := hspec v
      ⟨_, block_mono (det_seq (hS1 (PreV v)) hS (by rintro c - hc - -; exact hstep v c hc))
        (fun _ _ h => h) (by rintro c c'' - hc - ⟨-, -, hp2⟩; exact hpost v c c'' hc hp2) le_rfl⟩)
  have hT1 : BlockTouched (spec := spec) w M p o 2 (fun c => ∃ v, PreV v c) (fun _ => B) :=
    (simple_blockExitsTouched serPreCode hpre rfl (fun _ _ _ => ⟨trivial, trivial, trivial⟩)).toBlockTouched
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 2) lS (fun d => ∃ v, Pre2 v d) (fun _ => B) :=
    fun T' d c' hpc ⟨v, hv⟩ hm => let ⟨_, hS⟩ := hspec v
      blockExitsTouched_of_blockSpec hS
        (fun _ _ hpc₁ hpreB hc₂ => touchedBelow_of_blockSpec hS (htch v) hpc₁ hpreB hc₂) T' d c' hpc hv hm
  exact ⟨2 + tS', gH, block_mono hgH (fun _ _ h => h) (fun _ _ _ ⟨v, hv⟩ _ hp => hp v hv) le_rfl,
    (blockExitsTouched_seq_of_left (hS1 _) hT1 hT2 (fun _ _ _ => le_rfl)
      (by rintro c _ _ ⟨v, hv⟩ _ h'; rw [h']; exact ⟨⟨v, hstep v c hv⟩, le_rfl⟩)).toBlockTouched⟩

theorem natSerHaltT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w)
    (M : RAMMacros) (enc : EncFn S) (p : RProg) (o Hm tS B : Nat) (hB : Hm + tS ≤ B)
    {St : Ty S} (S0 : NSerI w enc regLen St []) (hS0 : NSerIT S0) (Pser : St.denote → Prop)
    (htS : ∀ u, Pser u → 5 + S0.time u + 5 ≤ tS) (hblk : BlockAt p o (natSerSuf S0 o)) :
    HaltSpec (spec := spec) (w := w) M p o (natSerSuf S0 o).length B
      (HaltPre w enc Hm tS St Pser (fun _ => True)) := by
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S0 hS0 M p (o + 2) 0 regX
    (blockAt_cons_right hblk (by simp only [serPreCode, List.length_cons, List.length_nil]))
  have hlenEq : (natSerSuf S0 o).length = 2 + (5 + S0.len + 5) := by rw [natSerSuf_length]; omega
  obtain ⟨tSH', gH, hsp, ht⟩ := serPre_ser_haltT (spec := spec) (w := w) (M := M) (p := p) (B := B)
    (V := { u : St.denote // Pser u }) (tS' := tS)
    (PreV := fun up c => Repr w enc 0 (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ True)
    (Pre2 := fun up d => SerFPre w enc 0 regX regC (5 + S0.time up.1 + 5) St up.1 d ∧ d.data.regs regC ≤ Hm)
    (Post2 := fun up => Compile.Codec.SerFPost regC regLen (SerKeepN regLen) (5 + S0.time up.1 + 5)
      (fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length) up.1)
    hblk.left
    (fun ⟨u, huP⟩ => let ⟨gS, hS⟩ := hFOKT.1 u; ⟨gS, block_mono hS (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (htS u huP)⟩)
    (fun ⟨u, huP⟩ => (hFOKT.2 u).mono (fun _ _ h => h.1) (fun _ _ ⟨_, hC⟩ => by dsimp only; have := htS u huP; omega))
    (fun ⟨u, huP⟩ c ⟨hr, _, hH, hF, _⟩ => by
      obtain ⟨_, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c; have := htS u huP
      exact ⟨⟨by rw [e3, e6, e7]; exact hr, by rw [e2, e3], by dsimp only; rw [e2]; exact fits_mono (by omega) hF⟩, by rw [e2]; exact hH⟩)
    (fun ⟨u, huP⟩ c c'' ⟨_, _, hH, _, _⟩ ⟨ws, ⟨hws, hlenR⟩, hwsL, _, _, _, _, hKeep⟩ => by
      obtain ⟨e1, -⟩ := serPreCode_exec c; have hwf := (packBits_length hw (S0.bits u)).symm
      dsimp only at hws hwsL; subst hws; have := htS u huP; rw [hKeep regOut serKeepN_of_lt13, e1, hlenR, hwf]; omega)
  exact ⟨tSH', gH, hlenEq ▸ block_mono hsp (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ _ _ h => h) le_rfl,
    hlenEq ▸ ht.mono (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ => le_rfl)⟩

theorem glue_suf_spec_touched {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RProg}
    {o lS lG lH tH B : Nat} (hlS : lS = lG + lH) (glueL : RIs) (hlG : glueL.length = lG)
    (hsimp : isSimpleAll glueL = true) (hgL : BlockAt p o glueL) {PreL PreH : RCfg → Prop}
    {gH : RCfg → RCfg}
    (hsafe : ∀ c, PreL c → SafeAll w glueL c ∧ InstrsTouchedBelow B glueL c ∧ PreH (execs glueL c))
    (hH_sp : BlockSpec (spec := spec) w M p (o + lG) lH PreH
      (fun _ c' => c'.data.regs regOut + wordsFor w (c'.data.regs regLen) ≤ B) tH (fun c => pure (some (gH c))))
    (hH_tch : BlockTouched (spec := spec) w M p (o + lG) lH PreH (fun _ => B)) :
    SufSpec (spec := spec) (w := w) M p o lS B regOut regLen PreL := by
  subst hlS; have hL0 := straight_spec (spec := spec) w M p glueL o hgL; rw [hlG] at hL0
  have hL : BlockSpec (spec := spec) w M p o lG PreL (fun c c' => c' = execs glueL c) lG (fun c => pure (some (execs glueL c))) :=
    block_mono hL0 (fun c _ hc => (hsafe c hc).1) (fun _ _ _ _ _ h => h) le_rfl
  have hTL : BlockTouched (spec := spec) w M p o lG PreL (fun _ => B) :=
    (hlG ▸ simple_blockExitsTouched glueL hgL hsimp (fun c _ hc => (hsafe c hc).2.1)).toBlockTouched
  have hSfx := det_seq hL hH_sp (by rintro c - hc - h'; rw [h']; exact (hsafe c hc).2.2)
  have hTH_ex := blockExitsTouched_of_det hH_sp
    (fun c hpc hc => hH_tch (c.time + tH) c (gH c) ⟨hpc, hc⟩ (by rw [hH_sp.run c ⟨hpc, hc⟩ _ le_rfl]; exact (mem_support_pure_iff _ _).2 rfl))
  exact ⟨lG + tH, fun c => gH (execs glueL c), block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl,
    (blockExitsTouched_seq_of_left hL hTL hTH_ex (fun _ _ _ => le_rfl)
      (by rintro c _ _ hc _ h'; rw [h']; exact ⟨(hsafe c hc).2.2, le_rfl⟩)).toBlockTouched,
    fun c₂ hpc₂ hc₂ => (det_post hSfx hpc₂ hc₂).2.2.2⟩

private def stripPreSum {S : Sig} {Rt Ct π σ : Ty S} :
    (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → (Ty.sum Rt Ct).denote
  | .inl (r, _) => .inl r | .inr (ch, _) => .inr ch

private theorem pairLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {enc : EncFn S}
    {p : RProg} {o lS lH dst Hm tS B : Nat} {Rt σ : Ty S} {Pser : Rt.denote → Prop}
    {Extra PreE : RCfg → Prop} (hlS : lS = 7 + lH) (hB : Hm + tS ≤ B)
    (hld : BlockAt p o (pairLoadCode dst)) (hExtra : ∀ c, PreE c → Extra (execs (pairLoadCode dst) c))
    (hH : HaltSpec (spec := spec) (w := w) M p (o + 7) lH B (HaltPre w enc Hm tS Rt Pser Extra)) :
    SufSpec (spec := spec) (w := w) M p o lS B regOut regLen
      (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧ PreE c ∧
        ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
          Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v (c.data.mem (c.data.regs regFp + dst)) ∧
          c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) :=
  let ⟨_, _, hH_sp, hH_tch⟩ := hH
  glue_suf_spec_touched hlS (pairLoadCode dst) rfl (pairLoadCode_isSimpleAll dst) hld
    (fun c ⟨hd1, hd2, hdB, hE, v, hvP, hr, hhp, hF⟩ =>
      let hpb := repr_prod_bounds hr; let ⟨e1, _, e3, _, e5⟩ := pairLoadCode_exec dst c
      ⟨pairLoadCode_safe w dst c hd1 (fits_mono (by omega) hF) (fits_mono (by omega) hF),
        pairLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
        ⟨v.1, hvP, by rw [e1, e3, e5]; exact hpb.2.2.2.1, Nat.zero_le _, by rw [e3]; exact hhp, hF, hExtra c hE⟩⟩)
    hH_sp hH_tch

private theorem finOrCdLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {enc : EncFn S}
    {p : RProg} {o lS lH dst Hm tS B : Nat} (isCd : Bool) {Ot : Ty S} {Pser : Ot.denote → Prop}
    (hlS : lS = (if isCd then 4 else 3) + lH) (hld : BlockAt p o (if isCd then cdLoadCode dst else finLoadCode dst))
    (hH : HaltSpec (spec := spec) (w := w) M p (o + (if isCd then 4 else 3)) lH B
      (HaltPre w enc Hm tS Ot Pser (fun _ => True))) :
    SufSpec (spec := spec) (w := w) M p o lS B regOut regLen
      (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧
        ∃ v : Ot.denote, Pser v ∧
          Repr w enc 0 (c.data.regs regHp) c.data.mem Ot v (c.data.mem (c.data.regs regFp + dst)) ∧
          c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) := by
  obtain ⟨_, _, hH_sp, hH_tch⟩ := hH
  cases isCd
  · exact glue_suf_spec_touched hlS (finLoadCode dst) rfl (finLoadCode_isSimpleAll dst) hld
      (fun c ⟨hd1, hd2, hdB, v, hvP, hr, hhp, hF⟩ => let ⟨e1, _, e3, _, e5⟩ := finLoadCode_exec dst c
        ⟨finLoadCode_safe w dst c hd1 (fits_mono (by omega) hF), finLoadCode_instrsTouchedBelow dst B c (by omega),
          ⟨v, hvP, by rw [e1, e3, e5]; exact hr, Nat.zero_le _, by rw [e3]; exact hhp, hF, trivial⟩⟩) hH_sp hH_tch
  · exact glue_suf_spec_touched hlS (cdLoadCode dst) rfl rfl hld
      (fun c ⟨hd1, hd2, hdB, v, hvP, hr, hhp, hF⟩ => let ⟨e1, _, e3, _, e5⟩ := cdLoadCode_exec dst c
        ⟨cdLoadCode_safe w dst c hd1 (fits_mono (by omega) hF), cdLoadCode_instrsTouchedBelow dst B c (by omega) (by omega),
          ⟨v, hvP, by rw [e1, e3, e5]; exact hr, Nat.zero_le _, by rw [e3]; exact hhp, hF, trivial⟩⟩) hH_sp hH_tch

private theorem preLoad_suf {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {enc : EncFn S}
    {p : RProg} {o lS lH dst Hm tS B : Nat} {Rt Ct π σ : Ty S} {Pser : (Ty.sum Rt Ct).denote → Prop}
    (hlS : lS = 15 + lH) (hB : Hm + tS ≤ B) (hld : BlockAt p o (preLoadCode dst))
    (hH : HaltSpec (spec := spec) (w := w) M p (o + 15) lH B (HaltPre w enc Hm tS (.sum Rt Ct) Pser (fun _ => True))) :
    SufSpec (spec := spec) (w := w) M p o lS B regOut regLen
      (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧ c.data.regs regFp + dst < B ∧ 0 < c.data.regs regHp ∧
        ∃ v : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote, Pser (stripPreSum v) ∧
          Repr w enc 0 (c.data.regs regHp) c.data.mem (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) v
            (c.data.mem (c.data.regs regFp + dst)) ∧ c.data.regs regHp + 2 ≤ Hm ∧ Fits w (Hm + tS)) := by
  obtain ⟨_, _, hH_sp, hH_tch⟩ := hH
  refine glue_suf_spec_touched hlS (preLoadCode dst) rfl rfl hld
    (fun c ⟨hd1, hd2, hdB, hpos, v, hvP, hr, hhp2, hF⟩ => ?_) hH_sp hH_tch
  obtain ⟨e1, _, e3, _, e5⟩ := preLoadCode_exec dst c
  obtain ⟨w0, w1, w2⟩ := upd2_apply c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + dst)))
    (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1))) (c.data.regs regHp)
  have hag : AgreeOn 0 (c.data.regs regHp) c.data.mem (execs (preLoadCode dst) c).data.mem := fun a _ ha => by rw [e5]; exact w2 a ha
  have hsum : c.data.mem (c.data.regs regFp + dst) + 2 ≤ c.data.regs regHp ∧
      c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 2 ≤ c.data.regs regHp ∧
      Repr w enc 0 ((execs (preLoadCode dst) c).data.regs regHp) (execs (preLoadCode dst) c).data.mem
        (.sum Rt Ct) (stripPreSum v) ((execs (preLoadCode dst) c).data.regs regX) := by
    rcases v with ⟨r, _⟩ | ⟨ch, _, _⟩ <;>
    · obtain ⟨_, _, hpH, htag, _, _, hqH, hR, _⟩ := hr
      exact ⟨hpH, hqH, by rw [e1, e3]; exact ⟨hpos, Nat.zero_le _, le_rfl, by rw [e5, w0]; exact htag,
        by rw [e5, w1]; exact Repr_transfer w enc hag (by omega) _ _ _ hR⟩⟩
  exact ⟨preLoadCode_safe w dst c hd1 (fits_mono (by omega) hF) (by omega) (by omega) (fits_mono (by omega) hF),
    preLoadCode_instrsTouchedBelow dst B c (by omega) (by omega) (by omega) (by omega),
    ⟨stripPreSum v, hvP, hsum.2.2, Nat.zero_le _, by rw [e3]; exact hhp2, hF, trivial⟩⟩

theorem pairNatSerSuf_suffix_spec_touched {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w)
    {M : RAMMacros} {enc : EncFn S} {p : RProg} {o lS dst Hm tS B : Nat} {Rt σ : Ty S}
    (S0 : NSerI w enc regLen Rt []) (hS0 : NSerIT S0) (hlS : lS = 7 + (natSerSuf S0 (o + 7)).length)
    (hB : Hm + tS ≤ B) (Pser : Rt.denote → Prop) (htS : ∀ r, Pser r → 5 + S0.time r + 5 ≤ tS)
    (hld : BlockAt p o (pairLoadCode dst)) (hser : BlockAt p (o + 7) (natSerSuf S0 (o + 7))) :
    SufSpec (spec := spec) (w := w) M p o lS B regOut regLen
      (fun c => Fits w dst ∧ c.data.regs regFp + dst ≤ Hm ∧
        ∃ v : (Ty.prod Rt σ).denote, Pser v.1 ∧
          Repr w enc 0 (c.data.regs regHp) c.data.mem (.prod Rt σ) v (c.data.mem (c.data.regs regFp + dst)) ∧
          c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS)) := by
  obtain ⟨tS', gS', h1, h2, h3⟩ := pairLoad_suf (σ := σ) (PreE := fun _ => True) hlS hB hld (fun _ _ => trivial)
    (natSerHaltT_spec (spec := spec) hw M enc p (o + 7) Hm tS B hB S0 hS0 Pser htS hser)
  exact ⟨tS', gS',
    block_mono h1 (fun _ _ ⟨a, b, v, hv, hr, hh, hf⟩ => ⟨a, b, by have := htS v.1 hv; omega, trivial, v, hv, hr, hh, hf⟩) (fun _ _ _ _ _ _ => trivial) le_rfl,
    h2.mono (fun _ _ ⟨a, b, v, hv, hr, hh, hf⟩ => ⟨a, b, by have := htS v.1 hv; omega, trivial, v, hv, hr, hh, hf⟩) (fun _ _ _ => le_rfl),
    fun c₂ hpc ⟨a, b, v, hv, hr, hh, hf⟩ => h3 c₂ hpc ⟨a, b, by have := htS v.1 hv; omega, trivial, v, hv, hr, hh, hf⟩⟩

@[expose] def SerNatOKPT {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (w : Nat) (M : RAMMacros) (enc : EncFn S)
    (p : RProg) (o len HB Hmax tS : Nat) (t : Ty S) (P : t.denote → Prop) (Extra : RCfg → Prop)
    (Out : List Bool → t.denote → Prop) : Prop :=
  ∃ tS' hw : Nat, tS' + hw ≤ tS ∧
    (∀ v : t.denote, P v → ∃ g : RCfg → RCfg,
      BlockSpec (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra)
        (fun c c' => SerNatPost w hw Out v c c' ∧ c'.data.regs regOut = c.data.regs regOut) tS' (fun c => pure (some (g c)))) ∧
    ∀ v : t.denote, P v →
      BlockTouched (spec := spec) w M p o len (SerNatPre w enc HB Hmax tS t v Extra) (fun c => c.data.regs regHp + tS)

theorem SerNatOKPT.toSerNatOKP {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {enc : EncFn S}
    {p : RProg} {o len HB Hmax tS : Nat} {t : Ty S} {P : t.denote → Prop} {Extra : RCfg → Prop}
    {Out : List Bool → t.denote → Prop}
    (h : SerNatOKPT (spec := spec) w M enc p o len HB Hmax tS t P Extra Out) :
    SerNatOKP (spec := spec) w M enc p o len HB Hmax tS t P Extra Out :=
  let ⟨tS', hw, hsum, h1, _⟩ := h
  ⟨tS', hw, hsum, fun v hv => let ⟨g, hg⟩ := h1 v hv
    ⟨g, block_mono hg (fun _ _ hp => hp) (fun _ _ _ _ _ hp => hp.1) le_rfl⟩⟩

theorem serNatOKPT_of_nwSerCode {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w) {M : RAMMacros}
    {enc : EncFn S} {t : Ty S} (S0 : NSerI w enc regLen t []) (hS0 : NSerIT S0) {p : RProg}
    {o HB Hmax tS : Nat} {P : t.denote → Prop} {Extra : RCfg → Prop}
    (htS : ∀ v, P v → 2 * (5 + S0.time v + 5) ≤ tS) (hc : BlockAt p o (nwSerCode S0 regX o)) :
    SerNatOKPT (spec := spec) w M enc p o (5 + S0.len + 5) HB Hmax tS t P Extra (fun bs v => bs = S0.bits v) := by
  have hFOKT := nwSer_serFOKT (spec := spec) hw regLen_ge13 S0 hS0 M p o HB regX hc
  refine ⟨tS / 2, tS / 2, by omega, fun v hvP => ?_, fun v hvP => ?_⟩
  · obtain ⟨g, hg⟩ := hFOKT.1 v; have hvB : 5 + S0.time v + 5 ≤ tS / 2 := by have := htS v hvP; omega
    refine ⟨g, hg.mono (fun c ⟨hpc, hR, _, hC, _, _, hFit, _⟩ => ⟨hpc, hR, by omega, fits_mono (by dsimp only; omega) hFit⟩) ?_ hvB⟩
    rintro c c' ⟨_, _, hOut, hC, _, _, hFit, _⟩ ⟨hpc', ws, ⟨hws, hlen⟩, hwlen, hmem, _, hHp, _, hK⟩
    have hKOut := hK regOut serKeepN_of_lt13; subst hws; dsimp only at hwlen; rw [packBits_length hw] at hwlen
    exact ⟨hpc', ⟨by simp only [haltOut]; rw [hmem, hKOut, hOut, hC, hlen]; exact unpackWords_writeWords_packBits hw _ _ _,
      by rw [hKOut, hOut, hlen]; exact fits_mono (by omega) hFit, by rw [hlen]; omega,
      hHp, hK regFp serKeepN_of_lt13, hK regSt serKeepN_of_lt13, fun a ha => by rw [hmem, hC, writeWords_below _ _ _ ha]⟩, hKOut⟩
  · have := htS v hvP
    exact (hFOKT.2 v).mono (fun _ _ ⟨hR, _, hC, _, _, hFit, _⟩ => ⟨hR, by omega, fits_mono (by dsimp only; omega) hFit⟩)
      (fun _ _ ⟨_, _, hC, _⟩ => by dsimp only; rw [hC]; omega)

theorem serNatOKPT_of_flatSer {ℓ : Nat} {Pt : Type} [BitCodec Pt] {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} (hw : 0 < w)
    {M : RAMMacros} (t : Ty (atomicSig ℓ Pt)) (hf : Native.SessQuerySer.tyFlat t = true)
    {p : RProg} {o HB Hmax tS : Nat} {P : t.denote → Prop} {Extra : RCfg → Prop}
    (htS : ∀ v, P v → 2 * (5 + (48 * ((t.bitCodec (tyFlat_noTbl t hf)).encode v).length + flatTimeConst t []) + 5) ≤ tS)
    (hc : BlockAt p o (nwSerCode (Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []) regX o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o
      (5 + (Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf []).len + 5)
      HB Hmax tS t P Extra (fun bs v => bs = (t.bitCodec (tyFlat_noTbl t hf)).encode v) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  simpa only [flatSer_bits] using serNatOKPT_of_nwSerCode (spec := spec) (M := M) (Extra := Extra) hw
    (Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [])
    (sessFlatSer_t regLen_ge13 t hf []) (P := P) (tS := tS) (HB := HB) (Hmax := Hmax)
    (fun v hv => by have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regLen_ge13 t hf [] v; rw [flatSer_bits] at ht; have := htS v hv; omega) hc

private theorem serNatHaltT_spec {S : Sig} {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {enc : EncFn S}
    {p : RProg} {o lS Hm tS B : Nat} (hB : Hm + tS ≤ B) {St : Ty S} {Pser : St.denote → Prop}
    {Extra : RCfg → Prop} {Out : List Bool → St.denote → Prop}
    (hExtra : ∀ c, Extra c → Extra (execs serPreCode c)) (hpre : BlockAt p o serPreCode)
    (hser : SerNatOKPT (spec := spec) w M enc p (o + 2) lS 0 Hm tS St Pser Extra Out) :
    HaltSpec (spec := spec) (w := w) M p o (2 + lS) B (HaltPre w enc Hm tS St Pser Extra) := by
  obtain ⟨tS', hw', hsum, hser_sp, hser_tch⟩ := hser
  obtain ⟨tSH', gH, hsp, ht⟩ := serPre_ser_haltT (spec := spec) (w := w) (M := M) (p := p) (B := B)
    (V := { u : St.denote // Pser u }) (tS' := tS')
    (PreV := fun up c => Repr w enc 0 (c.data.regs regHp) c.data.mem St up.1 (c.data.regs regX) ∧
      0 ≤ c.data.regs regHp ∧ c.data.regs regHp ≤ Hm ∧ Fits w (Hm + tS) ∧ Extra c)
    (Pre2 := fun up d => SerNatPre w enc 0 Hm tS St up.1 Extra d)
    (Post2 := fun up c c' => SerNatPost w hw' Out up.1 c c' ∧ c'.data.regs regOut = c.data.regs regOut) hpre
    (fun ⟨u, huP⟩ => hser_sp u huP)
    (fun ⟨u, huP⟩ => (hser_tch u huP).mono (fun _ _ h => h) (fun _ _ h => by have := h.2.2.2.2.1; omega))
    (fun ⟨_, _⟩ c ⟨hr, hb, hH, hF, hEx⟩ => let ⟨e1, e2, e3, _, _, e6, e7⟩ := serPreCode_exec c
      ⟨by rw [e3, e6, e7]; exact hr, by rw [e1, e3], by rw [e2, e3], by rw [e3]; exact hb, by rw [e3]; exact hH, hF, hExtra c hEx⟩)
    (fun ⟨_, _⟩ c _ ⟨_, _, hH, _, _⟩ ⟨⟨_, _, hWords, _⟩, hOutEq⟩ => by rw [hOutEq, (serPreCode_exec c).1]; omega)
  exact ⟨tSH', gH, block_mono hsp (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ _ _ h => h) le_rfl,
    ht.mono (fun _ _ ⟨u, hu, hp⟩ => ⟨⟨u, hu⟩, hp⟩) (fun _ _ _ => le_rfl)⟩
end Glue2Stage

/-! ## 4. Native `DesSlope` (`ndesPhase_desOKT`) & `CodecBundle`-Bridged `NSerIT` Instances -/

section DesSlopeAndLaySer
theorem DesFOKNT.toDesOKT {S : Sig} {w : Nat} {enc : EncFn S} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros}
    {p : RProg} {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop} (hpro : BlockAt p o desPrologueN)
    (h : DesFOKNT (spec := spec) w M enc p (o + 4) len HB regC rZ regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → 4 + tD bs.length ≤ T) :
    DesOKT (spec := spec) w M enc p o (4 + len) HB T t In := by
  refine ⟨DesFOKN.toDesOK hpro h.1 hst hT, fun bs v hin => ?_⟩
  have hTb := hT bs v hin
  have hS1 := block_mono (straight_spec (spec := spec) w M p desPrologueN o hpro) (Pre' := DesPre w HB T bs)
    (fun _ _ hc => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ _ by omega) hc.2.2.2.2
      exact ⟨h1, fits_mono (Nat.zero_le 1) h1, trivial, fits_mono (Nat.zero_le 1) h1, trivial⟩)
    (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 4 (DesPre w HB T bs) (fun c => c.data.regs regHp + T) := by
    have ht := (simple_blockExitsTouched (spec := spec) (w := w) (M := M) desPrologueN hpro rfl
      (Pre := DesPre w HB T bs) (B := fun c => c.data.regs regHp + T)
      (fun _ _ hc => by
        simp only [desPrologueN, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
          Function.update, regC, regT, rZ, ↓reduceDIte, and_true, true_and]
        have := hc.2.2.1; have := hc.2.2.2.1; omega)).toBlockTouched
    exact (show desPrologueN.length = 4 from rfl) ▸ ht
  obtain ⟨g2, hg2⟩ := h.1 [] bs v hin
  have hT2 := blockExitsTouched_of_det hg2
    (fun d hpc hd => (h.2 [] bs v hin) (d.time + tD bs.length) d (g2 d) ⟨hpc, hd⟩
      (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; exact (mem_support_pure_iff _ _).2 rfl))
  refine (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) ?_).toBlockTouched
  rintro c _ _ ⟨hm, _, h0, hHB, hF⟩ _ h'; rw [h']
  obtain ⟨hC, hTr, hZ0, hHp, -, hmem⟩ := Native.DesSlope.desPrologueN_exec c
  exact ⟨⟨hZ0, by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => by
      simp only [List.nil_append] at hk ⊢; rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hk, Option.getD_some],
    by simp only [List.nil_append]; rw [hC, hHp]; omega, h0, by rw [hHp]; exact hHB,
    by rw [hHp]; exact fits_mono (by omega) hF⟩, by rw [hHp]; omega⟩

theorem ndesPhase_desOKT {S : Sig} {w : Nat} {enc : EncFn S} {t : Ty S} (L : Lay t) (hL : LayW w L)
    (hn : NoListLay L = true) (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RProg) (o HB T : Nat)
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧ ndesSlopeTD L w bs.length ≤ T)
    (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    DesOKT (spec := spec) w M enc p o (natDesLen enc hw L hL) HB T t In := by
  obtain ⟨hpro, hbody⟩ := blockAt_app hc (rfl : desPrologueN.length = 4)
  have hFOKNT := ndes_desFOKNT (spec := spec) L hL hw M p (o + 4) HB regC rZ regT regX
    (· = regSt) (ndesInnerTD L w) In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs v hv => let ⟨hEq, hl, hvf, _⟩ := hIn bs v hv
      ⟨hEq, hl, hvf, by have := ndes_slope_cost (enc := enc) hw L hL hn v; subst hEq; unfold ndesInnerTD; nlinarith⟩) hbody
  simpa only [natDesLen, show 4 + (8 + (ndes w enc hw L hL).len + 1) = 13 + (ndes w enc hw L hL).len by omega] using
    DesFOKNT.toDesOKT (T := T) hpro hFOKNT rfl (fun bs v hv => by rw [ndesInnerTD_add_four]; exact (hIn bs v hv).2.2.2)

theorem nserConst_t {S : Sig} {w : Nat} {enc : EncFn S} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (t : Ty S) (bs π : List Bool) : NSerIT (nserConst (w := w) (enc := enc) h13 t bs π) :=
  fun M p o _ _ _ _ acc hc => let ⟨_, h1⟩ := wrConstSeq_detBT (w := w) (M := M) (p := p) lenR h13 bs acc o hc
    (h1.mono (fun _ hc' => hc'.wrPre) (fun _ _ _ hq => hq) (fun _ _ _ => le_rfl) le_rfl).toBlockTouched

theorem nserBranch_t {S : Sig} {w : Nat} {enc : EncFn S} {lenR : Fin numRegs} {t u : Ty S}
    {π : List Bool} (h13 : 13 ≤ lenR.val) {A : NSerI w enc lenR t (π ++ [true])}
    {B : NSerI w enc lenR u (π ++ [true])} (hA : NSerIT A) (hB : NSerIT B) :
    NSerIT (nserBranch h13 A B) := by
  intro ι spec _ _ M p o hb H R v acc hc
  obtain ⟨hnav, hrest⟩ := blockAt_app (show BlockAt p o (nserBranchCode π A B o) from hc) rfl
  obtain ⟨hL, hite⟩ := blockAt_app (show BlockAt p (o + (navCode π).length)
    (([.load rT rX] : RIs) ++ iteC (.eq rT rZ) (o + (navCode π).length + 1) B.code A.code) from hrest) rfl
  rw [Nat.add_assoc] at hite; obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hite
  set mBits : Nat := (nserBranchBits A B v).length
  have hLoad := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.load rT rX] _
    (Pre := fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rX = navFrom c.data.mem R π)
    (B := fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) hL (fun _ _ => ⟨trivial, trivial⟩)
    (fun c ⟨hc', hX⟩ => by
      have hxH : navFrom c.data.mem R π + 2 ≤ H := by cases v <;> exact hc'.repr.2.2.1
      have := hc'.hpLeC; simp only [InstrsTouchedBelow, InstrTouchedBelow, hX, and_true]; omega)) (rfl : _ = 1)
  have hFinish : ∀ {tB : Nat} {gI : RCfg → RCfg},
      DetBT (spec := spec) w M p _ (B.len + 2 + A.len)
        (fun c => NSerPre w enc lenR hb H R (.sum t u) v π acc mBits c ∧ c.data.regs rT = c.data.mem (navFrom c.data.mem R π))
        gI (fun _ _ => True) tB (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) →
      BlockTouched (spec := spec) w M p o (nserBranch h13 A B).len (NSerPre w enc lenR hb H R (.sum t u) v π acc mBits)
        (fun c => c.data.regs rC + wordsFor w (acc.length + mBits)) := fun hI =>
    blockTouched_after_navSer h13 hnav (by
      have hreg : ∀ (c : RCfg) i, i ≠ rT → (execs [.load rT rX] c).data.regs i = c.data.regs i :=
        fun c i hi => by simp only [execs, exec, RAMData.set, Function.update_of_ne hi]
      have hseq := detBT_seq hLoad hI (fun c _ ⟨hc', hX⟩ _ =>
        ⟨⟨⟨hc'.wrPre.wpos, by rw [hreg c _ (by decide)]; exact hc'.wrPre.one,
          by rw [hreg c _ (by decide)]; exact hc'.wrPre.zero, by rw [hreg c _ (by decide)]; exact hc'.wrPre.wr,
          by rw [hreg c _ (by decide)]; exact hc'.wrPre.words, by rw [hreg c _ (lenR_ne h13 (i := rT) (by decide))]; exact hc'.wrPre.len,
          by rw [hreg c _ (by decide)]; exact hc'.wrPre.fit⟩,
          by rw [hreg c _ (by decide)]; exact hc'.root, by rw [hreg c _ (by decide)]; exact hc'.hpLeC,
          hc'.navIn, hc'.repr⟩, by simp only [execs, exec, RAMData.set, Function.update_self, hX]⟩)
        (fun _ _ _ => le_rfl) (fun c _ _ _ => by rw [hreg c _ (by decide)])
      exact hseq.toBlockExitsTouched)
  have liftArm : ∀ {aT : Ty S} (C : NSerI w enc lenR aT (π ++ [true])) (x : aT.denote) (oC : Nat),
      NSerIT C → BlockAt p oC (C.code oC) →
      (∀ c, NSerPre w enc lenR hb H R (.sum t u) v π acc (C.bits x).length c →
        NSerPre w enc lenR hb H R aT x (π ++ [true]) acc (C.bits x).length c) →
      ∃ g, DetBT (spec := spec) w M p oC (C.code oC).length
        (NSerPre w enc lenR hb H R (.sum t u) v π acc (C.bits x).length) g (fun _ _ => True)
        (C.time x) (fun c => c.data.regs rC + wordsFor w (acc.length + (C.bits x).length)) :=
    fun C x oC hC hbk hsub => let ⟨_, h2⟩ := hC.detBT (spec := spec) M p oC hb H R x acc hbk
      ⟨_, DetBT.len_eq (h2.mono hsub (fun _ _ _ _ => trivial) (fun _ _ _ => le_rfl) le_rfl) (C.code_length _).symm⟩
  cases v with
  | inl a =>
      obtain ⟨_, h2⟩ := liftArm A a _ hA hT fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
        ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp only [↓reduceIte]; omega), by rw [navFrom_append]; exact hr⟩
      exact hFinish (DetBT.len_eq (detBT_ite_true (.eq rT rZ) hbr hj h2
        (fun _ _ ⟨hc', hT0⟩ => by simp only [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero, decide_true])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp only [A.code_length, B.code_length]))
  | inr b =>
      obtain ⟨_, h2⟩ := liftArm B b _ hB hE fun _ hc' => let ⟨_, _, hxH, _, hr⟩ := hc'.repr
        ⟨hc'.wrPre, hc'.root, hc'.hpLeC, navIn_append _ _ _ _ true hc'.navIn (by simp only [↓reduceIte]; omega), by rw [navFrom_append]; exact hr⟩
      exact hFinish (DetBT.len_eq (detBT_ite_false (.eq rT rZ) hbr hj h2
        (fun _ _ ⟨hc', hT0⟩ => by simp only [condHolds, hT0, hc'.repr.2.2.2.1, hc'.wrPre.zero, decide_eq_false_iff_not, Nat.one_ne_zero, not_false_eq_true])
        (fun _ _ ⟨hc', _⟩ => hc'.goto_pc _) (fun _ _ _ => le_rfl)) (by simp only [A.code_length, B.code_length]))

private theorem nserIT_of_bundle {w : Nat} {t : Ty pqAtomicSig} {s : WireSchema pqAtomicSig t}
    {π : List Bool} (S0 : NSerI w pqEnc regLen t π) (B : 0 < w → CodecBundle pqBaseCodec w s)
    (hNL : s.noList = true) (hV : ∀ v, s.Valid pqBaseCodec.enc v)
    (hcode : ∀ o, S0.code o = compileSerCode regLen s π o)
    (hlen : S0.len = s.serLen π) (hbits : ∀ v, S0.bits v = s.encode pqBaseCodec.enc v) :
    NSerIT S0 := by
  intro ι spec _ _ M p o hb H R v acc hc
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · intro _ _ _ ⟨_, h⟩ _; exact (Nat.lt_irrefl 0 h.wrPre.wpos).elim
  · have hc' : BlockAt p o (compileSerCode regLen s π o) := by rw [← hcode o]; exact hc
    have ht := bundle_toTouchedNativeNSerIT (B hw) regLen_ge13 hNL hV π (spec := spec) M p o hb H R v acc hc'
    rw [hlen, hbits v]; exact ht

private theorem pbPqSchema_valid (k : ℕ+) (v : (PB k).denote) :
    (pbPqSchema k).Valid pqBaseCodec.enc v := by
  have h := pbPq_layOK k v; simp only [Native.PqPhaseLaySer.pbPqLay, Native.PqLay.pbLay, LayOK] at h; exact h

private theorem idxFlatArm_t (w idx : Nat) (t : Ty pqAtomicSig) (ht : DslBitCodecProofs.tyFlat t)
    (π : List Bool) : NSerIT (idxFlatArm w idx t ht (π := π)) :=
  nserPrefixed_t regLen_ge13 (BitCodec.encode idx) (pqFlatSer_t regLen_ge13 t ht π)

theorem unitSer_t (w : Nat) (π : List Bool := []) : NSerIT (unitSer w π) :=
  nserIT_of_bundle (unitSer w π) unitBundle rfl (fun _ => trivial) (fun _ => rfl) rfl (fun _ => rfl)

theorem boolSer_t (w : Nat) (π : List Bool := []) : NSerIT (boolSer w π) :=
  nserIT_of_bundle (boolSer w π) boolBundle rfl (fun _ => trivial) (fun _ => rfl) rfl (fun _ => rfl)

theorem pbSer_t (w : Nat) (k : ℕ+) (π : List Bool := []) : NSerIT (pbSer w k π) :=
  nserIT_of_bundle (pbSer w k π) (fun hw => pbPqBundle hw k) rfl (pbPqSchema_valid k)
    (fun _ => rfl) rfl (fun _ => rfl)

theorem pbPairSer_t (w : Nat) (a b : ℕ+) (π : List Bool := []) : NSerIT (pbPairSer w a b π) :=
  nserIT_of_bundle (pbPairSer w a b π) (fun hw => pbPairBundle hw a b) rfl
    (fun v => ⟨pbPqSchema_valid a v.1, pbPqSchema_valid b v.2⟩)
    (fun _ => by simp only [pbPairSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbPairSchema, pbPqSchema, compileSerCode, WireSchema.serLen])
    (by simp only [pbPairSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbPairSchema, pbPqSchema, WireSchema.serLen])
    (fun _ => by simp only [pbPairSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbPairSchema, pbPqSchema, WireSchema.encode, pqBaseCodec, CodecSchema.Schema.BaseCodec.ofSigCodec])

theorem pbTripleSer_t (w : Nat) (a b c : ℕ+) (π : List Bool := []) : NSerIT (pbTripleSer w a b c π) :=
  nserIT_of_bundle (pbTripleSer w a b c π) (fun hw => pbTripleBundle hw a b c) rfl
    (fun v => ⟨pbPqSchema_valid a v.1, pbPqSchema_valid b v.2.1, pbPqSchema_valid c v.2.2⟩)
    (fun _ => by simp only [pbTripleSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbTripleSchema, pbPairSchema, pbPqSchema, compileSerCode, WireSchema.serLen])
    (by simp only [pbTripleSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbTripleSchema, pbPairSchema, pbPqSchema, WireSchema.serLen])
    (fun _ => by simp only [pbTripleSer, Native.PqQuerySer.flatSer, nserProd, nserBase, pbTripleSchema, pbPairSchema, pbPqSchema, WireSchema.encode, pqBaseCodec, CodecSchema.Schema.BaseCodec.ofSigCodec])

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
  [BitCodec (WDom I)] [BitCodec (WPair I)]

theorem blockAt_phase5 {p a b body ld ser tail : RProg} (la lb lB lL : Nat)
    (h0 : BlockAt p 0 (a ++ (b ++ (body ++ (ld ++ (ser ++ tail))))))
    (ha : a.length = la) (hb : b.length = lb) (hB : body.length = lB) (hl : ld.length = lL) :
    BlockAt p 0 a ∧ BlockAt p la b ∧ BlockAt p (la + lb + lB) ld ∧ BlockAt p (la + lb + lB + lL) ser :=
  let h1 := blockAt_cons_right h0 (o' := la) (by omega)
  let h2 := blockAt_cons_right h1 (o' := la + lb) (by omega)
  let h3 := blockAt_cons_right h2 (o' := la + lb + lB) (by omega)
  let h4 := blockAt_cons_right h3 (o' := la + lb + lB + lL) (by omega)
  ⟨h0.left, h1.left, h3.left, h4.left⟩

theorem blockAt_phase6 {p c0 a b body ld ser tail : RProg} (lc la lb lB lL : Nat)
    (h0 : BlockAt p 0 (c0 ++ (a ++ (b ++ (body ++ (ld ++ (ser ++ tail)))))))
    (hc : c0.length = lc) (ha : a.length = la) (hb : b.length = lb) (hB : body.length = lB) (hl : ld.length = lL) :
    BlockAt p 0 c0 ∧ BlockAt p lc a ∧ BlockAt p (lc + la) b ∧
    BlockAt p (lc + la + lb + lB) ld ∧ BlockAt p (lc + la + lb + lB + lL) ser :=
  let h1 := blockAt_cons_right h0 (o' := lc) (by omega)
  let h2 := blockAt_cons_right h1 (o' := lc + la) (by omega)
  let h3 := blockAt_cons_right h2 (o' := lc + la + lb) (by omega)
  let h4 := blockAt_cons_right h3 (o' := lc + la + lb + lB) (by omega)
  let h5 := blockAt_cons_right h4 (o' := lc + la + lb + lB + lL) (by omega)
  ⟨h0.left, h1.left, h2.left, h4.left, h5.left⟩

theorem ndesPhase_desOKT_at {w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : EncFn S)
    (Pprog : RProg) (o HB tD : Nat) {Qt : Ty S} (L : Lay Qt) (hL : LayW w L)
    (hn : NoListLay L = true) (bs : List Bool) (q : Qt.denote) (hIn : LayIn w HB tD enc L bs q)
    (hblk : BlockAt Pprog o (ndesPhaseCode w enc hw L hL o)) :
    DesOKT (spec := wireSpec I) w M enc Pprog o (natDesLen enc hw L hL) HB tD Qt (fun bs' q' => bs' = bs ∧ q' = q) :=
  ndesPhase_desOKT (spec := wireSpec I) L hL hn hw M Pprog o HB tD _
    (fun _ _ ⟨hb, hq⟩ => ⟨hb ▸ hq ▸ hIn.2.1, hq ▸ hIn.2.2.1, hq ▸ hIn.2.2.2.1, hb ▸ hIn.2.2.2.2⟩) hblk

private theorem desPre_of_load {w HB Hm tD tS : Nat} {snap : RSnap} {bs : List Bool}
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hHp : HB ≤ snap.data.regs regHp) (hin : InOK w HB bs)
    (hΔ : snap.data.regs regHp + tD ≤ Hm) : DesPre w HB tD bs (loadCfg w snap bs) :=
  ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, hHp,
    fits_mono (by show snap.data.regs regHp + tD ≤ Hm + tS; omega) hWH⟩

theorem initDesStore_prefix_load {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Pprog : RProg}
    {lP lD FB HB Hm tD tB tS : Nat} {Xt : Ty S} {InD : List Bool → Xt.denote → Prop}
    {bs : List Bool} {x : Xt.denote} (hpl : lP = 1 + lD + 5) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hin : InOK w HB bs)
    (hx : InD bs x) (hΔ : HB + tD + tB ≤ Hm) (hhp : BlockAt Pprog 0 [.const regHp HB])
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 1 lD HB tD Xt InD)
    (hst : BlockAt Pprog (1 + lD) (stStoreCode FB)) :
    ∀ c₀, ramLoad w (RAMSnapshot.empty numRegs) bs = some c₀ →
      PrefSpec (I := I) (w := w) M Pprog lP tB B FB (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) c₀ := by
  intro c₀ hload; have hHBf : Fits w HB := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB (RAMSnapshot.empty numRegs) bs hin hHBf, Option.some.injEq] at hload; subst hload
  exact initDesStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hhp hHBf hDes hst hFB hx
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0,
      by simp only [exec, RAMData.set, Function.update_self, le_refl],
      by simp only [exec, RAMData.set, Function.update_self]; exact fits_mono (by omega) hWH⟩ hΔ (by omega)

theorem desStore_prefix_load {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Pprog : RProg}
    {lP lD FB HB Hm tD tB tS : Nat} {Qt : Ty S} {InD : List Bool → Qt.denote → Prop}
    {snap : RSnap} {bs : List Bool} {q : Qt.denote} (hpl : lP = lD + 5) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hq : InD bs q) (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Qt InD)
    (hst : BlockAt Pprog lD (stStoreCode FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M Pprog lP tB B FB
        (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm ∧
          Repr w enc HB (c₁.data.regs regHp) c₁.data.mem Qt q (c₁.data.mem (FB + 1))) c₀ := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desStore_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes hst
    (fits_mono (by omega) hFm) hFB hq (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

theorem desStore_prefix_load_sub2 {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Pprog : RProg}
    {lP lD FB HB Hm tD tB tS : Nat} {Qt : Ty S} {InD : List Bool → Qt.denote → Prop}
    {snap : RSnap} {bs : List Bool} {q : Qt.denote} (hpl : lP = lD + 5) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hFB : FB + 2 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hin : InOK w HB bs) (hq : InD bs q) (hΔ : snap.data.regs regHp + tD + tB + 2 ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Qt InD)
    (hst : BlockAt Pprog lD (stStoreCode FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M Pprog lP tB B FB (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB + 2 ≤ Hm) c₀ := by
  intro c₀ hload
  obtain ⟨tP', gP', hsp, htch, _, hfp, hHB', hHm1, _⟩ :=
    desStore_prefix_load (I := I) (B := B) (Hm := Hm - 2) (tD := tD) (tB := tB) (tS := tS + 2)
      hpl (by omega) (fits_mono (by omega) hWH) hHB0 hFB hHp hin hq (by omega) hDes hst c₀ hload
  exact ⟨tP', gP', hsp, htch, by omega, hfp, hHB', by omega⟩

theorem desResGlue_prefix_load {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Pprog : RProg}
    {lP lD FB HB Hm tD tB tS : Nat} {Yt : Ty S} {InD : List Bool → Yt.denote → Prop}
    {snap : RSnap} {bs : List Bool} {y : Yt.denote} (hpl : lP = lD + 11) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hFB : FB + 3 ≤ HB) (hHp : HB ≤ snap.data.regs regHp)
    (hSt_lt : snap.data.regs regSt + 1 < Hm) (hin : InOK w HB bs) (hy : InD bs y)
    (hΔ : snap.data.regs regHp + tD + tB ≤ Hm) (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD Yt InD)
    (hres : BlockAt Pprog lD (resGlue FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M Pprog lP tB B FB (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) c₀ := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desGlue_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes (resGlue FB) rfl rfl hres
    (PreG := fun cD => cD.data.regs regSt = (loadCfg w snap bs).data.regs regSt)
    (fun cD hst => resGlue_safe w FB cD (fits_mono (by omega) hFm) (hst ▸ fits_mono (by show snap.data.regs regSt + 1 ≤ Hm; omega) hFm))
    (fun cD hst => resGlue_instrsTouchedBelow FB B cD (by rw [hst]; show snap.data.regs regSt + 1 < B; omega) (by omega))
    (fun _ ⟨_, _, _, _, hst⟩ => hst) (fun cD => let ⟨e1, e2, _⟩ := resGlue_exec FB cD; ⟨e1, e2⟩) hy
    (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

theorem desFinGlue_prefix_load {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Pprog : RProg}
    {lP lD FB HB Hm tD tB tS : Nat} {Bt Yt : Ty S} {InD : List Bool → (Ty.prod Bt Yt).denote → Prop}
    {snap : RSnap} {bs : List Bool} {byv : (Ty.prod Bt Yt).denote} (hpl : lP = lD + 11)
    (hB : Hm + tS ≤ B) (hWH : Fits w (Hm + tS)) (hHB0 : 0 < HB) (hFB : FB + 3 ≤ HB)
    (hHp : HB ≤ snap.data.regs regHp) (hin : InOK w HB bs) (hby : InD bs byv)
    (hΔ : snap.data.regs regHp + tD + tB ≤ Hm)
    (hDes : DesOKT (spec := wireSpec I) w M enc Pprog 0 lD HB tD (.prod Bt Yt) InD)
    (hfin : BlockAt Pprog lD (finGlue FB)) :
    ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M Pprog lP tB B FB (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB ≤ Hm) c₀ := by
  intro c₀ hload; have hFm : Fits w Hm := fits_mono (by omega) hWH
  rw [ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm), Option.some.injEq] at hload; subst hload
  exact desGlue_prefix_spec_touched (tB := tB) (Hm := Hm) (B := B) hpl rfl hDes (finGlue FB) rfl rfl hfin
    (PreG := fun cD => cD.data.regs regX + 2 ≤ Hm)
    (fun cD _ => finGlue_safe w FB cD (fits_mono (by omega) hFm) (fits_mono (by omega) hFm))
    (fun cD _ => finGlue_instrsTouchedBelow FB B cD (by omega) (by omega))
    (fun _ ⟨hr, _, hD2, _, _⟩ => by change _ ≤ snap.data.regs regHp + tD at hD2; have := (repr_prod_bounds hr).2.2.1; omega)
    (fun cD => let ⟨e1, e2, _, _⟩ := finGlue_exec FB cD; ⟨e1, e2⟩) hby
    (desPre_of_load hWH hHB0 hHp hin (by omega)) hΔ (by omega)

theorem phase_pair_touched (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I} {pc : PhaseCode} {body : RProg}
    {FB HB dst room Hm lB tB tS lH : Nat} (hlB : body.length = lB) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hHB_Hm : HB ≤ Hm) (hdstB : FB + dst < B)
    (hdstEq : pc.dst = dst) (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (hsl : pc.suf.length = 7 + lH)
    {Γ : List (Ty S)} {σ Rt : Ty S} {cm : Comp O I Γ (.prod Rt σ)} {ρ : Env Γ} {snap : RSnap}
    {bs : List Bool} {β : Type} {m : (Ty.prod Rt σ).denote → β} {Rel : List Bool × RSnap → β → Prop}
    {G : (Ty.prod Rt σ).denote → Prop}
    (hDS : DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs (.prod Rt σ) ρ m Rel G)
    (hG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), G v) {Pser : Rt.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), Pser v.1) {Extra PreE PostP₀ : RCfg → Prop}
    (hPostHm : ∀ c₁, PostP₀ c₁ → c₁.data.regs regHp + tB ≤ Hm) {time : Env Γ → Nat}
    (hPreE : ∀ hb c₁ v c₂, c₁.data.regs regFp = FB → PostP₀ c₁ →
      FrameDiscipline w enc (.prod Rt σ) hb pc.dst pc.room (time ρ) c₁ v c₂ → PreE c₂)
    (hExtra : ∀ c, PreE c → Extra (execs (pairLoadCode dst) c))
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hPref : ∀ c₀, ramLoad w snap bs = some c₀ → PrefSpec (I := I) (w := w) M (phaseProg pc body) pc.pre.length tB B FB PostP₀ c₀)
    (hld : BlockAt (phaseProg pc body) (pc.pre.length + lB) (pairLoadCode dst))
    (hH : HaltSpec (spec := wireSpec I) (w := w) M (phaseProg pc body) (pc.pre.length + lB + 7) lH B (HaltPre w enc Hm tS Rt Pser Extra))
    (htime : time ρ ≤ tB) (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH; obtain ⟨_, _, hFB⟩ := hL
  have hSuf := pairLoad_suf (σ := σ) hsl hB hld hExtra hH; rw [← hptr, ← hlen] at hSuf
  intro out c_end hm
  exact desSerOKV_touched_where P (B := B) hlB hDS hG htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega)) hPref hSuf
    (fun hb c₁ v c₂ hfp _ hP0 _ _ hd hv => by
      have hHm1 := hPostHm c₁ hP0; have hE := hPreE hb c₁ v c₂ hfp hP0 hd
      obtain ⟨d1, _, d3, d4, _⟩ := hd; rw [hdstEq] at d4
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB, hE,
        v, hPG v hv, by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel hm

theorem phase_finOrCd_touched (isCd : Bool) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I} {pc : PhaseCode} {body : RProg}
    {FB HB dst room Hm lB tB tS lH : Nat} (hlB : body.length = lB) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hHB_Hm : HB ≤ Hm) (hdstB : FB + dst < B)
    (hdstEq : pc.dst = dst) (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (hsl : pc.suf.length = (if isCd then 4 else 3) + lH) {Γ : List (Ty S)} {Ot : Ty S}
    {cm : Comp O I Γ Ot} {ρ : Env Γ} {snap : RSnap} {bs : List Bool} {β : Type} {m : Ot.denote → β}
    {Rel : List Bool × RSnap → β → Prop} {G : Ot.denote → Prop}
    (hDS : DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs Ot ρ m Rel G)
    (hG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), G v) {Pser : Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), Pser v) {PostP₀ : RCfg → Prop}
    (hPostHm : ∀ c₁, PostP₀ c₁ → c₁.data.regs regHp + tB ≤ Hm)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hPref : ∀ c₀, ramLoad w snap bs = some c₀ → PrefSpec (I := I) (w := w) M (phaseProg pc body) pc.pre.length tB B FB PostP₀ c₀)
    (hld : BlockAt (phaseProg pc body) (pc.pre.length + lB) (if isCd then cdLoadCode dst else finLoadCode dst))
    (hH : HaltSpec (spec := wireSpec I) (w := w) M (phaseProg pc body) (pc.pre.length + lB + (if isCd then 4 else 3)) lH B (HaltPre w enc Hm tS Ot Pser (fun _ => True)))
    {time : Env Γ → Nat} (htime : time ρ ≤ tB) (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH; obtain ⟨_, _, hFB⟩ := hL
  have hSuf := finOrCdLoad_suf isCd hsl hld hH; rw [← hptr, ← hlen] at hSuf
  intro out c_end hm
  exact desSerOKV_touched_where P (B := B) hlB hDS hG htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega)) hPref hSuf
    (fun hb c₁ v _ hfp _ hP0 _ _ ⟨d1, _, d3, d4, _⟩ hv => by
      have hHm1 := hPostHm c₁ hP0; rw [hdstEq] at d4
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; exact hdstB,
        v, hPG v hv, by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel hm

theorem phase_pre_touched (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I} {pc : PhaseCode} {body : RProg}
    {FB HB dst room Hm lB tB tS lH : Nat} (hlB : body.length = lB) (hB : Hm + tS ≤ B)
    (hWH : Fits w (Hm + tS)) (hL : LayoutOK FB HB dst room) (hHB_Hm : HB ≤ Hm)
    (hdstEq : pc.dst = dst) (hptr : pc.ptr = regOut) (hlen : pc.len = regLen) (hsl : pc.suf.length = 15 + lH)
    {Γ : List (Ty S)} {σ π Rt Ct : Ty S} {cm : Comp O I Γ (.sum (.prod Rt σ) (.prod Ct (.prod π σ)))}
    {ρ : Env Γ} {snap : RSnap} {bs : List Bool} {β : Type}
    {m : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → β} {Rel : List Bool × RSnap → β → Prop}
    {G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop}
    (hDS : DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) ρ m Rel G)
    (hG : ∀ v ∈ gsupp I Ans (wireEval cm ρ), G v) {Pser : (Ty.sum Rt Ct).denote → Prop}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm ρ) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm ρ) → Pser (.inr c))
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hin : InOK w HB bs)
    (hPref : ∀ c₀, ramLoad w snap bs = some c₀ →
      PrefSpec (I := I) (w := w) M (phaseProg pc body) pc.pre.length tB B FB
        (fun c₁ => HB ≤ c₁.data.regs regHp ∧ c₁.data.regs regHp + tB + 2 ≤ Hm) c₀)
    (hld : BlockAt (phaseProg pc body) (pc.pre.length + lB) (preLoadCode dst))
    (hH : HaltSpec (spec := wireSpec I) (w := w) M (phaseProg pc body) (pc.pre.length + lB + 15) lH B (HaltPre w enc Hm tS (.sum Rt Ct) Pser (fun _ => True)))
    {time : Env Γ → Nat} (htime : time ρ ≤ tB) (hfits : compFitsW w enc Ans cm ρ)
    (hok : CompOKGHT P w M enc Ans (phaseProg pc body) pc.pre.length lB cm pc.offs pc.dst pc.room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M (phaseProg pc body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  have hFm : Fits w Hm := fits_mono (by omega) hWH; obtain ⟨_, hHB0, hFB⟩ := hL
  have hSuf := preLoad_suf (π := π) (σ := σ) hsl hB hld hH; rw [← hptr, ← hlen] at hSuf
  intro out c_end hm
  exact desSerOKV_touched_where P (B := B) hlB hDS hG htime hfits hok
    (fun c₀ hload => ramLoad_touched_lt hload hsnap_tch (by have := hin.2; omega)) hPref hSuf
    (fun hb _ v _ hfp _ ⟨hHB1, hHm1⟩ _ _ ⟨d1, d2, d3, d4, _⟩ hv => by
      rw [hdstEq] at d4
      exact ⟨fits_mono (by omega) hFm, by rw [d1, hfp]; omega, by rw [d1, hfp]; omega, by omega, v,
        by cases v with | inl rs => exact hPGL rs.1 rs.2 hv | inr cps => exact hPGR cps.1 cps.2.1 cps.2.2 hv,
        by rw [d1]; exact Repr_lower_all (Nat.zero_le hb) _ _ _ d4, by omega, hWH⟩) fuel hm

private theorem pcn5_blks (cc : CodecCode S) (lB : Nat) {pc : PhaseCode} {body gS ld : RProg}
    {Qt St : Ty S} (lg ll : Nat) (hpre : pc.pre = cc.des Qt 0 ++ gS)
    (hsuf : pc.suf = ld ++ (serPreCode ++ cc.ser St (cc.desLen Qt + lg + lB + ll + 2)))
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (hg : gS.length = lg) (hB : body.length = lB) (hl : ld.length = ll) :
    BlockAt (phaseProg pc body) (cc.desLen Qt) gS ∧
    BlockAt (phaseProg pc body) (cc.desLen Qt + lg + lB) ld ∧
    BlockAt (phaseProg pc body) (cc.desLen Qt + lg + lB + ll) serPreCode ∧
    pc.pre.length = cc.desLen Qt + lg ∧ pc.suf.length = ll + (2 + cc.serLen St) := by
  obtain ⟨_, b1, b3, b4⟩ := blockAt_phase5 (cc.desLen Qt) lg lB ll
    (show BlockAt (phaseProg pc body) 0 (cc.des Qt 0 ++ (gS ++ (body ++
      (ld ++ ((serPreCode ++ cc.ser St (cc.desLen Qt + lg + lB + ll + 2)) ++ [.halt regOut regLen]))))) by
      simp only [phaseProg, hpre, hsuf, hptr, hlen, List.append_assoc]; exact blockAt_whole _)
    (cc.des_length Qt 0) hg hB hl
  exact ⟨b1, b3, b4.left, by simp only [hpre, List.length_append, cc.des_length, hg],
    by simp only [hsuf, List.length_append, hl, serPreCode, cc.ser_length, List.length_cons, List.length_nil]⟩

section PCNTouched
variable (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {B w : Nat} {M : RAMMacros} {enc : EncFn S} {Ans : AnsPred I}
  (cc : CodecCode S) (FB HB dst room Hm xMax lB tB : Nat) (hB : Hm + cc.tS ≤ B)
include hB

theorem initPCN_touched_where {σ Xt At : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ)) {x : Xt.denote} {bs : List Bool} {β : Type}
    {m : (Ty.prod At σ).denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOK I w M enc (initPCN cc FB HB dst room xMax lB Xt At)
      (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) lB tB (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil) m Rel)
    (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room) (hΔ : HB + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Xt.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) 1 (cc.desLen Xt) HB cc.tD Xt InD)
    {Pser : At.denote → Prop} {Out : List Bool → At.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
      (1 + cc.desLen Xt + 5 + lB + 7 + 2) (cc.serLen At) 0 Hm cc.tS At Pser (fun _ => True) Out)
    {time : Env [Xt] → Nat} (htime : time (.cons x .nil) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons x .nil))
    (hok : CompOKGHT P w M enc Ans (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body)
      (initPCN cc FB HB dst room xMax lB Xt At).pre.length lB cm [1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (initPCN cc FB HB dst room xMax lB Xt At) body) fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := initPCN cc FB HB dst room xMax lB Xt At with hpcDef
  obtain ⟨b0, _, b2, b3, b4⟩ := blockAt_phase6 1 (cc.desLen Xt) 5 lB 7
    (show BlockAt (phaseProg pc body) 0 ([.const regHp HB] ++ (cc.des Xt 1 ++ (stStoreCode FB ++
      (body ++ (pairLoadCode dst ++ ((serPreCode ++ cc.ser At (1 + cc.desLen Xt + 5 + lB + 7 + 2)) ++ [.halt regOut regLen])))))) by
      rw [hpcDef]; simp only [phaseProg, initPCN, List.append_assoc]; exact blockAt_whole _)
    rfl (cc.des_length Xt 1) rfl hlB rfl
  have hpl : pc.pre.length = 1 + cc.desLen Xt + 5 := by
    simp only [hpcDef, initPCN, List.length_append, cc.des_length, stStoreCode, List.length_cons, List.length_nil]; omega
  obtain ⟨c0, tP, tS_d, hw_d, gP, gS, hb, PreS, h1', h2', h3', h4', h5', h6', h7'⟩ := hDS
  intro out c_end hm
  exact phase_pair_touched P hlB hB hWH hL (by omega) hdstB rfl rfl rfl
    (by simp only [hpcDef, initPCN, List.length_append, cc.ser_length, pairLoadCode, serPreCode, List.length_cons, List.length_nil])
    ⟨c0, tP, tS_d, hw_d, gP, gS, hb, PreS, h1', h2', h3', h4', h5', h6', fun tm htm v c' hpc hd _ => h7' tm htm v c' hpc hd⟩
    (fun _ _ => trivial) hPG (PreE := fun _ => True) (fun _ h => h.2) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (emptySnap_touched_lt _ B) hin
    (initDesStore_prefix_load (I := I) hpl hB hWH hL.2.1 (by have := hL.1; have := hL.2.2; omega) hin hx hΔ b0 hDes b2)
    (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4.left hser) htime hfits hok fuel hm

theorem handlePCN_touched_where {σ Qt Rt : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {s : σ.denote} {q : Qt.denote} {snap : RSnap}
    {bs : List Bool} {β : Type} {m : (Ty.prod Rt σ).denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (handlePCN cc FB dst room xMax lB Qt Rt)
      (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) lB tB snap bs cm (.cons s (.cons q .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Qt.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    {Pser : Rt.denote → Prop} {Extra : RCfg → Prop} {Out : List Bool → Rt.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) → HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (cc.desLen Qt + 5 + lB + 7 + 2) (cc.serLen Rt) 0 Hm cc.tS Rt Pser Extra Out)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body)
      (handlePCN cc FB dst room xMax lB Qt Rt).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (handlePCN cc FB dst room xMax lB Qt Rt) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := handlePCN cc FB dst room xMax lB Qt Rt)
    (Qt := Qt) (St := Rt) 5 7 rfl rfl rfl rfl rfl hlB rfl
  obtain ⟨hL1, hHB0, hFB⟩ := hL; intro out c_end hm
  exact phase_pair_touched P hlB hB hWH ⟨hL1, hHB0, hFB⟩ (by omega) hdstB rfl rfl rfl hsl
    hDS (fun _ hv => hv) hPG (fun _ h => h.2.1)
    (PreE := fun c => Repr w enc HB (c.data.regs regHp) c.data.mem Qt q (c.data.mem (FB + 1)) ∧ HB ≤ c.data.regs regHp)
    (fun _ c₁ _ c₂ hfp ⟨hHB1, _, hq1⟩ ⟨_, d2, _, _, d5⟩ =>
      ⟨by rw [d5 (FB + 1) (by omega) (Or.inl (by rw [hfp]; dsimp only [handlePCN]; omega))]
          exact Repr_transfer w enc (fun a _ ha2 => d5 a ha2 (Or.inr (by rw [hfp]; dsimp only [handlePCN]; omega))) d2 Qt q _ hq1,
        by omega⟩)
    (fun c h => hExtra_load c h.1 h.2) hsnap_tch hin
    (desStore_prefix_load (I := I) hpl hB hWH hHB0 (by omega) hHp_snap hin hq hΔ hDes b1)
    (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB hExtra_pre b4l hser) htime hfits hok fuel hm

private theorem finOrCdPCN_core (isCd : Bool) {σ Bt Ot : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} {snap : RSnap} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RSnap → β → Prop}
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
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body)
      (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (if isCd then cdPCN cc FB dst room xMax lB Bt Ot else finishPCN cc FB dst room xMax lB Bt Ot) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  cases isCd
  · simp only [Bool.false_eq_true, ↓reduceIte] at hDS hDes hser hok ⊢
    obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := finishPCN cc FB dst room xMax lB Bt Ot)
      (Qt := Bt) (St := Ot) 5 3 rfl rfl rfl rfl rfl hlB rfl
    intro out c_end hm
    exact phase_finOrCd_touched false P hlB hB hWH hL (by omega) hdstB rfl rfl rfl hsl hDS
      (fun _ hv => hv) hPG (fun _ h => h.2.1) hsnap_tch hin
      (desStore_prefix_load (I := I) hpl hB hWH hL.2.1 (by have := hL.1; have := hL.2.2; omega) hHp_snap hin hb_in hΔ hDes b1)
      (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4l hser) htime hfits hok fuel hm
  · simp only [↓reduceIte] at hDS hDes hser hok ⊢
    obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := cdPCN cc FB dst room xMax lB Bt Ot)
      (Qt := Bt) (St := Ot) 5 4 rfl rfl rfl rfl rfl hlB rfl
    intro out c_end hm
    exact phase_finOrCd_touched true P hlB hB hWH hL (by omega) hdstB rfl rfl rfl hsl hDS
      (fun _ hv => hv) hPG (fun _ h => h.2.1) hsnap_tch hin
      (desStore_prefix_load (I := I) hpl hB hWH hL.2.1 (by have := hL.1; have := hL.2.2; omega) hHp_snap hin hb_in hΔ hDes b1)
      (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4l hser) htime hfits hok fuel hm

theorem finishPCN_touched_where {σ Bt Ot : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} {snap : RSnap} {bs : List Bool}
    {β : Type} {m : Ot.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (finishPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) lB tB snap bs cm (.cons s (.cons b .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Bt.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    {Pser : Ot.denote → Prop} {Out : List Bool → Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) 0 Hm cc.tS Ot Pser (fun _ => True) Out)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (finishPCN cc FB dst room xMax lB Bt Ot).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B :=
  finOrCdPCN_core P cc FB HB dst room Hm xMax lB tB hB false body hlB cm hDS hsnap_tch hWH hL
    hHp_snap hΔ hin hb_in hDes hPG hser htime hfits hok fuel hdstB

theorem cdPCN_touched_where {σ Bt Ct : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) {s : σ.denote} {b : Bt.denote} {snap : RSnap} {bs : List Bool}
    {β : Type} {m : Ct.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (cdPCN cc FB dst room xMax lB Bt Ct)
      (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) lB tB snap bs cm (.cons s (.cons b .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Bt.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    {Pser : Ct.denote → Prop} {Out : List Bool → Ct.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body)
      (cc.desLen Bt + 5 + lB + 4 + 2) (cc.serLen Ct) 0 Hm cc.tS Ct Pser (fun _ => True) Out)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body)
      (cdPCN cc FB dst room xMax lB Bt Ct).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (cdPCN cc FB dst room xMax lB Bt Ct) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B :=
  finOrCdPCN_core P cc FB HB dst room Hm xMax lB tB hB true body hlB cm hDS hsnap_tch hWH hL
    hHp_snap hΔ hin hb_in hDes hPG hser htime hfits hok fuel hdstB

theorem resPCN_touched_where {σ π Yt Rt : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ)) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    {snap : RSnap} {bs : List Bool} {β : Type} {m : (Ty.prod Rt σ).denote → β}
    {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (resPCN cc FB dst room xMax lB Yt Rt)
      (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) lB tB snap bs cm (.cons s (.cons pv (.cons y .nil))) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hdst : 2 < dst) (hHp_snap : HB ≤ snap.data.regs regHp) (hSt_lt : snap.data.regs regSt + 1 < Hm)
    (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs) {InD : List Bool → Yt.denote → Prop} (hy : InD bs y)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) 0 (cc.desLen Yt) HB cc.tD Yt InD)
    {Pser : Rt.denote → Prop} {Out : List Bool → Rt.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body)
      (cc.desLen Yt + 11 + lB + 7 + 2) (cc.serLen Rt) 0 Hm cc.tS Rt Pser (fun _ => True) Out)
    {time : Env [σ, π, Yt] → Nat} (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body)
      (resPCN cc FB dst room xMax lB Yt Rt).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (resPCN cc FB dst room xMax lB Yt Rt) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := resPCN cc FB dst room xMax lB Yt Rt)
    (Qt := Yt) (St := Rt) 11 7 rfl rfl rfl rfl rfl hlB rfl
  intro out c_end hm
  exact phase_pair_touched P hlB hB hWH hL (by omega) hdstB rfl rfl rfl hsl
    hDS (fun _ hv => hv) hPG (PreE := fun _ => True) (fun _ h => h.2) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) hsnap_tch hin
    (desResGlue_prefix_load (I := I) hpl hB hWH hL.2.1 (by have := hL.2.2; omega) hHp_snap hSt_lt hin hy hΔ hDes b1)
    (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4l hser) htime hfits hok fuel hm

theorem fin2PCN_touched_where {σ Bt Yt Ot : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) {s : σ.denote} {b : Bt.denote} {y : Yt.denote} {snap : RSnap}
    {bs : List Bool} {β : Type} {m : Ot.denote → β} {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (fin2PCN cc FB dst room xMax lB Bt Yt Ot)
      (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) lB tB snap bs cm (.cons s (.cons b (.cons y .nil))) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hdst : 2 < dst) (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → (Ty.prod Bt Yt).denote → Prop} (hby : InD bs (b, y))
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) 0
      (cc.desLen (.prod Bt Yt)) HB cc.tD (.prod Bt Yt) InD)
    {Pser : Ot.denote → Prop} {Out : List Bool → Ot.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body)
      (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) (cc.serLen Ot) 0 Hm cc.tS Ot Pser (fun _ => True) Out)
    {time : Env [σ, Bt, Yt] → Nat} (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body)
      (fin2PCN cc FB dst room xMax lB Bt Yt Ot).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) (hdstB : FB + dst < B := by omega) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (fin2PCN cc FB dst room xMax lB Bt Yt Ot) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := fin2PCN cc FB dst room xMax lB Bt Yt Ot)
    (Qt := .prod Bt Yt) (St := Ot) 11 3 rfl rfl rfl rfl rfl hlB rfl
  intro out c_end hm
  exact phase_finOrCd_touched false P hlB hB hWH hL (by omega) hdstB rfl rfl rfl hsl
    hDS (fun _ hv => hv) hPG (fun _ h => h.2) hsnap_tch hin
    (desFinGlue_prefix_load (I := I) hpl hB hWH hL.2.1 (by have := hL.2.2; omega) hHp_snap hin hby hΔ hDes b1)
    (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4l hser) htime hfits hok fuel hm

theorem prePCN_touched_where {σ π Qt Rt Ct : Ty S} (body : RProg) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ)))) {s : σ.denote} {q : Qt.denote}
    {snap : RSnap} {bs : List Bool} {β : Type} {m : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → β}
    {Rel : List Bool × RSnap → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (prePCN cc FB dst room xMax lB Qt Rt Ct)
      (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) lB tB snap bs cm (.cons s (.cons q .nil)) m Rel)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hWH : Fits w (Hm + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hHp_snap : HB ≤ snap.data.regs regHp) (hΔ : snap.data.regs regHp + cc.tD + tB + 2 ≤ Hm) (hin : InOK w HB bs)
    {InD : List Bool → Qt.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) 0 (cc.desLen Qt) HB cc.tD Qt InD)
    {Pser : (Ty.sum Rt Ct).denote → Prop} {Out : List Bool → (Ty.sum Rt Ct).denote → Prop}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inr c))
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body)
      (cc.desLen Qt + 5 + lB + 15 + 2) (cc.serLen (.sum Rt Ct)) 0 Hm cc.tS (.sum Rt Ct) Pser (fun _ => True) Out)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body)
      (prePCN cc FB dst room xMax lB Qt Rt Ct).pre.length lB cm [0, 1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RCfg},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (prePCN cc FB dst room xMax lB Qt Rt Ct) body) fuel snap bs) → ∀ a ∈ c_end.touched, a < B := by
  obtain ⟨b1, b3, b4l, hpl, hsl⟩ := pcn5_blks cc lB (pc := prePCN cc FB dst room xMax lB Qt Rt Ct)
    (Qt := Qt) (St := .sum Rt Ct) 5 15 rfl rfl rfl rfl rfl hlB rfl
  intro out c_end hm
  exact phase_pre_touched P hlB hB hWH hL (by omega) rfl rfl rfl hsl
    hDS (fun _ hv => hv) hPGL hPGR hsnap_tch hin
    (desStore_prefix_load_sub2 (I := I) hpl hB hWH hL.2.1 (by have := hL.1; have := hL.2.2; omega) hHp_snap hin hq hΔ hDes b1)
    (hpl ▸ b3) (hpl ▸ serNatHaltT_spec (B := B) hB (fun _ _ => trivial) b4l hser) htime hfits hok fuel hm
end PCNTouched
end PhaseEngines

end Computational.Proofs.WordRAM.Compile.Touched.NativePhase
