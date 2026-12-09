/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase  -- proof-setup: allow-public-import

/-! # Touched-address sidecar: kind-weighted `NatInvAt` phase wrappers (`Touched/NatInvAt`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.NatInvAt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot ramRunPhase)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW wireSpec AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regLen LayoutOK InOK stStoreCode pairLoadCode finLoadCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (cdLoadCode resGlue finGlue preLoadCode splitCode store3Code)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI nserSum)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD ndesPhaseCode)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (regLen_ge13 preSumSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natSerSuf natDesLen natInitPC natHandlePC
  natFinishPC natCdPC natResPC natFin2PC natPrePC natDesSerOK_resVR_core)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt NatInvAt
  natDesSerOK_initVR_at natDesSerOK_handleVR_at natDesSerOK_finishVR_at natDesSerOK_cdVR_at
  natDesSerOK_fin2VR_at natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT nserSum_t)
open Computational.Proofs.WordRAM.Compile.Touched.Phase (emptySnap_touched_lt)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (natSerHaltT_spec blockAt_phase5
  blockAt_phase6 ndesPhase_desOKT_at initDesStore_prefix_load desStore_prefix_load
  desStore_prefix_load_sub2 desResGlue_prefix_load desFinGlue_prefix_load
  phase_pair_touched phase_finOrCd_touched phase_pre_touched)

section PqPhaseTouchedAt

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
  (Ans : AnsPred I) (FB HB dst room : Nat)

theorem natInitPC_touched_where_at (hp_init Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ)) {x : Xt.denote} (Pser : At.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK FB HB dst room) (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS) (bs : List Bool) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD) {time : Env [Xt] → Nat} (htime : time (.cons x .nil) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons x .nil))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
      (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst).pre.length lB cm [1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body)
        fuel (RAMSnapshot.empty numRegs) bs) → ∀ a ∈ c_end.touched, a < B := by
  set pc := natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst with hpcDef
  set lD := natDesLen enc hw LX hLX with hlD
  obtain ⟨b0, b1, b2, b3, b4⟩ := blockAt_phase6 1 lD 5 lB 7
    (show BlockAt (phaseProg pc body) 0 ([.const regHp HB] ++ (ndesPhaseCode w enc hw LX hLX 1 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SA (1 + lD + 5 + lB + 7) ++ [.halt regOut regLen])))))) by
      rw [hpcDef]; simp only [phaseProg, natInitPC, hlD, List.append_assoc]; exact blockAt_whole _)
    rfl (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = 1 + lD + 5 := by simp [hpcDef, natInitPC, hlD, stStoreCode]; omega
  intro out c_end hm
  exact phase_pair_touched P hlB hB hW.2 hL (by omega) (by unfold ndesSlopeTD at htD; have := hL.2.2; omega) rfl rfl rfl
    (by simp [hpcDef, natInitPC, pairLoadCode]; omega)
    (natDesSerOK_initVR_at (I := I) hw M enc FB HB dst room hp_init Hm xMax lB tB tD tS LX hLX hnX SA
      body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm (x := x) (fun _ hb => by rw [hb, ← hxEnc]; exact htD)
      htS (fun _ _ => trivial) bs hin hxEnc hxOK hxFit)
    (fun _ hv => hv) hPG (PreE := fun _ => True) (fun _ h => h.2) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (emptySnap_touched_lt _ B) hin
    (initDesStore_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.1; have := hL.2.2; omega) hin ⟨rfl, rfl⟩ (by omega) b0
      (ndesPhase_desOKT_at (I := I) hw M enc _ 1 HB tD LX hLX hnX bs x ⟨hin, hxEnc, hxOK, hxFit, htD⟩ b1) b2)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SA hSA Pser htS b4) htime hfits hok fuel hm

theorem natHandlePC_touched_where_at (hp_cur hp_next Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {s : σ.denote} {q : Qt.denote} (Pser : Rt.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs) (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q)
    (hqFit : ValFitsW w enc Qt q) (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body)
      (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).pre.length lB cm [0, 1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst with hpcDef
  set lD := natDesLen enc hw LQ hLQ with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 5 lB 7
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SR (lD + 5 + lB + 7) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natHandlePC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natHandlePC, hlD, stStoreCode]
  intro out c_end hm
  exact phase_pair_touched P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega)
    (by unfold ndesSlopeTD at htD; have := hL.2.2; have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natHandlePC, pairLoadCode]; omega)
    (natDesSerOK_handleVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
      LQ hLQ hnQ SR body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm htS (fun _ _ => trivial)
      snap s hinv bs hin hqEnc hqOK hqFit htD)
    (fun _ hv => hv) hPG (PreE := fun _ => True) (fun _ h => h.2.1) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) hsnap_tch hin
    (desStore_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.1; have := hL.2.2; omega) hinv.1 hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LQ hLQ hnQ bs q ⟨hin, hqEnc, hqOK, hqFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SR hSR Pser htS b4) htime hfits hok fuel hm

theorem natFinishPC_touched_where_at (hp_cur Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs) (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b)
    (hbFit : ValFitsW w enc Bt b) (htD : ndesSlopeTD LB w bs.length ≤ tD)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body)
      (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst).pre.length lB cm [0, 1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natFinishPC hw FB room xMax lB tD tS LB hLB SO dst with hpcDef
  set lD := natDesLen enc hw LB hLB with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 5 lB 3
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LB hLB 0 ++
      (stStoreCode FB ++ (body ++ (finLoadCode dst ++ (natSerSuf SO (lD + 5 + lB + 3) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natFinishPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [finLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natFinishPC, hlD, stStoreCode]
  intro out c_end hm
  exact phase_finOrCd_touched false P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega)
    (by unfold ndesSlopeTD at htD; have := hL.2.2; have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natFinishPC, finLoadCode]; omega)
    (natDesSerOK_finishVR_at (I := I) hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LB hLB hnB SO
      body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ htS (fun _ _ => trivial) snap s hinv bs hin hbEnc hbOK hbFit htD)
    (fun _ hv => hv) hPG (fun _ h => h.2.1) hsnap_tch hin
    (desStore_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.1; have := hL.2.2; omega) hinv.1 hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LB hLB hnB bs b ⟨hin, hbEnc, hbOK, hbFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SO hSO Pser htS b4) htime hfits hok fuel hm

theorem natCdPC_touched_where_at (hp_cur hp_next Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (hSC : NSerIT SC) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) {s : σ.denote} {b : Bt.denote} (Pser : Ct.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs) (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b)
    (hbFit : ValFitsW w enc Bt b) (htD : ndesSlopeTD LB w bs.length ≤ tD)
    {time : Env [σ, Bt] → Nat} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body)
      (natCdPC hw FB room xMax lB tD tS LB hLB SC dst).pre.length lB cm [0, 1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natCdPC hw FB room xMax lB tD tS LB hLB SC dst with hpcDef
  set lD := natDesLen enc hw LB hLB with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 5 lB 4
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LB hLB 0 ++
      (stStoreCode FB ++ (body ++ (cdLoadCode dst ++ (natSerSuf SC (lD + 5 + lB + 4) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natCdPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [cdLoadCode, finLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natCdPC, hlD, stStoreCode]
  intro out c_end hm
  exact phase_finOrCd_touched true P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega)
    (by unfold ndesSlopeTD at htD; have := hL.2.2; have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natCdPC, cdLoadCode, finLoadCode]; omega)
    (natDesSerOK_cdVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LB hLB hnB SC
      body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm htS (fun _ _ => trivial) snap s hinv bs hin hbEnc hbOK hbFit htD)
    (fun _ hv => hv) hPG (fun _ h => h.2.1) hsnap_tch hin
    (desStore_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.1; have := hL.2.2; omega) hinv.1 hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LB hLB hnB bs b ⟨hin, hbEnc, hbOK, hbFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SC hSC Pser htS b4) htime hfits hok fuel hm

theorem natResPC_touched_where_at (hp_cur hp_next Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ)) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (Pser : Rt.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s))
    (bs : List Bool) (hin : InOK w HB bs) (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y)
    (hyFit : ValFitsW w enc Yt y) (htD : ndesSlopeTD LY w bs.length ≤ tD)
    {time : Env [σ, π, Yt] → Nat} (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body)
      (natResPC hw FB room xMax lB tD tS LY hLY SR dst).pre.length lB cm [0, 1, 2] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natResPC hw FB room xMax lB tD tS LY hLY SR dst with hpcDef
  set lD := natDesLen enc hw LY hLY with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 11 lB 7
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LY hLY 0 ++
      (resGlue FB ++ (body ++ (pairLoadCode dst ++ (natSerSuf SR (lD + 11 + lB + 7) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natResPC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [resGlue, splitCode, store3Code]) hlB (by simp [pairLoadCode])
  have hpl : pc.pre.length = lD + 11 := by simp [hpcDef, natResPC, hlD, resGlue, splitCode, store3Code]
  intro out c_end hm
  exact phase_pair_touched P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega)
    (by unfold ndesSlopeTD at htD; have := hL.2.2; have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natResPC, pairLoadCode]; omega)
    (natDesSerOK_resVR_core (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LY
      hLY hnY SR body hlB (fun _ _ => True) Pser _ hPG hW.2 hL hdst hΔ hHm htS (fun _ _ => trivial)
      snap pv s hinv bs ⟨hin, hyEnc, hyOK, hyFit, htD⟩)
    (fun _ hv => hv) hPG (PreE := fun _ => True) (fun _ h => h.2) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => trivial) hsnap_tch hin
    (desResGlue_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.2.2; omega) hinv.1
      (by have := (repr_prod_bounds hinv.2.2.2).2.2.1; have := hinv.2.1; omega) hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LY hLY hnY bs y ⟨hin, hyEnc, hyOK, hyFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SR hSR Pser htS b4) htime hfits hok fuel hm

theorem natFin2PC_touched_where_at (hp_cur Hm xMax lB tB tD tS : Nat) (hB : Hm + tS ≤ B)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) {s : σ.denote} {b : Bt.denote} {y : Yt.denote} (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y)) (htD : ndesSlopeTD LBY w bs.length ≤ tD)
    {time : Env [σ, Bt, Yt] → Nat} (htime : time (.cons s (.cons b (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons b (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body)
      (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst).pre.length lB cm [0, 1, 2] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst with hpcDef
  set lD := natDesLen enc hw LBY hLBY with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 11 lB 3
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LBY hLBY 0 ++
      (finGlue FB ++ (body ++ (finLoadCode dst ++ (natSerSuf SO (lD + 11 + lB + 3) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natFin2PC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [finGlue, splitCode, store3Code]) hlB (by simp [finLoadCode])
  have hpl : pc.pre.length = lD + 11 := by simp [hpcDef, natFin2PC, hlD, finGlue, splitCode, store3Code]
  intro out c_end hm
  exact phase_finOrCd_touched false P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega)
    (by unfold ndesSlopeTD at htD; have := hL.2.2; have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natFin2PC, finLoadCode]; omega)
    (natDesSerOK_fin2VR_at (I := I) hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LBY hLBY
      hnBY SO body hlB (fun _ _ => True) Pser _ hPG hW hL hdst hΔ htS (fun _ _ => trivial)
      snap s hinv bs hin hbyEnc hbyOK hbyFit htD)
    (fun _ hv => hv) hPG (fun _ h => h.2) hsnap_tch hin
    (desFinGlue_prefix_load (I := I) hpl hB hW.2 hL.2.1 (by have := hL.2.2; omega) hinv.1 hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LBY hLBY hnBY bs (b, y) ⟨hin, hbyEnc, hbyOK, hbyFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB SO hSO Pser htS b4) htime hfits hok fuel hm

theorem natPrePC_touched_where_at (hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B) {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (hrSer : NSerIT rSer)
    (chSer : NSerI w enc regLen Ct [true]) (hchSer : NSerIT chSer) (body : RAMProgram numRegs)
    (hlB : body.length = lB) (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ))))
    (decCh : List Bool → Ct.denote) {s : σ.denote} {q : Qt.denote} (Pser : (Ty.sum Rt Ct).denote → Prop)
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inr c))
    (hOutCh : ∀ c, Pser (.inr c) → decCh (chSer.bits c) = c) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK FB HB dst room) (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs) (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q)
    (hqFit : ValFitsW w enc Qt q) (htD : ndesSlopeTD LQ w bs.length ≤ tD) {time : Env [σ, Qt] → Nat}
    (htime : time (.cons s (.cons q .nil)) ≤ tB) (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body)
      (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).pre.length lB cm [0, 1] dst room time) (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M
        (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  set pc := natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst with hpcDef
  set lD := natDesLen enc hw LQ hLQ with hlD
  obtain ⟨b0, b1, b3, b4⟩ := blockAt_phase5 lD 5 lB 15
    (show BlockAt (phaseProg pc body) 0 (ndesPhaseCode w enc hw LQ hLQ 0 ++
      (stStoreCode FB ++ (body ++ (preLoadCode dst ++ (natSerSuf (preSumSer rSer chSer) (lD + 5 + lB + 15) ++ [.halt regOut regLen]))))) by
      rw [hpcDef]; simp only [phaseProg, natPrePC, hlD, List.append_assoc]; exact blockAt_whole _)
    (by rw [hlD]; exact Native.PqPhaseCodec.ndesPhaseCode_len_natDesLen _ _ _ _ _) (by simp [stStoreCode]) hlB (by simp [preLoadCode])
  have hpl : pc.pre.length = lD + 5 := by simp [hpcDef, natPrePC, hlD, stStoreCode]
  have htS_sum : ∀ u, Pser u → 5 + (preSumSer rSer chSer).time u + 5 ≤ tS := by
    rintro (r | c) hu <;> [have := htSL r hu; have := htSR c hu] <;>
      (dsimp only [preSumSer, nserSum]; rw [show (navCode ([] : List Bool)).length = 1 from rfl]; omega)
  intro out c_end hm
  exact phase_pre_touched P hlB hB hW.2 hL (by have := hinv.1; have := hinv.2.1; omega) rfl rfl rfl
    (by simp [hpcDef, natPrePC, preLoadCode]; omega)
    (natDesSerOK_preV_at (I := I) hw M enc FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB
      tD tS LQ hLQ hnQ rSer chSer body hlB (fun _ => ()) (fun _ => ()) decCh Pser _ hPGL hPGR hW
      hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR (fun _ _ => rfl) hOutCh snap s hinv bs hin hqEnc hqOK hqFit htD)
    (fun _ hv => hv) hPGL hPGR hsnap_tch hin
    (desStore_prefix_load_sub2 (I := I) hpl hB hW.2 hL.2.1 (by have := hL.1; have := hL.2.2; omega) hinv.1 hin ⟨rfl, rfl⟩
      (by have := hinv.2.1; omega)
      (ndesPhase_desOKT_at (I := I) hw M enc _ 0 HB tD LQ hLQ hnQ bs q ⟨hin, hqEnc, hqOK, hqFit, htD⟩ b0) b1)
    (hpl ▸ b3) (hpl ▸ natSerHaltT_spec (spec := wireSpec I) hw M enc _ _ Hm tS B hB (preSumSer rSer chSer)
      (nserSum_t regLen_ge13 hrSer hchSer) Pser htS_sum b4) htime hfits hok fuel hm

end PqPhaseTouchedAt

end Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
