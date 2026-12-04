/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.NativePhase  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: kind-weighted `NatInvAt` phase wrappers (`Touched/NatInvAt`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.NatInvAt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot Fits ramLoad ramRunPhase)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr ValFitsW wireSpec AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regOut regLen LayoutOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natInitPC natHandlePC natFinishPC natCdPC
  natResPC natFin2PC natPrePC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatWidthAt NatInvAt
  natDesSerOK_initVR_at natDesSerOK_handleVR_at natDesSerOK_finishVR_at natDesSerOK_cdVR_at
  natDesSerOK_resVR_at natDesSerOK_fin2VR_at natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (repr_prod_bounds)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (natInitPC_touched_core
  natHandlePC_touched_core natFinOrCdPC_touched_core natResPC_touched_core natFin2PC_touched_core
  natPrePC_touched_core)

section PqPhaseTouchedAt

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem natInitPC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_init Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (hSA : NSerIT SA)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [Xt] (.prod At σ)) {x : Xt.denote} (Pser : At.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons x .nil)), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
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
    (natDesSerOK_initVR_at (I := I) hw M enc FB HB dst room hp_init Hm xMax lB tB tD tS LX hLX
      hnX SA body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm
      (x := x) (fun _ hb => by rw [hb, ← hxEnc]; exact htD) htS (fun _ _ => trivial) bs hin hxEnc hxOK hxFit)
    hPG hW.2 hL (by omega) htS hin hxEnc hxOK hxFit htD htime hfits hok fuel

theorem natHandlePC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ)) {s : σ.denote} {q : Qt.denote} (Pser : Rt.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body)
      (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natHandlePC_touched_core P hw hB LQ hLQ hnQ SR hSR body hlB cm
    (natDesSerOK_handleVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
      LQ hLQ hnQ SR body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm htS (fun _ _ => trivial)
      snap s hinv bs hin hqEnc hqOK hqFit htD)
    hPG hW.2 hL hinv.1 (by have := hinv.2.1; omega) htS hsnap_tch hin hqEnc hqOK hqFit htD htime hfits hok fuel

theorem natFinishPC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) {s : σ.denote} {b : Bt.denote} (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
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
    (natDesSerOK_finishVR_at (I := I) hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LB hLB
      hnB SO body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ htS (fun _ _ => trivial)
      snap s hinv bs hin hbEnc hbOK hbFit htD)
    hPG hW.2 hL hinv.1 (by have := hinv.2.1; omega) htS hsnap_tch hin hbEnc hbOK hbFit htD htime hfits hok fuel

theorem natCdPC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (hSC : NSerIT SC)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) {s : σ.denote} {b : Bt.denote} (Pser : Ct.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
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
    (natDesSerOK_cdVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LB
      hLB hnB SC body hlB (fun _ _ => True) Pser _ hPG hW hL hΔ hHm htS (fun _ _ => trivial)
      snap s hinv bs hin hbEnc hbOK hbFit htD)
    hPG hW.2 hL hinv.1 (by have := hinv.2.1; omega) htS hsnap_tch hin hbEnc hbOK hbFit htD htime hfits hok fuel

theorem natResPC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (hSR : NSerIT SR)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ)) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (Pser : Rt.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s)) (bs : List Bool) (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD)
    {time : Env [σ, π, Yt] → Nat} (htime : time (.cons s (.cons pv (.cons y .nil))) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons pv (.cons y .nil))))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body)
      (natResPC hw FB room xMax lB tD tS LY hLY SR dst).pre.length lB cm [0, 1, 2] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natResPC_touched_core P hw hB LY hLY hnY SR hSR body hlB cm
    (natDesSerOK_resVR_at (I := I) hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LY
      hLY hnY SR body hlB (fun _ _ => True) Pser _ hPG hW hL hdst hΔ hHm htS (fun _ _ => trivial)
      snap pv s hinv bs hin hyEnc hyOK hyFit htD)
    hPG hW.2 hL hdst hinv.1
    (by have := (repr_prod_bounds hinv.2.2.2).2.2.1; have := hinv.2.1; omega)
    (by have := hinv.2.1; omega) htS hsnap_tch hin hyEnc hyOK hyFit htD htime hfits hok fuel

theorem natFin2PC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (hSO : NSerIT SO)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    (Pser : Ot.denote → Prop)
    (hPG : ∀ v ∈ gsupp I Ans (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm) (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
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
    (natDesSerOK_fin2VR_at (I := I) hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LBY hLBY
      hnBY SO body hlB (fun _ _ => True) Pser _ hPG hW hL hdst hΔ htS (fun _ _ => trivial)
      snap s hinv bs hin hbyEnc hbyOK hbyFit htD)
    hPG hW.2 hL hdst hinv.1 (by have := hinv.2.1; omega) htS hsnap_tch hin hbyEnc hbyOK hbyFit htD htime hfits hok fuel

theorem natPrePC_touched_where_at
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {B w : Nat} (hw : 0 < w) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (Ans : AnsPred I) (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    (hB : Hm + tS ≤ B)
    {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (hrSer : NSerIT rSer)
    (chSer : NSerI w enc regLen Ct [true]) (hchSer : NSerIT chSer)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.sum (.prod Rt σ) (.prod Ct (.prod π σ))))
    (decCh : List Bool → Ct.denote) {s : σ.denote} {q : Qt.denote}
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I Ans (wireEval cm (.cons s (.cons q .nil))) → Pser (.inr c))
    (hOutCh : ∀ c, Pser (.inr c) → decCh (chSer.bits c) = c)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s) (bs : List Bool) (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD)
    {time : Env [σ, Qt] → Nat} (htime : time (.cons s (.cons q .nil)) ≤ tB)
    (hfits : compFitsW w enc Ans cm (.cons s (.cons q .nil)))
    (hok : CompOKGHT P w M enc Ans
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body)
      (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst).pre.length lB cm [0, 1] dst room time)
    (fuel : Nat) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B :=
  natPrePC_touched_core P hw hB LQ hLQ hnQ rSer hrSer chSer hchSer body hlB cm
    (natDesSerOK_preV_at (I := I) hw M enc FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB
      tD tS LQ hLQ hnQ rSer chSer body hlB (fun _ => ()) (fun _ => ()) decCh Pser _ hPGL hPGR hW
      hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR (fun _ _ => rfl) hOutCh snap s hinv bs hin hqEnc hqOK hqFit htD)
    hPGL hPGR hW.2 hL hinv.1 (by have := hinv.2.1; omega) htSL htSR hsnap_tch hin hqEnc hqOK hqFit
    htD htime hfits hok fuel

end PqPhaseTouchedAt

end Computational.Proofs.WordRAM.Compile.Touched.NatInvAt
