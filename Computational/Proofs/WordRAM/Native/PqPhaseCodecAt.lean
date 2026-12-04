/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqPhaseCodec  -- proof-setup: allow-public-import

/-!
# Kind-Weighted Heap Invariant `NatInvAt` & Arbitrary-Ceiling Native Phase `DesSerOK` (`PqPhaseCodecAt`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`).

`PqPhaseCodec.natDesSerOK_*` fixes the heap ceiling to the uniform product
`Hmax HB Δ Q = HB + (Q + 2) * Δ`. When online queries (`kind = 0`, bounded by `M_on := min q_on q_total`)
incur a per-step cost `Δ_on` proportional to `M_on` or `q_total`, multiplying `Δ_on` by total queries
`Q = q_total` overflows `2 ^ 64` at `w = 64` (Escape #9), whereas the actual reachable heap pointer is
bounded by the kind-weighted sum `HB + Δ_init + M_on * Δ_0 + q_total * Δ_1 + Δ_fin ≤ min T_unif T_split`.

This module generalizes all 7 native exact-bit phase `DesSerOKV` / `DesSerOK` / `DesSerOKG` obligations
to an explicit current-heap / ceiling-heap pair `(hp_cur, Hm)` with **zero changes** to `natInitPC`,
`natHandlePC`, `natFinishPC`, `natPrePC`, `natCdPC`, `natResPC`, `natFin2PC`, `natRC`, or `natRC2`:

1. **`NatWidthAt w Hm tS` & `NatInvAt w enc HB hp_cur Hm σ snap s` (§1)**:
   Decouples the current heap upper bound `hp_cur` from the phase-wide ceiling `Hm` and decouples the
   per-call DSL body budget `tB` from `pc.xMax` (`tStep`), together with 2-kind closed-form helpers
   `hp2Kind` / `NatInv2Kind` (`HB + Δ_init + c0 * Δ_0 + c1 * Δ_1`) and `min T_unif T_split` dominance
   (`hp2Kind_le_min_unif_split`).
2. **All 7 `_at` phase `DesSerOKV` / `DesSerOK` / `DesSerOKG` theorems (§2)**:
   `natDesSerOK_initVR_at`, `natDesSerOK_init_at`, `natDesSerOK_handleVR_at`, `natDesSerOKG_step_at`,
   `natDesSerOKG_post_at`, `natDesSerOK_finishVR_at`, `natDesSerOKG_fin_at`, `natDesSerOK_cdVR_at`,
   `natDesSerOKG_cd_at`, `natDesSerOK_resVR_at`, `natDesSerOKG_res_at`, `natDesSerOK_fin2VR_at`,
   `natDesSerOKG_fin2_at`, `natDesSerOK_preV_at`, `natDesSerOKG_pre_at`.
3. **2-kind & `KeyInd` / `Auth` game-step / 2-stage specializations (§3)**:
   `natDesSerOK_init_2kind`, `natDesSerOKG_step_2kind`, `natDesSerOKG_fin_2kind`, `keyInd_dsStep_at`,
   `auth_dsStep_at`, `auth_dsPre2_at`, `auth_dsPost2_at`, `auth_dsRes2_at`.
4. **Machine-checked `w = 64` and `w = 192, n = 2 ^ 130` satisfiability witnesses (§4)**:
   Verifies `NatWidthAt` and `Hm + tS ≤ min T_unif T_split + nIO + 2 < 2 ^ w` in both the offline-heavy
   (`q_on = 0, q_total = 2 ^ 24` at `w = 64`; `q_on = 0, q_total = 2 ^ 130, n = 2 ^ 130` at `w = 192`)
   and split quadratic-online (`q_on = 2 ^ 12, q_total = 2 ^ 35` at `w = 64`) regimes.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr Fits wordsFor
  writeWords ramLoad WireCodec GameWireCodec)
open ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction
  pqAtomicSig pqAtomicOps keyIndRT pqKeyIndCodec)
open SignalPqxdh (Setup SetupFits32 KeyIndQuery AuthQuery authSpec)
open SignalPqxdh.Costed (authRT authCodec)
open SignalPqxdh.Security.RAM (keyIndGame authGame)

namespace Computational.Proofs.WordRAM.Native.PqPhaseCodecAt

open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr ValFitsW wireSpec AnsPred
  gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (regSt regLen LayoutOK InOK fits_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (DesSerOKV desSerOK_of_V desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (keyIndQLay keyIndQ_layOK keyIndQ_layEnc
  keyIndQLay_noList keyIndQ_valFitsW_of_fits authQLay authQ_layOK authQ_layEnc authQLay_noList
  authQ_valFitsW_of_fits NoDhSecretsKeyInd keyIndRSer keyIndRSer_bits keyIndGame_decR_encode
  NoDhSecretsAuth authRSer authRSer_bits authGame_decR_encode)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natInitPC natHandlePC natFinishPC natCdPC
  natResPC natFin2PC natPrePC layW_keyIndQ layW_authQ natDesSerOK_initVR_core
  natDesSerOK_handleVR_core natDesSerOK_finishVR_core natDesSerOK_cdVR_core natDesSerOK_resVR_core
  natDesSerOK_fin2VR_core natDesSerOK_preV_core)

/-! ## 1. `NatWidthAt`, `NatInvAt`, and 2-kind closed-form heap arithmetic (`NatInv2Kind`) -/

/-- Native exact-bit width side condition at an explicit heap ceiling `Hm` (`0 < w ∧ Fits w (Hm + tS)`). -/
@[expose] def NatWidthAt (w Hm tS : Nat) : Prop := 0 < w ∧ Fits w (Hm + tS)

theorem NatWidthAt.mono_Hm {w Hm Hm' tS : Nat} (h : NatWidthAt w Hm' tS) (hle : Hm ≤ Hm') :
    NatWidthAt w Hm tS := ⟨h.1, fits_mono (by omega) h.2⟩

/-- Kind-weighted / arbitrary-ceiling native snapshot invariant:
`HB ≤ regHp ≤ hp_cur ≤ Hm` together with `Repr w enc HB regHp mem σ s regSt`. -/
@[expose] def NatInvAt {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (HB hp_cur Hm : Nat) (σ : Ty S) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  HB ≤ snap.data.regs regHp ∧ snap.data.regs regHp ≤ hp_cur ∧ hp_cur ≤ Hm ∧
  Repr w enc HB (snap.data.regs regHp) snap.data.mem σ s (snap.data.regs regSt)

theorem NatInvAt.mono_hp {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {HB hp_cur hp_cur' Hm : Nat} {σ : Ty S} {snap : RAMSnapshot numRegs} {s : σ.denote}
    (h : NatInvAt w enc HB hp_cur Hm σ snap s) (hle : hp_cur ≤ hp_cur') (hHm : hp_cur' ≤ Hm) :
    NatInvAt w enc HB hp_cur' Hm σ snap s := ⟨h.1, le_trans h.2.1 hle, hHm, h.2.2.2⟩

theorem NatInvAt.mono_Hm {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {HB hp_cur Hm Hm' : Nat} {σ : Ty S} {snap : RAMSnapshot numRegs} {s : σ.denote}
    (h : NatInvAt w enc HB hp_cur Hm σ snap s) (hle : Hm ≤ Hm') :
    NatInvAt w enc HB hp_cur Hm' σ snap s := ⟨h.1, h.2.1, le_trans h.2.2.1 hle, h.2.2.2⟩

/-- Closed-form heap pointer bound after `init` + `c0` kind-`0` (online) queries + `c1` kind-`≠ 0`
(offline) queries: `HB + Δ_init + c0 * Δ_0 + c1 * Δ_1`. -/
@[expose] def hp2Kind (HB Δ_init Δ_0 Δ_1 c0 c1 : Nat) : Nat := HB + Δ_init + c0 * Δ_0 + c1 * Δ_1

/-- 2-kind specialization of `NatInvAt` at `hp_cur := hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1`. -/
@[expose] def NatInv2Kind {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (HB Δ_init Δ_0 Δ_1 c0 c1 Hm : Nat) (σ : Ty S) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  NatInvAt w enc HB (hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1) Hm σ snap s

@[simp] theorem hp2Kind_zero (HB Δ_init Δ_0 Δ_1 : Nat) :
    hp2Kind HB Δ_init Δ_0 Δ_1 0 0 = HB + Δ_init := by simp [hp2Kind]

theorem hp2Kind_step_zero (HB Δ_init Δ_0 Δ_1 c0 c1 : Nat) :
    hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1 + Δ_0 = hp2Kind HB Δ_init Δ_0 Δ_1 (c0 + 1) c1 := by
  simp only [hp2Kind, Nat.add_mul, one_mul]; omega

theorem hp2Kind_step_nonzero (HB Δ_init Δ_0 Δ_1 c0 c1 : Nat) :
    hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1 + Δ_1 = hp2Kind HB Δ_init Δ_0 Δ_1 c0 (c1 + 1) := by
  simp only [hp2Kind, Nat.add_mul, one_mul]; omega

theorem hp2Kind_mono {HB Δ_init Δ_0 Δ_1 c0 c1 m0 m1 : Nat} (h0 : c0 ≤ m0) (h1 : c1 ≤ m1) :
    hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1 ≤ hp2Kind HB Δ_init Δ_0 Δ_1 m0 m1 := by
  unfold hp2Kind
  have := Nat.mul_le_mul_right Δ_0 h0; have := Nat.mul_le_mul_right Δ_1 h1; omega

theorem hp2Kind_le_min_unif_split {HB Δ_i Δ_0 Δ_1 Δ_f c0 c1 m0 m1 Q Δ_u Δ_s0 Δ_s1 : Nat}
    (hc0 : c0 ≤ m0) (hc1 : c1 ≤ m1) (hsum : c0 + c1 ≤ Q)
    (hu0 : Δ_0 ≤ Δ_u) (hu1 : Δ_1 ≤ Δ_u) (hs0 : Δ_0 ≤ Δ_s0) (hs1 : Δ_1 ≤ Δ_s1) :
    hp2Kind HB Δ_i Δ_0 Δ_1 c0 c1 + Δ_f ≤
      min (HB + Δ_i + Q * Δ_u + Δ_f) (HB + Δ_i + m0 * Δ_s0 + m1 * Δ_s1 + Δ_f) := by
  unfold hp2Kind
  refine le_min ?_ ?_
  · have := Nat.mul_le_mul_left c0 hu0; have := Nat.mul_le_mul_left c1 hu1
    have := (Nat.add_mul c0 c1 Δ_u).symm; have := Nat.mul_le_mul_right Δ_u hsum; omega
  · have := Nat.mul_le_mul hc0 hs0; have := Nat.mul_le_mul hc1 hs1; omega

/-! ## 2. Arbitrary-ceiling `DesSerOKV` / `DesSerOK` / `DesSerOKG` for all 7 native phases -/

section PhaseProofsAt

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **1. Init phase `DesSerOKV` (`natDesSerOK_initVR_at`)** establishing `NatInvAt w enc HB hp_init Hm`. -/
theorem natDesSerOK_initVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_init Hm xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → At.denote → Prop) (Pser : At.denote → Prop)
    (G : (Ty.prod At σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    {x : Xt.denote}
    (htD : ∀ bs : List Bool, bs = layEnc enc LX x → ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, Pser a → 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SA.bits v.1) v.1)
    (bs : List Bool) (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x) :
    DesSerOKV I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        RelO p.1 z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) G :=
  natDesSerOK_initVR_core hw M enc FB HB dst room hp_init Hm xMax lB tB tD tS LX hLX hnX SA
    body hlB RelO Pser G hPG hW.2 hL hΔ hHm htD htS hOut bs hin hxEnc hxOK hxFit

/-- **Init phase `DesSerOK` (`natDesSerOK_init_at`)** producing `NatInvAt w enc HB hp_init Hm`. -/
theorem natDesSerOK_init_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_init Hm xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (dec : List Bool → At.denote)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : HB + (tD + tB) ≤ hp_init) (hHm : hp_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a) :
    DesSerOK I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_init Hm σ p.2 z.2) :=
  desSerOK_of_V (natDesSerOK_initVR_at hw M enc FB HB dst room hp_init Hm xMax lB tB tD tS LX hLX
    hnX SA body hlB (fun bs' a => dec bs' = a) (fun _ => True) (fun _ => True) (fun _ _ => trivial)
    hW hL hΔ hHm (x := x) (fun bs' hb => by rw [hb, ← hxEnc]; exact htD) (fun a _ => htS a)
    (fun v _ => hOut v.1) bs hin hxEnc hxOK hxFit)

/-- **2. Handle / handlePost phase `DesSerOKV` (`natDesSerOK_handleVR_at`)**. -/
theorem natDesSerOK_handleVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ Qt Rt : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) G :=
  natDesSerOK_handleVR_core hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LQ hLQ hnQ
    SR body hlB RelO Pser G hPG hW.2 hL hΔ hHm htS hOut snap s hinv bs hin hqEnc hqOK hqFit htD

/-- **1-stage `dsStep` (`natDesSerOKG_step_at`)** advancing `hp_cur → hp_next ≤ Hm` at independent `tB`. -/
theorem natDesSerOKG_step_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) :=
  desSerOKG_of_V (natDesSerOK_handleVR_at hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD
    tS LQ hLQ hnQ SR body hlB (fun bs' r => dec bs' = rd r) Pser _ hPG hW hL hΔ hHm htS
    (fun v hv => hOut v.1 (hPG v hv)) snap s hinv bs hin hqEnc hqOK hqFit htD)

/-- **2-stage `dsPost` (`natDesSerOKG_post_at`)** (`m := fun p => (rd p.1, p.2)`) advancing
`hp_cur → hp_next ≤ Hm` at independent `tB`. -/
theorem natDesSerOKG_post_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) :=
  desSerOKG_of_V (natDesSerOK_handleVR_at hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD
    tS LQ hLQ hnQ SR body hlB (fun bs' r => dec bs' = rd r) Pser _ hPG hW hL hΔ hHm htS
    (fun v hv => hOut v.1 (hPG v hv)) snap s hinv bs hin hqEnc hqOK hqFit htD)

/-- **3. 1-stage finish phase `DesSerOKV` (`natDesSerOK_finishVR_at`)**. -/
theorem natDesSerOK_finishVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    {σ Bt Ot : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G :=
  natDesSerOK_finishVR_core hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LB hLB hnB SO
    body hlB RelO Pser G hPG hW.2 hL hΔ htS hOut snap s hinv bs hin hbEnc hbOK hbFit htD

/-- **1-stage `dsFin` (`natDesSerOKG_fin_at`)** from `NatInvAt w enc HB hp_cur Hm`. -/
theorem natDesSerOKG_fin_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat) {σ Bt Ot : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) :=
  desSerOKG_of_V (natDesSerOK_finishVR_at hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LB
    hLB hnB SO body hlB (fun bs' o => dec bs' = o) Pser _ hPG hW hL hΔ htS
    (fun o ho => hOut o (hPG o ho)) snap s hinv bs hin hbEnc hbOK hbFit htD)

/-- **4. 2-stage `chDone` phase `DesSerOKV` (`natDesSerOK_cdVR_at`)**. -/
theorem natDesSerOK_cdVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ Bt Ct : Ty S} (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ct.denote → Prop) (Pser : Ct.denote → Prop) (G : Ct.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, G c → RelO (SC.bits c) c)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {b : Bt.denote} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKV I w M enc (natCdPC hw FB room xMax lB tD tS LB hLB SC dst)
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) lB tB snap bs Ct
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        RelO p.1 c ∧ NatInvAt w enc HB hp_next Hm σ p.2 s) G :=
  natDesSerOK_cdVR_core hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LB hLB hnB SC
    body hlB RelO Pser G hPG hW.2 hL hΔ hHm htS hOut snap s hinv bs hin hbEnc hbOK hbFit htD

/-- **2-stage `dsCD` (`natDesSerOKG_cd_at`)** advancing `hp_cur → hp_next ≤ Hm`. -/
theorem natDesSerOKG_cd_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ Bt Ct : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SC : NSerI w enc regLen Ct []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ct) (dec : List Bool → Ct.denote) (Pser : Ct.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ c, Pser c → 5 + SC.time c + 5 ≤ tS)
    (hOut : ∀ c, Pser c → dec (SC.bits c) = c)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natCdPC hw FB room xMax lB tD tS LB hLB SC dst)
      (phaseProg (natCdPC hw FB room xMax lB tD tS LB hLB SC dst) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : Ct.denote) =>
        dec p.1 = c ∧ NatInvAt w enc HB hp_next Hm σ p.2 s) :=
  desSerOKG_of_V (natDesSerOK_cdVR_at hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
    LB hLB hnB SC body hlB (fun bs' c => dec bs' = c) Pser _ hPG hW hL hΔ hHm htS
    (fun c hc => hOut c (hPG c hc)) snap s hinv bs hin hbEnc hbOK hbFit htD)

/-- **5. 2-stage `resume` phase `DesSerOKV` (`natDesSerOK_resVR_at`)**. -/
theorem natDesSerOK_resVR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ π Yt Rt : Ty S} (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Rt.denote → Prop) (Pser : Rt.denote → Prop)
    (G : (Ty.prod Rt σ).denote → Prop) (hPG : ∀ v, G v → Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ v, G v → RelO (SR.bits v.1) v.1)
    (snap : RAMSnapshot numRegs) (pv : π.denote) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s))
    (bs : List Bool) {y : Yt.denote} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natResPC hw FB room xMax lB tD tS LY hLY SR dst)
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) lB tB snap bs
      (.prod Rt σ) (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        RelO p.1 v.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 v.2) G :=
  natDesSerOK_resVR_core hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LY hLY hnY SR
    body hlB RelO Pser G hPG hW.2 hL hdst hΔ hHm htS hOut snap pv s hinv bs hin hyEnc hyOK hyFit htD

/-- **2-stage `dsRes` (`natDesSerOKG_res_at`)** (`m := fun p => (rd p.1, p.2)`) advancing
`NatInvAt w enc HB hp_cur Hm (.prod π σ)` to `NatInvAt w enc HB hp_next Hm σ`. -/
theorem natDesSerOKG_res_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ π Yt Rt : Ty S}
    (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, Yt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm (.prod π σ) snap (pv, s))
    {bs : List Bool} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc enc LY y) (hyOK : LayOK enc LY y) (hyFit : ValFitsW w enc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natResPC hw FB room xMax lB tD tS LY hLY SR dst)
      (phaseProg (natResPC hw FB room xMax lB tD tS LY hLY SR dst) body) lB tB snap bs cm
      (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt]) (fun p => (rd p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : β × σ.denote) =>
        dec p.1 = z.1 ∧ NatInvAt w enc HB hp_next Hm σ p.2 z.2) :=
  desSerOKG_of_V (natDesSerOK_resVR_at hw M enc FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
    LY hLY hnY SR body hlB (fun bs' r => dec bs' = rd r) Pser _ hPG hW hL hdst hΔ hHm htS
    (fun v hv => hOut v.1 (hPG v hv)) snap pv s hinv bs hin hyEnc hyOK hyFit htD)

/-- **6. 2-stage finish phase `DesSerOKV` (`natDesSerOK_fin2VR_at`)**. -/
theorem natDesSerOK_fin2VR_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat)
    {σ Bt Yt Ot : Ty S} (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY)
    (hnBY : NoListLay LBY = true) (SO : NSerI w enc regLen Ot [])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (RelO : List Bool → Ot.denote → Prop) (Pser : Ot.denote → Prop) (G : Ot.denote → Prop)
    (hPG : ∀ v, G v → Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, G o → RelO (SO.bits o) o)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {b : Bt.denote} {y : Yt.denote} (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) :
    DesSerOKV I w M enc (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB snap bs Ot
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => RelO p.1 o) G :=
  natDesSerOK_fin2VR_core hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LBY hLBY hnBY SO
    body hlB RelO Pser G hPG hW.2 hL hdst hΔ htS hOut snap s hinv bs hin hbyEnc hbyOK hbyFit htD

/-- **2-stage `dsFin` (`natDesSerOKG_fin2_at`)** from `NatInvAt w enc HB hp_cur Hm`. -/
theorem natDesSerOKG_fin2_at {O : Ops S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room hp_cur Hm xMax lB tB tD tS : Nat) {σ Bt Yt Ot : Ty S}
    (LBY : Lay (.prod Bt Yt)) (hLBY : LayW w LBY) (hnBY : NoListLay LBY = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt, Yt] Ot) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote} {y : Yt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbyEnc : bs = layEnc enc LBY (b, y)) (hbyOK : LayOK enc LBY (b, y))
    (hbyFit : ValFitsW w enc (.prod Bt Yt) (b, y))
    (htD : ndesSlopeTD LBY w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst)
      (phaseProg (natFin2PC hw FB room xMax lB tD tS LBY hLBY SO dst) body) lB tB snap bs cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, Bt, Yt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) :=
  desSerOKG_of_V (natDesSerOK_fin2VR_at hw M enc FB HB dst room hp_cur Hm xMax lB tB tD tS LBY
    hLBY hnBY SO body hlB (fun bs' o => dec bs' = o) Pser _ hPG hW hL hdst hΔ htS
    (fun o ho => hOut o (hPG o ho)) snap s hinv bs hin hbyEnc hbyOK hbyFit htD)

/-- **7. 2-stage `handlePre` phase `DesSerOKV` (`natDesSerOK_preV_at`, zero `shift1Code`!)**. -/
theorem natDesSerOK_preV_at {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    {σ π Qt Rt Ct : Ty S} (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Rt [true]) (chSer : NSerI w enc regLen Ct [true])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {β : Type} (rd : Rt.denote → β) (decR : List Bool → β) (decCh : List Bool → Ct.denote)
    (Pser : (Ty.sum Rt Ct).denote → Prop)
    (G : (Ty.sum (.prod Rt σ) (.prod Ct (.prod π σ))).denote → Prop)
    (hPGL : ∀ r s', G (.inl (r, s')) → Pser (.inl r))
    (hPGR : ∀ c pv s', G (.inr (c, pv, s')) → Pser (.inr c))
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → decR (rSer.bits r) = rd r)
    (hOutR : ∀ c, Pser (.inr c) → decCh (chSer.bits c) = c)
    (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : NatInvAt w enc HB hp_cur Hm σ snap s)
    (bs : List Bool) {q : Qt.denote} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKV I w M enc (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst)
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) lB tB snap bs
      (.sum (.prod Rt σ) (.prod Ct (.prod π σ))) (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs)
           (o : (Rt.denote × σ.denote) ⊕ (Ct.denote × π.denote × σ.denote)) =>
        match o with
        | .inl (v, s') =>
            ∃ resp, p.1 = false :: resp ∧ decR resp = rd v ∧
              NatInvAt w enc HB hp_next₁ Hm σ p.2 s'
        | .inr (c, pv, s') =>
            ∃ chBits, p.1 = true :: chBits ∧ decCh chBits = c ∧
              NatInvAt w enc HB hp_next₂ Hm (.prod π σ) p.2 (pv, s')) G :=
  natDesSerOK_preV_core hw M enc FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS LQ
    hLQ hnQ rSer chSer body hlB rd decR decCh Pser G hPGL hPGR hW.2 hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL
    htSR hOutL hOutR snap s hinv bs hin hqEnc hqOK hqFit htD

/-- **2-stage `dsPre` (`natDesSerOKG_pre_at`)** matching `PreRel` at `(hp_next₁, hp_next₂)`. -/
theorem natDesSerOKG_pre_at {O : Ops S} {κ : Type} {G_sp : OracleSpec κ} {Cd : GameCodec S G_sp}
    {rIn aIn aOut ch rIn2 out : Ty S} {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (R : TwoStageCostedReduction O I G_sp Cd rIn aIn aOut ch rIn2 out)
    (game : GameWireCodec G_sp) (cCh : WireCodec ch.denote)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    (LQ : Lay Cd.Q) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (rSer : NSerI w enc regLen Cd.R [true]) (chSer : NSerI w enc regLen ch [true])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (Pser : (Ty.sum Cd.R ch).denote → Prop)
    {t : κ} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) →
      Pser (.inr c))
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (htSL : ∀ r, Pser (.inl r) → 30 + rSer.time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hOutL : ∀ r, Pser (.inl r) → game.decR t (rSer.bits r) = Cd.rdec t r)
    (hOutR : ∀ c, Pser (.inr c) → cCh.decodeOut (chSer.bits c) = c)
    (hinv : NatInvAt w enc HB hp_cur Hm R.σ snap s)
    (hin : InOK w HB (game.encQ t))
    (hqEnc : game.encQ t = layEnc enc LQ (Cd.qenc t))
    (hqOK : LayOK enc LQ (Cd.qenc t)) (hqFit : ValFitsW w enc Cd.Q (Cd.qenc t))
    (htD : ndesSlopeTD LQ w (game.encQ t).length ≤ tD) :
    DesSerOKG I w M enc A (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst)
      (phaseProg (natPrePC hw FB room xMax lB tD tS LQ hLQ rSer chSer dst) body) lB tB snap
      (game.encQ t) R.handlePre (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) id
      (PreRel R t game cCh (NatInvAt w enc HB hp_next₁ Hm R.σ)
        (fun sn pv s' => NatInvAt w enc HB hp_next₂ Hm (.prod R.π R.σ) sn (pv, s'))) := by
  have hpre := natDesSerOK_preV_at (I := I) (π := R.π) hw M enc FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax lB tB tD tS LQ hLQ hnQ rSer chSer body hlB (Cd.rdec t) (game.decR t)
    cCh.decodeOut Pser
    (fun v => v ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))))
    hPGL hPGR hW hL hΔ₁ hHm₁ hΔ₂ hHm₂ htSL htSR hOutL hOutR snap s hinv (game.encQ t) hin hqEnc
    hqOK hqFit htD
  refine desSerOKG_of_V (Eq.mp ?_ hpre)
  congr 1
  funext p o; rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩ <;> rfl

end PhaseProofsAt

/-! ## 3. 2-kind `(c0, c1)` wrappers & `KeyInd` / `Auth` game-step / 2-stage specializations -/

section SpecializationsAt

section TwoKind

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **2-kind `init` (`natDesSerOK_init_2kind`)**: establishes `NatInv2Kind ... 0 0 Hm`. -/
theorem natDesSerOK_init_2kind {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool)
    (FB HB dst room Δ_init Δ_0 Δ_1 Hm xMax lB tB tD tS : Nat)
    {σ Xt At : Ty S} (LX : Lay Xt) (hLX : LayW w LX) (hnX : NoListLay LX = true)
    (SA : NSerI w enc regLen At []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (dec : List Bool → At.denote)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : tD + tB ≤ Δ_init) (hHm : HB + Δ_init ≤ Hm)
    (bs : List Bool) {x : Xt.denote} (hin : InOK w HB bs)
    (hxEnc : bs = layEnc enc LX x) (hxOK : LayOK enc LX x) (hxFit : ValFitsW w enc Xt x)
    (htD : ndesSlopeTD LX w bs.length ≤ tD)
    (htS : ∀ a, 5 + SA.time a + 5 ≤ tS)
    (hOut : ∀ a, dec (SA.bits a) = a) :
    DesSerOK I w M enc (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst)
      (phaseProg (natInitPC hw FB HB room xMax lB tD tS LX hLX SA dst) body) lB tB
      (RAMSnapshot.empty numRegs) bs (.prod At σ) (.cons x .nil : Env [Xt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : At.denote × σ.denote) =>
        dec p.1 = z.1 ∧ NatInv2Kind w enc HB Δ_init Δ_0 Δ_1 0 0 Hm σ p.2 z.2) := by
  unfold NatInv2Kind
  rw [hp2Kind_zero]
  exact natDesSerOK_init_at hw M enc FB HB dst room (HB + Δ_init) Hm xMax lB tB tD tS LX hLX hnX
    SA body hlB dec hW hL (by omega) hHm bs hin hxEnc hxOK hxFit htD htS hOut

/-- **2-kind `step` (`natDesSerOKG_step_2kind`)**: advances `(c0, c1)` by `(1, 0)` on `ki = 0`
(under `tD + tB ≤ Δ_0`) and `(0, 1)` on `ki ≠ 0` (under `tD + tB ≤ Δ_1`). -/
theorem natDesSerOKG_step_2kind {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ_init Δ_0 Δ_1 c0 c1 Hm ki xMax lB tB tD tS : Nat) {σ Qt Rt : Ty S}
    (LQ : Lay Qt) (hLQ : LayW w LQ) (hnQ : NoListLay LQ = true)
    (SR : NSerI w enc regLen Rt []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Qt] (.prod Rt σ))
    {β : Type} (rd : Rt.denote → β) (dec : List Bool → β) (Pser : Rt.denote → Prop)
    {s : σ.denote} {q : Qt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons q .nil))), Pser v.1)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : tD + tB ≤ if ki = 0 then Δ_0 else Δ_1)
    (hHm : hp2Kind HB Δ_init Δ_0 Δ_1 (c0 + if ki = 0 then 1 else 0)
      (c1 + if ki = 0 then 0 else 1) ≤ Hm)
    (htS : ∀ r, Pser r → 5 + SR.time r + 5 ≤ tS)
    (hOut : ∀ r, Pser r → dec (SR.bits r) = rd r)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInv2Kind w enc HB Δ_init Δ_0 Δ_1 c0 c1 Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hqEnc : bs = layEnc enc LQ q) (hqOK : LayOK enc LQ q) (hqFit : ValFitsW w enc Qt q)
    (htD : ndesSlopeTD LQ w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst)
      (phaseProg (natHandlePC hw FB room xMax lB tD tS LQ hLQ SR dst) body) lB tB snap bs cm
      (.cons s (.cons q .nil) : Env [σ, Qt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Rt.denote × σ.denote) =>
        dec p.1 = rd v.1 ∧
          NatInv2Kind w enc HB Δ_init Δ_0 Δ_1 (c0 + if ki = 0 then 1 else 0)
            (c1 + if ki = 0 then 0 else 1) Hm σ p.2 v.2) := by
  refine natDesSerOKG_step_at hw M enc A FB HB dst room
    (hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1)
    (hp2Kind HB Δ_init Δ_0 Δ_1 (c0 + if ki = 0 then 1 else 0) (c1 + if ki = 0 then 0 else 1))
    Hm xMax lB tB tD tS LQ hLQ hnQ SR body hlB cm rd dec Pser hPG hW hL ?_ hHm htS hOut hinv hin
    hqEnc hqOK hqFit htD
  by_cases hki : ki = 0
  · simp only [hki, ↓reduceIte, Nat.add_zero] at hΔ ⊢
    have := hp2Kind_step_zero HB Δ_init Δ_0 Δ_1 c0 c1
    omega
  · simp only [hki, ↓reduceIte, Nat.add_zero] at hΔ ⊢
    have := hp2Kind_step_nonzero HB Δ_init Δ_0 Δ_1 c0 c1
    omega

/-- **2-kind `fin` (`natDesSerOKG_fin_2kind`)**: finishes from `NatInv2Kind ... c0 c1 Hm` whenever
`c0 ≤ m0`, `c1 ≤ m1`, `tD + tB ≤ Δ_fin`, and `hp2Kind HB Δ_init Δ_0 Δ_1 m0 m1 + Δ_fin ≤ Hm`. -/
theorem natDesSerOKG_fin_2kind {w : Nat} (hw : 0 < w) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (FB HB dst room Δ_init Δ_0 Δ_1 Δ_fin c0 c1 m0 m1 Hm xMax lB tB tD tS : Nat) {σ Bt Ot : Ty S}
    (LB : Lay Bt) (hLB : LayW w LB) (hnB : NoListLay LB = true)
    (SO : NSerI w enc regLen Ot []) (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, Bt] Ot) (dec : List Bool → Ot.denote) (Pser : Ot.denote → Prop)
    {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hc0 : c0 ≤ m0) (hc1 : c1 ≤ m1) (hΔ : tD + tB ≤ Δ_fin)
    (hHm : hp2Kind HB Δ_init Δ_0 Δ_1 m0 m1 + Δ_fin ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS)
    (hOut : ∀ o, Pser o → dec (SO.bits o) = o)
    {snap : RAMSnapshot numRegs}
    (hinv : NatInv2Kind w enc HB Δ_init Δ_0 Δ_1 c0 c1 Hm σ snap s)
    {bs : List Bool} (hin : InOK w HB bs)
    (hbEnc : bs = layEnc enc LB b) (hbOK : LayOK enc LB b) (hbFit : ValFitsW w enc Bt b)
    (htD : ndesSlopeTD LB w bs.length ≤ tD) :
    DesSerOKG I w M enc A (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst)
      (phaseProg (natFinishPC hw FB room xMax lB tD tS LB hLB SO dst) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => dec p.1 = o) := by
  have hle := hp2Kind_mono (HB := HB) (Δ_init := Δ_init) (Δ_0 := Δ_0) (Δ_1 := Δ_1) hc0 hc1
  exact natDesSerOKG_fin_at hw M enc A FB HB dst room (hp2Kind HB Δ_init Δ_0 Δ_1 c0 c1) Hm
    xMax lB tB tD tS LB hLB hnB SO body hlB cm dec Pser hPG hW hL (by omega) htS hOut hinv hin
    hbEnc hbOK hbFit htD

end TwoKind

section PqGamesAt

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Ready-to-apply `KeyInd` 1-stage `dsStep` (`keyInd_dsStep_at`) advancing `NatInvAt` from
`hp_cur` to `hp_next ≤ Hm` at decoupled `(tB, xMax)`. -/
theorem keyInd_dsStep_at {S : Setup} {w : Nat} (hw64 : 64 ≤ w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat) {σ : Ty pqAtomicSig}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp pqAtomicOps I [σ, (pqKeyIndCodec S).Q] (.prod (pqKeyIndCodec S).R σ))
    {snap : RAMSnapshot numRegs} {s : σ.denote} {q : KeyIndQuery S}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil))),
      NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (hinv : NatInvAt w sEnc HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((keyIndGame S).encQ q))
    (htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ q).length ≤ tD) :
    DesSerOKG I w M sEnc A
      (natHandlePC (by omega) FB room xMax lB tD tS (keyIndQLay S) (layW_keyIndQ S hw64)
        (keyIndRSer w []) dst)
      (phaseProg (natHandlePC (by omega) FB room xMax lB tD tS (keyIndQLay S)
        (layW_keyIndQ S hw64) (keyIndRSer w []) dst) body)
      lB tB snap ((keyIndGame S).encQ q) cm
      (.cons s (.cons ((pqKeyIndCodec S).qenc q) .nil) : Env [σ, (pqKeyIndCodec S).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (pqKeyIndCodec S).R.denote × σ.denote) =>
        (keyIndGame S).decR q p.1 = (pqKeyIndCodec S).rdec q v.1 ∧
          NatInvAt w sEnc HB hp_next Hm σ p.2 v.2) :=
  natDesSerOKG_step_at (by omega) M sEnc A FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
    (keyIndQLay S) (layW_keyIndQ S hw64) (keyIndQLay_noList S) (keyIndRSer w []) body hlB cm
    ((pqKeyIndCodec S).rdec q) ((keyIndGame S).decR q)
    (fun r => NoDhSecretsKeyInd r ∧ 5 + (keyIndRSer w []).time r + 5 ≤ tS)
    hResp hW hL hΔ hHm (fun _ hr => hr.2)
    (fun r hr => by rw [keyIndRSer_bits w [] q hr.1, keyIndGame_decR_encode])
    hinv hin (keyIndQ_layEnc S q) (keyIndQ_layOK S q) (keyIndQ_valFitsW_of_fits q hin.1) htD

/-- Ready-to-apply `Auth` 1-stage `dsStep` (`auth_dsStep_at`) advancing `NatInvAt` from
`hp_cur` to `hp_next ≤ Hm` at decoupled `(tB, xMax)`. -/
theorem auth_dsStep_at {S : Setup} (hS : SetupFits32 S) {w : Nat} (hw64 : 64 ≤ w) (M : RAMMacros)
    (A : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ : Ty pqAtomicSig} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    {snap : RAMSnapshot numRegs} {s : σ.denote} {q : AuthQuery S}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((authCodec S).qenc q) .nil))),
      NoDhSecretsAuth v.1 ∧ 5 + (authRSer w []).time v.1 + 5 ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (hinv : NatInvAt w sEnc HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((authGame S).encQ q))
    (htD : ndesSlopeTD authQLay w ((authGame S).encQ q).length ≤ tD) :
    DesSerOKG I w M sEnc A
      (natHandlePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w []) dst)
      (phaseProg (natHandlePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w []) dst) body)
      lB tB snap ((authGame S).encQ q) cm
      (.cons s (.cons ((authCodec S).qenc q) .nil) : Env [σ, (authCodec S).Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : (authCodec S).R.denote × σ.denote) =>
        (authGame S).decR q p.1 = (authCodec S).rdec q v.1 ∧
          NatInvAt w sEnc HB hp_next Hm σ p.2 v.2) :=
  natDesSerOKG_step_at (by omega) M sEnc A FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
    authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) body hlB cm
    ((authCodec S).rdec q) ((authGame S).decR q)
    (fun r => NoDhSecretsAuth r ∧ 5 + (authRSer w []).time r + 5 ≤ tS)
    hResp hW hL hΔ hHm (fun _ hr => hr.2)
    (fun r hr => by rw [authRSer_bits w [] q hr.1, authGame_decR_encode])
    hinv hin (authQ_layEnc S q) (authQ_layOK S q) (authQ_valFitsW_of_fits hS hw64 q hin.1) htD

/-- Shared 2-stage `authGame` `dsPre` (`auth_dsPre2_at`) advancing `NatInvAt` from `hp_cur` to
`hp_next₁` (answer) and `hp_next₂` (pause) at decoupled `(tB, xMax)`. -/
theorem auth_dsPre2_at {S : Setup} (hS : SetupFits32 S) {w : Nat} (hw64 : 64 ≤ w) (M : RAMMacros)
    (A : AnsPred I) {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I (authSpec S) (authCodec S) rIn aIn aOut ch rIn2 out)
    (cCh : WireCodec ch.denote)
    (FB HB dst room hp_cur hp_next₁ hp_next₂ Hm xMax lB tB tD tS : Nat)
    (chSer : NSerI w sEnc regLen ch [true])
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {t : AuthQuery S} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hRespL : ∀ r s',
      .inl (r, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        NoDhSecretsAuth r ∧ 30 + (authRSer w [true]).time r ≤ tS)
    (hRespR : ∀ c pv s',
      .inr (c, pv, s') ∈ gsupp I A (wireEval R.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        30 + chSer.time c ≤ tS ∧ cCh.decodeOut (chSer.bits c) = c)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ₁ : hp_cur + (tD + tB + 2) ≤ hp_next₁) (hHm₁ : hp_next₁ ≤ Hm)
    (hΔ₂ : hp_cur + (tD + tB + 2) ≤ hp_next₂) (hHm₂ : hp_next₂ ≤ Hm)
    (hinv : NatInvAt w sEnc HB hp_cur Hm R.σ snap s)
    (hin : InOK w HB ((authGame S).encQ t))
    (htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD) :
    DesSerOKG I w M sEnc A
      (natPrePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w [true]) chSer dst)
      (phaseProg (natPrePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w [true]) chSer dst) body)
      lB tB snap ((authGame S).encQ t) R.handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil) : Env [R.σ, (authCodec S).Q]) id
      (PreRel R t (authGame S) cCh (NatInvAt w sEnc HB hp_next₁ Hm R.σ)
        (fun sn pv s' => NatInvAt w sEnc HB hp_next₂ Hm (.prod R.π R.σ) sn (pv, s'))) :=
  natDesSerOKG_pre_at (by omega) M sEnc A R (authGame S) cCh FB HB dst room hp_cur hp_next₁
    hp_next₂ Hm xMax lB tB tD tS authQLay (layW_authQ hw64) authQLay_noList (authRSer w [true])
    chSer body hlB
    (Sum.elim (fun r => NoDhSecretsAuth r ∧ 30 + (authRSer w [true]).time r ≤ tS)
      (fun c => 30 + chSer.time c ≤ tS ∧ cCh.decodeOut (chSer.bits c) = c))
    (fun r s' h => hRespL r s' h) (fun c pv s' h => hRespR c pv s' h) hW hL hΔ₁ hHm₁ hΔ₂ hHm₂
    (fun _ hr => hr.2) (fun _ hc => hc.1)
    (fun r hr => by
      change (authGame S).decR t ((authRSer w [true]).bits r) = (authCodec S).rdec t r
      rw [authRSer_bits w [true] t hr.1, authGame_decR_encode])
    (fun _ hc => hc.2)
    hinv hin (authQ_layEnc S t) (authQ_layOK S t) (authQ_valFitsW_of_fits hS hw64 t hin.1) htD

/-- Shared 2-stage `authGame` `dsPost` (`auth_dsPost2_at`) advancing `NatInvAt` from `hp_cur` to
`hp_next ≤ Hm` at decoupled `(tB, xMax)`. -/
theorem auth_dsPost2_at {S : Setup} (hS : SetupFits32 S) {w : Nat} (hw64 : 64 ≤ w) (M : RAMMacros)
    (A : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ : Ty pqAtomicSig} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp pqAtomicOps I [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    {t : AuthQuery S} {snap : RAMSnapshot numRegs} {s : σ.denote}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons ((authCodec S).qenc t) .nil))),
      NoDhSecretsAuth v.1 ∧ 5 + (authRSer w []).time v.1 + 5 ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    (hinv : NatInvAt w sEnc HB hp_cur Hm σ snap s)
    (hin : InOK w HB ((authGame S).encQ t))
    (htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD) :
    DesSerOKG I w M sEnc A
      (natHandlePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w []) dst)
      (phaseProg (natHandlePC (by omega) FB room xMax lB tD tS authQLay (layW_authQ hw64)
        (authRSer w []) dst) body)
      lB tB snap ((authGame S).encQ t) cm
      (.cons s (.cons ((authCodec S).qenc t) .nil) : Env [σ, (authCodec S).Q])
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : SignalPqxdh.AuthResponse × σ.denote) =>
        (authGame S).decR t p.1 = z.1 ∧ NatInvAt w sEnc HB hp_next Hm σ p.2 z.2) :=
  natDesSerOKG_post_at (by omega) M sEnc A FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS
    authQLay (layW_authQ hw64) authQLay_noList (authRSer w []) body hlB cm
    ((authCodec S).rdec t) ((authGame S).decR t)
    (fun r => NoDhSecretsAuth r ∧ 5 + (authRSer w []).time r + 5 ≤ tS)
    hResp hW hL hΔ hHm (fun _ hr => hr.2)
    (fun r hr => by rw [authRSer_bits w [] t hr.1, authGame_decR_encode])
    hinv hin (authQ_layEnc S t) (authQ_layOK S t) (authQ_valFitsW_of_fits hS hw64 t hin.1) htD

/-- Shared 2-stage `authGame` `dsRes` (`auth_dsRes2_at`) advancing `NatInvAt` from `hp_cur` to
`hp_next ≤ Hm` at decoupled `(tB, xMax)`. -/
theorem auth_dsRes2_at {S : Setup} {w : Nat} (hw64 : 64 ≤ w) (M : RAMMacros)
    (A : AnsPred I) (FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS : Nat)
    {σ π Yt : Ty pqAtomicSig}
    (LY : Lay Yt) (hLY : LayW w LY) (hnY : NoListLay LY = true)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp pqAtomicOps I [σ, π, Yt] (.prod (authCodec S).R σ))
    (t : AuthQuery S) {pv : π.denote} {s : σ.denote} {y : Yt.denote}
    (hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      NoDhSecretsAuth v.1 ∧ 5 + (authRSer w []).time v.1 + 5 ≤ tS)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (hΔ : hp_cur + (tD + tB) ≤ hp_next) (hHm : hp_next ≤ Hm)
    {snap : RAMSnapshot numRegs} (hinv : NatInvAt w sEnc HB hp_cur Hm (.prod π σ) snap (pv, s))
    {bs : List Bool} (hin : InOK w HB bs)
    (hyEnc : bs = layEnc sEnc LY y) (hyOK : LayOK sEnc LY y) (hyFit : ValFitsW w sEnc Yt y)
    (htD : ndesSlopeTD LY w bs.length ≤ tD) :
    DesSerOKG I w M sEnc A
      (natResPC (by omega) FB room xMax lB tD tS LY hLY (authRSer w []) dst)
      (phaseProg (natResPC (by omega) FB room xMax lB tD tS LY hLY (authRSer w []) dst) body)
      lB tB snap bs cm (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, Yt])
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : SignalPqxdh.AuthResponse × σ.denote) =>
        (authGame S).decR t p.1 = z.1 ∧ NatInvAt w sEnc HB hp_next Hm σ p.2 z.2) :=
  natDesSerOKG_res_at (by omega) M sEnc A FB HB dst room hp_cur hp_next Hm xMax lB tB tD tS LY hLY
    hnY (authRSer w []) body hlB cm ((authCodec S).rdec t) ((authGame S).decR t)
    (fun r => NoDhSecretsAuth r ∧ 5 + (authRSer w []).time r + 5 ≤ tS)
    hResp hW hL hdst hΔ hHm (fun _ hr => hr.2)
    (fun r hr => by rw [authRSer_bits w [] t hr.1, authGame_decR_encode])
    hinv hin hyEnc hyOK hyFit htD

end PqGamesAt

end SpecializationsAt

end Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
