/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkResBase

/-!
# `Auth.cpa` Shared Interface for Audit-M5 (`AuthCpaV2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros RAMProgram RAMSnapshot ShortAnsAt)
open _root_.ReductionDsl (Comp Env Iface Ops PB Sig Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open Compile.CompileSim (GuardedQueriesWithin PhaseOKG compQFit)
open Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval wireSpec)
open Compile.MacroWord.Ser (sEnc)
open Form1.Pqxdh.Link (pqBaseSampFn)
open PqCanonSimHoles (authAnsCap)
open PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open UnboundedAssembly (CpaIn₂Honest authNIO cpaChOK pqPrimAnsBudget)
open Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Native.PqPhaseLaySer (pbTripleSer)
open Session.LiftCompile (wireBridgeT)

/-! ## §1. Shared Interface for Audit-M5 `Auth.cpa` (`AuthM5WCpa*`, `AuthM5WHonestBase`) -/

abbrev hw0Of64 {w : ℕ} (hw : 64 ≤ w) : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hw

structure TransFieldsEq
    (pI₁ pI₂ pC₁ pC₂ pR₁ pR₂ pF₁ pF₂ pP₁ pP₂ pO₁ pO₂ : RAMProgram numRegs)
    (tI₁ tI₂ tC₁ tC₂ tR₁ tR₂ tF₁ tF₂ tP₁ tP₂ tO₁ tO₂ : ℕ) (kP₁ kP₂ kO₁ kO₂ : List ℕ) : Prop where
  initP : pI₁ = pI₂
  tInit : tI₁ = tI₂
  chDoneP : pC₁ = pC₂
  tCD : tC₁ = tC₂
  resumeP : pR₁ = pR₂
  tRes : tR₁ = tR₂
  finishP : pF₁ = pF₂
  tFin : tF₁ = tF₂
  handlePreP : pP₁ = pP₂
  tPre : tP₁ = tP₂
  tPreK : kP₁ = kP₂
  handlePostP : pO₁ = pO₂
  tPost : tO₁ = tO₂
  tPostK : kO₁ = kO₂

@[expose] def c0Of (b : QueryBudget) (rem : Fin 2 → ℕ) : ℕ := authKindCounts b 0 - rem 0
@[expose] def c1Of (b : QueryBudget) (rem : Fin 2 → ℕ) : ℕ := authKindCounts b 1 - rem 1

theorem c01_update_eq {S : Setup} (b : QueryBudget) (rem : Fin 2 → ℕ)
    (hrem : ∀ j : Fin 2, rem j ≤ authKindCounts b j) {t : AuthQuery S} {kk : Fin 2}
    (hkind : (authGame S).kind t = kk.val) (hpos : 0 < rem kk) :
    let rem' := Function.update rem kk (rem kk - 1)
    c0Of b rem' = (if (authGame S).kind t = 0 then c0Of b rem + 1 else c0Of b rem) ∧
    c1Of b rem' = (if (authGame S).kind t = 0 then c1Of b rem else c1Of b rem + 1) ∧
    (∀ j : Fin 2, rem' j ≤ authKindCounts b j) := by
  intro rem'; have h0 := hrem 0; have h1 := hrem 1
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl <;> simp [hkind, c0Of, c1Of, rem'] <;> omega

abbrev auCpaJ (w : ℕ) (hw : 0 < w) := Compile.ReSamp.reSampI pqAuthPrimIface (pqBaseSampFn w hw)
abbrev auCpaWS (w : ℕ) (hw : 0 < w) := (CanonComp.pqAuthPrimWireSecW CanonComp.tightWidths).reSamp (pqBaseSampFn w hw)
abbrev auCpaAns (w : ℕ) (hw : 0 < w) : AnsPred (auCpaJ w hw) :=
  nativeAnsAG (CanonComp.ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw)) (auAuthPrimCapG authAnsCap)

theorem auCpaAns_eq_nativeAnsAG (w : ℕ) (hw0 : 0 < w) :
    (nativeAnsAG (I := pqAuthPrimIface) pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap) : AnsPred (auCpaJ w hw0)) = auCpaAns w hw0 := rfl

theorem phaseOKG_congr_pt {w : ℕ} (hw0 : 0 < w) {p₁ p₂ : RAMProgram numRegs} {f₁ f₂ : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ t} {cm : Comp pqAtomicOps (auCpaJ w hw0) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hp : p₁ = p₂) (hf : f₁ = f₂)
    (h : let _ := (auCpaWS w hw0).domCodec; let _ := (auCpaWS w hw0).pairCodec
      PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc (auCpaAns w hw0) p₁ f₁ snap bs cm ρ m Rel) :
    let _ := (auCpaWS w hw0).domCodec; let _ := (auCpaWS w hw0).pairCodec
    PhaseOKG (I := auCpaJ w hw0) w RAMMacros.none sEnc
      (nativeAnsAG (I := pqAuthPrimIface) pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      p₂ f₂ snap bs cm ρ m Rel := by subst hp; subst hf; exact h

@[expose] def AuCpaShortDom0 : (g : AuthPTag) → (pqAuthPrimIface.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (ck, r) => ck.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (ck, m) => ck.length ≤ 14563 ∧ m.length ≤ 131072
  | .inr (.aeadEnc _ _ _), (k, ad, pt) | .inr (.aeadDec _ _ _), (k, ad, pt) =>
      k.1.length ≤ 14563 ∧ k.2.1.length ≤ 14563 ∧ k.2.2.length ≤ 14563 ∧ ad.length ≤ 200000 ∧ pt.length ≤ 131072
  | _, _ => True

private theorem shortBudgetLe (t : AuthPTag) (x : t.dom.denote) (hx : AuCpaShortDom0 t x) (hVar : PqQuerySerG.isVarAuthPTag t = true) :
    pqPrimAnsBudget (t.enc x) ≤ authAnsCap := by
  have hle : ∀ m < 31, (BitCodec.encode m).length ≤ 12 := fun m _ => by
    have := Abstract.ShortAnsWitness.encode_nat_len_le m
    have := Nat.log_lt_of_lt_pow (by positivity) (by omega : m + 1 < 2 ^ 5); omega
  have hcap : authAnsCap = 8388608 := by unfold authAnsCap; decide
  have h2 (m : Nat) (a b : Bytes) (hm : m < 31) (_ : a.length ≤ 14563) (_ : b.length ≤ 131072) :
      2 * (BitCodec.encode m ++ BitCodec.encode a ++ BitCodec.encode b).length + 2 ^ 18 ≤ authAnsCap := by
    have := hle m hm; simp only [List.length_append, hcap, Abstract.ShortAnsWitness.encode_bytes_len]; omega
  have h5 (m : Nat) (ck mk iv ad pt : Bytes) (hm : m < 31)
      (_ : ck.length ≤ 14563) (_ : mk.length ≤ 14563) (_ : iv.length ≤ 14563) (_ : ad.length ≤ 200000) (_ : pt.length ≤ 131072) :
      2 * (BitCodec.encode m ++ (BitCodec.encode ck ++ BitCodec.encode mk ++ BitCodec.encode iv) ++ BitCodec.encode ad ++ BitCodec.encode pt).length + 2 ^ 18 ≤ authAnsCap := by
    have := hle m hm; simp only [List.length_append, hcap, Abstract.ShortAnsWitness.encode_bytes_len]; omega
  rcases t with t0 | t0
  · cases t0 <;> cases hVar
  · cases t0 with
    | spqrInitSend _ _ => exact h2 14 x.1 x.2 (by decide) (by have := hx.1; omega) (by have := hx.2; omega)
    | spqrInitRecv _ _ => exact h2 15 x.1 x.2 (by decide) hx.1 hx.2
    | aeadEnc _ _ _ => exact h5 17 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 (by decide) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    | aeadDec _ _ _ => exact h5 18 x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 (by decide) hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
    | _ => cases hVar

theorem auCpa_shortAnsAt_to_auCpaAns (w : ℕ) (hw : 0 < w) :
    let _ := (auCpaWS w hw).domCodec; let _ := (auCpaWS w hw).pairCodec
    ∀ g x y, AuCpaShortDom0 g x →
      ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ) ⟨g, x⟩ y → auCpaAns w hw g x y :=
  let _ := (auCpaWS w hw).domCodec; let _ := (auCpaWS w hw).pairCodec
  fun g x y hDom hShort => PqQuerySerG.auPTagCapG_of_shortAnsAt g x y hShort (shortBudgetLe g x hDom)

theorem guardedQueriesWithin_of_compQFit_le {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type}
    {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁} (A : AnsPred I₁) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop)
    {Q_cap : ℕ} {Γ t} (cm : Comp O₁ I₁ Γ t) (ρ : Env Γ)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) (hQ : compQFit A Q cm ρ) :
    GuardedQueriesWithin I₁ A Q (fun _ => 1) Q_cap (wireEval cm ρ) :=
  AuthCkResBase.guardedQueriesWithin_of_compQFit_le A Q cm ρ hle hQ

theorem supportWhere_sub_gsupp {S₁ : Sig} {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S₁ T₁}
    (A : AnsPred I₁) {α : Type} (oa : OracleComp (unifSpec + wireSpec I₁) α) :
    Form1.RestrictSupport.supportWhere (PqCanonTouchedAt.wireAnsPred (I := I₁) A) oa ⊆ gsupp I₁ A oa :=
  AuthCkResBase.supportWhere_sub_gsupp A oa

theorem unitInHonest_cpa_encode_le_authNIO {S : Setup} (n : ℕ) (x : Unit) :
    ((cpaWire (authGame S)).cIn₁.encode x).length ≤ authNIO n := by cases x; exact Nat.zero_le _

theorem cpaIn2Honest_encode_le_authNIO {S : Setup} {n : ℕ} {ch : Bytes × Bytes × Bytes}
    (hch : cpaChOK n ch) {c? : Option Bytes} (hc : CpaIn₂Honest ch c?) :
    ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n := by
  have h18 : n + 2 ^ 18 ≤ authNIO n := le_max_left _ _
  cases c? with
  | none => change (1 : ℕ) ≤ authNIO n; omega
  | some ct =>
      have := hc ct rfl; obtain ⟨hc1, hc2⟩ := hch
      change (BitCodec.encode ct).length + 1 ≤ authNIO n; rw [Abstract.ShortAnsWitness.encode_bytes_len ct]; omega

abbrev cpaWS (S : Setup) (w : ℕ) (hw0 : 0 < w) :=
  (cpaWire (authGame S)).withBridges (wireBridgeT (auCpaJ w hw0)) (wireBridgeT (auCpaJ w hw0))
abbrev cpaYOK (S : Setup) (w : ℕ) (hw0 : 0 < w) (n : ℕ) : Option Bytes → Prop :=
  fun y => ((cpaWS S w hw0).cIn₂.encode y).length ≤ authNIO n

theorem valFitsW_of_cpaYOK (S : Setup) {w n : ℕ} (hw0 : 0 < w) (hNIO : Fits w (authNIO n)) {y : Option Bytes} (hy : cpaYOK S w hw0 n y) :
    ValFitsW w sEnc (.opt (PB authMaxWireLen) : Ty pqAtomicSig) y :=
  Native.PqAnsBridge.valFitsW_of_layNoNat (Native.PqPhaseLaySer.optPbLay authMaxWireLen) rfl y
    (Compile.Phase.fits_mono (by rw [Native.PqPhaseLaySer.optPb_layEnc]; exact hy) hNIO)

theorem cpaChSer_time_le (w : ℕ) (a b c : ℕ+) (x : Bytes × Bytes × Bytes) :
    (pbTripleSer w a b c [true]).time x ≤ 48 * (BitCodec.encode x).length + 270 := by
  rw [← Native.PqPhaseLaySer.pbTripleSer_bits w a b c [true] x]
  simpa [pbTripleSer, DslBitCodecProofs.tyNodes] using
    Native.PqPhaseLaySer.flatSer_time_bits_le (S := pqAtomicSig) (w := w) Native.PqPhaseLaySer.regLen_ge13
      (.prod (PB a) (.prod (PB b) (PB c))) ⟨trivial, trivial, trivial⟩ [true] x

abbrev auCpaShortAns (w : ℕ) (hw : 0 < w) : AnsPred (auCpaJ w hw) :=
  let _ := (auCpaWS w hw).domCodec; let _ := (auCpaWS w hw).pairCodec
  fun g x y => ShortAnsAt (wireSpec (auCpaJ w hw)) (pqPrimAnsBudget ∘ (auCpaWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auCpaAns w hw g x y

@[expose] def AuCpaPreOut (S : Setup) (t : AuthQuery S) : List Bool → Prop
  | true :: chBits => ∃ c tail, (cpaWire (authGame S)).cCh.decode chBits = some (c, tail)
  | false :: respBits => respBits = BitCodec.encode ((authGame S).decR t respBits)
  | [] => False

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2
