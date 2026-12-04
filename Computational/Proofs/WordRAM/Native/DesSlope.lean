/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.NativeCodecs

/-!
# Tight linear deserializer slope (`laySlope` / `layConst`), `Phase.DesOK` wrapper, and `Fin`/`UInt32` layouts

**Not trusted.**

`DesCost.layK` sums constants across `.prod`, `.sum`, `.opt`, and `.tag`, yielding `~6500` on
`AuthQuery S`. For list-free layouts (`NoListLay L = true`), this module proves:

1. **Tight linear slope (`laySlope` / `layConst`, `tagSlope` / `tagConst`)**:
   `(ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤ laySlope L * |layEnc enc L v| + layConst L`,
   where `laySlope` takes **`max`** across `.opt`, `.sum`, `.prod`, and `.tag`.
2. **Closed `DesFOKN` and direct `Phase.DesOK` wrapper**:
   * `ndesSlopeTD L w n := (laySlope L + 2) * n + layConst L + w + 20` (monotone in `n`),
   * `ndes_desFOKN_slope`,
   * `desPrologueN` (4 instructions setting `regC := 1`, `regT := mem[0]`, `rZ := 0`) +
     `ndesPhaseCode` meeting `Phase.DesOK` directly,
   * `layDesLenN` (static instruction count independent of `w` and `hw`) and `SmallP N` bounds for
     `ndes`, `ntag`, and `ndesPhaseCode` on all `NoListLay` layouts.
3. **Unconditional `Frame` layouts for `Fin m` and `UInt32` (`finLay`, `pu32Lay`)**:
   * `finLay m : Lay (FinT m) := .base (.fin m) (.seq (.listFixed 1) (.fixed 1))` with unconditional
     `LayOK`, `layEnc = BitCodec.encode`, `layWB = 0`, `laySlope = 211 ≤ 275`,
   * `pu32Lay : Lay PU32 := .base .pu32 (.fixed 32)` with unconditional `LayOK`,
     `layEnc = BitCodec.encode`, `layWB = 0`, `laySlope = 147`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor packBits
  natToBits)
open ReductionDsl (Sig Ty AtomicSort atomicSig pqAtomicSig FinT PU32)
open SignalPqxdh.NativeCodecs (instBitCodecUInt32)

namespace Computational.Proofs.WordRAM.Native.DesSlope

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt DesPre DesPost DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (desProdP1 desProdP2 desRestoreR
  desOptArmP desSumArmP)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList Lay TagLay layEnc tagPay LayOK)
open Computational.Proofs.WordRAM.Native.Code (loopC rdBit maxCode rdNatBody rdNat rdFix putBit
  putD cpBit cpN cpFrame cpFrameLen baseFin rdBase putBit_length rdBit_length rdNat_length
  rdFix_length cpBit_length cpN_length cpFrame_length rdBase_length loopC_length)
open Computational.Proofs.WordRAM.Native.LeafSpec (rdNatT)
open Computational.Proofs.WordRAM.Native.DesI (NScratch ndesUnit ndesBool ndesNat ndesFix ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesOptCode ndesOptAlloc
  ndesOptTime ndesSum ndesSumCode ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesTag (ntagOne ntagP ntagCons ntagConsCode ntagConsAlloc
  ntagConsTime ndesTag ndesTagCode)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwP nwCode nwCode_length nw_desFOKN)
open Computational.Proofs.WordRAM.Native.DesCost (layWB wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

/-! ## 1. List-free layouts and tight slope / constant bounds -/

section Slope

variable {S : Sig}

mutual

/-- Boolean check that a layout contains no `.list` combinator. -/
@[expose] def NoListLay : {t : Ty S} → Lay t → Bool
  | _, .unit => true
  | _, .bool => true
  | _, .nat => true
  | _, .natFix _ => true
  | _, .base _ _ => true
  | _, .opt L => NoListLay L
  | _, .sum L M => NoListLay L && NoListLay M
  | _, .prod L M => NoListLay L && NoListLay M
  | _, .list _ => false
  | _, .tag T => NoListTag T

/-- Boolean check that every branch of a tag chain is list-free. -/
@[expose] def NoListTag : {t : Ty S} → TagLay t → Bool
  | _, .one L => NoListLay L
  | _, .cons L T => NoListLay L && NoListTag T

end

mutual

/-- Per-bit deserializer slope of a list-free layout (`max` across `.opt`, `.sum`, `.prod`, `.tag`). -/
@[expose] def laySlope : {t : Ty S} → Lay t → Nat
  | _, .unit => 0
  | _, .bool => 0
  | _, .nat => 33
  | _, .natFix _ => 0
  | _, .base _ _ => 65
  | _, .opt L => laySlope L
  | _, .sum L M => max (laySlope L) (laySlope M)
  | _, .prod L M => max (laySlope L) (laySlope M)
  | _, .list L => laySlope L
  | _, .tag T => max 33 (tagSlope T)

/-- Per-bit deserializer slope of a tag chain. -/
@[expose] def tagSlope : {t : Ty S} → TagLay t → Nat
  | _, .one L => laySlope L
  | _, .cons L T => max (laySlope L) (tagSlope T)

end

mutual

/-- Additive overhead constant of a list-free layout (`max` across `.sum` and `.tag`). -/
@[expose] def layConst : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 33
  | _, .natFix k => 16 * k + 9
  | _, .base _ fr => 64 * LeafSpec.Frame.size fr + 83
  | _, .opt L => layConst L + 35
  | _, .sum L M => max (layConst L) (layConst M) + 38
  | _, .prod L M => layConst L + layConst M + 12
  | _, .list L => layConst L + 47
  | _, .tag T => tagConst T + 33

/-- Additive overhead constant of a tag chain. -/
@[expose] def tagConst : {t : Ty S} → TagLay t → Nat
  | _, .one L => layConst L
  | _, .cons L T => max (layConst L) (tagConst T) + 15

end

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

mutual

/-- **Tight linear cost bound for list-free `ndes`.** -/
theorem ndes_slope_cost (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
    NoListLay L = true → ∀ v : t.denote,
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
        laySlope L * (layEnc enc L v).length + layConst L
  | _, .unit, _, _, _ => by simp [ndes, ndesUnit, laySlope, layConst]
  | _, .bool, _, _, _ => by simp [ndes, ndesBool, laySlope, layConst, layEnc]
  | _, .nat, _, _, v => by simp [ndes, ndesNat, laySlope, layConst, layEnc, rdNatT]; omega
  | _, .natFix k, _, _, _ => by simp [ndes, ndesFix, laySlope, layConst]
  | _, .base b fr, _, _, v => by
      have hw1 := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, laySlope, layConst, layEnc]
      nlinarith
  | _, .opt L, hL, hn, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, laySlope, layConst, layEnc]; omega
  | _, .opt L, hL, hn, some a => by
      have ih := ndes_slope_cost hw L hL hn a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, laySlope, layConst, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih]
  | _, .sum L M, hL, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_slope_cost hw L hL.1 hn1 a
      have hs : laySlope L ≤ max (laySlope L) (laySlope M) := le_max_left _ _
      have hc : layConst L ≤ max (layConst L) (layConst M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, laySlope, layConst, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .sum L M, hL, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_slope_cost hw M hL.2 hn2 b
      have hs : laySlope M ≤ max (laySlope L) (laySlope M) := le_max_right _ _
      have hc : layConst M ≤ max (layConst L) (layConst M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, laySlope, layConst, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .prod L M, hL, hn, v => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih1 := ndes_slope_cost hw L hL.1 hn1 v.1
      have ih2 := ndes_slope_cost hw M hL.2 hn2 v.2
      have hs1 : laySlope L ≤ max (laySlope L) (laySlope M) := le_max_left _ _
      have hs2 : laySlope M ≤ max (laySlope L) (laySlope M) := le_max_right _ _
      simp only [ndes, ndesProd, laySlope, layConst, layEnc, List.length_append] at ih1 ih2 ⊢
      nlinarith [ih1, ih2, hs1, hs2]
  | _, .list _, _, hn, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, v => by
      have ih := ntag_slope_cost hw T hL.2 hn v
      have hs1 : 33 ≤ max 33 (tagSlope T) := le_max_left _ _
      have hs2 : tagSlope T ≤ max 33 (tagSlope T) := le_max_right _ _
      simp only [ndes, ndesTag, laySlope, layConst, layEnc, rdNatT, List.length_append] at ih ⊢
      nlinarith [ih, hs1, hs2]

/-- **Tight linear cost bound for list-free `ntag`.** -/
theorem ntag_slope_cost (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
    NoListTag T = true → ∀ v : t.denote,
      (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
        tagSlope T * (tagPay enc T v).length + tagConst T
  | _, .one L, hT, hn, v => by
      have ih := ndes_slope_cost hw L hT hn v
      simpa only [ntag, ntagOne, tagSlope, tagConst, tagPay] using ih
  | _, .cons L T, hT, hn, .inl a => by
      obtain ⟨hn1, _⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ndes_slope_cost hw L hT.1 hn1 a
      have hs : laySlope L ≤ max (laySlope L) (tagSlope T) := le_max_left _ _
      have hc : layConst L ≤ max (layConst L) (tagConst T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagSlope, tagConst, tagPay] at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .cons L T, hT, hn, .inr b => by
      obtain ⟨_, hn2⟩ := Bool.and_eq_true_iff.1 hn
      have ih := ntag_slope_cost hw T hT.2 hn2 b
      have hs : tagSlope T ≤ max (laySlope L) (tagSlope T) := le_max_right _ _
      have hc : tagConst T ≤ max (layConst L) (tagConst T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagSlope, tagConst, tagPay] at ih ⊢
      nlinarith [ih, hs, hc]

end

/-! ## 2. Closed `DesFOKN` and direct `Phase.DesOK` wrapper -/

/-- Monotone time/space budget of the wrapped native deserializer of list-free `L` (including the
4-instruction phase prologue `desPrologueN`). -/
@[expose] def ndesSlopeTD {t : Ty S} (L : Lay t) (w n : Nat) : Nat :=
  (laySlope L + 2) * n + layConst L + w + 20

theorem ndesSlopeTD_mono {t : Ty S} (L : Lay t) (w : Nat) : Monotone (ndesSlopeTD L w) := by
  intro a b hab
  unfold ndesSlopeTD
  have := Nat.mul_le_mul_left (laySlope L + 2) hab
  omega

/-- Inner `DesFOKN` budget `(laySlope L + 2) * n + layConst L + w + 16` (`ndesSlopeTD - 4`). -/
@[expose] def ndesInnerTD {t : Ty S} (L : Lay t) (w n : Nat) : Nat :=
  (laySlope L + 2) * n + layConst L + w + 16

theorem ndesInnerTD_add_four {t : Ty S} (L : Lay t) (w n : Nat) :
    4 + ndesInnerTD L w n = ndesSlopeTD L w n := by
  unfold ndesInnerTD ndesSlopeTD; omega

private theorem ndes_desFOKN_budget {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (tD : Nat → Nat) (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hB : ∀ n, (laySlope L + 2) * n + layConst L + w + 16 ≤ tD n)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t tD In :=
  nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => by
      obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
      have := ndes_slope_cost (enc := enc) hw L hL hn v
      have := hB (layEnc enc L v).length
      exact ⟨rfl, hl, hvf, by nlinarith⟩) hc

/-- **`ndes` meets `DesFOKN` with tight slope budget `ndesInnerTD L w` (hence `ndesSlopeTD L w`).** -/
theorem ndes_desFOKN_inner {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesInnerTD L w) In :=
  ndes_desFOKN_budget L hL hn hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep hIn
    (fun _ => le_rfl) hc

/-- **`ndes` meets `DesFOKN` with `ndesSlopeTD L w`.** -/
theorem ndes_desFOKN_slope {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesSlopeTD L w) In :=
  ndes_desFOKN_budget L hL hn hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep hIn
    (fun _ => by unfold ndesSlopeTD; omega) hc

/-- 4-instruction phase deserializer prologue for `DesFOKN` (`regC := 1`, `regT := mem[0]`,
`rZ := 0` as bit offset `0`). -/
@[expose] def desPrologueN : List (RAMInstr numRegs) :=
  [.const regC 1, .const regT 0, .load regT regT, .const rZ 0]

theorem desPrologueN_length : desPrologueN.length = 4 := rfl

theorem desPrologueN_exec (c : RAMCfg numRegs) :
    (execs desPrologueN c).data.regs regC = 1 ∧
    (execs desPrologueN c).data.regs regT = c.data.mem 0 ∧
    (execs desPrologueN c).data.regs rZ = 0 ∧
    (execs desPrologueN c).data.regs regHp = c.data.regs regHp ∧
    (execs desPrologueN c).data.regs regSt = c.data.regs regSt ∧
    (execs desPrologueN c).data.mem = c.data.mem := by
  simp +decide [desPrologueN, execs, exec, MainSecurity.RAMData.set, Function.update,
    regC, regT, rZ, regHp, regSt]

theorem nwRegs_regC_rZ : NwRegs regC rZ :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem regX_ne_regHp : regX ≠ regHp := by decide

theorem keep_regSt (i : Fin numRegs) (hi : i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  subst hi
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Generic `DesFOKN` → `Phase.DesOK` wrapper using `desPrologueN` (`pre = []`). -/
theorem DesFOKN.toDesOK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop}
    (hpro : BlockAt p o desPrologueN)
    (h : DesFOKN (spec := spec) w M enc p (o + 4) len HB regC rZ regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → 4 + tD bs.length ≤ T) :
    DesOK (spec := spec) w M enc p o (4 + len) HB T t In := by
  intro bs v hin
  obtain ⟨g, hg⟩ := h [] bs v hin
  have hTb := hT bs v hin
  have hA := block_mono (straight_spec (spec := spec) w M p desPrologueN o hpro)
    (Pre' := DesPre w HB T bs)
    (Post' := fun c c' => c' = execs desPrologueN c ∧ DesPre w HB T bs c)
    (fun c _ hc => by
      have h1 : Fits w 1 :=
        Compile.Phase.fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc.2.2.2.2
      have h0 : Fits w 0 := Compile.Phase.fits_mono (Nat.zero_le 1) h1
      simp +decide [desPrologueN, SafeAll, Safe, h0, h1])
    (fun _ _ _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq hA hg ?_) (fun _ _ h => h) ?_ hTb⟩
  · rintro c - - - ⟨-, hm, hpk, h0, hHB, hF⟩
    obtain ⟨hC, hTr, hZ0, hHp, -, hmem⟩ := desPrologueN_exec c
    refine ⟨hZ0, ?_, ?_, ?_, h0, by omega, Compile.Phase.fits_mono (by omega) hF⟩
    · rw [hTr, hm 0 (by omega)]; rfl
    · intro k hk
      simp only [List.nil_append] at hk ⊢
      rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]
      simp [List.getElem?_eq_getElem hk]
    · simp only [List.nil_append]
      rw [hC, hHp]; omega
  · rintro c c'' - - - ⟨⟨-, -⟩, rfl, hR, hle, hle', hbelow, -, hK⟩
    obtain ⟨-, -, -, hHp, hSt, hmem⟩ := desPrologueN_exec c
    refine ⟨hR, by omega, by omega, fun a ha => ?_, by rw [hK _ hst, hSt]⟩
    rw [hbelow a (by omega), hmem]

/-- Complete phase deserializer block `desPrologueN ++ nwCode (ndes w enc hw L hL) regC rZ regX (o + 4)`. -/
@[expose] def ndesPhaseCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologueN ++ nwCode (ndes w enc hw L hL) regC rZ regX (o + 4)

theorem ndesPhaseCode_length (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) :
    (ndesPhaseCode w enc hw L hL o).length = 13 + (ndes w enc hw L hL).len := by
  simp [ndesPhaseCode, desPrologueN, nwCode_length]; omega

/-- **Direct `Phase.DesOK` for `ndesPhaseCode` on any list-free layout `L` with budget `T`
covering `ndesSlopeTD L w |bs|`.** -/
theorem ndesPhase_desOK {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      ndesSlopeTD L w bs.length ≤ T)
    (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    DesOK (spec := spec) w M enc p o (13 + (ndes w enc hw L hL).len) HB T t In := by
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  have hinner := ndes_desFOKN_inner (spec := spec) L hL hn hw M p (o + 4) HB regC rZ regT regX
    (· = regSt) In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs v hv => by obtain ⟨h1, h2, h3, -⟩ := hIn bs v hv; exact ⟨h1, h2, h3⟩) hnw
  have hd := DesFOKN.toDesOK hpro hinner rfl (fun bs v hv => by
    rw [ndesInnerTD_add_four]
    exact (hIn bs v hv).2.2.2)
  rwa [show 4 + (8 + (ndes w enc hw L hL).len + 1) = 13 + (ndes w enc hw L hL).len by omega] at hd

end Slope

/-! ## 3. Static instruction count (`layDesLenN`) and `SmallP N` for all `NoListLay` layouts -/

section SmallPAndLen

variable {S : Sig}

/-- Largest fixed chunk width occurring inside a `Frame`. -/
@[expose] def frameMaxK : Frame → Nat
  | .fixed k => k
  | .listFixed k => k
  | .seq f g => max (frameMaxK f) (frameMaxK g)

mutual

/-- Largest fixed-width constant (`natFix k` or `Frame` chunk width) inside `L`. -/
@[expose] def layMaxK : {t : Ty S} → Lay t → Nat
  | _, .unit => 0
  | _, .bool => 1
  | _, .nat => 0
  | _, .natFix k => k
  | _, .base _ fr => frameMaxK fr
  | _, .opt L => max 1 (layMaxK L)
  | _, .sum L M => max 1 (max (layMaxK L) (layMaxK M))
  | _, .prod L M => max (layMaxK L) (layMaxK M)
  | _, .list L => layMaxK L
  | _, .tag T => tagMaxK T

/-- Largest fixed-width constant inside a tag chain `T`. -/
@[expose] def tagMaxK : {t : Ty S} → TagLay t → Nat
  | _, .one L => layMaxK L
  | _, .cons L T => max (layMaxK L) (tagMaxK T)

end

mutual

/-- Static instruction count `(ndes w enc hw L hL).len` on `NoListLay` layouts (independent of `w`
and `hw`). -/
@[expose] def layDesLenN : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 17
  | _, .nat => 49
  | _, .natFix _ => 17
  | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (layDesLenN L + 2)) + 2 + 1)
  | _, .sum L M => 16 + ((7 + (layDesLenN M + 2)) + 2 + (7 + (layDesLenN L + 2)))
  | _, .prod L M => 6 + (layDesLenN L + (1 + (layDesLenN M + 2)))
  | _, .list _ => 0
  | _, .tag T => 48 + 1 + tagDesLenN T

/-- Static instruction count `(ntag w enc hw T hT).len` on `NoListTag` tag chains. -/
@[expose] def tagDesLenN : {t : Ty S} → TagLay t → Nat
  | _, .one L => layDesLenN L
  | _, .cons L T => (8 + (tagDesLenN T + 2)) + 2 + (7 + (layDesLenN L + 2))

end

/-- Static instruction count of `ndesPhaseCode`: `13 + layDesLenN L`. -/
@[expose] def layPhaseDesLen {t : Ty S} (L : Lay t) : Nat := 13 + layDesLenN L

mutual

theorem ndes_len_eq_layDesLenN {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L),
      NoListLay L = true → (ndes w enc hw L hL).len = layDesLenN L
  | _, .unit, _, _ => rfl
  | _, .bool, _, _ => rfl
  | _, .nat, _, _ => rfl
  | _, .natFix _, _, _ => rfl
  | _, .base _ _, _, _ => rfl
  | _, .opt L, hL, hn => by
      simp only [ndes, ndesOpt, layDesLenN, ndes_len_eq_layDesLenN enc hw L hL hn]
  | _, .sum L M, hL, hn => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ndes, ndesSum, layDesLenN, ndes_len_eq_layDesLenN enc hw L hL.1 h1,
        ndes_len_eq_layDesLenN enc hw M hL.2 h2]
  | _, .prod L M, hL, hn => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ndes, ndesProd, layDesLenN, ndes_len_eq_layDesLenN enc hw L hL.1 h1,
        ndes_len_eq_layDesLenN enc hw M hL.2 h2]
  | _, .list _, _, hn => Bool.noConfusion hn
  | _, .tag T, hL, hn => by
      simp only [ndes, ndesTag, layDesLenN, ntag_len_eq_tagDesLenN enc hw T hL.2 hn]

theorem ntag_len_eq_tagDesLenN {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T),
      NoListTag T = true → (ntag w enc hw T hT).len = tagDesLenN T
  | _, .one L, hT, hn => ndes_len_eq_layDesLenN enc hw L hT hn
  | _, .cons L T, hT, hn => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ntag, ntagCons, tagDesLenN, ndes_len_eq_layDesLenN enc hw L hT.1 h1,
        ntag_len_eq_tagDesLenN enc hw T hT.2 h2]

end

theorem ndesPhaseCode_len_eq {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (o : Nat) :
    (ndesPhaseCode w enc hw L hL o).length = layPhaseDesLen L := by
  rw [ndesPhaseCode_length, ndes_len_eq_layDesLenN enc hw L hL hn]; rfl

private theorem sp_iteC' {N o lE lT : Nat} {cnd : MainSecurity.RAMCond numRegs}
    {E T : Nat → List (RAMInstr numRegs)}
    (hEl : (E (o + 1)).length = lE) (hTl : (T (o + lE + 2)).length = lT)
    (ho : o + (lE + 2 + lT) ≤ N)
    (hE : SmallP N (E (o + 1))) (hT : SmallP N (T (o + lE + 2))) :
    SmallP N (iteC cnd o E T) := by
  change SmallP N (.branch cnd (o + (E (o + 1)).length + 2) :: (E (o + 1) ++
    .jump (o + ((E (o + 1)).length + 2 + (T (o + (E (o + 1)).length + 2)).length)) ::
    T (o + (E (o + 1)).length + 2)))
  rw [hEl, hTl]
  refine ⟨by simp [SmallF]; omega, ?_⟩
  rw [smallP_append]
  exact ⟨hE, by simp [SmallF]; omega, hT⟩

private theorem sp_loopC' {N o lB : Nat} {cnd : MainSecurity.RAMCond numRegs}
    {B : Nat → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

private theorem sp_rdBit' (N : Nat) (rb rc : Fin numRegs) : SmallP N (rdBit rb rc) := by
  simp [rdBit, SmallP, SmallF]

private theorem sp_putBit' {N o : Nat} (rb rk : Fin numRegs) (e : Bool)
    (ho : o + ((if e then 1 else 0) + 11) ≤ N) : SmallP N (putBit rb rk e o) := by
  cases e <;>
    { simp [putBit, iteC, SmallP, SmallF] at ho ⊢
      omega }

private theorem sp_rdFix' {N k o : Nat} (hk : k ≤ N) (ho : o + 16 ≤ N) :
    SmallP N (rdFix k o) := by
  unfold rdFix
  simp only [smallP_append]
  refine ⟨by simp [SmallP, SmallF]; omega, ?_⟩
  refine sp_loopC' (lB := 11) (by simp) (by omega) ?_
  simp only [smallP_append]
  exact ⟨sp_rdBit' N rC rSB, by simp [SmallP, SmallF]⟩

private theorem sp_rdNat' {N o : Nat} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩,
    sp_rdBit' N rC rSB⟩, ?_, sp_rdBit' N rC rSB⟩
  have hbodyL : ∀ o', (rdNatBody o').length = 24 := by
    intro o'; simp [rdNatBody, iteC]
  refine sp_loopC' (lB := 24) (hbodyL _) (by omega) ?_
  unfold rdNatBody
  simp only [smallP_append]
  refine ⟨sp_rdBit' N rC rSB, ?_, by simp [SmallF], sp_rdBit' N rC rSB⟩
  refine sp_iteC' (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega) ?_
    (by simp [SmallP, SmallF])
  exact sp_iteC' (lE := 1) (lT := 0) rfl rfl (by omega)
    (by simp [SmallP, SmallF]) trivial

private theorem sp_cpN' {N o : Nat} (ho : o + 23 ≤ N) : SmallP N (cpN o) := by
  unfold cpN
  refine sp_loopC' (lB := 21) (by simp [cpBit_length]) (by omega) ?_
  simp only [smallP_append, cpBit]
  exact ⟨⟨sp_rdBit' N rC rSB, sp_putBit' regHp rI true (by simpa using by omega)⟩,
    by simp [SmallP, SmallF]⟩

theorem sp_cpFrame {N : Nat} : ∀ (fr : Frame) (o : Nat),
    frameMaxK fr ≤ N → o + cpFrameLen fr ≤ N → SmallP N (cpFrame fr o)
  | .fixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      unfold cpFrame
      exact ⟨by simp [SmallF]; omega, sp_cpN' (by omega)⟩
  | .listFixed k, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      have hflag : ∀ o', o' + 21 ≤ N →
          SmallP N (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))) := by
        intro o' ho'
        rw [smallP_append]
        exact ⟨sp_rdBit' N rC rSB, trivial, sp_putBit' regHp rI true (by simpa using by omega)⟩
      have hflL : ∀ o', (rdBit rC rSB ++ (RAMInstr.copy rN rT :: putD (o' + 9))).length = 21 := by
        intro o'; simp [putD, putBit_length]
      unfold cpFrame
      dsimp only
      rw [smallP_append]
      refine ⟨hflag o (by omega), ?_⟩
      rw [hflL o]
      refine sp_loopC' (lB := 45)
        (by simp [cpN_length, putD, putBit_length]) (by omega) ?_
      rw [smallP_append]
      refine ⟨⟨by simp [SmallF]; omega, sp_cpN' (by omega)⟩, ?_⟩
      rw [cpN_length]
      exact hflag _ (by omega)
  | .seq f g, o, hk, ho => by
      simp only [frameMaxK, cpFrameLen] at hk ho
      unfold cpFrame
      rw [smallP_append, cpFrame_length]
      exact ⟨sp_cpFrame f o (le_of_max_le_left hk) (by omega),
        sp_cpFrame g (o + cpFrameLen f) (le_of_max_le_right hk) (by omega)⟩

theorem sp_rdBase {N : Nat} (fr : Frame) (o : Nat) (hk : frameMaxK fr ≤ N)
    (ho : o + (cpFrameLen fr + 8) ≤ N) : SmallP N (rdBase fr o) := by
  unfold rdBase
  refine ⟨by simp [SmallF], ?_⟩
  rw [smallP_append]
  exact ⟨sp_cpFrame fr (o + 1) hk (by omega), by simp [baseFin, SmallP, SmallF]⟩

mutual

/-- **`SmallP N` for `ndes` on every list-free layout `L` once `1 ≤ N`, `layMaxK L ≤ N`, and
`o + len ≤ N`.** -/
theorem sp_ndes_noList {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (h1 : 1 ≤ N) :
    ∀ {t : Ty S} (L : Lay t) (hL : LayW w L), NoListLay L = true → layMaxK L ≤ N →
      ∀ o, o + (ndes w enc hw L hL).len ≤ N → SmallP N ((ndes w enc hw L hL).code o)
  | _, .unit, _, _, _, _, _ => by simp [ndes, ndesUnit, SmallP, SmallF]
  | _, .bool, _, _, _, o, ho => by
      simp only [ndes, ndesBool, smallP_append] at ho ⊢
      exact ⟨sp_rdFix' h1 (by omega), by simp [SmallP, SmallF]⟩
  | _, .nat, _, _, _, o, ho => by
      simp only [ndes, ndesNat, smallP_append] at ho ⊢
      exact ⟨sp_rdNat' (by omega), by simp [SmallP, SmallF]⟩
  | _, .natFix k, _, _, hk, o, ho => by
      simp only [ndes, ndesFix, layMaxK, smallP_append] at hk ho ⊢
      exact ⟨sp_rdFix' hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .base b fr, _, _, hk, o, ho => by
      simp only [ndes, ndesBase, layMaxK, smallP_append] at hk ho ⊢
      exact ⟨sp_rdBase fr o hk (by omega), by simp [SmallP, SmallF]⟩
  | _, .opt L, hL, hn, hk, o, ho => by
      simp only [ndes, ndesOpt, ndesOptCode, layMaxK, smallP_append] at hk ho ⊢
      refine ⟨sp_rdFix' h1 (by omega), sp_iteC' (lE := 5 + ((ndes w enc hw L hL).len + 2)) (lT := 1)
        (by simp [desOptArmP, desRestoreR, (ndes w enc hw L hL).code_length]; omega) rfl (by omega) ?_
        (by simp [SmallP, SmallF])⟩
      simp only [smallP_append]
      exact ⟨by simp [desOptArmP, SmallP, SmallF],
        sp_ndes_noList enc hw h1 L hL hn (le_of_max_le_right hk) _ (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .sum L M, hL, hn, hk, o, ho => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ndes, ndesSum, ndesSumCode, layMaxK, smallP_append] at hk ho ⊢
      have hkLM := le_of_max_le_right hk
      refine ⟨sp_rdFix' h1 (by omega), sp_iteC' (lE := 7 + ((ndes w enc hw M hL.2).len + 2))
        (lT := 7 + ((ndes w enc hw L hL.1).len + 2))
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw M hL.2).code_length]; omega)
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw L hL.1).code_length]; omega) (by omega) ?_ ?_⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_noList enc hw h1 M hL.2 hn2 (le_of_max_le_right hkLM) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_noList enc hw h1 L hL.1 hn1 (le_of_max_le_left hkLM) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .prod L M, hL, hn, hk, o, ho => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ndes, ndesProd, layMaxK, smallP_append] at hk ho ⊢
      exact ⟨by simp [desProdP1, SmallP, SmallF],
        sp_ndes_noList enc hw h1 L hL.1 hn1 (le_of_max_le_left hk) _ (by omega),
        by simp [desProdP2, SmallP, SmallF],
        sp_ndes_noList enc hw h1 M hL.2 hn2 (le_of_max_le_right hk) _ (by omega),
        by simp [desRestoreR, SmallP, SmallF]⟩
  | _, .list _, _, hn, _, _, _ => Bool.noConfusion hn
  | _, .tag T, hL, hn, hk, o, ho => by
      simp only [ndes, ndesTag, ndesTagCode, layMaxK, smallP_append] at hk ho ⊢
      exact ⟨sp_rdNat' (by omega), by simp [SmallP, SmallF],
        sp_ntag_noList enc hw h1 T hL.2 hn hk _ (by omega)⟩

/-- **`SmallP N` for `ntag` on every list-free tag chain `T`.** -/
theorem sp_ntag_noList {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (h1 : 1 ≤ N) :
    ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T), NoListTag T = true → tagMaxK T ≤ N →
      ∀ o, o + (ntag w enc hw T hT).len ≤ N → SmallP N ((ntag w enc hw T hT).code o)
  | _, .one L, hT, hn, hk, o, ho => sp_ndes_noList enc hw h1 L hT hn hk o ho
  | _, .cons L T, hT, hn, hk, o, ho => by
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn
      simp only [ntag, ntagCons, ntagConsCode, tagMaxK] at hk ho ⊢
      refine sp_iteC' (lE := 8 + ((ntag w enc hw T hT.2).len + 2))
        (lT := 7 + ((ndes w enc hw L hT.1).len + 2))
        (by simp [ntagP, desSumArmP, desRestoreR, (ntag w enc hw T hT.2).code_length]; omega)
        (by simp [desSumArmP, desRestoreR, (ndes w enc hw L hT.1).code_length]; omega) (by omega) ?_ ?_
      · simp only [smallP_append]
        exact ⟨by simp [ntagP, desSumArmP, SmallP, SmallF],
          sp_ntag_noList enc hw h1 T hT.2 hn2 (le_of_max_le_right hk) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩
      · simp only [smallP_append]
        exact ⟨by simp [desSumArmP, SmallP, SmallF],
          sp_ndes_noList enc hw h1 L hT.1 hn1 (le_of_max_le_left hk) _ (by omega),
          by simp [desRestoreR, SmallP, SmallF]⟩

end

theorem sp_nwCode_noList {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (inp off dstR : Fin numRegs) (o : Nat)
    (ho : o + (8 + layDesLenN L + 1) ≤ N) :
    SmallP N (nwCode (ndes w enc hw L hL) inp off dstR o) := by
  have h1 : 1 ≤ N := by omega
  have hlen := ndes_len_eq_layDesLenN enc hw L hL hn
  unfold nwCode
  simp only [smallP_append]
  refine ⟨?_, sp_ndes_noList enc hw h1 L hL hn hk (o + 8) (by omega), by simp [SmallP, SmallF]⟩
  simp only [nwP, SmallP, SmallF, and_true, true_and]
  omega

theorem sp_ndesPhaseCode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (o : Nat) (ho : o + layPhaseDesLen L ≤ N) :
    SmallP N (ndesPhaseCode w enc hw L hL o) := by
  have h1 : 1 ≤ N := by omega
  unfold ndesPhaseCode
  rw [smallP_append]
  refine ⟨by simp [desPrologueN, SmallP, SmallF]; omega, ?_⟩
  exact sp_nwCode_noList enc hw hwN L hL hn hk regC rZ regX (o + 4)
    (by unfold layPhaseDesLen at ho; omega)

end SmallPAndLen

/-! ## 4. Unconditional `Frame` layouts for `Fin m` (`finLay`) and `UInt32` (`pu32Lay`) -/

section FinAndPU32

private theorem flatMap_true_pair_append_false : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]) ++ [false] = encList id (bs.map fun b => [b])
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, encList, id_eq]
      rw [flatMap_true_pair_append_false bs]

/-- Every framed `Nat` encoding `BitCodec.encode n` has shape `Frame.seq (.listFixed 1) (.fixed 1)`
unconditionally! -/
theorem nat_encode_frameOK (n : Nat) :
    (Frame.seq (.listFixed 1) (.fixed 1)).OK (BitCodec.encode n) := by
  change ∃ b₁ b₂, ((natToBits n).flatMap fun b => [true, b]) ++ [false, false] = b₁ ++ b₂ ∧
    (Frame.listFixed 1).OK b₁ ∧ (Frame.fixed 1).OK b₂
  refine ⟨((natToBits n).flatMap fun b => [true, b]) ++ [false], [false], ?_, ?_, rfl⟩
  · simp [List.append_assoc]
  · refine ⟨(natToBits n).map fun b => [b], ?_, flatMap_true_pair_append_false (natToBits n)⟩
    intro c hc
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc
    rfl

/-- Native layout of `FinT m` (`.base (.fin m)`) over `atomicSig ℓ Pt`. -/
@[expose] def finLayGen {ℓ : ℕ} {Pt : Type} (m : Nat) :
    Lay (S := atomicSig ℓ Pt) (.base (AtomicSort.fin m)) :=
  Lay.base (S := atomicSig ℓ Pt) (AtomicSort.fin m) (.seq (.listFixed 1) (.fixed 1))

/-- Native layout of `FinT m` over `pqAtomicSig`. -/
abbrev finLay (m : Nat) : Lay (S := pqAtomicSig) (FinT m) :=
  finLayGen (ℓ := 0) (Pt := Empty) m

@[simp] theorem fin_layEnc (m : Nat) (i : Fin m) :
    layEnc (sEnc (S := pqAtomicSig)) (finLay m) i = BitCodec.encode i := by
  simp only [finLay, finLayGen, layEnc]; rfl

theorem fin_layOK (m : Nat) (i : Fin m) :
    LayOK (sEnc (S := pqAtomicSig)) (finLay m) i := by
  simp only [finLay, finLayGen, LayOK]
  exact nat_encode_frameOK i.val

@[simp] theorem fin_layWB (m : Nat) : layWB (finLay m) = 0 := rfl
@[simp] theorem fin_noList (m : Nat) : NoListLay (finLay m) = true := rfl
@[simp] theorem fin_laySlope (m : Nat) : laySlope (finLay m) = 65 := rfl
@[simp] theorem fin_layConst (m : Nat) : layConst (finLay m) = 211 := rfl
@[simp] theorem fin_layMaxK (m : Nat) : layMaxK (finLay m) = 1 := rfl

/-- Native layout of `PU32` (`.base .pu32`) over `atomicSig ℓ Pt`. -/
@[expose] def pu32LayGen {ℓ : ℕ} {Pt : Type} : Lay (S := atomicSig ℓ Pt) (.base AtomicSort.pu32) :=
  Lay.base (S := atomicSig ℓ Pt) AtomicSort.pu32 (.fixed 32)

/-- Native layout of `PU32` over `pqAtomicSig`. -/
abbrev pu32Lay : Lay (S := pqAtomicSig) PU32 :=
  pu32LayGen (ℓ := 0) (Pt := Empty)

@[simp] theorem pu32_layEnc (x : UInt32) :
    layEnc (sEnc (S := pqAtomicSig)) pu32Lay x =
      @BitCodec.encode UInt32 instBitCodecUInt32 x := by
  simp only [pu32Lay, pu32LayGen, layEnc]; rfl

theorem pu32_encode_length (x : UInt32) :
    (sEnc (S := pqAtomicSig) AtomicSort.pu32 x).length = 32 := by
  change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length = 32
  exact List.length_ofFn

theorem pu32_layOK (x : UInt32) :
    LayOK (sEnc (S := pqAtomicSig)) pu32Lay x := by
  simp only [pu32Lay, pu32LayGen, LayOK]
  exact pu32_encode_length x

@[simp] theorem pu32_layWB : layWB pu32Lay = 0 := rfl
@[simp] theorem pu32_noList : NoListLay pu32Lay = true := rfl
@[simp] theorem pu32_laySlope : laySlope pu32Lay = 65 := rfl
@[simp] theorem pu32_layConst : layConst pu32Lay = 147 := rfl
@[simp] theorem pu32_layMaxK : layMaxK pu32Lay = 32 := rfl

end FinAndPU32

end Computational.Proofs.WordRAM.Native.DesSlope
