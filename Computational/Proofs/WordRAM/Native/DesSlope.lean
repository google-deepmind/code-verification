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
import Computational.Proofs.WordRAM.Compile.CodecSchema.Sound

/-! # Tight linear deserializer slope (`laySlope` / `layConst`), `Phase.DesOK` wrapper, and `Fin`/`UInt32` layouts -/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits natToBits)
open ReductionDsl (Sig Ty AtomicSort atomicSig pqAtomicSig FinT PU32)
open SignalPqxdh.NativeCodecs (instBitCodecUInt32)

namespace Computational.Proofs.WordRAM.Native.DesSlope

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt DesPre DesOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rC rONE rZ rWR)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList Lay TagLay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Code (cpFrame cpFrameLen rdBase)
open Computational.Proofs.WordRAM.Native.DesI (NScratch)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwCode nwCode_length nw_desFOKN)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Schema (WireSchema TagSchema
  compileDesNode compileDesCode compileDesPhaseCode compileDesNode_len
  sp_compileDesNode sp_compileDesCode sp_compileDesPhaseCode)
open Computational.Proofs.WordRAM.Compile.CodecSchema.Sound (compileDesNode_slope_cost)

section Slope
variable {S : Sig}

mutual
@[expose] def NoListLay : {t : Ty S} → Lay t → Bool
  | _, .unit | _, .bool | _, .nat | _, .natFix _ | _, .base _ _ => true
  | _, .opt L => NoListLay L
  | _, .sum L M | _, .prod L M => NoListLay L && NoListLay M
  | _, .list _ => false
  | _, .tag T => NoListTag T

@[expose] def NoListTag : {t : Ty S} → TagLay t → Bool
  | _, .one L => NoListLay L
  | _, .cons L T => NoListLay L && NoListTag T
end

mutual
@[expose] def laySlope : {t : Ty S} → Lay t → Nat
  | _, .unit | _, .bool | _, .natFix _ => 0
  | _, .nat => 33
  | _, .base _ _ => 65
  | _, .opt L | _, .list L => laySlope L
  | _, .sum L M | _, .prod L M => max (laySlope L) (laySlope M)
  | _, .tag T => max 33 (tagSlope T)

@[expose] def tagSlope : {t : Ty S} → TagLay t → Nat
  | _, .one L => laySlope L
  | _, .cons L T => max (laySlope L) (tagSlope T)
end

mutual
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

@[expose] def tagConst : {t : Ty S} → TagLay t → Nat
  | _, .one L => layConst L
  | _, .cons L T => max (layConst L) (tagConst T) + 15
end

@[expose] def frameMaxK : Frame → Nat
  | .fixed k => k
  | .listFixed k => k
  | .seq f g => max (frameMaxK f) (frameMaxK g)

private theorem frameMaxK_eq : ∀ fr : Frame, frameMaxK fr = Compile.CodecSchema.Schema.frameMaxK fr
  | .fixed _ | .listFixed _ => rfl
  | .seq f g => by simp [frameMaxK, Compile.CodecSchema.Schema.frameMaxK, frameMaxK_eq f, frameMaxK_eq g]

mutual
@[expose] def layMaxK : {t : Ty S} → Lay t → Nat
  | _, .unit | _, .nat => 0
  | _, .bool => 1
  | _, .natFix k => k
  | _, .base _ fr => frameMaxK fr
  | _, .opt L => max 1 (layMaxK L)
  | _, .sum L M => max 1 (max (layMaxK L) (layMaxK M))
  | _, .prod L M => max (layMaxK L) (layMaxK M)
  | _, .list L => layMaxK L
  | _, .tag T => tagMaxK T

@[expose] def tagMaxK : {t : Ty S} → TagLay t → Nat
  | _, .one L => layMaxK L
  | _, .cons L T => max (layMaxK L) (tagMaxK T)
end

mutual
@[expose] def layDesLenN : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool | _, .natFix _ => 17
  | _, .nat => 49
  | _, .base _ fr => (cpFrameLen fr + 8) + 1
  | _, .opt L => 16 + ((5 + (layDesLenN L + 2)) + 2 + 1)
  | _, .sum L M => 16 + ((7 + (layDesLenN M + 2)) + 2 + (7 + (layDesLenN L + 2)))
  | _, .prod L M => 6 + (layDesLenN L + (1 + (layDesLenN M + 2)))
  | _, .list _ => 0
  | _, .tag T => 48 + 1 + tagDesLenN T

@[expose] def tagDesLenN : {t : Ty S} → TagLay t → Nat
  | _, .one L => layDesLenN L
  | _, .cons L T => (8 + (tagDesLenN T + 2)) + 2 + (7 + (layDesLenN L + 2))
end

@[expose] def layPhaseDesLen {t : Ty S} (L : Lay t) : Nat := 13 + layDesLenN L

mutual
private def layToSchema : {t : Ty S} → Lay t → WireSchema S t
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .natFix k => .fixed k
  | _, .base b fr => .blob b fr
  | _, .opt L => .opt (layToSchema L)
  | _, .sum L M => .sum (layToSchema L) (layToSchema M)
  | _, .prod L M => .prod (layToSchema L) (layToSchema M)
  | _, .list L => .list (layToSchema L)
  | _, .tag T => .tagged (tagToSchema T)

private def tagToSchema : {t : Ty S} → TagLay t → TagSchema S t
  | _, .one L => .one (layToSchema L)
  | _, .cons L T => .cons (layToSchema L) (tagToSchema T)
end

mutual
private theorem layToSchema_props : ∀ {t : Ty S} (L : Lay t),
    (layToSchema L).toLay = L ∧ (layToSchema L).noList = NoListLay L ∧
    (layToSchema L).desSlope = laySlope L ∧ (layToSchema L).desConst = layConst L ∧
    (NoListLay L = true → (layToSchema L).desLen = layDesLenN L ∧ (layToSchema L).desMaxK = layMaxK L)
  | _, .unit | _, .bool | _, .nat | _, .natFix _ => ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | _, .base _ fr => ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, (frameMaxK_eq fr).symm⟩⟩
  | _, .opt L => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := layToSchema_props L
      exact ⟨by simp [layToSchema, WireSchema.toLay, h1], h2, h3, by simp [layToSchema, WireSchema.desConst, layConst, h4],
        fun hn => let ⟨a, b⟩ := h5 hn; ⟨by simp [layToSchema, WireSchema.desLen, layDesLenN, a], by simp [layToSchema, WireSchema.desMaxK, layMaxK, b]⟩⟩
  | _, .sum L M | _, .prod L M => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := layToSchema_props L; obtain ⟨g1, g2, g3, g4, g5⟩ := layToSchema_props M
      refine ⟨by simp [layToSchema, WireSchema.toLay, h1, g1], by simp [layToSchema, WireSchema.noList, NoListLay, h2, g2],
        by simp [layToSchema, WireSchema.desSlope, laySlope, h3, g3], by simp [layToSchema, WireSchema.desConst, layConst, h4, g4], fun hn => ?_⟩
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn; obtain ⟨a1, b1⟩ := h5 hn1; obtain ⟨a2, b2⟩ := g5 hn2
      exact ⟨by simp [layToSchema, WireSchema.desLen, layDesLenN, a1, a2], by simp [layToSchema, WireSchema.desMaxK, layMaxK, b1, b2]⟩
  | _, .list L => by
      obtain ⟨h1, _, h3, h4, _⟩ := layToSchema_props L
      exact ⟨by simp [layToSchema, WireSchema.toLay, h1], rfl, h3, by simp [layToSchema, WireSchema.desConst, layConst, h4], fun hn => Bool.noConfusion hn⟩
  | _, .tag T => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := tagToSchema_props T
      exact ⟨by simp [layToSchema, WireSchema.toLay, h1], h2, by simp [layToSchema, WireSchema.desSlope, laySlope, h3],
        by simp [layToSchema, WireSchema.desConst, layConst, h4], fun hn => let ⟨a, b⟩ := h5 hn; ⟨by simp [layToSchema, WireSchema.desLen, layDesLenN, a], b⟩⟩

private theorem tagToSchema_props : ∀ {t : Ty S} (T : TagLay t),
    (tagToSchema T).toLay = T ∧ (tagToSchema T).noList = NoListTag T ∧
    (tagToSchema T).desSlope = tagSlope T ∧ (tagToSchema T).desConst = tagConst T ∧
    (NoListTag T = true → (tagToSchema T).desLen = tagDesLenN T ∧ (tagToSchema T).desMaxK = tagMaxK T)
  | _, .one L => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := layToSchema_props L
      exact ⟨by simp [tagToSchema, TagSchema.toLay, h1], h2, h3, h4, h5⟩
  | _, .cons L T => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := layToSchema_props L; obtain ⟨g1, g2, g3, g4, g5⟩ := tagToSchema_props T
      refine ⟨by simp [tagToSchema, TagSchema.toLay, h1, g1], by simp [tagToSchema, TagSchema.noList, NoListTag, h2, g2],
        by simp [tagToSchema, TagSchema.desSlope, tagSlope, h3, g3], by simp [tagToSchema, TagSchema.desConst, tagConst, h4, g4], fun hn => ?_⟩
      obtain ⟨hn1, hn2⟩ := Bool.and_eq_true_iff.1 hn; obtain ⟨a1, b1⟩ := h5 hn1; obtain ⟨a2, b2⟩ := g5 hn2
      exact ⟨by simp [tagToSchema, TagSchema.desLen, tagDesLenN, a1, a2], by simp [tagToSchema, TagSchema.desMaxK, tagMaxK, b1, b2]⟩
end

private theorem of_schema_eq {w : Nat} {t : Ty S} {s : WireSchema S t} {L : Lay t}
    (e : s.toLay = L) (hL : LayW w L) (P : ∀ L' : Lay t, LayW w L' → Prop)
    (h : P s.toLay ((s.wf_iff_layW w).1 ((s.wf_iff_layW w).2 (e.symm ▸ hL)))) : P L hL := by subst e; exact h

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem ndes_slope_cost (hw : 0 < w) {t : Ty S} (L : Lay t) (hL : LayW w L)
    (hn : NoListLay L = true) (v : t.denote) :
    (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤ laySlope L * (layEnc enc L v).length + layConst L := by
  obtain ⟨h1, h2, h3, h4, _⟩ := layToSchema_props L
  refine of_schema_eq h1 hL (fun L' hL' => (ndes w enc hw L' hL').alloc v + (ndes w enc hw L' hL').time v ≤ laySlope L * (layEnc enc L' v).length + layConst L) ?_
  have hc := compileDesNode_slope_cost (enc := enc) hw (layToSchema L) (((layToSchema L).wf_iff_layW w).2 (h1.symm ▸ hL)) (h2.trans hn) v
  rwa [h3, h4, WireSchema.encode_eq_layEnc] at hc

@[expose] def ndesSlopeTD {t : Ty S} (L : Lay t) (w n : Nat) : Nat := (laySlope L + 2) * n + layConst L + w + 20

theorem ndesSlopeTD_mono {t : Ty S} (L : Lay t) (w : Nat) : Monotone (ndesSlopeTD L w) :=
  fun _ _ hab => by unfold ndesSlopeTD; have := Nat.mul_le_mul_left (laySlope L + 2) hab; omega

@[expose] def ndesInnerTD {t : Ty S} (L : Lay t) (w n : Nat) : Nat := (laySlope L + 2) * n + layConst L + w + 16

theorem ndesInnerTD_add_four {t : Ty S} (L : Lay t) (w n : Nat) : 4 + ndesInnerTD L w n = ndesSlopeTD L w n := by
  unfold ndesInnerTD ndesSlopeTD; omega

private theorem ndes_desFOKN_budget {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (tD : Nat → Nat) (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hB : ∀ n, (laySlope L + 2) * n + layConst L + w + 16 ≤ tD n)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR Keep t tD In :=
  nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => by
      obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
      have := ndes_slope_cost (enc := enc) hw L hL hn v; have := hB (layEnc enc L v).length
      exact ⟨rfl, hl, hvf, by nlinarith⟩) hc

theorem ndes_desFOKN_slope {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR Keep t (ndesSlopeTD L w) In :=
  ndes_desFOKN_budget L hL hn hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep hIn (fun _ => by unfold ndesSlopeTD; omega) hc

@[expose] def desPrologueN : List (RAMInstr numRegs) := [.const regC 1, .const regT 0, .load regT regT, .const rZ 0]

theorem desPrologueN_length : desPrologueN.length = 4 := rfl

theorem desPrologueN_exec (c : RAMCfg numRegs) :
    (execs desPrologueN c).data.regs regC = 1 ∧ (execs desPrologueN c).data.regs regT = c.data.mem 0 ∧
    (execs desPrologueN c).data.regs rZ = 0 ∧ (execs desPrologueN c).data.regs regHp = c.data.regs regHp ∧
    (execs desPrologueN c).data.regs regSt = c.data.regs regSt ∧ (execs desPrologueN c).data.mem = c.data.mem := by
  simp +decide [desPrologueN, execs, exec, MainSecurity.RAMData.set, Function.update, regC, regT, rZ, regHp, regSt]

theorem nwRegs_regC_rZ : NwRegs regC rZ := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem regX_ne_regHp : regX ≠ regHp := by decide
theorem keep_regSt (i : Fin numRegs) (hi : i = regSt) :
    ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧ i ≠ rR ∧ i ≠ regX := by
  subst hi; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem DesFOKN.toDesOK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {o len HB T : Nat} {Keep : Fin numRegs → Prop} {t : Ty S} {tD : Nat → Nat}
    {In : List Bool → t.denote → Prop} (hpro : BlockAt p o desPrologueN)
    (h : DesFOKN (spec := spec) w M enc p (o + 4) len HB regC rZ regT regX Keep t tD In)
    (hst : Keep regSt) (hT : ∀ bs v, In bs v → 4 + tD bs.length ≤ T) :
    DesOK (spec := spec) w M enc p o (4 + len) HB T t In := by
  intro bs v hin; obtain ⟨g, hg⟩ := h [] bs v hin; have hTb := hT bs v hin
  have hA := block_mono (straight_spec (spec := spec) w M p desPrologueN o hpro)
    (Pre' := DesPre w HB T bs) (Post' := fun c c' => c' = execs desPrologueN c ∧ DesPre w HB T bs c)
    (fun c _ hc => by
      have h1 : Fits w 1 := Compile.Phase.fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc.2.2.2.2
      simp +decide [desPrologueN, SafeAll, Safe, Compile.Phase.fits_mono (Nat.zero_le 1) h1, h1])
    (fun _ _ _ hc _ h' => ⟨h', hc⟩) le_rfl
  refine ⟨_, block_mono (det_seq hA hg ?_) (fun _ _ h => h) ?_ hTb⟩
  · rintro c - - - ⟨-, hm, hpk, h0, hHB, hF⟩; obtain ⟨hC, hTr, hZ0, hHp, -, hmem⟩ := desPrologueN_exec c
    refine ⟨hZ0, by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => ?_, by simp [hC, hHp]; omega, h0, by omega, Compile.Phase.fits_mono (by omega) hF⟩
    simp only [List.nil_append] at hk ⊢; rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]; simp [List.getElem?_eq_getElem hk]
  · rintro c _ - - - ⟨⟨-, -⟩, rfl, hR, hle, hle', hbelow, -, hK⟩; obtain ⟨-, -, -, hHp, hSt, hmem⟩ := desPrologueN_exec c
    exact ⟨hR, by omega, by omega, fun a ha => by rw [hbelow a (by omega), hmem], by rw [hK _ hst, hSt]⟩

@[expose] def ndesPhaseCode (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) : List (RAMInstr numRegs) :=
  desPrologueN ++ nwCode (ndes w enc hw L hL) regC rZ regX (o + 4)

theorem ndesPhaseCode_length (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (o : Nat) :
    (ndesPhaseCode w enc hw L hL o).length = 13 + (ndes w enc hw L hL).len := by
  simp [ndesPhaseCode, desPrologueN, nwCode_length]; omega

theorem ndesPhase_desOK {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hw : 0 < w) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : Nat) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧ ndesSlopeTD L w bs.length ≤ T)
    (hc : BlockAt p o (ndesPhaseCode w enc hw L hL o)) :
    DesOK (spec := spec) w M enc p o (13 + (ndes w enc hw L hL).len) HB T t In := by
  obtain ⟨hpro, hnw⟩ := blockAt_app hc desPrologueN_length
  have hinner := ndes_desFOKN_budget (spec := spec) L hL hn hw M p (o + 4) HB regC rZ regT regX
    (· = regSt) (ndesInnerTD L w) In nwRegs_regC_rZ regX_ne_regHp keep_regSt
    (fun bs v hv => let ⟨h1, h2, h3, _⟩ := hIn bs v hv; ⟨h1, h2, h3⟩) (fun _ => le_rfl) hnw
  have hd := DesFOKN.toDesOK hpro hinner rfl (fun bs v hv => by rw [ndesInnerTD_add_four]; exact (hIn bs v hv).2.2.2)
  rwa [show 4 + (8 + (ndes w enc hw L hL).len + 1) = 13 + (ndes w enc hw L hL).len by omega] at hd
end Slope

section SmallPAndLen
variable {S : Sig}

theorem ndes_len_eq_layDesLenN {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) :
    (ndes w enc hw L hL).len = layDesLenN L := by
  obtain ⟨h1, _, _, _, h5⟩ := layToSchema_props L
  refine of_schema_eq h1 hL (fun L' hL' => (ndes w enc hw L' hL').len = layDesLenN L) ?_
  exact (compileDesNode_len w enc hw (layToSchema L) (((layToSchema L).wf_iff_layW w).2 (h1.symm ▸ hL))).trans (h5 hn).1

theorem ndesPhaseCode_len_eq {w : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true) (o : Nat) :
    (ndesPhaseCode w enc hw L hL o).length = layPhaseDesLen L := by
  rw [ndesPhaseCode_length, ndes_len_eq_layDesLenN enc hw L hL hn]; rfl

theorem sp_cpFrame {N : Nat} (fr : Frame) (o : Nat) (hk : frameMaxK fr ≤ N) (ho : o + cpFrameLen fr ≤ N) :
    SmallP N (cpFrame fr o) := Compile.CodecSchema.Schema.sp_cpFrame fr o (frameMaxK_eq fr ▸ hk) ho

theorem sp_rdBase {N : Nat} (fr : Frame) (o : Nat) (hk : frameMaxK fr ≤ N) (ho : o + (cpFrameLen fr + 8) ≤ N) :
    SmallP N (rdBase fr o) := Compile.CodecSchema.Schema.sp_rdBase fr o (frameMaxK_eq fr ▸ hk) ho

theorem sp_ndes_noList {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (_h1 : 1 ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (o : Nat) (ho : o + (ndes w enc hw L hL).len ≤ N) :
    SmallP N ((ndes w enc hw L hL).code o) := by
  obtain ⟨h1, _, _, _, h5⟩ := layToSchema_props L; obtain ⟨hlen, hmax⟩ := h5 hn
  rw [ndes_len_eq_layDesLenN enc hw L hL hn] at ho
  exact of_schema_eq h1 hL (fun L' hL' => SmallP N ((ndes w enc hw L' hL').code o))
    (sp_compileDesNode enc hw (layToSchema L) (((layToSchema L).wf_iff_layW w).2 (h1.symm ▸ hL)) (hmax.symm ▸ hk) o (hlen.symm ▸ ho))

theorem sp_nwCode_noList {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (inp off dstR : Fin numRegs) (o : Nat) (ho : o + (8 + layDesLenN L + 1) ≤ N) :
    SmallP N (nwCode (ndes w enc hw L hL) inp off dstR o) := by
  obtain ⟨h1, _, _, _, h5⟩ := layToSchema_props L; obtain ⟨hlen, hmax⟩ := h5 hn
  exact of_schema_eq h1 hL (fun L' hL' => SmallP N (nwCode (ndes w enc hw L' hL') inp off dstR o))
    (sp_compileDesCode enc hw hwN (layToSchema L) (((layToSchema L).wf_iff_layW w).2 (h1.symm ▸ hL)) (hmax.symm ▸ hk) inp off dstR o (by unfold WireSchema.desCodeLen; rw [hlen]; exact ho))

theorem sp_ndesPhaseCode {w N : Nat} (enc : (b : S.Base) → S.den b → List Bool) (hw : 0 < w)
    (hwN : w ≤ N) {t : Ty S} (L : Lay t) (hL : LayW w L) (hn : NoListLay L = true)
    (hk : layMaxK L ≤ N) (o : Nat) (ho : o + layPhaseDesLen L ≤ N) :
    SmallP N (ndesPhaseCode w enc hw L hL o) := by
  obtain ⟨h1, _, _, _, h5⟩ := layToSchema_props L; obtain ⟨hlen, hmax⟩ := h5 hn
  exact of_schema_eq h1 hL (fun L' hL' => SmallP N (ndesPhaseCode w enc hw L' hL' o))
    (sp_compileDesPhaseCode enc hw hwN (layToSchema L) (((layToSchema L).wf_iff_layW w).2 (h1.symm ▸ hL)) (hmax.symm ▸ hk) o (by unfold WireSchema.desPhaseLen; rw [hlen]; exact ho))
end SmallPAndLen

section FinAndPU32
private theorem flatMap_true_pair_append_false : ∀ bs : List Bool,
    (bs.flatMap fun b => [true, b]) ++ [false] = encList id (bs.map fun b => [b])
  | [] => rfl
  | _ :: bs => by simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, encList, id_eq]; rw [flatMap_true_pair_append_false bs]

theorem nat_encode_frameOK (n : Nat) : (Frame.seq (.listFixed 1) (.fixed 1)).OK (BitCodec.encode n) :=
  ⟨((natToBits n).flatMap fun b => [true, b]) ++ [false], [false], by simp [BitCodec.encode, List.append_assoc],
    ⟨(natToBits n).map fun b => [b], fun _ hc => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; rfl, flatMap_true_pair_append_false _⟩, rfl⟩

@[expose] def finLayGen {ℓ : ℕ} {Pt : Type} (m : Nat) : Lay (S := atomicSig ℓ Pt) (.base (AtomicSort.fin m)) :=
  Lay.base (S := atomicSig ℓ Pt) (AtomicSort.fin m) (.seq (.listFixed 1) (.fixed 1))
abbrev finLay (m : Nat) : Lay (S := pqAtomicSig) (FinT m) := finLayGen (ℓ := 0) (Pt := Empty) m
@[simp] theorem fin_layEnc (m : Nat) (i : Fin m) : layEnc (sEnc (S := pqAtomicSig)) (finLay m) i = BitCodec.encode i := by simp only [finLay, finLayGen, layEnc]; rfl
theorem fin_layOK (m : Nat) (i : Fin m) : LayOK (sEnc (S := pqAtomicSig)) (finLay m) i := by simp only [finLay, finLayGen, LayOK]; exact nat_encode_frameOK i.val

@[expose] def pu32LayGen {ℓ : ℕ} {Pt : Type} : Lay (S := atomicSig ℓ Pt) (.base AtomicSort.pu32) :=
  Lay.base (S := atomicSig ℓ Pt) AtomicSort.pu32 (.fixed 32)
abbrev pu32Lay : Lay (S := pqAtomicSig) PU32 := pu32LayGen (ℓ := 0) (Pt := Empty)
@[simp] theorem pu32_layEnc (x : UInt32) : layEnc (sEnc (S := pqAtomicSig)) pu32Lay x = @BitCodec.encode UInt32 instBitCodecUInt32 x := by simp only [pu32Lay, pu32LayGen, layEnc]; rfl
theorem pu32_layOK (x : UInt32) : LayOK (sEnc (S := pqAtomicSig)) pu32Lay x := by
  simp only [pu32Lay, pu32LayGen, LayOK]; change (List.ofFn fun (i : Fin 32) => x.toBitVec.getLsbD i.val).length = 32; exact List.length_ofFn
end FinAndPU32

end Computational.Proofs.WordRAM.Native.DesSlope
