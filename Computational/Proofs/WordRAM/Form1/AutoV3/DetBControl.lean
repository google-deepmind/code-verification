/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`DesFOKNT`, `DetBT`, `QFree`, `SmallP`, `Lay`, `RdPre` in statements)
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
-- proof-setup: allow-public-import (`DesFOKNT`, `DetBT`, `QFree` in statements)
public import Computational.Proofs.WordRAM.Compile.Touched.Native
-- proof-setup: allow-public-import (`Lay`, `TagLay`, `ndes`, `layK` in statements)
public import Computational.Proofs.WordRAM.Native.DesCost
-- proof-setup: allow-public-import (`RdPre`, `rdNatT` in statements)
public import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.OpIface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.QueryGN
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.BitsRd
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.Code
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesComb
import Computational.Proofs.WordRAM.Native.DesI
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Composable `DetBT` Micro-Templates & Layout-Slope Bounds (`Form1/AutoV3/DetBControl`)

Untrusted, proof-only, `std3`-axiom-clean, generic Word-RAM micro-template engine.

Provides:
1. **§1. General Per-Bit Layout-Slope Deserializer Bounds (`laySlopeAll`, `layConstAll`,
   `ndesSlopeAllTD`)**: tight per-bit slope + constant cost bound for arbitrary `Lay t`
   (including `.list` fallback via `layK`), reusable across PQXDH, Session, Composition, and CLI.
2. **§2. Reusable `SmallP` & `QFree` Micro-Template Combinators (`sp_loopC`, `sp_rdNat`,
   `qfree_rdNatBody`, `qfree_rdNat`)**: eliminates duplicated `SmallP`/`QFree` proofs for
   `rdNat`/`loopC`/`iteC`-based deserializers and guards.
3. **§3. Atomic `DetBT` Control-Flow & Clamping Combinators (`detBT_const_reg`,
   `detBT_ite_bool_const`, `detBT_ite_branch_const`, `desFOKNT_of_detBT_ite_clamp`,
   `detBT_rdNat_len_check`)**: packages straight-line + `iteC` branching + touched bounds +
   `DesFOKNT` clamping into single reusable combinators.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl

open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMProgram)
open _root_.ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.Interface (Repr numRegs regFp regHp)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB DetB.queries QFree QFree.append
  QFree.cons noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rC rD rI rN rONE rR rSB rT
  rWR rX rZ set_regs)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_iteC qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.Phase (regC regOut regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DetBT DetBT.of_detB_blockTouched
  DetBT.toBlockTouched DetBT.toDetB detBT_ite_false detBT_ite_true detBT_point detBT_seq
  detBT_straight)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT rdNat_blockTouched)
open Computational.Proofs.WordRAM.Native.Bits (bitsAt_append)
open Computational.Proofs.WordRAM.Native.BitsRd (rdNatOK)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.Code (loopC maxCode rdNat rdNatBody rdNat_length)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesComb (ndesOpt ndesOptAlloc ndesOptTime ndesProd
  ndesSum ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndes_cost)
open Computational.Proofs.WordRAM.Native.DesI (ndesBase ndesBool ndesFix ndesNat ndesUnit)
open Computational.Proofs.WordRAM.Native.DesTag (ndesTag ntagCons ntagConsAlloc ntagConsTime
  ntagOne)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre rdNatT)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_rdBit)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)

/-! ## §1. General Per-Bit Layout-Slope Deserializer Bounds -/

section LayoutSlopeAll

theorem two_mul_add_two_lt_two_pow {w : ℕ} (hw4 : 4 ≤ w) : 2 * w + 2 < 2 ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 4 := ⟨w - 4, by omega⟩
  clear hw4
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.add_right_comm, Nat.pow_succ]; omega

mutual

/-- Per-bit deserializer slope of any layout (`max` across `.opt`, `.sum`, `.prod`, `.tag`, and
`layK L + 47` on `.list L`). -/
@[expose] def laySlopeAll {S₀ : Sig} : {t : Ty S₀} → Lay t → ℕ
  | _, .unit => 0
  | _, .bool => 0
  | _, .nat => 33
  | _, .natFix _ => 0
  | _, .base _ fr => 64 * Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr + 83
  | _, .opt L => laySlopeAll L
  | _, .sum L M => max (laySlopeAll L) (laySlopeAll M)
  | _, .prod L M => max (laySlopeAll L) (laySlopeAll M)
  | _, .list L => layK L + 47
  | _, .tag T => max 33 (tagSlopeAll T)

/-- Per-bit deserializer slope of a tag chain. -/
@[expose] def tagSlopeAll {S₀ : Sig} : {t : Ty S₀} → TagLay t → ℕ
  | _, .one L => laySlopeAll L
  | _, .cons L T => max (laySlopeAll L) (tagSlopeAll T)

end

mutual

/-- Additive overhead constant of any layout (`max` across `.sum` and `.tag`). -/
@[expose] def layConstAll {S₀ : Sig} : {t : Ty S₀} → Lay t → ℕ
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 33
  | _, .natFix k => 16 * k + 9
  | _, .base _ fr => 64 * Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size fr + 83
  | _, .opt L => layConstAll L + 35
  | _, .sum L M => max (layConstAll L) (layConstAll M) + 38
  | _, .prod L M => layConstAll L + layConstAll M + 12
  | _, .list L => layK L + 47
  | _, .tag T => tagConstAll T + 33

/-- Additive overhead constant of a tag chain. -/
@[expose] def tagConstAll {S₀ : Sig} : {t : Ty S₀} → TagLay t → ℕ
  | _, .one L => layConstAll L
  | _, .cons L T => max (layConstAll L) (tagConstAll T) + 15

end

mutual

theorem ndes_slopeAll_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (L : Lay t) (hL : LayW w L) (v : t.denote),
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
        laySlopeAll L * (layEnc enc L v).length + layConstAll L
  | _, .unit, _, _ => by simp [ndes, ndesUnit, laySlopeAll, layConstAll]
  | _, .bool, _, _ => by simp [ndes, ndesBool, laySlopeAll, layConstAll, layEnc]
  | _, .nat, _, v => by simp [ndes, ndesNat, laySlopeAll, layConstAll, layEnc, rdNatT]; omega
  | _, .natFix k, _, _ => by simp [ndes, ndesFix, laySlopeAll, layConstAll]
  | _, .base b fr, _, v => by
      have hw1 := wordsFor_le_self hw (enc b v).length
      simp only [ndes, ndesBase, laySlopeAll, layConstAll, layEnc]
      nlinarith
  | _, .opt L, hL, none => by
      simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, laySlopeAll, layConstAll, layEnc]; omega
  | _, .opt L, hL, some a => by
      have ih := ndes_slopeAll_cost enc hw L hL a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, laySlopeAll, layConstAll, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih]
  | _, .sum L M, hL, .inl a => by
      have ih := ndes_slopeAll_cost enc hw L hL.1 a
      have hs : laySlopeAll L ≤ max (laySlopeAll L) (laySlopeAll M) := le_max_left _ _
      have hc : layConstAll L ≤ max (layConstAll L) (layConstAll M) := le_max_left _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, laySlopeAll, layConstAll, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .sum L M, hL, .inr b => by
      have ih := ndes_slopeAll_cost enc hw M hL.2 b
      have hs : laySlopeAll M ≤ max (laySlopeAll L) (laySlopeAll M) := le_max_right _ _
      have hc : layConstAll M ≤ max (layConstAll L) (layConstAll M) := le_max_right _ _
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, laySlopeAll, layConstAll, layEnc,
        List.length_cons] at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .prod L M, hL, v => by
      have ih1 := ndes_slopeAll_cost enc hw L hL.1 v.1
      have ih2 := ndes_slopeAll_cost enc hw M hL.2 v.2
      have hs1 : laySlopeAll L ≤ max (laySlopeAll L) (laySlopeAll M) := le_max_left _ _
      have hs2 : laySlopeAll M ≤ max (laySlopeAll L) (laySlopeAll M) := le_max_right _ _
      simp only [ndes, ndesProd, laySlopeAll, layConstAll, layEnc, List.length_append] at ih1 ih2 ⊢
      nlinarith [ih1, ih2, hs1, hs2]
  | _, .list L, hL, l => by
      have hc := ndes_cost (enc := enc) hw (.list L) hL l
      simp only [layK, laySlopeAll, layConstAll] at hc ⊢
      nlinarith [hc]
  | _, .tag T, hL, v => by
      have ih := ntag_slopeAll_cost enc hw T hL.2 v
      have hs1 : 33 ≤ max 33 (tagSlopeAll T) := le_max_left _ _
      have hs2 : tagSlopeAll T ≤ max 33 (tagSlopeAll T) := le_max_right _ _
      simp only [ndes, ndesTag, laySlopeAll, layConstAll, layEnc, rdNatT, List.length_append]
        at ih ⊢
      nlinarith [ih, hs1, hs2]

theorem ntag_slopeAll_cost {S₀ : Sig} {w : ℕ} (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (hw : 0 < w) : ∀ {t : Ty S₀} (T : TagLay t) (hT : TagW w T) (v : t.denote),
      (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
        tagSlopeAll T * (tagPay enc T v).length + tagConstAll T
  | _, .one L, hT, v => by
      have ih := ndes_slopeAll_cost enc hw L hT v
      simpa only [ntag, ntagOne, tagSlopeAll, tagConstAll, tagPay] using ih
  | _, .cons L T, hT, .inl a => by
      have ih := ndes_slopeAll_cost enc hw L hT.1 a
      have hs : laySlopeAll L ≤ max (laySlopeAll L) (tagSlopeAll T) := le_max_left _ _
      have hc : layConstAll L ≤ max (layConstAll L) (tagConstAll T) := le_max_left _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagSlopeAll, tagConstAll, tagPay]
        at ih ⊢
      nlinarith [ih, hs, hc]
  | _, .cons L T, hT, .inr b => by
      have ih := ntag_slopeAll_cost enc hw T hT.2 b
      have hs : tagSlopeAll T ≤ max (laySlopeAll L) (tagSlopeAll T) := le_max_right _ _
      have hc : tagConstAll T ≤ max (layConstAll L) (tagConstAll T) := le_max_right _ _
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagSlopeAll, tagConstAll, tagPay]
        at ih ⊢
      nlinarith [ih, hs, hc]

end

@[expose] def ndesSlopeAllTD {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w n : ℕ) : ℕ :=
  (laySlopeAll L + 2) * n + layConstAll L + w + 20

theorem ndesSlopeAllTD_mono {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w : ℕ) :
    Monotone (ndesSlopeAllTD L w) := by
  intro a b hab
  unfold ndesSlopeAllTD
  have := Nat.mul_le_mul_left (laySlopeAll L + 2) hab
  omega

theorem self_le_ndesSlopeAllTD {S₀ : Sig} {t : Ty S₀} (L : Lay t) (w m : ℕ) :
    m ≤ ndesSlopeAllTD L w m := by
  unfold ndesSlopeAllTD
  have h1 : 1 * m ≤ (laySlopeAll L + 2) * m := Nat.mul_le_mul_right m (by omega)
  omega

end LayoutSlopeAll

/-! ## §2. Reusable `SmallP` & `QFree` Micro-Template Combinators -/

section SmallPAndQFree

theorem sp_loopC {N o lB : ℕ} {cnd : RAMCond numRegs} {B : ℕ → List (RAMInstr numRegs)}
    (hBl : (B (o + 1)).length = lB) (ho : o + (lB + 2) ≤ N)
    (hB : SmallP N (B (o + 1))) : SmallP N (loopC cnd o B) := by
  unfold loopC
  rw [hBl]
  simp only [SmallP, SmallF, smallP_append, and_true]
  exact ⟨by omega, hB, by omega⟩

theorem sp_rdNat {N o : ℕ} (ho : o + 48 ≤ N) : SmallP N (rdNat o) := by
  unfold rdNat
  simp only [smallP_append]
  refine ⟨⟨⟨by simp [maxCode, SmallP, SmallF], by simp [SmallP, SmallF]⟩,
    sp_rdBit N rC rSB⟩, ?_, sp_rdBit N rC rSB⟩
  have hbodyL : ∀ o', (rdNatBody o').length = 24 := fun o' => by simp [rdNatBody, iteC]
  refine sp_loopC (lB := 24) (hbodyL _) (by omega) ?_
  unfold rdNatBody
  simp only [smallP_append]
  refine ⟨sp_rdBit N rC rSB, ?_, by simp [SmallF], sp_rdBit N rC rSB⟩
  refine sp_iteC (lE := 3) (lT := 2) (by simp [iteC]) rfl (by omega) ?_
    (by simp [SmallP, SmallF])
  exact sp_iteC (lE := 1) (lT := 0) rfl rfl (by omega) (by simp [SmallP, SmallF]) trivial

theorem qfree_rdNatBody (o : ℕ) : QFree (rdNatBody o) := by
  unfold rdNatBody
  refine QFree.append (qfree_lit rfl) (QFree.append ?_ (QFree.cons rfl (qfree_lit rfl)))
  exact qfree_iteC _ _ _ _
    (fun _ => qfree_iteC _ _ _ _ (fun _ => qfree_lit rfl) (fun _ => qfree_lit rfl))
    (fun _ => qfree_lit rfl)

theorem qfree_rdNat (o : ℕ) : QFree (rdNat o) := by
  unfold rdNat loopC
  refine QFree.append (QFree.append (QFree.append (qfree_lit rfl) (qfree_lit rfl))
    (qfree_lit rfl)) ?_
  exact QFree.append (QFree.cons rfl (QFree.append (qfree_rdNatBody _) (qfree_lit rfl)))
    (qfree_lit rfl)

end SmallPAndQFree

/-! ## §3. Atomic `DetBT` Control-Flow & Clamping Combinators -/

section DetBCombinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- `DetBT` for a single `[.const reg v]` instruction, preserving memory and all other registers. -/
theorem detBT_const_reg {w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs)
    (reg : Fin numRegs) (v o : ℕ) (hv : Fits w v) (hb : BlockAt p o [.const reg v])
    (Pre : RAMCfg numRegs → Prop) (B : RAMCfg numRegs → ℕ) :
    DetBT (spec := spec) w M p o 1 Pre (execs [.const reg v])
      (fun c c' =>
        c'.data.regs reg = v ∧ c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ reg → c'.data.regs i = c.data.regs i) 1 B :=
  (DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.const reg v] o hb
    (Pre := Pre) (B := B)
    (fun _ _ => by simp [SafeAll, Safe, hv])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)).mono
    (fun _ h => h)
    (fun c _ _ _ => ⟨by simp [exec], rfl, fun i hi => by simp [exec, hi]⟩)
    (fun _ _ _ => le_rfl) le_rfl

/-- `DetBT` for a 4-instruction boolean-constant `iteC`:
`iteC cnd o (fun _ => [.const reg 1]) (fun _ => [.const reg 0])`.
When `condHolds c cnd = !b`, writes `if b then 1 else 0` to `reg` and preserves memory
and every other register. -/
theorem detBT_ite_bool_const {w : ℕ} (hw : 0 < w) (M : RAMMacros) (p : RAMProgram numRegs)
    (cnd : RAMCond numRegs) (reg : Fin numRegs) (b : Bool) (o : ℕ)
    (hb : BlockAt p o (iteC cnd o (fun _ => [.const reg 1]) (fun _ => [.const reg 0]))) :
    ∃ g, DetBT (spec := spec) w M p o 4
      (fun c => condHolds c cnd = !b) g
      (fun c c' =>
        c'.data.regs reg = (if b then 1 else 0) ∧
        c'.data.mem = c.data.mem ∧
        ∀ i, i ≠ reg → c'.data.regs i = c.data.regs i)
      3 (fun _ => 0) := by
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hb
  simp only [List.length_singleton] at hbr hj hT
  have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
  have h0 : Fits w 0 := Nat.two_pow_pos w
  cases b
  · have hTB := detBT_const_reg (spec := spec) M p reg 0 _ h0 hT (fun _ => True) (fun _ => 0)
    have hI := DetBT.len_eq (detBT_ite_true cnd (Pre := fun c => condHolds c cnd = true)
      (B := fun _ => 0) hbr hj hTB (fun _ _ hc => hc) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl)) (rfl : 1 + 2 + 1 = 4)
    exact ⟨_, hI.mono (fun _ h => h)
      (fun c _ _ ⟨hR, hM, hK⟩ => ⟨by simpa [goto_data] using hR, by simpa [goto_data] using hM,
        fun i hi => by simpa [goto_data] using hK i hi⟩) (fun _ _ _ => le_rfl) le_rfl⟩
  · have hEB := detBT_const_reg (spec := spec) M p reg 1 _ h1 hE (fun _ => True) (fun _ => 0)
    have hI := DetBT.len_eq (detBT_ite_false cnd (Pre := fun c => condHolds c cnd = false)
      (B := fun _ => 0) hbr hj hEB (fun _ _ hc => hc) (fun _ _ _ => trivial)
      (fun _ _ _ => le_rfl)) (rfl : 1 + 2 + 1 = 4)
    exact ⟨_, hI.mono (fun _ h => h)
      (fun c _ _ ⟨hR, hM, hK⟩ => ⟨by simpa [goto_data] using hR, by simpa [goto_data] using hM,
        fun i hi => by simpa [goto_data] using hK i hi⟩) (fun _ _ _ => le_rfl) le_rfl⟩

/-- `DetBT` for a `iteC cnd o E (fun _ => [.const reg v])` block where `E` has length `lE`,
parametric over whether `cnd` evaluates to `false` (running `E`) or `true` (writing `v` to `reg`). -/
theorem detBT_ite_else_or_const {w : ℕ} (M : RAMMacros) (p : RAMProgram numRegs)
    (cnd : RAMCond numRegs) (reg : Fin numRegs) (v o lE : ℕ)
    (E : ℕ → List (RAMInstr numRegs)) (hlE : (E (o + 1)).length = lE)
    (hb : BlockAt p o (iteC cnd o E (fun _ => [.const reg v])))
    (Pre : RAMCfg numRegs → Prop) (Q : RAMCfg numRegs → RAMData numRegs → Prop)
    (t : ℕ) (B : RAMCfg numRegs → ℕ)
    (hv : Fits w v)
    (hCases : ∀ c0, Pre c0 →
      (condHolds c0 cnd = false ∧
        ∃ gE tE, DetBT (spec := spec) w M p (o + 1) lE (fun d => d = goto c0 (o + 1)) gE
          (fun _ c' => Q c0 c'.data) tE (fun _ => B c0) ∧ tE + 2 ≤ t) ∨
      (condHolds c0 cnd = true ∧
        Q c0 (execs [.const reg v] (goto c0 (o + lE + 2))).data ∧ 3 ≤ t)) :
    ∃ g, DetBT (spec := spec) w M p o (lE + 2 + 1) Pre g (fun c c' => Q c c'.data) t B := by
  obtain ⟨hbr, hj, _, hT⟩ := iteC_parts (p := p) hb
  simp only [List.length_singleton] at hbr hj hT
  rw [hlE] at hbr hj hT
  refine detBT_point _ _ _ (fun c0 _ hpre0 => ?_)
  rcases hCases c0 hpre0 with ⟨hcnd, gE, tE, hEB, htE⟩ | ⟨hcnd, hQ, ht3⟩
  · have hI := DetBT.len_eq (detBT_ite_false cnd (Pre := fun d => d = c0) (B := fun _ => B c0)
      hbr hj hEB (fun d _ hd => hd ▸ hcnd) (fun d _ hd => hd ▸ rfl) (fun _ _ _ => le_rfl))
      (rfl : lE + 2 + 1 = lE + 2 + 1)
    exact ⟨_, hI.mono (fun _ e => e) (fun c _ hc hq _ => by subst c; simpa [goto_data] using hq)
      (fun _ _ _ => le_rfl) htE⟩
  · have hTB := detBT_const_reg (spec := spec) M p reg v (o + lE + 2) hv hT
      (fun d => d = goto c0 (o + lE + 2)) (fun _ => B c0)
    have hI := DetBT.len_eq (detBT_ite_true cnd (Pre := fun d => d = c0) (B := fun _ => B c0)
      hbr hj hTB (fun d _ hd => hd ▸ hcnd) (fun d _ hd => hd ▸ rfl) (fun _ _ _ => le_rfl))
      (rfl : lE + 2 + 1 = lE + 2 + 1)
    exact ⟨_, hI.mono (fun _ e => e) (fun c _ hc _ _ => by subst c; exact hQ)
      (fun _ _ _ => le_rfl) (by omega)⟩

/-- **Master `DesFOKNT` closer for clamping deserializers (`preCode ++ iteC cnd ... desC (const regX 0)`)**:
eliminates all boilerplate converting `DetBT` + `QFree` into `DesFOKNT` (both `DesFOKN` and
`BlockTouched`). -/
theorem desFOKNT_of_detBT_qfree {S₀ : Sig} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool} (M : RAMMacros) (p : RAMProgram numRegs)
    (o len hb : ℕ) {t : Ty S₀} (tD : ℕ → ℕ) (In : List Bool → t.denote → Prop)
    (code : List (RAMInstr numRegs)) (hlen : code.length = len)
    (hc : BlockAt p o code) (hqf : QFree code)
    (hBT : ∀ pre bs v, In bs v →
      ∃ g, DetBT (spec := spec) w M p o len
        (DesFPreN w hb regC regQ regT (tD bs.length) pre bs) g
        (fun c c' =>
          Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.regs regX) ∧
          c.data.regs regHp ≤ c'.data.regs regHp ∧
          c'.data.regs regHp ≤ c.data.regs regHp + tD bs.length ∧
          (∀ a, a < c.data.regs regHp → c'.data.mem a = c.data.mem a) ∧
          c'.data.regs regFp = c.data.regs regFp)
        (tD bs.length)
        (fun c => c.data.regs regHp + tD bs.length)) :
    DesFOKNT (spec := spec) w M enc p o len hb regC regQ regT regX (· = regFp) t tD In := by
  have hNQ := noQ_of_block hc hqf
  rw [hlen] at hNQ
  refine ⟨fun pre bs v hIn => ?_, fun pre bs v hIn => ?_⟩
  · obtain ⟨g, hg⟩ := hBT pre bs v hIn
    have hgD := hg.toDetB
    refine ⟨g, hgD.mono (fun _ h => h) ?_ le_rfl⟩
    rintro c c' ⟨hpc, hpre⟩ ⟨hpc', rfl, hp1, hp2, hp3, hp4, hp5⟩
    exact ⟨hpc', hp1, hp2, hp3, hp4, DetB.queries hgD hNQ hpc hpre, fun i hi => hi ▸ hp5⟩
  · obtain ⟨_, hg⟩ := hBT pre bs v hIn
    exact hg.toBlockTouched

/-- Standard 53-instruction `rdNat` bit-length checker micro-template:
reads a `BitCodec.encode n` prefix via `rdNat`, stores its exact bit-length in `rD`, sets
`rX := 2 * w + 2`, advances `rSB` by `|encode n|`, and preserves `mem` and all frame registers. -/
theorem detBT_rdNat_len_check {w : ℕ} (hw4 : 4 ≤ w) (M : RAMMacros) (p : RAMProgram numRegs)
    (n : ℕ) (rest : List Bool) (o : ℕ)
    (hb : BlockAt p o ([.copy rR rSB] ++ rdNat (o + 1) ++
      [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE])) :
    ∃ g, DetBT (spec := spec) w M p o 53
      (fun c => RdPre w (BitCodec.encode n ++ rest) c) g
      (fun c c' =>
        c'.data.regs rD = (BitCodec.encode n).length ∧
        c'.data.regs rX = 2 * w + 2 ∧
        c'.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
        c'.data.mem = c.data.mem ∧
        c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧ c'.data.regs rWR = w ∧
        c'.data.regs rC = c.data.regs rC ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs regOut = c.data.regs regOut ∧ c'.data.regs regSt = c.data.regs regSt ∧
        c'.data.regs regQ = c.data.regs regQ)
      (1 + rdNatT n + 4)
      (fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1) := by
  have hbAssoc : BlockAt p o ([.copy rR rSB] ++ (rdNat (o + 1) ++
      [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE])) := by
    simpa only [List.append_assoc] using hb
  obtain ⟨hb0, hbRest⟩ := blockAt_app (b₁ := [.copy rR rSB]) hbAssoc rfl
  obtain ⟨hbNat, hbPost⟩ := blockAt_app hbRest (rdNat_length (o + 1))
  let Bfn : RAMCfg numRegs → ℕ :=
    fun c => c.data.regs rC + (c.data.regs rSB + (BitCodec.encode n).length) / w + 1
  have h0 := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) [.copy rR rSB]
    o hb0 (Pre := fun c => RdPre w (BitCodec.encode n ++ rest) c) (B := Bfn)
    (fun _ _ => by simp [SafeAll, Safe])
    (fun _ _ => by simp [InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 1)
  obtain ⟨gNat, hNat0⟩ := rdNatOK (spec := spec) (w := w) (M := M) (p := p) (o + 1) n hbNat
  have hNatBT := DetBT.len_eq
    (DetBT.of_detB_blockTouched hNat0 (rdNat_blockTouched n (o + 1) hbNat)) (rdNat_length (o + 1))
  let postI : List (RAMInstr numRegs) :=
    [.bin .sub rD rSB rR, .bin .add rX rWR rWR, .bin .add rX rX rONE, .bin .add rX rX rONE]
  have h2w2 := two_mul_add_two_lt_two_pow hw4
  have h01 := detBT_seq h0 hNatBT
    (fun c _ hpre _ =>
      ⟨hpre.wpos, by simp [exec, hpre.one], by simp [exec, hpre.zero],
        by simp [exec, hpre.wr], by simpa [exec] using (bitsAt_append.1 hpre.bits).1,
        by simp +decide [exec, set_regs]; exact fits_mono hpre.fit (by simp [List.length_append])⟩)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => by simp [Bfn, exec])
  have hPost := DetBT.len_eq (detBT_straight (spec := spec) (w := w) (M := M) (p := p) postI
    (o + 1 + 48) hbPost
    (Pre := fun c1 => ∃ c, RdPre w (BitCodec.encode n ++ rest) c ∧
      c1.data.regs rR = c.data.regs rSB ∧
      c1.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length ∧
      c1.data.regs rWR = w ∧ c1.data.regs rONE = 1)
    (B := fun _ => 0)
    (fun c1 ⟨c, hpre, hR_val, hSB_val, hWR_val, h1_val⟩ => by
      have hD_fit : Fits w (BitCodec.encode n).length :=
        fits_mono hpre.fit (by simp [List.length_append]; omega)
      have h2w : Fits w (w + w) := by unfold Fits; omega
      have h2w1 : Fits w (w + w + 1) := by unfold Fits; omega
      have h2w2' : Fits w (w + w + 1 + 1) := by unfold Fits; omega
      dsimp only [postI, SafeAll, Safe, exec]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩
      · simp [RAMBinOp.eval, hSB_val, hR_val, hD_fit]
      · dsimp [RAMBinOp.eval, set_regs, Function.update]; rw [hWR_val]; exact h2w
      · dsimp [RAMBinOp.eval, set_regs, Function.update]; rw [hWR_val, h1_val]; exact h2w1
      · dsimp [RAMBinOp.eval, set_regs, Function.update]; rw [hWR_val, h1_val]; exact h2w2')
    (fun _ _ => by simp [postI, InstrsTouchedBelow, InstrTouchedBelow])) (rfl : _ = 4)
  have h012 := DetBT.len_eq (detBT_seq h01 hPost
    (fun c _ hpre ⟨_, _, hSB, _, hR⟩ => by
      refine ⟨c, hpre, ?_, ?_, ?_, ?_⟩
      · rw [hR rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [exec]
      · rw [hSB]; simp [exec]
      · rw [hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [exec, hpre.wr]
      · rw [hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        simp [exec, hpre.one])
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ => Nat.zero_le _)) (by rfl : (1 + 48) + 4 = 53)
  refine ⟨_, h012.mono (fun _ h => h) (fun c _ hpre ⟨⟨_, _, hSB, hM, hR⟩, _⟩ => ?_)
    (fun _ _ _ => le_rfl) le_rfl⟩
  set c1 := gNat (execs [.copy rR rSB] c)
  have hR_val : c1.data.regs rR = c.data.regs rSB := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rR = _
    rw [hR rR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [exec]
  have hSB_val : c1.data.regs rSB = c.data.regs rSB + (BitCodec.encode n).length := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rSB = _; rw [hSB]; simp [exec]
  have hWR_val : c1.data.regs rWR = w := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rWR = _
    rw [hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [exec, hpre.wr]
  have h1_val : c1.data.regs rONE = 1 := by
    change (gNat (execs [.copy rR rSB] c)).data.regs rONE = _
    rw [hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [exec, hpre.one]
  have hM_val : c1.data.mem = c.data.mem := by
    change (gNat (execs [.copy rR rSB] c)).data.mem = _; rw [hM]; rfl
  have hKeep : ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → i ≠ rR →
      (execs postI c1).data.regs i = c.data.regs i := fun i h1 h2 h3 h4 h5 h6 h7 => by
    have hp : (execs postI c1).data.regs i = c1.data.regs i := by simp [postI, exec, h1, h4]
    rw [hp]; change (gNat (execs [.copy rR rSB] c)).data.regs i = _
    rw [hR i h1 h2 h3 h4 h5 h6]; simp [exec, h7]
  have hPostData : ∀ d : RAMCfg numRegs,
      (execs postI d).data.regs rD = d.data.regs rSB - d.data.regs rR ∧
      (execs postI d).data.regs rX =
        d.data.regs rWR + d.data.regs rWR + d.data.regs rONE + d.data.regs rONE ∧
      (execs postI d).data.regs rSB = d.data.regs rSB := fun d => by
    simp +decide [postI, exec, set_regs, RAMBinOp.eval]
  refine ⟨?_, ?_, ?_, by dsimp only [postI, exec, _root_.MainSecurity.RAMData.set]; exact hM_val,
    (hKeep rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpre.one,
    (hKeep rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpre.zero,
    (hKeep rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hpre.wr,
    hKeep rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide),
    hKeep regSt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hKeep regQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · change (execs postI c1).data.regs rD = _; rw [(hPostData c1).1, hSB_val, hR_val]; omega
  · change (execs postI c1).data.regs rX = _; rw [(hPostData c1).2.1, hWR_val, h1_val]; omega
  · change (execs postI c1).data.regs rSB = _; exact (hPostData c1).2.2.trans hSB_val

end DetBCombinators

end Computational.Proofs.WordRAM.Form1.AutoV3.DetBControl
