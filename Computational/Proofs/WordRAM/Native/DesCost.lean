/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.DesFOKN  -- proof-setup: allow-public-import

/-!
# Native deserializer: linear cost bounds and the closed `DesFOKN` instance (NativeDes)

**Not trusted.**

* `layK L` (`tagK T`): a layout constant with
  `alloc v + time v ≤ layK L * (|layEnc enc L v| + 1)` for the full recursion `Des.ndes`
  (`ndes_cost`, `ntag_cost`); no `LayOK` or word-size assumption is needed.
* `layWB L`: the word size a layout needs; `layWB L ≤ w → LayW w L` (`layW_of_le`). For a concrete
  layout `layWB L` is a closed numeral (`rfl`).
* `ndesTD L w n = (layK L + 1) * (n + 1) + w + 16`, a monotone budget, and `ndes_desFOKN'`: the
  `DesFOKN` contract with only `bs = layEnc ∧ LayOK ∧ ValFitsW` left as the input relation.
* `pbytes` (`Lay.list (Lay.natFix 8)`): `layWB = 8`, `layK = 184`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram wordsFor)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesCost

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rC rONE rZ rWR)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN)
open Computational.Proofs.WordRAM.Native.Layout (Lay TagLay layEnc layEncList tagPay LayOK)
open Computational.Proofs.WordRAM.Native.DesI (NScratch NDesI ndesUnit ndesBool ndesNat ndesFix
  ndesBase)
open Computational.Proofs.WordRAM.Native.DesComb (ndesProd ndesOpt ndesSum ndesOptAlloc ndesOptTime
  ndesSumAlloc ndesSumTime)
open Computational.Proofs.WordRAM.Native.DesList (ndesList nlAlloc ndesListTime)
open Computational.Proofs.WordRAM.Native.DesTag (NTagI ntagOne ntagCons ndesTag ntagConsAlloc
  ntagConsTime)
open Computational.Proofs.WordRAM.Native.Des (LayW TagW ndes ntag)
open Computational.Proofs.WordRAM.Native.DesFOKN (NwRegs nwCode nw_desFOKN)
open Computational.Proofs.WordRAM.Native.LeafSpec (rdNatT)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Layout constants -/

mutual

/-- Cost constant of a layout. -/
@[expose] def layK : {t : Ty S} → Lay t → Nat
  | _, .unit => 1
  | _, .bool => 25
  | _, .nat => 33
  | _, .natFix k => 16 * k + 9
  | _, .base _ fr => 64 * LeafSpec.Frame.size fr + 83
  | _, .opt L => layK L + 35
  | _, .sum L M => layK L + layK M + 38
  | _, .prod L M => layK L + layK M + 12
  | _, .list L => layK L + 47
  | _, .tag T => tagK T + 33

/-- Cost constant of a tag chain. -/
@[expose] def tagK : {t : Ty S} → TagLay t → Nat
  | _, .one L => layK L
  | _, .cons L T => layK L + tagK T + 15

end

mutual

/-- Word size needed by a layout (fixed widths, tag depths). -/
@[expose] def layWB : {t : Ty S} → Lay t → Nat
  | _, .unit => 0
  | _, .bool => 0
  | _, .nat => 0
  | _, .natFix k => k
  | _, .base _ _ => 0
  | _, .opt L => layWB L
  | _, .sum L M => max (layWB L) (layWB M)
  | _, .prod L M => max (layWB L) (layWB M)
  | _, .list L => layWB L
  | _, .tag T => max (DesTag.TagLay.depth T + 1) (tagWB T)

/-- Word size needed by the branches of a tag chain. -/
@[expose] def tagWB : {t : Ty S} → TagLay t → Nat
  | _, .one L => layWB L
  | _, .cons L T => max (layWB L) (tagWB T)

end

mutual

theorem layW_of_le {w : Nat} : ∀ {t : Ty S} (L : Lay t), layWB L ≤ w → LayW w L
  | _, .unit, _ => trivial
  | _, .bool, _ => trivial
  | _, .nat, _ => trivial
  | _, .natFix _, h => h
  | _, .base _ _, _ => trivial
  | _, .opt L, h => layW_of_le L h
  | _, .sum L M, h => ⟨layW_of_le L (le_of_max_le_left h), layW_of_le M (le_of_max_le_right h)⟩
  | _, .prod L M, h => ⟨layW_of_le L (le_of_max_le_left h), layW_of_le M (le_of_max_le_right h)⟩
  | _, .list L, h => layW_of_le L h
  | _, .tag T, h =>
      ⟨lt_of_lt_of_le (Nat.lt_of_succ_le (le_of_max_le_left h)) (le_of_lt Nat.lt_two_pow_self),
        tagW_of_le T (le_of_max_le_right h)⟩

theorem tagW_of_le {w : Nat} : ∀ {t : Ty S} (T : TagLay t), tagWB T ≤ w → TagW w T
  | _, .one L, h => layW_of_le L h
  | _, .cons L T, h => ⟨layW_of_le L (le_of_max_le_left h), tagW_of_le T (le_of_max_le_right h)⟩

end

/-! ## 2. Cost bounds -/

theorem wordsFor_le_self (w s : Nat) : wordsFor w s ≤ s := by
  unfold wordsFor
  split
  · omega
  · have hw : 0 < w := by omega
    have h1 : s ≤ s * w := Nat.le_mul_of_pos_right s hw
    have : (s + w - 1) / w < s + 1 := (Nat.div_lt_iff_lt_mul hw).2 (by rw [Nat.succ_mul]; omega)
    omega

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

theorem list_cost {t : Ty S} {L : Lay t} (A : NDesI w enc L) (K : Nat)
    (hA : ∀ a, A.alloc a + A.time a ≤ K * ((layEnc enc L a).length + 1)) :
    ∀ l : List t.denote, nlAlloc A l + ndesListTime A l ≤ (K + 47) * ((layEncList enc L l).length + 1)
  | [] => by simp [nlAlloc, ndesListTime, layEncList]; omega
  | a :: l => by
      have ih := list_cost A K hA l
      have ha := hA a
      simp only [nlAlloc, ndesListTime, List.map_cons, List.sum_cons, layEncList, List.length_cons,
        List.length_append] at ih ⊢
      nlinarith [ih, ha]

mutual

theorem ndes_cost (hw : 0 < w) : ∀ {t : Ty S} (L : Lay t) (hL : LayW w L) (v : t.denote),
    (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v ≤
      layK L * ((layEnc enc L v).length + 1)
  | _, .unit, _, _ => by simp [ndes, ndesUnit, layK]
  | _, .bool, _, _ => by simp [ndes, ndesBool, layK, layEnc]
  | _, .nat, _, v => by simp [ndes, ndesNat, layK, layEnc, rdNatT]; omega
  | _, .natFix k, _, _ => by
      simp only [ndes, ndesFix, layK]
      nlinarith
  | _, .base b fr, _, v => by
      have := wordsFor_le_self w (enc b v).length
      simp only [ndes, ndesBase, layK, layEnc]
      nlinarith
  | _, .opt L, h, none => by simp [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layK, layEnc]; omega
  | _, .opt L, h, some a => by
      have ih := ndes_cost hw L h a
      simp only [ndes, ndesOpt, ndesOptAlloc, ndesOptTime, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | _, .sum L M, h, .inl a => by
      have ih := ndes_cost hw L h.1 a
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | _, .sum L M, h, .inr b => by
      have ih := ndes_cost hw M h.2 b
      simp only [ndes, ndesSum, ndesSumAlloc, ndesSumTime, layK, layEnc, List.length_cons] at ih ⊢
      nlinarith [ih]
  | _, .prod L M, h, v => by
      have ih1 := ndes_cost hw L h.1 v.1
      have ih2 := ndes_cost hw M h.2 v.2
      simp only [ndes, ndesProd, layK, layEnc, List.length_append] at ih1 ih2 ⊢
      nlinarith [ih1, ih2]
  | _, .list L, h, l => by
      have := list_cost (ndes w enc hw L h) (layK L) (fun a => ndes_cost hw L h a) l
      simpa only [ndes, ndesList, layK, layEnc] using this
  | _, .tag T, h, v => by
      have ih := ntag_cost hw T h.2 v
      simp only [ndes, ndesTag, layK, layEnc, rdNatT, List.length_append] at ih ⊢
      nlinarith [ih]

theorem ntag_cost (hw : 0 < w) : ∀ {t : Ty S} (T : TagLay t) (hT : TagW w T) (v : t.denote),
    (ntag w enc hw T hT).alloc v + (ntag w enc hw T hT).time v ≤
      tagK T * ((tagPay enc T v).length + 1)
  | _, .one L, h, v => by
      have ih := ndes_cost hw L h v
      simpa only [ntag, ntagOne, tagK, tagPay] using ih
  | _, .cons L T, h, .inl a => by
      have ih := ndes_cost hw L h.1 a
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagK, tagPay] at ih ⊢
      nlinarith [ih]
  | _, .cons L T, h, .inr b => by
      have ih := ntag_cost hw T h.2 b
      simp only [ntag, ntagCons, ntagConsAlloc, ntagConsTime, tagK, tagPay] at ih ⊢
      nlinarith [ih]

end

/-! ## 3. The closed `DesFOKN` instance -/

/-- Monotone time/space budget of the wrapped native deserializer of `L`. -/
@[expose] def ndesTD {t : Ty S} (L : Lay t) (w : Nat) (n : Nat) : Nat :=
  (layK L + 1) * (n + 1) + w + 16

theorem ndesTD_mono {t : Ty S} (L : Lay t) (w : Nat) : Monotone (ndesTD L w) := by
  intro a b hab
  unfold ndesTD
  have := Nat.mul_le_mul_left (layK L + 1) (Nat.add_le_add_right hab 1)
  omega

/-- **The full native deserializer meets `DesFOKN` with the budget `ndesTD L w`.** -/
theorem ndes_desFOKN' {t : Ty S} (L : Lay t) (hL : LayW w L) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t (ndesTD L w) In := by
  refine nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep _ In hr hdH hKeep
    (fun bs v hv => ?_) hc
  obtain ⟨rfl, hl, hvf⟩ := hIn bs v hv
  refine ⟨rfl, hl, hvf, ?_⟩
  have := ndes_cost (enc := enc) hw L hL v
  unfold ndesTD
  nlinarith [this]

end Computational.Proofs.WordRAM.Native.DesCost
