/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure -- proof-setup: allow-public-import

/-!
# Shared `InvNTT` Helpers & Slot Lemmas (`Decaps768InvNttB`)

Provides `step_subAtom_lift_regs`, `poly5160Slots`, `st0`/`stOut` slot bridges at `sp + 0x5160`,
and shared sub-atom / relocation helpers for `Decaps768InvNttV`, `Decaps768InvNttW`,
`Decaps768InvNttLoops`, `Decaps768CpaDecDot`, and `Decaps768ReencVDot` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches emp regsOwn ptsTo)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom vec32ToBytes poly16ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  hwZetaTblLayer2 hwZetaTblLayer4 hwInvNttLayer2Pair hwInvNttLayer4Pair
  polyVec128_invNttStage2 polyVec128_invNttStage4 neonInvNttStage16_size
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128
)

theorem step_subAtom_lift_regs
    {onExit : ProcessOutcome → Prop} {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {Pre R : SepProp} {ExitPre : MachineRegs → SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hSubProof : ∀ (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit
          ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
            (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs)
            (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            ExitPre rbS' ∗ R') post) →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗ Pre ∗ R') post)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
        (CodeAtomLoaded parentAtom pl0 ∗ ExitPre rbS' ∗ R) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) post := by
  have hdup : (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) ⊢
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        Pre ∗ (R ∗ CodeAtomLoaded parentAtom pl0)) := by
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded parentAtom pl0)]
    rw [AtomSep.sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono hSub (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup (hSubProof (R ∗ CodeAtomLoaded parentAtom pl0) fun rbS' => ?_)
  change Reaches onExit
    ((pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len) _ post
  rw [hExitPc]
  refine Reaches.mono_pre ?_ (hNext rbS')
  sep_perm

@[expose] def poly5160Slots (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x5160#64) dq (leBytes128 (vecs ⟨0, by decide⟩)) ∗
  ptsTo (sp + 0x5170#64) dq (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x5180#64) dq (leBytes128 (vecs ⟨2, by decide⟩)) ∗
  ptsTo (sp + 0x5190#64) dq (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x51a0#64) dq (leBytes128 (vecs ⟨4, by decide⟩)) ∗
  ptsTo (sp + 0x51b0#64) dq (leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x51c0#64) dq (leBytes128 (vecs ⟨6, by decide⟩)) ∗
  ptsTo (sp + 0x51d0#64) dq (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x51e0#64) dq (leBytes128 (vecs ⟨8, by decide⟩)) ∗
  ptsTo (sp + 0x51f0#64) dq (leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x5200#64) dq (leBytes128 (vecs ⟨10, by decide⟩)) ∗
  ptsTo (sp + 0x5210#64) dq (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x5220#64) dq (leBytes128 (vecs ⟨12, by decide⟩)) ∗
  ptsTo (sp + 0x5230#64) dq (leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x5240#64) dq (leBytes128 (vecs ⟨14, by decide⟩)) ∗
  ptsTo (sp + 0x5250#64) dq (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + 0x5260#64) dq (leBytes128 (vecs ⟨16, by decide⟩)) ∗
  ptsTo (sp + 0x5270#64) dq (leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + 0x5280#64) dq (leBytes128 (vecs ⟨18, by decide⟩)) ∗
  ptsTo (sp + 0x5290#64) dq (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + 0x52a0#64) dq (leBytes128 (vecs ⟨20, by decide⟩)) ∗
  ptsTo (sp + 0x52b0#64) dq (leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + 0x52c0#64) dq (leBytes128 (vecs ⟨22, by decide⟩)) ∗
  ptsTo (sp + 0x52d0#64) dq (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + 0x52e0#64) dq (leBytes128 (vecs ⟨24, by decide⟩)) ∗
  ptsTo (sp + 0x52f0#64) dq (leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + 0x5300#64) dq (leBytes128 (vecs ⟨26, by decide⟩)) ∗
  ptsTo (sp + 0x5310#64) dq (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + 0x5320#64) dq (leBytes128 (vecs ⟨28, by decide⟩)) ∗
  ptsTo (sp + 0x5330#64) dq (leBytes128 (vecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + 0x5340#64) dq (leBytes128 (vecs ⟨30, by decide⟩)) ∗
  ptsTo (sp + 0x5350#64) dq (leBytes128 (vecs ⟨31, by decide⟩))

theorem poly5160Slots_of_ptsTo (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    ptsTo (sp + 0x5160#64) dq (vec32ToBytes vecs) ⊢ poly5160Slots sp dq vecs := by
  rw [ptsTo_vec32ToBytes_eq_slots16 (sp + 0x5160#64) dq vecs]
  dsimp only [poly5160Slots, vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

theorem ptsTo_of_poly5160Slots (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    poly5160Slots sp dq vecs ⊢ ptsTo (sp + 0x5160#64) dq (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16 (sp + 0x5160#64) dq vecs]
  dsimp only [poly5160Slots, vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

/-- Shared helper: Stage 1 + Stage 2 vector views agree with `PolyVec128` of `neonInvNttStage16`. -/
theorem hwStage2_eq_polyVec128 {p0 : Poly16} (hp0 : p0.size = 256)
    {v1 v2 : Fin 32 → BitVec 128}
    (hv1 : ∀ (c : Nat) (hc : c < 16),
      (v1 ⟨2 * c, by omega⟩, v1 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer2Pair (PolyVec128 p0 ⟨2 * c, by omega⟩)
          (PolyVec128 p0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c))
    (hv2 : ∀ (c : Nat) (hc : c < 16),
      (v2 ⟨2 * c, by omega⟩, v2 ⟨2 * c + 1, by omega⟩) =
        hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩)
          (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)) :
    v2 = PolyVec128 (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true p0).1).1 := by
  have heq1 : v1 = PolyVec128 (neonInvNttStage16 2 127 true p0).1 := by
    funext ⟨idx, hidx⟩
    have hc : idx / 2 < 16 := by omega
    have hpair := (hv1 (idx / 2) hc).trans (polyVec128_invNttStage2 hp0 hc).symm
    by_cases he : idx % 2 = 0
    · have h0 : 2 * (idx / 2) = idx := by omega
      simpa [h0] using congrArg Prod.fst hpair
    · have h1 : 2 * (idx / 2) + 1 = idx := by omega
      simpa [h1] using congrArg Prod.snd hpair
  have hp1_sz : (neonInvNttStage16 2 127 true p0).1.size = 256 :=
    neonInvNttStage16_size hp0 (by decide) (by decide)
  rcases e1 : neonInvNttStage16 2 127 true p0 with ⟨p1, k1⟩
  rw [e1] at heq1 hp1_sz; dsimp only at heq1 hp1_sz; subst heq1
  funext ⟨idx, hidx⟩
  have hc : idx / 2 < 16 := by omega
  have hpair := (hv2 (idx / 2) hc).trans (polyVec128_invNttStage4 hp1_sz hc).symm
  by_cases he : idx % 2 = 0
  · have h0 : 2 * (idx / 2) = idx := by omega
    simpa [h0] using congrArg Prod.fst hpair
  · have h1 : 2 * (idx / 2) + 1 = idx := by omega
    simpa [h1] using congrArg Prod.snd hpair

@[expose] def natVecSlots5160 (sp : BitVec 64) (f : Nat → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (sp + BitVec.ofNat 64 (0x5160 + 16 * k)) .full (leBytes128 (f k)) ∗
      natVecSlots5160 sp f (k + 1) n

section Slots5160
attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

set_option maxRecDepth 262144 in
theorem ptsTo_poly16_eq_st0_5160 (sp : BitVec 64) (p : Poly16) :
    ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 p)) =
      natVecSlots5160 sp (st0 p) 0 32 := by
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      vec32SlotsFrom (sp + 0x5160#64) .full (PolyVec128 p) k n =
        natVecSlots5160 sp (st0 p) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vec32SlotsFrom, natVecSlots5160]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      have haddr : (sp + 0x5160#64) + BitVec.ofNat 64 (16 * k) =
          sp + BitVec.ofNat 64 (0x5160 + 16 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hfin, haddr, polyVec128_eq_st0 p k hk]
  exact haux 0 32 (by decide)

set_option maxRecDepth 262144 in
theorem stOut_5160_eq_ptsTo_poly16 (sp : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlots5160 sp (stOut p2) 0 32 =
      ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  subst hp2
  change _ = ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dot)))
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      natVecSlots5160 sp (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) k n =
        vec32SlotsFrom (sp + 0x5160#64) .full (PolyVec128 (neonInvNttMontgomery16 dot)) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlots5160, vec32SlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      have haddr : (sp + 0x5160#64) + BitVec.ofNat 64 (16 * k) =
          sp + BitVec.ofNat 64 (0x5160 + 16 * k) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hfin, haddr, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 32 (by decide)

end Slots5160

theorem unpack_scratchSlot {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo a .full (leBytes128 v) ∗ R) post) :
    Reaches onExit pc (scratchSlot a ∗ R) post := by
  unfold scratchSlot
  rw [AtomSep.sepExists_sepConj_left]
  exact Reaches.exists_left h

@[expose] def keepNeon (pl0 : LinkPlacement) : SepProp :=
  CodeAtomLoaded decapsulateNeonAtom pl0
attribute [local irreducible] keepNeon

theorem with_subAtom_h {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ Q) →
        Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post := by
  let plSub := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
  have hdup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) ⊢
      CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ R := by
    unfold keepNeon
    conv => lhs; rw [AtomSep.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0), AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono hSub (Entails.refl _)
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtom idx bs).id + 0#64 =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
    change (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + 0#64 = _
    exact BitVec.add_zero _
  rw [← h0]
  refine hstep plSub fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    change (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepNeon
  exact AtomSep.sepConj_elim_right _ _

theorem align_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb1 rb2 : MachineRegs} {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ regsOwn rb1 ∗ R) (hrb : rb1 = rb2) (hpush : regsOwn rb2 ∗ R ⊢ Q)
    (hcont : Reaches onExit pc Q post) :
    Reaches onExit pc P post := by
  rw [hrb] at hpull
  exact Reaches.mono_pre (Entails.trans hpull hpush) hcont

theorem resolve_atom_248 (pl0 : LinkPlacement) (id : AtomId) :
    pl0.resolveTarget (.atom id 0) 248 = pl0.atomAddr id + 248#64 := by
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; simp only [BitVec.add_zero]; rfl

theorem resolve_atom_124 (pl0 : LinkPlacement) (id : AtomId) :
    pl0.resolveTarget (.atom id 0) 124 = pl0.atomAddr id + 124#64 := by
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; simp only [BitVec.add_zero]; rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB
