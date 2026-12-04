/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.Des  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryGN  -- proof-setup: allow-public-import

/-!
# Native deserializer: the `DesFOKN` block contract (NativeDes)

**Not trusted.**

`nwCode D inp off dstR o` wraps a native deserializer node `D : NDesI w enc L` into a block meeting
`QueryGN.DesFOKN`: the whole packed answer `packBits w (pre ++ bs)` at `regs inp`, the bit offset
`|pre|` in `regs off`.

* `nwP` (8 instructions): `rWR := w`, the cursor normalized to `rC := inp + off / w`,
  `rSB := off % w`, `rONE := 1`, `rZ := 0`, the destination cell `rR := hp + 1`, `hp := hp + 2`;
* `D.code`;
* `load dstR rR`.

`nw_desFOKN` proves the contract for any `D`; `ndes_desFOKN` instantiates it with the full recursion
`Des.ndes`. The time/space budget `tD |bs|` must cover `alloc v + time v + |bs| + w + 16`.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp Fits wordsFor packBits)
open ReductionDsl (Sig Ty)

namespace Computational.Proofs.WordRAM.Native.DesFOKN

open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq QFree QFree.append
  noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rN rSB rD
  fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (qfree_lit)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Compile.Codec (DesFPost)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFPreN DesFOKN)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc LayOK)
open Computational.Proofs.WordRAM.Native.Code (BitsAt)
open Computational.Proofs.WordRAM.Native.DesI (NScratch nscr_ne NDesPre NDesPost NDesI)
open Computational.Proofs.WordRAM.Native.Des (LayW ndes)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Arithmetic and stream facts -/

theorem div_split {w : Nat} (hw : 0 < w) (a n : Nat) : a / w + (a % w + n) / w = (a + n) / w := by
  have := Nat.mod_add_div a w
  rw [show a + n = (a % w + n) + w * (a / w) by omega, Nat.add_mul_div_left _ _ hw]; omega

theorem div_le_wordsFor {w : Nat} (m : Nat) : m / w ≤ wordsFor w m := by
  unfold wordsFor
  split
  · subst_vars; simp
  · exact Nat.div_le_div_right (by omega)

/-- `BitsAt` with the bit offset normalized below `w`. -/
theorem bitsAt_norm {w : Nat} (hw : 0 < w) {mem : Nat → Nat} {a off : Nat} {bs : List Bool}
    (h : BitsAt w mem a off bs) : BitsAt w mem (a + off / w) (off % w) bs := by
  intro i hi
  have hx := h i hi
  have e : off + i = (off % w + i) + w * (off / w) := by have := Nat.mod_add_div off w; omega
  rw [e, Nat.add_mul_div_left _ _ hw, Nat.add_mul_mod_self_left] at hx
  rwa [show a + ((off % w + i) / w + off / w) = a + off / w + (off % w + i) / w by omega] at hx

theorem fits_w {w : Nat} : Fits w w := Nat.lt_two_pow_self

/-! ## 2. The setup segment -/

/-- Setup: constants, normalized cursor `(rC, rSB) := (inp + off / w, off % w)`, destination cell
`rR := hp + 1`, `hp := hp + 2`. -/
@[expose] def nwP (w : Nat) (inp off : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const rWR w, .bin .div rT off rWR, .bin .add rC inp rT, .bin .mod rSB off rWR,
    .const rONE 1, .const rZ 0, .bin .add rR regHp rONE, .bin .add regHp rR rONE]

theorem nwP_length (w : Nat) (inp off : Fin numRegs) : (nwP w inp off).length = 8 := rfl

theorem qfree_nwP (w : Nat) (inp off : Fin numRegs) : QFree (nwP w inp off) := qfree_lit rfl

/-- Register-aliasing side conditions of the setup segment. -/
structure NwRegs (inp off : Fin numRegs) : Prop where
  i1 : inp ≠ rWR
  i2 : inp ≠ rT
  o1 : off ≠ rWR
  o2 : off ≠ rT
  o3 : off ≠ rC

theorem nwP_facts {w : Nat} {inp off : Fin numRegs} (hr : NwRegs inp off) (c : RAMCfg numRegs) :
    (execs (nwP w inp off) c).data.mem = c.data.mem ∧
    (execs (nwP w inp off) c).data.regs rWR = w ∧
    (execs (nwP w inp off) c).data.regs rONE = 1 ∧
    (execs (nwP w inp off) c).data.regs rZ = 0 ∧
    (execs (nwP w inp off) c).data.regs rC = c.data.regs inp + c.data.regs off / w ∧
    (execs (nwP w inp off) c).data.regs rSB = c.data.regs off % w ∧
    (execs (nwP w inp off) c).data.regs rR = c.data.regs regHp + 1 ∧
    (execs (nwP w inp off) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (∀ i, i ≠ rWR → i ≠ rT → i ≠ rC → i ≠ rSB → i ≠ rONE → i ≠ rZ → i ≠ rR → i ≠ regHp →
      (execs (nwP w inp off) c).data.regs i = c.data.regs i) := by
  obtain ⟨i1, i2, o1, o2, o3⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · intro i h1 h2 h3 h4 h5 h6 h7 h8
    simp only [regHp] at h8
    simp +decide [nwP, execs, exec, Function.update_apply, regHp, h1, h2, h3, h4, h5, h6, h7, h8]
  all_goals simp +decide [nwP, execs, exec, RAMBinOp.eval, regHp, i1, i2,
      o1, o2, o3, Nat.add_assoc]

theorem nwP_safe {w : Nat} (hw : 0 < w) {inp off : Fin numRegs} (hr : NwRegs inp off)
    (c : RAMCfg numRegs) (h1 : Fits w (c.data.regs inp + c.data.regs off / w))
    (h2 : Fits w (c.data.regs regHp + 2)) : SafeAll w (nwP w inp off) c := by
  obtain ⟨i1, i2, o1, o2, o3⟩ := hr
  have hw2 : w < 2 ^ w := Nat.lt_two_pow_self
  have hd : Fits w (c.data.regs off / w) := fits_mono h1 (by omega)
  have hm : Fits w (c.data.regs off % w) := by
    unfold Fits; exact lt_trans (Nat.mod_lt _ hw) hw2
  have h1' : Fits w 1 := by unfold Fits; omega
  have h0 : Fits w 0 := by unfold Fits; omega
  have hp1 : Fits w (c.data.regs regHp + 1) := fits_mono h2 (by omega)
  simp only [regHp] at h2 hp1
  simp +decide [nwP, SafeAll, Safe, exec, RAMBinOp.eval, regHp, i1, i2,
    o1, o2, o3, fits_w, hd, hm, h1, h1', h0, hp1, h2, Nat.add_assoc]

/-! ## 3. The wrapped block -/

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}

/-- **The `DesFOKN` block** around a native deserializer node. -/
@[expose] def nwCode {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs)
    (o : Nat) : List (RAMInstr numRegs) :=
  nwP w inp off ++ (D.code (o + 8) ++ [.load dstR rR])

theorem nwCode_length {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs)
    (o : Nat) : (nwCode D inp off dstR o).length = 8 + D.len + 1 := by
  simp [nwCode, nwP, D.code_length]; omega

theorem qfree_nwCode {t : Ty S} {L : Lay t} (D : NDesI w enc L) (inp off dstR : Fin numRegs)
    (o : Nat) : QFree (nwCode D inp off dstR o) :=
  (qfree_nwP w inp off).append ((D.qfree _).append (qfree_lit rfl))

theorem load_facts (dstR : Fin numRegs) (c : RAMCfg numRegs) :
    (execs [.load dstR rR] c).data.mem = c.data.mem ∧
    (execs [.load dstR rR] c).data.regs dstR = c.data.mem (c.data.regs rR) ∧
    (∀ i, i ≠ dstR → (execs [.load dstR rR] c).data.regs i = c.data.regs i) := by
  refine ⟨rfl, ?_, fun i h => ?_⟩
  · simp [execs, exec]
  · simp [execs, exec, h]

/-- **Native deserializer → `DesFOKN`.** For any native deserializer node `D` of layout `L`, the
block `nwCode D inp off dstR` meets `DesFOKN` for every input relation `In` that pins
`bs = layEnc enc L v`, the layout invariants, and a budget `tD |bs|` covering
`alloc v + time v + |bs| + w + 16`. -/
theorem nw_desFOKN {t : Ty S} {L : Lay t} (D : NDesI w enc L) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      D.alloc v + D.time v + bs.length + w + 16 ≤ tD bs.length)
    (hc : BlockAt p o (nwCode D inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + D.len + 1) hb inp off inLen dstR Keep t tD In := by
  intro pre bs v hv
  obtain ⟨hbs, hl, hvf, hbd⟩ := hIn bs v hv
  subst hbs
  obtain ⟨hbP, hrest⟩ := blockAt_app hc (nwP_length w inp off)
  obtain ⟨hbD, hbL⟩ := blockAt_app hrest (D.code_length (o + 8))
  rw [show o + 8 + D.len = o + (8 + D.len) by omega] at hbL
  obtain ⟨gD, hD⟩ := D.ok (spec := spec) M p (o + 8) v hl hvf hbD
  -- abbreviations
  have hplen : ∀ xs : List Bool, (packBits w xs).length = wordsFor w xs.length :=
    fun xs => Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw xs
  let Pre := DesFPreN w hb inp off inLen (tD (layEnc enc L v).length) pre (layEnc enc L v)
  -- the setup segment
  have hP : DetB (spec := spec) w M p o 8 Pre (execs (nwP w inp off)) (fun _ _ => True) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (nwP w inp off) o hbP).mono'
      (fun c h => by
        obtain ⟨hoff, -, -, hin, -, -, hfit⟩ := h
        rw [hplen, List.length_append] at hin
        have := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
        have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length
          (layEnc enc L v).length)
        refine nwP_safe hw hr c (fits_mono hfit ?_) (fits_mono hfit (by omega))
        rw [hoff]; omega)
      (fun _ _ _ _ => trivial) le_rfl
  have hL : DetB (spec := spec) w M p (o + (8 + D.len)) 1 (fun _ => True)
      (execs [.load dstR rR]) (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) [.load dstR rR] _ hbL).mono'
      (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ _ => trivial) le_rfl
  have h1 := det_seq hP hD (fun c _ hpre _ => by
    obtain ⟨m1, rWR1, rONE1, rZ1, rC1, rSB1, rR1, rHp1, -⟩ := nwP_facts (w := w) hr c
    obtain ⟨hoff, -, hW, hin, -, -, hfit⟩ := hpre
    rw [hplen, List.length_append] at hin
    have hdiv := div_le_wordsFor (w := w) (pre.length + (layEnc enc L v).length)
    have hsp := div_split hw pre.length (layEnc enc L v).length
    have hmod := Nat.mod_lt pre.length hw
    have h2 := Nat.div_le_div_right (c := w) (Nat.le_add_right pre.length (layEnc enc L v).length)
    rw [hoff] at rC1 rSB1
    refine ⟨hw, rONE1, rZ1, rWR1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m1, rC1, rSB1]
      exact bitsAt_norm hw (Bits.bitsAt_of_packBits_append hw hW)
    · rw [rC1, rSB1, rR1]; omega
    · rw [rR1, rHp1]; omega
    · rw [rC1, rSB1]; exact fits_mono hfit (by omega)
    · rw [rHp1]; exact fits_mono hfit (by omega))
  have h2 := det_seq h1 hL (fun _ _ _ _ => trivial)
  have hNQ := noQ_of_block hc (qfree_nwCode D inp off dstR o)
  rw [nwCode_length] at hNQ
  refine ⟨_, h2.mono (fun c hc => hc) (fun c c' hcc hh => ?_) (by omega)⟩
  obtain ⟨hpc, hpre⟩ := hcc
  obtain ⟨hpc', rfl, ⟨⟨-, hpost⟩, -⟩⟩ := hh
  refine ⟨hpc', ?_⟩
  have hq := DetB.queries h2 hNQ hpc hpre
  obtain ⟨m1, -, -, -, -, -, rR1, rHp1, r1o⟩ := nwP_facts (w := w) hr c
  obtain ⟨hHp, -, hRep, hMem, hRegs⟩ := hpost
  obtain ⟨mL, rLd, rLo⟩ := load_facts dstR (gD (execs (nwP w inp off) c))
  obtain ⟨-, -, -, -, -, hbhp, -⟩ := hpre
  have hRR : (gD (execs (nwP w inp off) c)).data.regs rR = c.data.regs regHp + 1 := by
    rw [hRegs rR (by decide) (by decide), rR1]
  have hHp' : (execs [.load dstR rR] (gD (execs (nwP w inp off) c))).data.regs regHp =
      c.data.regs regHp + 2 + D.alloc v := by
    rw [rLo regHp (Ne.symm hdH), hHp, rHp1]
  refine ⟨?_, ?_, ?_, ?_, hq, fun i hi => ?_⟩
  · rw [hHp', mL, rLd, hRR]
    have := hRep hb (by rw [rHp1]; omega)
    rwa [rHp1, rR1] at this
  · rw [hHp']; omega
  · rw [hHp']; omega
  · intro a ha
    rw [mL, hMem a (by rw [rR1]; omega) (Or.inl (by rw [rHp1]; omega)), m1]
  · obtain ⟨hs, hh, h1, hz, hwr, hcc, hrr, hd⟩ := hKeep i hi
    obtain ⟨-, ht, -, -, -, hsb⟩ := nscr_ne hs
    rw [rLo i hd, hRegs i hs hh, r1o i hwr ht hcc hsb h1 hz hrr hh]

/-- **The full native deserializer meets `DesFOKN`** (`Des.ndes` wrapped by `nwCode`). -/
theorem ndes_desFOKN {t : Ty S} (L : Lay t) (hL : LayW w L) (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb : Nat) (inp off inLen dstR : Fin numRegs) (Keep : Fin numRegs → Prop) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) (hr : NwRegs inp off) (hdH : dstR ≠ regHp)
    (hKeep : ∀ i, Keep i → ¬ NScratch i ∧ i ≠ regHp ∧ i ≠ rONE ∧ i ≠ rZ ∧ i ≠ rWR ∧ i ≠ rC ∧
      i ≠ rR ∧ i ≠ dstR)
    (hIn : ∀ bs v, In bs v → bs = layEnc enc L v ∧ LayOK enc L v ∧ ValFitsW w enc t v ∧
      (ndes w enc hw L hL).alloc v + (ndes w enc hw L hL).time v + bs.length + w + 16 ≤
        tD bs.length)
    (hc : BlockAt p o (nwCode (ndes w enc hw L hL) inp off dstR o)) :
    DesFOKN (spec := spec) w M enc p o (8 + (ndes w enc hw L hL).len + 1) hb inp off inLen dstR
      Keep t tD In :=
  nw_desFOKN (ndes w enc hw L hL) hw M p o hb inp off inLen dstR Keep tD In hr hdH hKeep hIn hc

end Computational.Proofs.WordRAM.Native.DesFOKN
