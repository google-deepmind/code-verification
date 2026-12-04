/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.BitsRdAux  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.BitsWrAux  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import

/-!
# Native bit codecs: the base-payload reader `rdBase` (NativeDes)

**Not trusted.** The copy state `CpSt` (the first `n` stream bits copied into the packed blob at
`hp + 1`), the one-bit copy step (`rdBit`, optional `rN := rT`, `putD`), the counted copy loop
`cpN`, the frame copier `cpFrame` by induction on the frame shape, and the blob close `baseFin`,
giving `rdBase_det`, the body of `LeafSpec.RdBaseOK`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Native.BitsRdBase

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor packBits writeWords unpackWords)
open OracleComp OracleSpec
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append
  execs_append execs_cons execs_nil)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rX rC rT rI rONE rZ rWR rN rSB rD
  set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt)
open Computational.Proofs.WordRAM.Native.Code (BitsAt rdBit putBit putD cpBit cpN cpFrame baseFin
  rdBase loopC)
open Computational.Proofs.WordRAM.Native.Layout (Frame encList)
open Computational.Proofs.WordRAM.Native.LeafSpec (RdPre BasePre BasePost)
open Computational.Proofs.WordRAM.Native.BitsRdAux (rdBit_data rdBit_safe det_point loopC_parts
  loopT_const)
open Computational.Proofs.WordRAM.Native.BitsWrAux (PBPre PBPost PBRegs putBit_det
  writeWords_writeWords_le wordsAt_writeWords)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK)

variable {w : Nat}

/-! ## 1. Arithmetic and memory facts -/

theorem pre_mono {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} {M : RAMMacros} {p : RAMProgram r}
    {o len t : Nat} {Pre Pre' : RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {Q : RAMCfg r → RAMCfg r → Prop} (h : DetB (spec := spec) w M p o len Pre g Q t)
    (hPre : ∀ c, Pre' c → Pre c) : DetB (spec := spec) w M p o len Pre' g Q t :=
  h.mono' hPre (fun _ _ _ h => h) le_rfl

theorem writeWords_lt {m : Nat → Nat} {a x : Nat} (L : List Nat) (h : x < a) :
    writeWords m a L x = m x := by
  simp only [writeWords]; split_ifs <;> first | rfl | omega

theorem writeWords_ge {m : Nat → Nat} {a x : Nat} (L : List Nat) (h : a + L.length ≤ x) :
    writeWords m a L x = m x := by
  simp only [writeWords]; split_ifs <;> first | rfl | omega

theorem writeWords_nil (m : Nat → Nat) (a : Nat) : writeWords m a [] = m := by
  funext x; simp [writeWords]

theorem packBits_nil (w : Nat) : packBits w [] = [] := by
  unfold packBits
  generalize wordsFor w ([] : List Bool).length = k
  cases k <;> rfl

theorem packBits_len {bs : List Bool} (hw : 0 < w) : (packBits w bs).length = wordsFor w bs.length :=
  Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw bs

theorem wordsFor_mono {n n' : Nat} (h : n ≤ n') : wordsFor w n ≤ wordsFor w n' := by
  unfold wordsFor
  split
  · exact le_rfl
  · exact Nat.div_le_div_right (by omega)

theorem wordsFor_le_self (hw : 0 < w) (n : Nat) : wordsFor w n ≤ n := by
  unfold wordsFor
  have hw0 : w ≠ 0 := by omega
  simp only [hw0, ↓reduceIte]
  rcases n with _ | n
  · exact Nat.le_of_eq (Nat.div_eq_of_lt (by omega))
  · apply Nat.div_le_of_le_mul
    have : n + 1 + w - 1 = n + w := by omega
    rw [this]
    nlinarith

theorem two_mul_le_two_pow : ∀ w : Nat, 0 < w → 2 * w ≤ 2 ^ w
  | w + 1, _ => by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    rw [pow_succ]; omega

theorem sq_le_two_pow : ∀ w : Nat, w * w ≤ 2 ^ w + w
  | 0 => by simp
  | w + 1 => by
    have ih := sq_le_two_pow w
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; simp
    · have := two_mul_le_two_pow w h
      nlinarith

/-- The blob close fits: `n / w < hp` and `hp + 1 + n < 2 ^ w` give `n + w < 2 ^ w`. -/
theorem fin_fit {n hp : Nat} (hw : 0 < w) (hb : n / w < hp) (hf : hp + 1 + n < 2 ^ w) :
    n + w < 2 ^ w := by
  by_contra hc
  have h1 : n < hp * w := (Nat.div_lt_iff_lt_mul hw).mp hb
  have h2 : hp + 2 ≤ w := by omega
  have h3 := Nat.mul_le_mul_right w h2
  have h4 := sq_le_two_pow w
  rw [Nat.add_mul] at h3
  omega

theorem drop_cons_step {T R : List Bool} {n : Nat} {x : Bool} (h : T.drop n = x :: R) :
    T[n]? = some x ∧ T.drop (n + 1) = R := by
  constructor
  · have := congrArg (fun l => l[0]?) h
    simpa using this
  · have := congrArg (List.drop 1) h
    simpa [List.drop_drop, Nat.add_comm] using this

theorem drop_append_step {T a R : List Bool} {n : Nat} (h : T.drop n = a ++ R) :
    T.drop (n + a.length) = R := by
  have := congrArg (List.drop a.length) h
  simpa [List.drop_drop, Nat.add_comm] using this

/-- `encList` after its leading flag. -/
@[expose] def tailEnc : List (List Bool) → List Bool
  | [] => []
  | a :: l => a ++ encList id l

theorem encList_split : ∀ t : List (List Bool), encList id t = (!t.isEmpty) :: tailEnc t
  | [] => rfl
  | _ :: _ => rfl

theorem encList_length (k : Nat) : ∀ cs : List (List Bool), (∀ u ∈ cs, u.length = k) →
    (encList id cs).length = cs.length * (k + 1) + 1
  | [], _ => by simp [encList]
  | a :: l, h => by
    have ha : a.length = k := h a (by simp)
    have hl := encList_length k l (fun u hu => h u (by simp [hu]))
    rw [Computational.Proofs.WordRAM.Native.Layout.encList_cons]
    simp only [List.length_cons, List.length_append, id, hl, ha]
    ring

theorem tailEnc_length (k : Nat) (cs : List (List Bool)) (h : ∀ u ∈ cs, u.length = k) :
    (tailEnc cs).length = cs.length * (k + 1) := by
  have := encList_length k cs h
  rw [encList_split, List.length_cons] at this
  omega

/-! ## 2. The copy state -/

/-- Environment of `rdBase` at entry data `d`: constants, the stream `T` at `rC`/`rSB`, the stream
words below `hp`, and room for the blob. -/
structure Env (w : Nat) (T : List Bool) (d : RAMData numRegs) : Prop where
  wpos : 0 < w
  one : d.regs rONE = 1
  zero : d.regs rZ = 0
  wr : d.regs rWR = w
  bits : BitsAt w d.mem (d.regs rC) (d.regs rSB) T
  fit : d.regs rC + d.regs rSB + T.length < 2 ^ w
  below : d.regs rC + (d.regs rSB + T.length) / w < d.regs regHp
  bfit : d.regs regHp + 1 + T.length < 2 ^ w

/-- Copy state: the first `n` bits of `T` consumed and packed at `hp + 1`, `rI = n`. -/
@[expose] def CpSt (w : Nat) (T : List Bool) (d : RAMData numRegs) (n : Nat) (c : RAMCfg numRegs) :
    Prop :=
  n ≤ T.length ∧ c.data.regs rI = n ∧ c.data.regs rSB = d.regs rSB + n ∧
    c.data.mem = writeWords d.mem (d.regs regHp + 1) (packBits w (T.take n)) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rI → i ≠ rD → i ≠ rN → i ≠ rSB → c.data.regs i = d.regs i

section
variable {T : List Bool} {d : RAMData numRegs}

theorem cp_regs (hE : Env w T d) {n : Nat} {c : RAMCfg numRegs} (h : CpSt w T d n c) :
    c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
      c.data.regs rC = d.regs rC ∧ c.data.regs regHp = d.regs regHp := by
  obtain ⟨-, -, -, -, hR⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hR rONE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE.one]
  · rw [hR rZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE.zero]
  · rw [hR rWR (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hE.wr]
  · exact hR rC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hR regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem cp_congr {n : Nat} {c c' : RAMCfg numRegs} (h : CpSt w T d n c)
    (hm : c'.data.mem = c.data.mem) (hr : ∀ i, i ≠ rN → c'.data.regs i = c.data.regs i) :
    CpSt w T d n c' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, by rw [hr rI (by decide), h2], by rw [hr rSB (by decide), h3], by rw [hm, h4],
    fun i a b c d e f => by rw [hr i e, h5 i a b c d e f]⟩

/-- The stream bit under the cursor of a copy state. -/
theorem cp_bit (hE : Env w T d) {n : Nat} {c : RAMCfg numRegs} (h : CpSt w T d n c)
    (hn : n < T.length) :
    (c.data.mem (c.data.regs rC + c.data.regs rSB / w)).testBit (c.data.regs rSB % w) = T[n] := by
  have hC := (cp_regs hE h).2.2.2.1
  obtain ⟨-, -, hSB, hM, -⟩ := h
  rw [hM, hC, hSB, writeWords_lt]
  · exact hE.bits n hn
  · have := hE.below
    have : (d.regs rSB + n) / w ≤ (d.regs rSB + T.length) / w := Nat.div_le_div_right (by omega)
    omega

/-- The optional `rN := rT` between the read and the write. -/
@[expose] def midL (f : Bool) : List (RAMInstr numRegs) := if f then [.copy rN rT] else []

theorem midL_data (f : Bool) (c : RAMCfg numRegs) :
    SafeAll w (midL f) c ∧ (execs (midL f) c).data.mem = c.data.mem ∧
    (execs (midL f) c).data.regs rN = (if f then c.data.regs rT else c.data.regs rN) ∧
    ∀ i, i ≠ rN → (execs (midL f) c).data.regs i = c.data.regs i := by
  cases f
  · simp [midL, SafeAll]
  · refine ⟨by simp [midL, SafeAll, Safe], by simp [midL, exec], by simp [midL, exec],
      fun i hi => by simp [midL, exec, Function.update_apply, hi]⟩

theorem rd_mid (hE : Env w T d) (f : Bool) {n : Nat} {x : Bool} (hx : T[n]? = some x)
    {c : RAMCfg numRegs} (hc : CpSt w T d n c) :
    SafeAll w (rdBit rC rSB ++ midL f) c ∧
    (execs (rdBit rC rSB ++ midL f) c).data.mem = c.data.mem ∧
    (execs (rdBit rC rSB ++ midL f) c).data.regs rT = (if x then 1 else 0) ∧
    (execs (rdBit rC rSB ++ midL f) c).data.regs rSB = c.data.regs rSB + 1 ∧
    (execs (rdBit rC rSB ++ midL f) c).data.regs rN =
      (if f then (if x then 1 else 0) else c.data.regs rN) ∧
    ∀ i, i ≠ rX → i ≠ rT → i ≠ rSB → i ≠ rN →
      (execs (rdBit rC rSB ++ midL f) c).data.regs i = c.data.regs i := by
  obtain ⟨hnT, hTn⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨h1, -, hw, hC, -⟩ := cp_regs hE hc
  have hbit := cp_bit hE hc hnT
  obtain ⟨hM1, hT1, hSB1, hR1⟩ := rdBit_data c h1 hw
  rw [hbit, hTn] at hT1
  obtain ⟨hS2, hM2, hN2, hR2⟩ := midL_data (w := w) f (execs (rdBit rC rSB) c)
  rw [execs_append, safeAll_append]
  refine ⟨⟨rdBit_safe c hE.wpos h1 hw ?_, hS2⟩, by rw [hM2, hM1], by rw [hR2 rT (by decide), hT1],
    by rw [hR2 rSB (by decide), hSB1], ?_, fun i a b s nn => by rw [hR2 i nn, hR1 i a b s]⟩
  · unfold Fits; rw [hC, hc.2.2.1]; have := hE.fit; omega
  · rw [hN2]
    cases f
    · simp [hR1 rN (by decide) (by decide) (by decide)]
    · simp [hT1]

theorem take_succ_of {n : Nat} {x : Bool} (hx : T[n]? = some x) :
    T.take (n + 1) = T.take n ++ [x] := by
  rw [List.take_add_one, hx]; rfl

theorem pb_pre (hE : Env w T d) (f : Bool) {n : Nat} {x : Bool} (hx : T[n]? = some x)
    {c : RAMCfg numRegs} (hc : CpSt w T d n c) :
    PBPre w regHp rI true (T.take n) x (execs (rdBit rC rSB ++ midL f) c) := by
  obtain ⟨hnT, -⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨-, hM, hT, -, -, hR⟩ := rd_mid hE f hx hc
  obtain ⟨h1, hz, hw, -, hH⟩ := cp_regs hE hc
  obtain ⟨-, hI, -, hM0, -⟩ := hc
  have hlt : (T.take n).length = n := by rw [List.length_take]; omega
  refine ⟨hE.wpos, ?_, ?_, ?_, hT, ?_, ?_, ?_⟩
  · rw [hR rONE (by decide) (by decide) (by decide) (by decide), h1]
  · rw [hR rZ (by decide) (by decide) (by decide) (by decide), hz]
  · rw [hR rWR (by decide) (by decide) (by decide) (by decide), hw]
  · rw [hM, hM0, hR regHp (by decide) (by decide) (by decide) (by decide), hH]
    exact wordsAt_writeWords _ _ _
  · rw [hR rI (by decide) (by decide) (by decide) (by decide), hI, hlt]
  · unfold Fits
    rw [hR regHp (by decide) (by decide) (by decide) (by decide), hH, hlt]
    have := hE.bfit
    simp only [↓reduceIte]
    omega

end

/-! ## 3. One copied bit -/

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}

section
variable {T : List Bool} {d : RAMData numRegs}

/-- `rdBit; [rN := rT]; putD`: copy the stream bit `x = T[n]` into the blob. -/
theorem step_det (hE : Env w T d) (f : Bool) (n : Nat) (x : Bool) (hx : T[n]? = some x)
    (o o2 : Nat) (ho2 : o2 = o + 8 + (if f then 1 else 0))
    (hb : BlockAt p o (rdBit rC rSB ++ (midL f ++ putD o2))) :
    ∃ g, DetB (spec := spec) w M p o (rdBit rC rSB ++ (midL f ++ putD o2)).length
      (CpSt w T d n) g
      (fun c c' => CpSt w T d (n + 1) c' ∧
        c'.data.regs rN = if f then (if x then 1 else 0) else c.data.regs rN)
      (8 + (if f then 1 else 0) + 12) := by
  subst ho2
  obtain ⟨hnT, -⟩ := List.getElem?_eq_some_iff.mp hx
  have hw := hE.wpos
  have hlen : (rdBit rC rSB ++ midL f).length = 8 + (if f then 1 else 0) := by
    cases f <;> rfl
  have hb2 : BlockAt p o ((rdBit rC rSB ++ midL f) ++ putD (o + 8 + if f then 1 else 0)) := by
    rw [List.append_assoc]; exact hb
  have hP : BlockAt p (o + 8 + if f then 1 else 0) (putD (o + 8 + if f then 1 else 0)) := by
    have := hb2.right; rwa [hlen, ← Nat.add_assoc] at this
  obtain ⟨gP, hPd⟩ := putBit_det (spec := spec) (w := w) (M := M) regHp rI true
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ _ hP
  have e : o + 8 + (if f then 1 else 0) = o + (rdBit rC rSB ++ midL f).length := by
    rw [hlen]; omega
  rw [e] at hPd
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb2.left).mono'
    (Pre' := CpSt w T d n) (Q' := fun _ _ => True)
    (fun c hc => (rd_mid hE f hx hc).1) (fun _ _ _ _ => trivial) le_rfl
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    ((det_seq hA hPd (fun c _ hc _ => ⟨_, _, pb_pre hE f hx hc⟩)).mono' (fun c h => h)
      (fun c _ hc hq => ?_) ?_) ?_⟩
  · obtain ⟨-, hq⟩ := hq
    obtain ⟨hI2, hM2, hR2⟩ := hq _ _ (pb_pre hE f hx hc)
    obtain ⟨-, hM, -, hSB, hN, hR⟩ := rd_mid hE f hx hc
    have hH := (cp_regs hE hc).2.2.2.2
    obtain ⟨hn, hI, hSB0, hM0, hR0⟩ := hc
    simp only [↓reduceIte] at hM2
    have hlt : (T.take n).length = n := by rw [List.length_take]; omega
    have hle : (packBits w (T.take n)).length ≤ (packBits w (T.take n ++ [x])).length := by
      rw [packBits_len hw, packBits_len hw]; exact wordsFor_mono (by simp)
    refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hI2, hlt]
    · rw [hR2 rSB (by decide) (by decide) (by decide) (by decide), hSB, hSB0]; omega
    · rw [hM2, hR regHp (by decide) (by decide) (by decide) (by decide), hH, hM, hM0,
        take_succ_of hx, writeWords_writeWords_le _ _ hle]
    · intro i a b c' d' e f'
      rw [hR2 i d' a b c', hR i a b f' e, hR0 i a b c' d' e f']
    · rw [hR2 rN (by decide) (by decide) (by decide) (by decide), hN]
  · rw [hlen]; cases f <;> simp
  · simp only [List.length_append, Computational.Proofs.WordRAM.Native.Code.putBit_length]
    omega

/-! ## 4. The counted copy loop `cpN` -/

theorem cpN_det (hE : Env w T d) (n k : Nat) (hk : n + k ≤ T.length) (o : Nat)
    (hb : BlockAt p o (cpN o)) :
    ∃ g, DetB (spec := spec) w M p o (cpN o).length
      (fun c => CpSt w T d n c ∧ c.data.regs rN = k) g
      (fun _ c' => CpSt w T d (n + k) c') (k * 23 + 1) := by
  have hb' : BlockAt p o (loopC (.eq rN rZ) o
      (fun o' => cpBit o' ++ [RAMInstr.bin RAMBinOp.sub rN rN rONE])) := hb
  obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'
  have hfit := hE.fit
  obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 21)
    (.eq rN rZ)
    (fun j c => j ≤ k ∧ CpSt w T d (n + k - j) c ∧ c.data.regs rN = j)
    (fun c => c.data.regs rN) hbr hj (fun _ _ _ h => h)
    (fun c _ h => by
      obtain ⟨-, hc, hN⟩ := h
      simp [condHolds, hN, (cp_regs hE hc).2.1])
    (fun j c _ h => by
      obtain ⟨-, hc, hN⟩ := h
      simp [condHolds, hN, (cp_regs hE hc).2.1])
    (fun j c h => h.2.2)
    (fun j => by
      by_cases hj1 : j + 1 ≤ k
      swap
      · exact ⟨_, (det_vac (spec := spec) (w := w) (M := M) (p := p) _ _ 21 id
          (fun _ c' => j ≤ k ∧ CpSt w T d (n + k - j) c' ∧ c'.data.regs rN = j)).mono'
          (fun c h => hj1 h.1) (fun _ _ h _ => (hj1 h.1).elim) le_rfl⟩
      have hm : n + k - (j + 1) < T.length := by omega
      have hS := step_det (spec := spec) (M := M) (p := p) hE false (n + k - (j + 1)) _
        (List.getElem?_eq_getElem hm) (o + 1) (o + 1 + 8) (by simp) hbody.left
      obtain ⟨gS, hS⟩ := hS
      have hC := det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hbody.right
      refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
        ((det_seq (pre_mono hS (Pre' := fun c => j + 1 ≤ k ∧
            CpSt w T d (n + k - (j + 1)) c ∧ c.data.regs rN = j + 1) (fun c h => h.2.1)) hC (fun c _ hc hq => ?_)).mono' (fun c h => h)
          (fun c _ hc hq => ?_) (by simp)) (by simp [Computational.Proofs.WordRAM.Native.Code.cpBit_length, midL, Computational.Proofs.WordRAM.Native.Code.putBit_length])⟩
      · obtain ⟨-, hN1⟩ := hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hN1
        simp only [SafeAll, Safe, RAMBinOp.eval, Fits, and_true, hN1, hc.2.2]
        omega
      · obtain ⟨⟨hc1, hN1⟩, -⟩ := hq
        simp only [Bool.false_eq_true, ↓reduceIte] at hN1
        have h1 := (cp_regs hE hc1).1
        generalize gS c = c1 at hc1 hN1 h1 ⊢
        refine ⟨by omega, ?_, ?_⟩
        · rw [show n + k - j = n + k - (j + 1) + 1 by omega]
          exact cp_congr hc1 (by simp [exec])
            (fun i hi => by simp [exec, Function.update_apply, hi])
        · simp [exec, RAMBinOp.eval, hN1, hc.2.2, h1])
    k
  refine ⟨gL, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    (hL.mono' (fun c h => ⟨le_rfl, by rw [Nat.add_sub_cancel]; exact h.1, h.2⟩)
      (fun c _ _ h => by have := h.2.1; rwa [Nat.sub_zero] at this) (by simp [loopT_const]))
    (by simp [Computational.Proofs.WordRAM.Native.Code.cpN_length,
      Computational.Proofs.WordRAM.Native.Code.cpBit_length])⟩

/-! ## 5. Frames -/

theorem cpFrame_det (hE : Env w T d) : ∀ (fr : Frame) (o n : Nat) (b S : List Bool),
    n ≤ T.length → fr.OK b → T.drop n = b ++ S → BlockAt p o (cpFrame fr o) →
    ∃ g, DetB (spec := spec) w M p o (cpFrame fr o).length (CpSt w T d n) g
      (fun _ c' => CpSt w T d (n + b.length) c')
      (64 * (b.length + LeafSpec.Frame.size fr))
  | .fixed k, o, n, b, S, hn, hok, hT, hb => by
    have hk : b.length = k := hok
    have hlen : n + k ≤ T.length := by
      have := congrArg List.length hT; simp at this; omega
    have hfit := hE.fit
    have hb' : BlockAt p o ([RAMInstr.const rN k] ++ cpN (o + 1)) := hb
    obtain ⟨gN, hN⟩ := cpN_det (spec := spec) (M := M) (p := p) hE n k hlen (o + 1) hb'.right
    have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb'.left).mono'
      (Pre' := CpSt w T d n) (Q' := fun _ _ => True)
      (fun c hc => by simp only [SafeAll, Safe, Fits, and_true]; omega)
      (fun _ _ _ _ => trivial) le_rfl
    refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_seq hA hN (fun c _ hc _ => ⟨cp_congr hc (by simp [exec])
          (fun i hi => by simp [exec, Function.update_apply, hi]), by simp [exec]⟩)).mono'
        (fun c h => h) (fun c _ _ hq => by rw [hk]; exact hq.2) ?_) ?_⟩
    · simp only [LeafSpec.Frame.size, List.length_singleton]; omega
    · simp only [Computational.Proofs.WordRAM.Native.Code.cpFrame, List.length_append,
        List.length_singleton, List.length_cons, List.length_nil]; omega
  | .listFixed k, o, n, b, S, hn, hok, hT, hb => by
    obtain ⟨cs, hcs, rfl⟩ := hok
    have hfit := hE.fit
    have hencl := encList_length k cs hcs
    have hTl : n + (encList id cs).length + S.length = T.length := by
      have := congrArg List.length hT; simp at this; omega
    -- the leading flag
    have hb' : BlockAt p o ((rdBit rC rSB ++ (midL true ++ putD (o + 9))) ++
        loopC (.eq rN rZ) (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length)
          (fun o' => ([RAMInstr.const rN k] ++ cpN (o' + 1)) ++
            (rdBit rC rSB ++ (midL true ++ putD (o' + 1 + (cpN (o' + 1)).length + 9))))) := hb
    rw [encList_split] at hT
    obtain ⟨hx0, hT1⟩ := drop_cons_step hT
    obtain ⟨gF, hF⟩ := step_det (spec := spec) (M := M) (p := p) hE true n _ hx0 o (o + 9)
      (by simp) hb'.left
    obtain ⟨hbr, hj, hbody⟩ := loopC_parts hb'.right
    -- the loop
    let Inv : Nat → RAMCfg numRegs → Prop := fun j c => ∃ m cs2,
      cs2.length = j ∧ (∀ u ∈ cs2, u.length = k) ∧ T.drop m = tailEnc cs2 ++ S ∧
        CpSt w T d m c ∧ c.data.regs rN = (if j = 0 then 0 else 1)
    obtain ⟨gL, hL⟩ := det_loopK (spec := spec) (w := w) (M := M) (p := p)
      (fun _ => k * 23 + 23) (.eq rN rZ) Inv
      (fun c => (T.length - S.length - c.data.regs rI) / (k + 1)) hbr hj (fun _ _ _ h => h)
      (fun c _ h => by
        obtain ⟨m, cs2, hl, -, -, hc, hN⟩ := h
        simp [condHolds, hN, hl, (cp_regs hE hc).2.1])
      (fun j c _ h => by
        obtain ⟨m, cs2, hl, -, -, hc, hN⟩ := h
        simp [condHolds, hN, hl, (cp_regs hE hc).2.1])
      (fun j c h => by
        obtain ⟨m, cs2, hl, hall, hTm, hc, -⟩ := h
        have h1 := congrArg List.length hTm
        rw [List.length_drop, List.length_append, tailEnc_length k cs2 hall, hl] at h1
        rw [hc.2.1, show T.length - S.length - m = (j + 1) * (k + 1) by omega,
          Nat.mul_div_cancel _ (by omega)])
      (fun j => by
        refine det_point _ _ (fun c0 _ h0 => ?_)
        obtain ⟨m, cs2, hl, hall, hTm, hc0, hN0⟩ := h0
        obtain _ | ⟨u, t⟩ := cs2
        · simp at hl
        have hu : u.length = k := hall u (by simp)
        have hall' : ∀ v ∈ t, v.length = k := fun v hv => hall v (by simp [hv])
        have htl : t.length = j := by simpa using hl
        have hTm' : T.drop m = u ++ (encList id t ++ S) := by
          rw [hTm]; simp [tailEnc]
        have hTk := drop_append_step hTm'
        rw [hu, encList_split] at hTk
        obtain ⟨hx1, hT2⟩ := drop_cons_step hTk
        have hmk : m + k ≤ T.length := by
          have := hc0.1; have := congrArg List.length hTm'; simp at this; omega
        have hB : BlockAt p (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length + 1)
            ([RAMInstr.const rN k] ++ (cpN (o + (rdBit rC rSB ++ (midL true ++
              putD (o + 9))).length + 1 + 1) ++ (rdBit rC rSB ++ (midL true ++
              putD (o + (rdBit rC rSB ++ (midL true ++ putD (o + 9))).length + 1 + 1 +
                (cpN (o + (rdBit rC rSB ++ (midL true ++
                  putD (o + 9))).length + 1 + 1)).length + 9))))) := by
          rw [← List.append_assoc]; exact hbody
        obtain ⟨gN, hN⟩ := cpN_det (spec := spec) (M := M) (p := p) hE m k hmk _ hB.right.left
        obtain ⟨gS, hS⟩ := step_det (spec := spec) (M := M) (p := p) hE true (m + k) _ hx1 _ _
          (by simp) hB.right.right
        have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hB.left).mono'
          (Pre' := fun c => c = c0) (Q' := fun _ _ => True)
          (fun c hc => by subst c; simp only [SafeAll, Safe, Fits, and_true]; omega)
          (fun _ _ _ _ => trivial) le_rfl
        refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
          ((det_seq hA (det_seq hN hS (fun c _ _ hq => hq)) (fun c _ hc _ => ?_)).mono'
            (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
        · subst c
          exact ⟨cp_congr hc0 (by simp [exec])
            (fun i hi => by simp [exec, Function.update_apply, hi]), by simp [exec]⟩
        · intro _
          subst c
          obtain ⟨-, -, hc3, hN3⟩ := hq
          refine ⟨m + k + 1, t, htl, hall', hT2, hc3, ?_⟩
          rw [hN3]
          cases t <;> simp at htl ⊢ <;> omega
        · simp; omega
        · simp [midL, Computational.Proofs.WordRAM.Native.Code.cpN_length,
            Computational.Proofs.WordRAM.Native.Code.putBit_length])
      cs.length
    refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_seq hF hL (fun c _ hc hq => ?_)).mono' (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
    · obtain ⟨hc1, hN1⟩ := hq
      refine ⟨n + 1, cs, rfl, hcs, hT1, hc1, ?_⟩
      rw [hN1]
      cases cs <;> simp
    · obtain ⟨-, m, cs2, hl, -, hTm, hc, -⟩ := hq
      rw [List.length_eq_zero_iff] at hl
      subst hl
      have h1 := congrArg List.length hTm
      simp only [tailEnc, List.nil_append, List.length_drop] at h1
      have hm := hc.1
      rw [show n + (encList id cs).length = m by omega]
      exact hc
    · rw [loopT_const, hencl]
      simp only [LeafSpec.Frame.size, ↓reduceIte]
      nlinarith
    · simp [midL, Computational.Proofs.WordRAM.Native.Code.cpFrame_length,
        Computational.Proofs.WordRAM.Native.Code.cpFrameLen,
        Computational.Proofs.WordRAM.Native.Code.cpN_length,
        Computational.Proofs.WordRAM.Native.Code.putBit_length]
  | .seq f g, o, n, b, S, hn, hok, hT, hb => by
    obtain ⟨b1, b2, rfl, h1, h2⟩ := hok
    have hb' : BlockAt p o (cpFrame f o ++ cpFrame g (o + (cpFrame f o).length)) := hb
    obtain ⟨g1, hd1⟩ := cpFrame_det hE f o n b1 (b2 ++ S) hn h1 (by rw [hT, List.append_assoc])
      hb'.left
    obtain ⟨g2, hd2⟩ := cpFrame_det hE g _ (n + b1.length) b2 S
      (by have := congrArg List.length hT; simp at this; omega) h2
      (drop_append_step (by rw [hT, List.append_assoc])) hb'.right
    refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
      ((det_seq hd1 hd2 (fun c _ _ hq => hq)).mono' (fun c h => h)
        (fun c _ _ hq => by rw [List.length_append, ← Nat.add_assoc]; exact hq.2) ?_) ?_⟩
    · simp only [LeafSpec.Frame.size, List.length_append]; omega
    · simp only [Computational.Proofs.WordRAM.Native.Code.cpFrame, List.length_append]

end

/-! ## 6. Closing the blob, and `rdBase` -/

theorem baseFin_data (c : RAMCfg numRegs) (hw0 : 0 < w) (h1 : c.data.regs rONE = 1)
    (hw : c.data.regs rWR = w) (hfit : c.data.regs rI + w < 2 ^ w)
    (hhp : c.data.regs regHp + 1 + c.data.regs rI < 2 ^ w) :
    SafeAll w baseFin c ∧
    (execs baseFin c).data.mem =
      Function.update c.data.mem (c.data.regs regHp) (c.data.regs rI) ∧
    (execs baseFin c).data.regs rN = c.data.regs regHp ∧
    (execs baseFin c).data.regs regHp = c.data.regs regHp + 1 + wordsFor w (c.data.regs rI) ∧
    ∀ i, i ≠ rD → i ≠ rN → i ≠ regHp → (execs baseFin c).data.regs i = c.data.regs i := by
  have hwf := wordsFor_le_self hw0 (c.data.regs rI)
  have hwf' : wordsFor w (c.data.regs rI) = (c.data.regs rI + w - 1) / w := by
    simp [wordsFor, show w ≠ 0 by omega]
  have hdl : (c.data.regs rI + w - 1) / w ≤ c.data.regs rI + w - 1 := Nat.div_le_self _ _
  refine ⟨by simp +decide [baseFin, SafeAll, Safe, exec, RAMBinOp.eval, Function.update_apply, Fits, h1, hw]; omega,
    by simp [baseFin, exec],
    by simp +decide [baseFin, exec, Function.update_apply],
    by simp +decide [baseFin, exec, RAMBinOp.eval, Function.update_apply, h1, hw, hwf']; omega,
    fun i a b e => by simp [baseFin, exec, Function.update_apply, a, b, e]⟩

theorem rdBase_det (fr : Frame) (bs : List Bool) (o : Nat) (hok : fr.OK bs)
    (hb : BlockAt p o (rdBase fr o)) :
    ∃ g, DetB (spec := spec) w M p o (rdBase fr o).length
      (fun c => RdPre w bs c ∧ BasePre w bs c) g (BasePost w bs)
      (64 * (bs.length + LeafSpec.Frame.size fr) + 16) := by
  refine det_point _ _ (fun c0 _ h0 => ?_)
  obtain ⟨⟨hw0, h1, hz, hw, hbits, hfit⟩, ⟨hbelow, hbfit⟩⟩ := h0
  have hE : Env w bs c0.data := ⟨hw0, h1, hz, hw, hbits, hfit, hbelow, hbfit⟩
  have hb' : BlockAt p o ([RAMInstr.const rI 0] ++ (cpFrame fr (o + 1) ++ baseFin)) := hb
  obtain ⟨gF, hFd⟩ := cpFrame_det (spec := spec) (M := M) (p := p) hE fr (o + 1) 0 bs []
    (Nat.zero_le _) hok (by simp) hb'.right.left
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hb'.left).mono'
    (Pre' := fun c => c = c0) (Q' := fun _ _ => True)
    (fun c hc => by subst c; simp [SafeAll, Safe, Fits])
    (fun _ _ _ _ => trivial) le_rfl
  have hC := det_straight (spec := spec) (w := w) (M := M) (p := p) _ _ hb'.right.right
  have hfin : bs.length + w < 2 ^ w := by
    refine fin_fit hw0 (hp := c0.data.regs regHp) ?_ hbfit
    have : bs.length / w ≤ (c0.data.regs rSB + bs.length) / w := Nat.div_le_div_right (by omega)
    omega
  refine ⟨_, Computational.Proofs.WordRAM.Compile.MacroWord.Ser.DetB.len_eq
    ((det_seq hA (det_seq hFd hC (fun c _ hc hq => ?_)) (fun c _ hc _ => ?_)).mono'
      (fun c h => h) (fun c _ hc hq => ?_) ?_) ?_⟩
  · -- `baseFin` safety
    rw [Nat.zero_add] at hq
    obtain ⟨h1', -, hw', -, hH⟩ := cp_regs hE hq
    have hI := hq.2.1
    exact (baseFin_data (gF c) hw0 h1' hw' (by rw [hI]; exact hfin)
      (by rw [hI, hH]; exact hbfit)).1
  · -- entry
    subst c
    refine ⟨Nat.zero_le _, by simp [exec], by simp [exec], ?_, ?_⟩
    · simp [exec, packBits_nil, writeWords_nil]
    · intro i a b e _ _ _
      simp [exec, Function.update_apply, e]
  · -- exit
    intro _
    subst c
    obtain ⟨-, hq, -⟩ := hq
    rw [Nat.zero_add] at hq
    obtain ⟨h1', -, hw', -, hH⟩ := cp_regs hE hq
    obtain ⟨-, hI, hSB, hM, hR⟩ := hq
    generalize gF (execs [RAMInstr.const rI 0] c0) = c2 at h1' hw' hH hI hSB hM hR ⊢
    obtain ⟨-, hM3, hN3, hH3, hR3⟩ := baseFin_data c2 hw0 h1' hw' (by rw [hI]; exact hfin)
      (by rw [hI, hH]; exact hbfit)
    rw [hI, hH] at hM3 hH3
    rw [hH] at hN3
    rw [List.take_length] at hM
    have hpl := packBits_len (bs := bs) hw0
    refine ⟨hN3, hH3, ⟨?_, le_rfl, le_rfl, ?_⟩, ?_, ?_, ?_⟩
    · rw [hM3]; simp
    · rw [hM3, Computational.Proofs.WordRAM.Compile.Prims.unpackWords_congr (w := w)
        (mem := writeWords c0.data.mem (c0.data.regs regHp + 1) (packBits w bs))]
      · rw [← hM]
        rw [hM]
        exact Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits hw0 _ _ bs
      · intro j _
        rw [Function.update_of_ne (by omega), hM]
    · intro a ha
      rw [hM3, Function.update_of_ne (by omega), hM]
      rcases ha with ha | ha
      · exact writeWords_lt _ (by omega)
      · exact writeWords_ge _ (by omega)
    · rw [hR3 rSB (by decide) (by decide) (by decide), hSB]
    · intro i a b c' d' e f' g'
      rw [hR3 i d' e g', hR i a b c' d' e f']
  · simp [baseFin]; omega
  · simp [Computational.Proofs.WordRAM.Native.Code.rdBase, baseFin]
    omega

end Computational.Proofs.WordRAM.Native.BitsRdBase
