/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWord.SerComb  -- proof-setup: allow-public-import

/-!
# Deserializer combinators (op-call templates, H12b)

**Not trusted.**

Deserializer instances (`OpIface.DesI`) for composite types, built from child instances:
`desProd`, `desOpt`, and `desSum`. Because `DesI` bump-allocates at `regHp` and preserves `rR`,
each composite node allocates one extra word right after its child slot (`childSlot + 1`) to save
the caller's destination `rR`, then restores `rR` in 2 instructions after the child finishes.
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open ReductionDsl (Sig Ty SigCodec)

namespace Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp Repr BlobAt triePathBelow
  ValFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  execs_pc)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq
  det_ite_true det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc iteC iteC_parts)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rWR rN rSB
  fits_mono set_regs)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (QFree QFree.append)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (DesI DesIPre DesIPost Scratch
  qfree_lit qfree_iteC)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (det_point blockAt_app)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Representation lowering and shared snippets -/

theorem triePathBelow_lower (mem : Nat → Nat) {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ d p i, triePathBelow mem hb hp d p i → triePathBelow mem hb' hp d p i
  | 0, p, _, hbp => fun hp0 => by have := hbp hp0; omega
  | d + 1, p, i, hbp => fun hp0 => by
      obtain ⟨h0, h1, h2⟩ := hbp hp0
      exact ⟨by omega, h1, triePathBelow_lower mem h d _ i h2⟩

theorem blobAt_lower {w : Nat} (mem : Nat → Nat) {hb hb' hp p : Nat} {bs : List Bool}
    (h : hb' ≤ hb) (hbl : BlobAt w mem hb hp p bs) : BlobAt w mem hb' hp p bs :=
  ⟨hbl.1, by have := hbl.2.1; omega, hbl.2.2.1, hbl.2.2.2⟩

/-- Lowering the ghost heap base `hb` preserves `Repr` for every `Ty S` (including lists/tables). -/
theorem Repr_lower_all {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {hb hb' hp : Nat} (h : hb' ≤ hb) :
    ∀ (t : Ty S) (v : t.denote) (x : Nat),
      Repr w enc hb hp mem t v x → Repr w enc hb' hp mem t v x
  | .base _, _, _, hr => ⟨hr.1, hr.2.1, blobAt_lower mem h hr.2.2⟩
  | .unit, _, _, hr => hr
  | .bool, _, _, hr => hr
  | .nat, _, _, hr => hr
  | .opt _, none, _, hr => hr
  | .opt t, some a, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, Repr_lower_all h t a _ hr.2.2.2⟩
  | .prod t u, _, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, Repr_lower_all h t _ _ hr.2.2.2.1,
        Repr_lower_all h u _ _ hr.2.2.2.2⟩
  | .sum t _, .inl a, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h t a _ hr.2.2.2.2⟩
  | .sum _ u, .inr b, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2.1, Repr_lower_all h u b _ hr.2.2.2.2⟩
  | .list t, _, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun k hk =>
        ⟨by have := (hr.2.2.2.2.2 k hk).1; omega, (hr.2.2.2.2.2 k hk).2.1,
          Repr_lower_all h t _ _ (hr.2.2.2.2.2 k hk).2.2⟩⟩
  | .tbl t, _, _, hr =>
      ⟨hr.1, by have := hr.2.1; omega, hr.2.2.1, fun i hi =>
        ⟨triePathBelow_lower mem h w _ i (hr.2.2.2 i hi).1,
          Repr_lower_all h t _ _ (hr.2.2.2 i hi).2⟩⟩

/-- Restore `rR` from the save word `mem[rR + 1]`. -/
@[expose] def desRestoreR : List (RAMInstr numRegs) := [.bin .add rR rR rONE, .load rR rR]

/-- Read a tag word from `rSB` into `rT` and advance `rSB`. -/
@[expose] def desTagPre : List (RAMInstr numRegs) := [.load rT rSB, .bin .add rSB rSB rONE]

theorem desRestoreR_facts (c : RAMCfg numRegs) :
    (execs desRestoreR c).data.mem = c.data.mem ∧
    (execs desRestoreR c).data.regs rR = c.data.mem (c.data.regs rR + c.data.regs rONE) ∧
    (∀ i, i ≠ rR → (execs desRestoreR c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h1 => ?_⟩ <;>
    simp +decide [desRestoreR, exec, set_regs, RAMBinOp.eval, *]

theorem desRestoreR_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rR + 1)) : SafeAll w desRestoreR c := by
  simp +decide [desRestoreR, SafeAll, Safe, RAMBinOp.eval, h1]
  exact hf

theorem desTagPre_facts (c : RAMCfg numRegs) :
    (execs desTagPre c).data.mem = c.data.mem ∧
    (execs desTagPre c).data.regs rT = c.data.mem (c.data.regs rSB) ∧
    (execs desTagPre c).data.regs rSB = c.data.regs rSB + c.data.regs rONE ∧
    (∀ i, i ≠ rT → i ≠ rSB → (execs desTagPre c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h1 h2 => ?_⟩ <;>
    simp +decide [desTagPre, exec, set_regs, RAMBinOp.eval, *]

theorem desTagPre_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rSB + 1)) : SafeAll w desTagPre c := by
  simp +decide [desTagPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  exact hf

/-! ## 2. Products -/

/-- Allocate `[slot0, slot1, savedD]` at `hp`: link `mem[D] := hp`, `mem[hp + 2] := D`,
`rR := hp`, `hp := hp + 3`. -/
@[expose] def desProdP1 : List (RAMInstr numRegs) :=
  [.store rR regHp, .bin .add rT regHp rONE, .bin .add rT rT rONE,
    .store rT rR, .copy rR regHp, .bin .add regHp rT rONE]

/-- Advance `rR` from `slot0` (`hp`) to `slot1` (`hp + 1`). -/
@[expose] def desProdP2 : List (RAMInstr numRegs) := [.bin .add rR rR rONE]

theorem desProdP1_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desProdP1 c).data.mem =
      Function.update (Function.update c.data.mem (c.data.regs rR) (c.data.regs regHp))
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs desProdP1 c).data.regs rR = c.data.regs regHp ∧
    (execs desProdP1 c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ regHp → (execs desProdP1 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [desProdP1, exec, set_regs, RAMBinOp.eval, *]

theorem desProdP1_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs regHp + 3)) : SafeAll w desProdP1 c := by
  simp +decide [desProdP1, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
  exact ⟨fits_mono hf (by omega), fits_mono hf (by omega), fits_mono hf (by omega)⟩

theorem desProdP2_facts (c : RAMCfg numRegs) :
    (execs desProdP2 c).data.mem = c.data.mem ∧
    (execs desProdP2 c).data.regs rR = c.data.regs rR + c.data.regs rONE ∧
    (∀ i, i ≠ rR → (execs desProdP2 c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, fun i h1 => ?_⟩ <;>
    simp +decide [desProdP2, exec, set_regs, RAMBinOp.eval, *]

theorem desProdP2_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1)
    (hf : Fits w (c.data.regs rR + 1)) : SafeAll w desProdP2 c := by
  simp +decide [desProdP2, SafeAll, Safe, RAMBinOp.eval, h1]
  exact hf

section Prod

variable [SigCodec S] {w : Nat} {t u : Ty S}

@[expose] def desProdCode (A : DesI w t) (B : DesI w u) (o : Nat) : List (RAMInstr numRegs) :=
  desProdP1 ++ (A.code (o + 6) ++ (desProdP2 ++ (B.code (o + 6 + A.len + 1) ++ desRestoreR)))

@[expose] def desProdAlloc (A : DesI w t) (B : DesI w u) (v : (Ty.prod t u).denote) : Nat :=
  3 + A.alloc v.1 + B.alloc v.2

@[expose] def desProdTime (A : DesI w t) (B : DesI w u) (v : (Ty.prod t u).denote) : Nat :=
  6 + (A.time v.1 + (1 + (B.time v.2 + 2)))

/-- Intermediate state at `c2` right after `A` finishes in `desProd`. -/
@[expose] def DesProdAfterA (A : DesI w t) (v1 : t.denote) (ws1 ws2 : List Nat)
    (c0 c2 : RAMCfg numRegs) : Prop :=
  c2.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + A.alloc v1 ∧
  c2.data.regs rR = c0.data.regs regHp ∧
  c2.data.regs rSB = c0.data.regs rSB + ws1.length ∧
  (∀ i, ¬ Scratch i → i ≠ regHp → c2.data.regs i = c0.data.regs i) ∧
  c2.data.mem (c0.data.regs rR) = c0.data.regs regHp ∧
  c2.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR ∧
  (∀ j (hj : j < ws2.length), c2.data.mem (c0.data.regs rSB + ws1.length + j) = ws2[j]) ∧
  Repr w sEnc (c0.data.regs regHp + 1 + 1 + 1) (c0.data.regs regHp + 1 + 1 + 1 + A.alloc v1)
    c2.data.mem t v1 (c2.data.mem (c0.data.regs regHp)) ∧
  (∀ a, a ≠ c0.data.regs rR →
    (a < c0.data.regs regHp ∨ c0.data.regs regHp + 1 + 1 + 1 + A.alloc v1 ≤ a) →
    c2.data.mem a = c0.data.mem a)

theorem desProd_tail {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (B : DesI w u) (o2 : Nat) (v : (Ty.prod t u).denote) (ws1 ws2 : List Nat)
    (c0 c2 : RAMCfg numRegs) (hv2 : ValFitsW w sEnc u v.2) (henc2 : u.LooseWordEnc w v.2 ws2)
    (hP2 : BlockAt p o2 desProdP2) (hBc : BlockAt p (o2 + 1) (B.code (o2 + 1)))
    (hP3 : BlockAt p (o2 + 1 + B.len) desRestoreR)
    (hpc2 : c2.pc = o2) (h1 : c0.data.regs rONE = 1) (h0 : c0.data.regs rZ = 0)
    (hwr : c0.data.regs rWR = w) (hRlt : c0.data.regs rR < c0.data.regs regHp)
    (hsb : c0.data.regs rSB + (ws1.length + ws2.length) ≤ c0.data.regs regHp)
    (hfit : Fits w (c0.data.regs regHp + (3 + A.alloc v.1 + B.alloc v.2) + 2))
    (hmid : DesProdAfterA A v.1 ws1 ws2 c0 c2) :
    ∃ g24, DetB (spec := spec) w M p o2 (1 + (B.len + 2)) (fun c => c = c2) g24
      (fun _ c5 => DesIPost w (.prod t u) v (ws1 ++ ws2) (desProdAlloc A B v) c0 c5)
      (1 + (B.time v.2 + 2)) := by
  obtain ⟨hpA, rRA, sbA, r2o, m2D, m2S, hbuf2, hrA0, mem2⟩ := hmid
  obtain ⟨gB, hB⟩ := B.ok (spec := spec) M p (o2 + 1) v.2 ws2 hv2 henc2 hBc
  -- P2
  obtain ⟨c3, hc3⟩ : ∃ c3, execs desProdP2 c2 = c3 := ⟨_, rfl⟩
  obtain ⟨m3, r3R, r3o⟩ := desProdP2_facts c2
  rw [hc3] at m3 r3R r3o
  have c2ONE : c2.data.regs rONE = 1 := (r2o rONE (by decide) (by decide)).trans h1
  rw [rRA, c2ONE] at r3R
  have hsafe2 : SafeAll w desProdP2 c2 :=
    desProdP2_safe c2 c2ONE (by rw [rRA]; exact fits_mono hfit (by omega))
  have hD2 : DetB (spec := spec) w M p o2 1 (fun c => c = c2) (execs desProdP2)
      (fun _ _ => True) 1 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desProdP2 o2 hP2).mono'
      (fun c h => h ▸ hsafe2) (fun _ _ _ _ => trivial) le_rfl
  have hpc3 : c3.pc = o2 + 1 := by rw [← hc3, execs_pc, hpc2]; rfl
  have r3Hp : c3.data.regs regHp = c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 := by
    rw [r3o regHp (by decide), hpA]
  have r3SB : c3.data.regs rSB = c0.data.regs rSB + ws1.length := by
    rw [r3o rSB (by decide), sbA]
  have r3o' : ∀ i, ¬ Scratch i → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [r3o i (fun e => hi (e ▸ by decide)), r2o i hi hh]
  have hpreB : DesIPre w ws2 (B.alloc v.2) c3 := by
    refine ⟨(r3o' rONE (by decide) (by decide)).trans h1,
      (r3o' rZ (by decide) (by decide)).trans h0,
      (r3o' rWR (by decide) (by decide)).trans hwr,
      by rw [r3R, r3Hp]; omega, by rw [r3SB, r3Hp]; omega,
      Or.inr (by rw [r3SB, r3R]; omega), fun j hj => by rw [r3SB, m3]; exact hbuf2 j hj,
      by rw [r3Hp]; exact fits_mono hfit (by omega)⟩
  have hB3 : DetB (spec := spec) w M p (o2 + 1) B.len (fun c => c = c3) gB
      (DesIPost w u v.2 ws2 (B.alloc v.2)) (B.time v.2) :=
    hB.mono' (fun c h => h ▸ hpreB) (fun _ _ _ h => h) le_rfl
  -- B
  obtain ⟨c4, hc4⟩ : ∃ c4, gB c3 = c4 := ⟨_, rfl⟩
  obtain ⟨hpc4, ⟨hpB, rRB, sbB, reprB, memB, regsB⟩, -⟩ := hB.facts hpc3 hpreB
  rw [hc4] at hpc4 hpB rRB sbB reprB memB regsB
  rw [r3Hp] at hpB reprB memB
  rw [r3R] at rRB reprB memB
  rw [r3SB] at sbB
  have hrB0 := reprB (c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1) le_rfl
  have r4o : ∀ i, ¬ Scratch i → i ≠ regHp → c4.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [regsB i hi hh, r3o' i hi hh]
  have m4S : c4.data.mem (c0.data.regs regHp + 1 + 1) = c0.data.regs rR := by
    rw [memB _ (by omega) (Or.inl (by omega)), m3, m2S]
  have m4D : c4.data.mem (c0.data.regs rR) = c0.data.regs regHp := by
    rw [memB _ (by omega) (Or.inl (by omega)), m3, m2D]
  have m40 : c4.data.mem (c0.data.regs regHp) = c2.data.mem (c0.data.regs regHp) := by
    rw [memB _ (by omega) (Or.inl (by omega)), m3]
  -- P3 (restore rR)
  obtain ⟨c5, hc5⟩ : ∃ c5, execs desRestoreR c4 = c5 := ⟨_, rfl⟩
  obtain ⟨m5, r5R, r5o⟩ := desRestoreR_facts c4
  rw [hc5] at m5 r5R r5o
  have c4ONE : c4.data.regs rONE = 1 := (r4o rONE (by decide) (by decide)).trans h1
  rw [rRB, c4ONE, m4S] at r5R
  have hsafe3 : SafeAll w desRestoreR c4 :=
    desRestoreR_safe c4 c4ONE (by rw [rRB]; exact fits_mono hfit (by omega))
  have hpost : DesIPost w (.prod t u) v (ws1 ++ ws2) (desProdAlloc A B v) c0 c5 := by
    have hagA : AgreeOn (c0.data.regs regHp + 1 + 1 + 1)
        (c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1) c2.data.mem c5.data.mem :=
      fun a _ ha2 => by rw [m5, memB a (by omega) (Or.inl ha2), m3]
    have htot : c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 + B.alloc v.2 =
        c0.data.regs regHp + desProdAlloc A B v := by unfold desProdAlloc; omega
    refine ⟨by rw [r5o regHp (by decide), hpB, htot], r5R,
      by rw [r5o rSB (by decide), sbB, List.length_append]; omega, fun hb' hle => ?_,
      fun a ha hout => ?_,
      fun i hi hh => by rw [r5o i (fun e => hi (e ▸ by decide)), r4o i hi hh]⟩
    · rw [m5, m4D]
      refine ⟨by omega, hle, by rw [← htot]; omega, ?_, ?_⟩
      · rw [m40]
        have hAtr := Repr_transfer w sEnc hagA
          (hp' := c0.data.regs regHp + desProdAlloc A B v) (by rw [← htot]; omega) t v.1 _ hrA0
        rw [m5] at hAtr
        exact Repr_lower_all (by omega) t v.1 _ hAtr
      · rw [← htot]
        exact Repr_lower_all (by omega) u v.2 _ hrB0
    · rw [← htot] at hout
      have hmB : a < c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 ∨
          c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 + B.alloc v.2 ≤ a := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hmA : a < c0.data.regs regHp ∨ c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 ≤ a := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hneB : a ≠ c0.data.regs regHp + 1 := by
        rcases hout with h | h <;> omega
      rw [m5, memB a hneB hmB, m3, mem2 a ha hmA]
  have hD3 : DetB (spec := spec) w M p (o2 + 1 + B.len) 2 (fun c => c = c4)
      (execs desRestoreR) (fun _ _ => True) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hP3).mono'
      (fun c h => h ▸ hsafe3) (fun _ _ _ _ => trivial) le_rfl
  have h34 := det_seq hB3 hD3 (fun c _ h _ => by rw [h, hc4])
  have h24 := det_seq hD2 h34 (fun c _ h _ => by rw [h, hc3])
  refine ⟨_, h24.mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - e -
  show DesIPost w (.prod t u) v (ws1 ++ ws2) (desProdAlloc A B v) c0
    (execs desRestoreR (gB (execs desProdP2 c)))
  rw [e, hc3, hc4, hc5]
  exact hpost

theorem desProd_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (B : DesI w u) (o : Nat) (v : (Ty.prod t u).denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.prod t u) v) (henc : (Ty.prod t u).LooseWordEnc w v ws)
    (hc : BlockAt p o (desProdCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o (6 + (A.len + (1 + (B.len + 2))))
      (DesIPre w ws (desProdAlloc A B v)) g (DesIPost w (.prod t u) v ws (desProdAlloc A B v))
      (desProdTime A B v) := by
  obtain ⟨hP1, hrest⟩ := blockAt_app hc (by rfl : desProdP1.length = 6)
  obtain ⟨hAc, hrest⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨hP2, hrest⟩ := blockAt_app hrest (by rfl : desProdP2.length = 1)
  obtain ⟨hBc, hP3⟩ := blockAt_app hrest (B.code_length _)
  obtain ⟨ws1, ws2, rfl, henc1, henc2⟩ := henc
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + 6) v.1 ws1 hv.1 henc1 hAc
  refine det_point _ _ (fun c0 hpc hpre => ?_)
  obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  simp only [desProdAlloc, List.length_append] at hsb hdsb hbuf hfit
  -- P1
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desProdP1 c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1R, r1Hp, r1o⟩ := desProdP1_facts c0 h1
  rw [hc1] at m1 r1R r1Hp r1o
  have hsafe1 : SafeAll w desProdP1 c0 := desProdP1_safe c0 h1 (fits_mono hfit (by omega))
  have hD1 : DetB (spec := spec) w M p o 6 (fun c => c = c0) (execs desProdP1)
      (fun _ _ => True) 6 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desProdP1 o hP1).mono'
      (fun c h => h ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hpc1 : c1.pc = o + 6 := by rw [← hc1, execs_pc, hpc]; rfl
  have r1SB : c1.data.regs rSB = c0.data.regs rSB := r1o rSB (by decide) (by decide) (by decide)
  have hpreA : DesIPre w ws1 (A.alloc v.1) c1 := by
    refine ⟨(r1o rONE (by decide) (by decide) (by decide)).trans h1,
      (r1o rZ (by decide) (by decide) (by decide)).trans h0,
      (r1o rWR (by decide) (by decide) (by decide)).trans hwr,
      by rw [r1R, r1Hp]; omega, by rw [r1SB, r1Hp]; omega,
      Or.inr (by rw [r1SB, r1R]; omega), fun i hi => ?_, by rw [r1Hp]; exact fits_mono hfit (by omega)⟩
    rw [r1SB, m1, Function.update_of_ne (by omega),
      Function.update_of_ne (by rcases hdsb with h | h <;> omega),
      hbuf i (by omega), List.getElem_append_left hi]
  have hA1 : DetB (spec := spec) w M p (o + 6) A.len (fun c => c = c1) gA
      (DesIPost w t v.1 ws1 (A.alloc v.1)) (A.time v.1) :=
    hA.mono' (fun c h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  -- A
  obtain ⟨c2, hc2⟩ : ∃ c2, gA c1 = c2 := ⟨_, rfl⟩
  obtain ⟨hpc2, ⟨hpA, rRA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts hpc1 hpreA
  rw [hc2] at hpc2 hpA rRA sbA reprA memA regsA
  rw [r1Hp] at hpA reprA memA
  rw [r1R] at rRA reprA memA
  rw [r1SB] at sbA
  have hmid : DesProdAfterA A v.1 ws1 ws2 c0 c2 := by
    refine ⟨hpA, rRA, sbA, fun i hi hh => by
        rw [regsA i hi hh, r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide)) hh],
      by rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_of_ne (by omega),
           Function.update_self],
      by rw [memA _ (by omega) (Or.inl (by omega)), m1, Function.update_self],
      fun j hj => ?_,
      reprA (c0.data.regs regHp + 1 + 1 + 1) le_rfl,
      fun a ha hout => ?_⟩
    · rw [Nat.add_assoc, memA _ (by omega) (Or.inl (by omega)), m1,
        Function.update_of_ne (by omega),
        Function.update_of_ne (by rcases hdsb with h | h <;> omega),
        hbuf (ws1.length + j) (by omega), List.getElem_append_right (by omega)]
      simp
    · have hmA : a < c0.data.regs regHp + 1 + 1 + 1 ∨
          c0.data.regs regHp + 1 + 1 + 1 + A.alloc v.1 ≤ a := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hneA : a ≠ c0.data.regs regHp := by
        rcases hout with h | h <;> omega
      rw [memA a hneA hmA, m1, Function.update_of_ne (by rcases hout with h | h <;> omega),
        Function.update_of_ne ha]
  obtain ⟨g24, hTail⟩ := desProd_tail (spec := spec) M p A B (o + 6 + A.len) v ws1 ws2 c0 c2
    hv.2 henc2 hP2 hBc hP3 hpc2 h1 h0 hwr hRlt hsb hfit hmid
  have h14 := det_seq hA1 hTail (fun c _ h _ => by rw [h, hc2])
  have h04 := det_seq hD1 h14 (fun c _ h _ => by rw [h, hc1])
  refine ⟨_, h04.mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - - hq e
  rw [e] at hq ⊢
  exact hq.2.2

/-- **Product deserializer**: allocates `[slot0, slot1, savedD]`, deserializes both components, and
restores `rR`. -/
@[expose] def desProd (A : DesI w t) (B : DesI w u) : DesI w (.prod t u) where
  code := desProdCode A B
  len := 6 + (A.len + (1 + (B.len + 2)))
  code_length o := by
    simp [desProdCode, desProdP1, desProdP2, desRestoreR, A.code_length, B.code_length]; omega
  qfree o := (qfree_lit rfl).append ((A.qfree _).append
    ((qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl))))
  alloc := desProdAlloc A B
  time := desProdTime A B
  ok {ι spec _ _} M p o v ws hv he hc := desProd_ok (spec := spec) M p A B o v ws hv he hc

end Prod

/-! ## 3. Tagged-child helper (options and sums) -/

/-- `some` arm prologue: allocate `[slot0, savedD]` at `hp`, link `mem[D] := hp`,
`mem[hp + 1] := D`, `rR := hp`, `hp := hp + 2`. -/
@[expose] def desOptArmP : List (RAMInstr numRegs) :=
  [.store rR regHp, .bin .add rT regHp rONE, .store rT rR, .copy rR regHp,
    .bin .add regHp rT rONE]

/-- `sum` arm prologue (tag register `k`): allocate `[tag, slot1, savedD]` at `hp`, link
`mem[D] := hp`, `mem[hp] := regs k`, `mem[hp + 2] := D`, `rR := hp + 1`, `hp := hp + 3`. -/
@[expose] def desSumArmP (k : Fin numRegs) : List (RAMInstr numRegs) :=
  [.store rR regHp, .store regHp k, .bin .add rT regHp rONE, .bin .add rN rT rONE,
    .store rN rR, .copy rR rT, .bin .add regHp rN rONE]

theorem desOptArmP_facts (c : RAMCfg numRegs) (h1 : c.data.regs rONE = 1) :
    (execs desOptArmP c).data.mem =
      Function.update (Function.update c.data.mem (c.data.regs rR) (c.data.regs regHp))
        (c.data.regs regHp + 1) (c.data.regs rR) ∧
    (execs desOptArmP c).data.regs rR = c.data.regs regHp ∧
    (execs desOptArmP c).data.regs regHp = c.data.regs regHp + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ regHp → (execs desOptArmP c).data.regs i = c.data.regs i) := by
  refine ⟨?_, ?_, ?_, fun i h2 h3 h4 => ?_⟩ <;>
    simp +decide [desOptArmP, exec, set_regs, RAMBinOp.eval, *]

theorem desSumArmP_facts (k : Fin numRegs) (hk : k = rZ ∨ k = rONE) (c : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) :
    (execs (desSumArmP k) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs rR)
        (c.data.regs regHp)) (c.data.regs regHp) (c.data.regs k))
        (c.data.regs regHp + 1 + 1) (c.data.regs rR) ∧
    (execs (desSumArmP k) c).data.regs rR = c.data.regs regHp + 1 ∧
    (execs (desSumArmP k) c).data.regs regHp = c.data.regs regHp + 1 + 1 + 1 ∧
    (∀ i, i ≠ rR → i ≠ rT → i ≠ rN → i ≠ regHp →
      (execs (desSumArmP k) c).data.regs i = c.data.regs i) := by
  rcases hk with rfl | rfl <;>
    (refine ⟨?_, ?_, ?_, fun i h2 h3 h4 h5 => ?_⟩ <;>
      simp +decide [desSumArmP, exec, set_regs, RAMBinOp.eval, *])

section ChildArm

variable [SigCodec S] {w : Nat}

/-- Shared proof for a tagged arm `P ++ A.code ++ desRestoreR` entered at `c1` after `desTagPre` has
consumed `kv` from `c0` (`ws = kv :: ws'`), with child slot `hp0 + j` and header size `j + 2`. -/
theorem des_childK {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} {p : RAMProgram numRegs}
    {t t' : Ty S} (A : DesI w t) (a : t.denote) (v' : t'.denote) (kv : Nat) (ws' : List Nat)
    (P : List (RAMInstr numRegs)) (lp j o : Nat) (c0 c1 : RAMCfg numRegs)
    (hPl : P.length = lp)
    (hc : BlockAt p o (P ++ (A.code (o + lp) ++ desRestoreR)))
    (hva : ValFitsW w sEnc t a) (henca : t.LooseWordEnc w a ws')
    (hpre0 : DesIPre w (kv :: ws') ((j + 2) + A.alloc a) c0)
    (hsafeP : SafeAll w P c1)
    (hP_rR : (execs P c1).data.regs rR = c0.data.regs regHp + j)
    (hP_hp : (execs P c1).data.regs regHp = c0.data.regs regHp + (j + 2))
    (hP_sb : (execs P c1).data.regs rSB = c0.data.regs rSB + 1)
    (hP_regs : ∀ i, ¬ Scratch i → i ≠ regHp → (execs P c1).data.regs i = c0.data.regs i)
    (hP_mD : (execs P c1).data.mem (c0.data.regs rR) = c0.data.regs regHp)
    (hP_mS : (execs P c1).data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR)
    (hP_mem : ∀ x, x ≠ c0.data.regs rR →
      (x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x) →
      (execs P c1).data.mem x = c0.data.mem x)
    (hmk : ∀ (mem : Nat → Nat),
      (∀ x, x ≠ c0.data.regs regHp + j → x < c0.data.regs regHp + (j + 2) →
        mem x = (execs P c1).data.mem x) →
      Repr w sEnc (c0.data.regs regHp + (j + 2))
        (c0.data.regs regHp + ((j + 2) + A.alloc a)) mem t a (mem (c0.data.regs regHp + j)) →
      ∀ hb', hb' ≤ c0.data.regs regHp →
        Repr w sEnc hb' (c0.data.regs regHp + ((j + 2) + A.alloc a)) mem t' v'
          (c0.data.regs regHp)) :
    ∃ g, DetB (spec := spec) w M p o (lp + (A.len + 2)) (fun c => c = c1) g
      (fun c c' => c = c1 → DesIPost w t' v' (kv :: ws') ((j + 2) + A.alloc a) c0 c')
      (lp + (A.time a + 2)) := by
  obtain ⟨hPb, hrest⟩ := blockAt_app hc hPl
  obtain ⟨hAc, hRb⟩ := blockAt_app hrest (A.code_length _)
  obtain ⟨gA, hA⟩ := A.ok (spec := spec) M p (o + lp) a ws' hva henca hAc
  obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre0
  simp only [List.length_cons] at hsb hdsb hbuf
  obtain ⟨c2, hc2⟩ : ∃ c2, execs P c1 = c2 := ⟨_, rfl⟩
  rw [hc2] at hP_rR hP_hp hP_sb hP_regs hP_mD hP_mS hP_mem
  have hDP : DetB (spec := spec) w M p o lp (fun c => c = c1) (execs P) (fun _ _ => True) lp := by
    have hs := det_straight (spec := spec) (w := w) (M := M) (p := p) P o hPb
    rw [hPl] at hs
    exact hs.mono' (fun c h => h ▸ hsafeP) (fun _ _ _ _ => trivial) le_rfl
  have hpreA : DesIPre w ws' (A.alloc a) c2 := by
    refine ⟨(hP_regs rONE (by decide) (by decide)).trans h1,
      (hP_regs rZ (by decide) (by decide)).trans h0,
      (hP_regs rWR (by decide) (by decide)).trans hwr,
      by rw [hP_rR, hP_hp]; omega, by rw [hP_sb, hP_hp]; omega,
      Or.inr (by rw [hP_sb, hP_rR]; omega), fun i hi => ?_,
      by rw [hP_hp]; exact fits_mono hfit (by omega)⟩
    rw [hP_sb, Nat.add_assoc,
      hP_mem _ (by rcases hdsb with h | h <;> omega) (Or.inl (by omega)),
      hbuf (1 + i) (by omega)]
    simp [Nat.add_comm 1 i]
  have hA2 : DetB (spec := spec) w M p (o + lp) A.len (fun c => c = c2) gA
      (DesIPost w t a ws' (A.alloc a)) (A.time a) :=
    hA.mono' (fun c h => h ▸ hpreA) (fun _ _ _ h => h) le_rfl
  refine det_point _ _ (fun c0' hpc e1 => ?_)
  have hpc2 : c2.pc = o + lp := by rw [← hc2, execs_pc, ← e1, hpc, hPl]
  obtain ⟨c3, hc3⟩ : ∃ c3, gA c2 = c3 := ⟨_, rfl⟩
  obtain ⟨hpc3, ⟨hpA, rRA, sbA, reprA, memA, regsA⟩, -⟩ := hA.facts hpc2 hpreA
  rw [hc3] at hpc3 hpA rRA sbA reprA memA regsA
  rw [hP_hp] at hpA reprA memA
  rw [hP_rR] at rRA reprA memA
  rw [hP_sb] at sbA
  have hrA0 := reprA (c0.data.regs regHp + (j + 2)) le_rfl
  have r3o : ∀ i, ¬ Scratch i → i ≠ regHp → c3.data.regs i = c0.data.regs i := fun i hi hh => by
    rw [regsA i hi hh, hP_regs i hi hh]
  have c3ONE : c3.data.regs rONE = 1 := (r3o rONE (by decide) (by decide)).trans h1
  have m3S : c3.data.mem (c0.data.regs regHp + j + 1) = c0.data.regs rR := by
    rw [memA _ (by omega) (Or.inl (by omega)), hP_mS]
  have m3D : c3.data.mem (c0.data.regs rR) = c0.data.regs regHp := by
    rw [memA _ (by omega) (Or.inl (by omega)), hP_mD]
  obtain ⟨c4, hc4⟩ : ∃ c4, execs desRestoreR c3 = c4 := ⟨_, rfl⟩
  obtain ⟨m4, r4R, r4o⟩ := desRestoreR_facts c3
  rw [hc4] at m4 r4R r4o
  rw [rRA, c3ONE, m3S] at r4R
  have hsafeR : SafeAll w desRestoreR c3 := by
    simp +decide [desRestoreR, SafeAll, Safe, RAMBinOp.eval, rRA, c3ONE]
    exact fits_mono hfit (by omega)
  have hpost : DesIPost w t' v' (kv :: ws') ((j + 2) + A.alloc a) c0 c4 := by
    have htot : c0.data.regs regHp + (j + 2) + A.alloc a =
        c0.data.regs regHp + ((j + 2) + A.alloc a) := by omega
    refine ⟨by rw [r4o regHp (by decide), hpA, htot], r4R,
      by rw [r4o rSB (by decide), sbA, List.length_cons]; omega, fun hb' hle => ?_,
      fun x hx hout => ?_,
      fun i hi hh => by rw [r4o i (fun e => hi (e ▸ by decide)), r3o i hi hh]⟩
    · rw [m4, m3D]
      refine hmk c3.data.mem (fun x hx1 hx2 => ?_) (by rwa [← htot]) hb' hle
      rw [memA x hx1 (Or.inl hx2), hc2]
    · have hmA : x < c0.data.regs regHp + (j + 2) ∨
          c0.data.regs regHp + (j + 2) + A.alloc a ≤ x := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      have hmP : x < c0.data.regs regHp ∨ c0.data.regs regHp + (j + 2) ≤ x := by
        rcases hout with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [m4, memA x (by omega) hmA, hP_mem x hx hmP]
  have hDR : DetB (spec := spec) w M p (o + lp + A.len) 2 (fun c => c = c3)
      (execs desRestoreR) (fun _ _ => True) 2 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) desRestoreR _ hRb).mono'
      (fun c h => h ▸ hsafeR) (fun _ _ _ _ => trivial) le_rfl
  have h24 := det_seq hA2 hDR (fun c _ h _ => by rw [h, hc3])
  have hDP' : DetB (spec := spec) w M p o lp (fun c => c = c0') (execs P) (fun _ _ => True) lp :=
    hDP.mono' (fun c h => h.trans e1) (fun _ _ _ _ => trivial) le_rfl
  have h14 := det_seq hDP' h24 (fun c _ h _ => by rw [h, e1, hc2])
  refine ⟨_, h14.mono' (fun c h => h) ?_ le_rfl⟩
  rintro c - - - e -
  show DesIPost w t' v' (kv :: ws') ((j + 2) + A.alloc a) c0
    (execs desRestoreR (gA (execs P c)))
  rw [e, e1, hc2, hc3, hc4]
  exact hpost

end ChildArm

/-! ## 4. Options -/

section Opt

variable [SigCodec S] {w : Nat} {t : Ty S}

@[expose] def desOptCode (A : DesI w t) (o : Nat) : List (RAMInstr numRegs) :=
  desTagPre ++ iteC (.eq rT rZ) (o + 2)
    (fun o' => desOptArmP ++ (A.code (o' + 5) ++ desRestoreR))
    (fun _ => [.store rR rZ])

@[expose] def desOptAlloc (A : DesI w t) : (Ty.opt t).denote → Nat
  | none => 0
  | some a => 2 + A.alloc a

@[expose] def desOptTime (A : DesI w t) : (Ty.opt t).denote → Nat
  | none => 5
  | some a => 2 + ((5 + (A.time a + 2)) + 2)

theorem desOpt_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (o : Nat) (v : (Ty.opt t).denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.opt t) v) (henc : (Ty.opt t).LooseWordEnc w v ws)
    (hc : BlockAt p o (desOptCode A o)) :
    ∃ g, DetB (spec := spec) w M p o (2 + ((5 + (A.len + 2)) + 2 + 1))
      (DesIPre w ws (desOptAlloc A v)) g (DesIPost w (.opt t) v ws (desOptAlloc A v))
      (desOptTime A v) := by
  obtain ⟨hPre, hI⟩ := blockAt_app hc (by rfl : desTagPre.length = 2)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desOptArmP ++ (A.code (o + 2 + 1 + 5) ++ desRestoreR)).length = 5 + (A.len + 2) := by
    simp [desOptArmP, desRestoreR, A.code_length]; omega
  simp only [hEl, List.length_singleton] at hbr hj hT
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 := hpre
  obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desTagPre c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1T, r1SB, r1o⟩ := desTagPre_facts c0
  rw [hc1] at m1 r1T r1SB r1o
  rw [h1] at r1SB
  cases v with
  | none =>
    subst henc
    have hsafe0 : SafeAll w desTagPre c0 := by
      simp +decide [desTagPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact fits_mono hfit (by simp at hsb; omega)
    have hD0 : DetB (spec := spec) w M p o 2 (fun c => c = c0) (execs desTagPre)
        (fun _ _ => True) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) desTagPre o hPre).mono'
        (fun c h => h ▸ hsafe0) (fun _ _ _ _ => trivial) le_rfl
    have hT0 : c1.data.regs rT = 0 := by
      have hb0 := hbuf 0 (by simp)
      simp at hb0
      rw [r1T, hb0]
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide) (by decide)).trans h0
    have hTN : DetB (spec := spec) w M p (o + 2 + (5 + (A.len + 2)) + 2) 1
        (fun c => c = goto c1 (o + 2 + (5 + (A.len + 2)) + 2)) (execs [.store rR rZ])
        (fun c c' => c = goto c1 (o + 2 + (5 + (A.len + 2)) + 2) →
          DesIPost w (.opt t) none [0] 0 c0 c') 1 := by
      refine (det_straight (spec := spec) (w := w) (M := M) (p := p) [.store rR rZ] _ hT).mono'
        (fun _ _ => by simp [SafeAll, Safe]) (fun c _ _ _ e => ?_) le_rfl
      subst e
      have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide) (by decide)
      refine ⟨by simp [exec, r1o regHp (by decide) (by decide)], by simp [exec, r1R],
        by simp [exec, r1SB],
        fun _ _ => by simp [exec, m1, r1R, h1Z,
          Computational.Proofs.WordRAM.Compile.Interface.Repr],
        fun a ha _ => by simp [exec, m1, r1R, Function.update_of_ne ha],
        fun i hi _ => by
          simp [exec, r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide))]⟩
    have hI2 := det_ite_true (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hTN
      (fun c _ e => by subst e; simp [condHolds, hT0, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [desOptTime])⟩
    subst e; subst hc1; exact hq.2 rfl
  | some a =>
    obtain ⟨ws', rfl, henca⟩ := henc
    have hsafe0 : SafeAll w desTagPre c0 := by
      simp +decide [desTagPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact fits_mono hfit (by simp at hsb; omega)
    have hD0 : DetB (spec := spec) w M p o 2 (fun c => c = c0) (execs desTagPre)
        (fun _ _ => True) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) desTagPre o hPre).mono'
        (fun c h => h ▸ hsafe0) (fun _ _ _ _ => trivial) le_rfl
    have hT1 : c1.data.regs rT = 1 := by
      have hb0 := hbuf 0 (by simp)
      simp at hb0
      rw [r1T, hb0]
    have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide) (by decide)).trans h1
    have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide) (by decide)).trans h0
    have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide) (by decide)
    have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide) (by decide)
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desOptArmP_facts (goto c1 (o + 2 + 1)) h1ONE
    simp only [goto_data, m1, r1R, r1Hp] at mP rPR rPHp rPo
    have hsafeP : SafeAll w desOptArmP (goto c1 (o + 2 + 1)) := by
      simp +decide [desOptArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfit (by simp [desOptAlloc] at hfit; omega),
        fits_mono hfit (by simp [desOptAlloc] at hfit; omega)⟩
    obtain ⟨gE, hE2⟩ := des_childK (spec := spec) (M := M) (p := p) (t' := .opt t) A a (some a)
      1 ws' desOptArmP 5 0 (o + 2 + 1) c0 (goto c1 (o + 2 + 1)) rfl hE hv henca
      (by simpa [desOptAlloc] using hpre0) hsafeP
      (by omega) (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide)]; exact r1SB)
      (fun i hi hh => by
        rw [rPo i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide)) hh]
        exact r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide)))
      (by rw [mP, Function.update_of_ne (by omega), Function.update_self])
      (by simp only [Nat.add_zero]; rw [mP, Function.update_self])
      (fun x hx _ => by
        rw [mP, Function.update_of_ne (by omega), Function.update_of_ne hx])
      (fun mem _ hr hb' hle => by
        simp only [Nat.zero_add, Nat.add_zero] at hr ⊢
        exact ⟨by omega, hle, by omega, Repr_lower_all (by omega) t a _ hr⟩)
    have hI2 := det_ite_false (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hE2
      (fun c _ e => by subst e; simp [condHolds, hT1, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [desOptTime])⟩
    subst e; subst hc1; exact hq.2 rfl

/-- **Option deserializer**: reads the tag word, allocates `[slot0, savedD]` on `some`, or writes
`0` on `none`. -/
@[expose] def desOpt (A : DesI w t) : DesI w (.opt t) where
  code := desOptCode A
  len := 2 + ((5 + (A.len + 2)) + 2 + 1)
  code_length o := by simp [desOptCode, desTagPre, iteC, desOptArmP, desRestoreR, A.code_length]; omega
  qfree o := (qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl)))
    (fun _ => qfree_lit rfl))
  alloc := desOptAlloc A
  time := desOptTime A
  ok {ι spec _ _} M p o v ws hv he hc := desOpt_ok (spec := spec) M p A o v ws hv he hc

end Opt

/-! ## 5. Sums -/

section Sum

variable [SigCodec S] {w : Nat} {t u : Ty S}

@[expose] def desSumCode (A : DesI w t) (B : DesI w u) (o : Nat) : List (RAMInstr numRegs) :=
  desTagPre ++ iteC (.eq rT rZ) (o + 2)
    (fun o' => desSumArmP rONE ++ (B.code (o' + 7) ++ desRestoreR))
    (fun o' => desSumArmP rZ ++ (A.code (o' + 7) ++ desRestoreR))

@[expose] def desSumAlloc (A : DesI w t) (B : DesI w u) : (Ty.sum t u).denote → Nat
  | .inl a => 3 + A.alloc a
  | .inr b => 3 + B.alloc b

@[expose] def desSumTime (A : DesI w t) (B : DesI w u) : (Ty.sum t u).denote → Nat
  | .inl a => 2 + ((7 + (A.time a + 2)) + 2)
  | .inr b => 2 + ((7 + (B.time b + 2)) + 2)

theorem desSum_ok {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (A : DesI w t) (B : DesI w u) (o : Nat) (v : (Ty.sum t u).denote) (ws : List Nat)
    (hv : ValFitsW w sEnc (.sum t u) v) (henc : (Ty.sum t u).LooseWordEnc w v ws)
    (hc : BlockAt p o (desSumCode A B o)) :
    ∃ g, DetB (spec := spec) w M p o (2 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2))))
      (DesIPre w ws (desSumAlloc A B v)) g (DesIPost w (.sum t u) v ws (desSumAlloc A B v))
      (desSumTime A B v) := by
  obtain ⟨hPre, hI⟩ := blockAt_app hc (by rfl : desTagPre.length = 2)
  obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts (p := p) hI
  have hEl : (desSumArmP rONE ++ (B.code (o + 2 + 1 + 7) ++ desRestoreR)).length =
      7 + (B.len + 2) := by simp [desSumArmP, desRestoreR, B.code_length]; omega
  simp only [hEl] at hbr hj hT
  have hTl : (desSumArmP rZ ++ (A.code (o + 2 + (7 + (B.len + 2)) + 2 + 7) ++ desRestoreR)).length =
      7 + (A.len + 2) := by simp [desSumArmP, desRestoreR, A.code_length]; omega
  simp only [hTl] at hj
  refine det_point _ _ (fun c0 _ hpre => ?_)
  have hpre0 := hpre
  obtain ⟨h1, h0, hwr, hRlt, hsb, hdsb, hbuf, hfit⟩ := hpre
  obtain ⟨c1, hc1⟩ : ∃ c1, execs desTagPre c0 = c1 := ⟨_, rfl⟩
  obtain ⟨m1, r1T, r1SB, r1o⟩ := desTagPre_facts c0
  rw [hc1] at m1 r1T r1SB r1o
  rw [h1] at r1SB
  have h1ONE : c1.data.regs rONE = 1 := (r1o rONE (by decide) (by decide)).trans h1
  have h1Z : c1.data.regs rZ = 0 := (r1o rZ (by decide) (by decide)).trans h0
  have r1R : c1.data.regs rR = c0.data.regs rR := r1o rR (by decide) (by decide)
  have r1Hp : c1.data.regs regHp = c0.data.regs regHp := r1o regHp (by decide) (by decide)
  cases v with
  | inl a =>
    obtain ⟨ws', rfl, henca⟩ := henc
    have hsafe0 : SafeAll w desTagPre c0 := by
      simp +decide [desTagPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact fits_mono hfit (by simp at hsb; omega)
    have hD0 : DetB (spec := spec) w M p o 2 (fun c => c = c0) (execs desTagPre)
        (fun _ _ => True) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) desTagPre o hPre).mono'
        (fun c h => h ▸ hsafe0) (fun _ _ _ _ => trivial) le_rfl
    have hT0 : c1.data.regs rT = 0 := by
      have hb0 := hbuf 0 (by simp)
      simp at hb0
      rw [r1T, hb0]
    let ot := o + 2 + (7 + (B.len + 2)) + 2
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rZ (Or.inl rfl) (goto c1 ot) h1ONE
    simp only [goto_data, m1, r1R, r1Hp, h1Z] at mP rPR rPHp rPo
    change Fits w (c0.data.regs regHp + (3 + A.alloc a) + 2) at hfit
    have hsafeP : SafeAll w (desSumArmP rZ) (goto c1 ot) := by
      simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
    obtain ⟨gT, hT2⟩ := des_childK (spec := spec) (M := M) (p := p) (t' := .sum t u) A a (.inl a)
      0 ws' (desSumArmP rZ) 7 1 ot c0 (goto c1 ot) rfl hT hv henca
      (by simpa [desSumAlloc] using hpre0) hsafeP
      rPR (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
      (fun i hi hh => by
        rw [rPo i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide))
          (fun e => hi (e ▸ by decide)) hh]
        exact r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide)))
      (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self])
      (by rw [mP, Function.update_self])
      (fun x hx _ => by
        rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne hx])
      (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
        by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
             Function.update_self],
        Repr_lower_all (by omega) t a _ hr⟩)
    have hI2 := det_ite_true (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hT2
      (fun c _ e => by subst e; simp [condHolds, hT0, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [desSumTime])⟩
    subst e; subst hc1; exact hq.2 rfl
  | inr b =>
    obtain ⟨ws', rfl, hencb⟩ := henc
    have hsafe0 : SafeAll w desTagPre c0 := by
      simp +decide [desTagPre, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1]
      exact fits_mono hfit (by simp at hsb; omega)
    have hD0 : DetB (spec := spec) w M p o 2 (fun c => c = c0) (execs desTagPre)
        (fun _ _ => True) 2 :=
      (det_straight (spec := spec) (w := w) (M := M) (p := p) desTagPre o hPre).mono'
        (fun c h => h ▸ hsafe0) (fun _ _ _ _ => trivial) le_rfl
    have hT1 : c1.data.regs rT = 1 := by
      have hb0 := hbuf 0 (by simp)
      simp at hb0
      rw [r1T, hb0]
    let oe := o + 2 + 1
    obtain ⟨mP, rPR, rPHp, rPo⟩ := desSumArmP_facts rONE (Or.inr rfl) (goto c1 oe) h1ONE
    simp only [goto_data, m1, r1R, r1Hp, h1ONE] at mP rPR rPHp rPo
    change Fits w (c0.data.regs regHp + (3 + B.alloc b) + 2) at hfit
    have hsafeP : SafeAll w (desSumArmP rONE) (goto c1 oe) := by
      simp +decide [desSumArmP, goto, SafeAll, Safe, exec, set_regs, RAMBinOp.eval, h1ONE, r1Hp]
      exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega), fits_mono hfit (by omega)⟩
    obtain ⟨gE, hE2⟩ := des_childK (spec := spec) (M := M) (p := p) (t' := .sum t u) B b (.inr b)
      1 ws' (desSumArmP rONE) 7 1 oe c0 (goto c1 oe) rfl hE hv hencb
      (by simpa [desSumAlloc] using hpre0) hsafeP
      rPR (by omega)
      (by rw [rPo rSB (by decide) (by decide) (by decide) (by decide)]; exact r1SB)
      (fun i hi hh => by
        rw [rPo i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide))
          (fun e => hi (e ▸ by decide)) hh]
        exact r1o i (fun e => hi (e ▸ by decide)) (fun e => hi (e ▸ by decide)))
      (by rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self])
      (by rw [mP, Function.update_self])
      (fun x hx _ => by
        rw [mP, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne hx])
      (fun mem hlow hr hb' hle => ⟨by omega, hle, by omega,
        by rw [hlow _ (by omega) (by omega), mP, Function.update_of_ne (by omega),
             Function.update_self],
        Repr_lower_all (by omega) u b _ hr⟩)
    have hI2 := det_ite_false (.eq rT rZ) (Pre := fun c => c = c1) hbr hj hE2
      (fun c _ e => by subst e; simp [condHolds, hT1, h1Z]) (fun c _ e => by rw [e])
    have h01 := det_seq hD0 hI2 (fun c _ h _ => by rw [h, hc1])
    refine ⟨_, h01.mono' (fun c h => h) (fun c _ e hq _ => ?_) (by simp [desSumTime])⟩
    subst e; subst hc1; exact hq.2 rfl

/-- **Sum deserializer**: reads the tag word, allocates `[tag, slot1, savedD]`, deserializes the
payload, and restores `rR`. -/
@[expose] def desSum (A : DesI w t) (B : DesI w u) : DesI w (.sum t u) where
  code := desSumCode A B
  len := 2 + ((7 + (B.len + 2)) + 2 + (7 + (A.len + 2)))
  code_length o := by
    simp [desSumCode, desTagPre, iteC, desSumArmP, desRestoreR, A.code_length, B.code_length]
    omega
  qfree o := (qfree_lit rfl).append (qfree_iteC _ _ _ _
    (fun _ => (qfree_lit rfl).append ((B.qfree _).append (qfree_lit rfl)))
    (fun _ => (qfree_lit rfl).append ((A.qfree _).append (qfree_lit rfl))))
  alloc := desSumAlloc A B
  time := desSumTime A B
  ok {ι spec _ _} M p o v ws hv he hc := desSum_ok (spec := spec) M p A B o v ws hv he hc

end Sum

end Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
