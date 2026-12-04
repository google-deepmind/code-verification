/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Instr  -- proof-setup: allow-public-import

/-!
# A length-bound answer guard block (`AGuardOK` for length predicates)

Untrusted. For an answer predicate that bounds the answer's encoded length,
`A g x y ↔ ansLen g x y ≤ B`, the five-instruction block

```
o+0: d := outLen - qlen        -- faults iff the difference does not fit a word
o+1: k := B
o+2: if k < d goto o+4
o+3: goto o+5                  -- exit
o+4: halt d d                  -- answer too long: runIn sees a halt, i.e. `none`
```

satisfies `SpecG.AGuardOK` in 4 steps, given that the wire encoding of `⟨⟨g, x⟩, y⟩` is the
encoding of the query `⟨g, x⟩` followed by `ansLen g x y` answer bits (`hsplit`).

* `lenGuardOK`: the generic statement.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.LenGuard

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMStep RAMData RAMInstr RAMBinOp RAMCond
  Fits ramStep ramInstrPreCost ramStepWithin)
open _root_.ReductionDsl (Sig Iface)
open Computational.Proofs.WordRAM.RamLib.Run (runIn runInK runIn_step runIn_out InR
  ramInstrPreCost_le_of_next)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc goto goto_pc condHolds ramStep_bin ramStep_const
  ramStep_branch ramStep_jump)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK AnsBits)

/-! ## 1. `runIn` single-step rewriting -/

section Step

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

theorem runIn_next {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T : Nat}
    {c c' : RAMCfg r}
    (hR : InR lo hi c.pc) (hT : c.time < T)
    (hs : ramStep (spec := spec) w M p c = pure (.next c')) (ht : c'.time = c.time + 1) :
    runIn (spec := spec) w M p lo hi T c = runIn w M p lo hi T c' := by
  rw [runIn_step w M p lo hi T c hR hT]
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · have h0 : ramStep (spec := spec) w M p c = pure .fault := by simp [ramStep, hp]
    rw [h0] at hs; simp at hs
  · have hmem : RAMStep.next c' ∈ support (ramStep (spec := spec) w M p c) := by rw [hs]; simp
    have hpre := ramInstrPreCost_le_of_next w M p hp hmem
    have hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T := by omega
    have hc'T : c'.time ≤ T := by omega
    have hlt : c.time < c'.time := by omega
    simp only [hpT, hs, hc'T, ite_true, pure_bind, runInK, hlt]

theorem runIn_bin_fault {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T : Nat}
    {c : RAMCfg r} {f : RAMBinOp} {d i j : Fin r} (hR : InR lo hi c.pc) (hT : c.time < T)
    (h : p[c.pc]? = some (.bin f d i j)) (hv : ¬ Fits w (f.eval (c.data.regs i) (c.data.regs j))) :
    runIn (spec := spec) w M p lo hi T c = pure none := by
  rw [runIn_step w M p lo hi T c hR hT]
  have hpT : c.time + 1 ≤ T := by omega
  have hs : ramStep (spec := spec) w M p c = pure .fault := by
    simp only [ramStep, h, hv, ite_false]
  simp [ramStepWithin, ramInstrPreCost, h, hpT, hs, runInK]

theorem runIn_halt {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T : Nat}
    {c : RAMCfg r} {a n : Fin r} (hR : InR lo hi c.pc) (hT : c.time < T)
    (h : p[c.pc]? = some (.halt a n)) :
    runIn (spec := spec) w M p lo hi T c = pure none := by
  rw [runIn_step w M p lo hi T c hR hT]
  unfold ramStepWithin
  simp only [h]
  split_ifs with hpT
  · have hc'T : c.time + 1 + MainSecurity.wordsFor w (c.data.regs n) ≤ T := by
      simp only [ramInstrPreCost] at hpT; omega
    simp only [ramStep, h]
    split_ifs <;> simp [hc'T, runInK]
  · simp [runInK]

end Step

/-! ## 2. The block -/

/-- The length guard block (see the module docstring). -/
@[expose] def lenGuardBlk (o B : Nat) (qlen outLen d k : Fin numRegs) : RAMProgram numRegs :=
  [.bin .sub d outLen qlen, .const k B, .branch (.lt k d) (o + 4), .jump (o + 5), .halt d d]

/-- Exit configuration of the guard block on an accepted answer. -/
@[expose] def lenGuardExit (o B : Nat) (qlen outLen d k : Fin numRegs) (c : RAMCfg numRegs) :
    RAMCfg numRegs :=
  let c₁ := adv c (c.data.set d (c.data.regs outLen - c.data.regs qlen)) c.touched
  let c₂ := adv c₁ (c₁.data.set k B) c₁.touched
  goto (goto c₂ (o + 3)) (o + 5)

section Generic

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}

theorem regs_exit (o B : Nat) (qlen outLen d k : Fin numRegs) (c : RAMCfg numRegs)
    (i : Fin numRegs) (hd : i ≠ d) (hk : i ≠ k) :
    (lenGuardExit o B qlen outLen d k c).data.regs i = c.data.regs i := by
  simp [lenGuardExit, RAMData.set, Function.update_of_ne hd, Function.update_of_ne hk]

open Classical in
/-- **Length guards are `AGuardOK`.** -/
theorem lenGuardOK {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {p : RAMProgram numRegs} {o B : Nat} {qlen out outLen d k : Fin numRegs}
    (ansLen : ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Nat)
    (hA : ∀ g x y, A g x y ↔ ansLen g x y ≤ B)
    (hsplit : ∀ g x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + ansLen g x y)
    (hB : Fits w B) (hblk : BlockAt p o (lenGuardBlk o B qlen outLen d k))
    (hdk : d ≠ k)
    (hfp : regFp ≠ d ∧ regFp ≠ k) (hhp : regHp ≠ d ∧ regHp ≠ k) (hout : out ≠ d ∧ out ≠ k)
    (hol : outLen ≠ d ∧ outLen ≠ k) (hql : qlen ≠ d ∧ qlen ≠ k) :
    AGuardOK w M A p o 5 qlen out outLen (fun _ => 4) := by
  intro g x y ι spec _ _
  refine ⟨lenGuardExit o B qlen outLen d k, ⟨?_, ?_⟩⟩
  · rintro c ⟨hpc, ⟨hlen, -, -⟩, hq⟩ Tm hTm
    have h0 : p[c.pc]? = some (.bin .sub d outLen qlen) := by
      simpa [hpc, lenGuardBlk] using hblk 0 (by simp [lenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const k B) := by
      simpa [hpc, lenGuardBlk] using hblk 1 (by simp [lenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.branch (.lt k d) (o + 4)) := by
      simpa [hpc, lenGuardBlk] using hblk 2 (by simp [lenGuardBlk])
    have h3 : p[o + 3]? = some (.jump (o + 5)) := by
      simpa [lenGuardBlk] using hblk 3 (by simp [lenGuardBlk])
    have h4 : p[o + 4]? = some (.halt d d) := by
      simpa [lenGuardBlk] using hblk 4 (by simp [lenGuardBlk])
    have hd0 : c.data.regs outLen - c.data.regs qlen = ansLen g x y := by
      have := hsplit g x y
      rw [hlen, hq]; omega
    simp only at hTm
    by_cases hfit : Fits w (RAMBinOp.sub.eval (c.data.regs outLen) (c.data.regs qlen))
    · rw [runIn_next (by simp only [InR]; omega) (by omega)
        (ramStep_bin w M p c .sub d outLen qlen h0 hfit) (by simp)]
      rw [runIn_next (by simp only [InR, adv_pc]; omega) (by simp; omega)
        (ramStep_const w M p _ k B (by simpa using h1) hB) (by simp)]
      rw [runIn_next (by simp only [InR, adv_pc]; omega) (by simp; omega)
        (ramStep_branch w M p _ _ (o + 4) (by simpa using h2)) (by simp)]
      have hc : condHolds (adv (adv c (c.data.set d (RAMBinOp.sub.eval (c.data.regs outLen)
          (c.data.regs qlen))) c.touched) ((adv c (c.data.set d (RAMBinOp.sub.eval
          (c.data.regs outLen) (c.data.regs qlen))) c.touched).data.set k B)
          (adv c (c.data.set d (RAMBinOp.sub.eval (c.data.regs outLen) (c.data.regs qlen)))
            c.touched).touched) (.lt k d) = decide (B < ansLen g x y) := by
        simp [condHolds, RAMData.set, Function.update_of_ne hdk, RAMBinOp.eval, hd0]
      rw [hc]
      by_cases hAy : A g x y
      · have hle : ¬ B < ansLen g x y := by have := (hA g x y).1 hAy; omega
        simp only [hle, decide_false, Bool.false_eq_true, ite_false, adv_pc, hAy, ite_true]
        rw [runIn_next (by simp only [InR, goto_pc]; omega) (by simp; omega)
          (ramStep_jump w M p _ (o + 5) (by simpa [hpc] using h3)) (by simp)]
        rw [runIn_out w M p _ _ _ _ (by simp only [InR, goto_pc]; omega)]
        simp [lenGuardExit, hpc, RAMBinOp.eval]
      · have hlt : B < ansLen g x y := by
          have := mt (hA g x y).2 hAy; omega
        simp only [hlt, decide_true, ite_true, hAy, ite_false]
        exact runIn_halt (by simp only [InR, goto_pc]; omega) (by simp; omega)
          (by simpa using h4)
    · have hAy : ¬ A g x y := by
        intro hAy
        apply hfit
        have := (hA g x y).1 hAy
        simp only [RAMBinOp.eval, hd0, Fits] at hB ⊢
        omega
      simp only [hAy, ite_false]
      exact runIn_bin_fault (by simp only [InR]; omega) (by omega) h0 hfit
  · rintro c ⟨hpc, -⟩ c' hc'
    by_cases hAy : A g x y
    · simp only [hAy, ite_true, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
      subst hc'
      refine ⟨⟨by simp [lenGuardExit], rfl, by simp [lenGuardExit], by simp [lenGuardExit,
        RAMData.set], regs_exit _ _ _ _ _ _ c _ hfp.1 hfp.2,
        regs_exit _ _ _ _ _ _ c _ hhp.1 hhp.2, regs_exit _ _ _ _ _ _ c _ hout.1 hout.2,
        regs_exit _ _ _ _ _ _ c _ hol.1 hol.2, regs_exit _ _ _ _ _ _ c _ hql.1 hql.2⟩,
        by simp [lenGuardExit]⟩
    · simp [hAy] at hc'

end Generic

end Computational.Proofs.WordRAM.Compile.LenGuard
