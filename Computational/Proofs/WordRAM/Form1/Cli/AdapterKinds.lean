/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ElfNative
public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij -- proof-setup: allow-public-import (adapterIface in adapterCompileIface)
public import Computational.Proofs.WordRAM.Compile.LenGuard -- proof-setup: allow-public-import (AGuardOK in faultLenGuardOK)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij -- proof-setup: allow-public-import (e2eBhAdapterIface in adapterCompileIface)
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run

/-!
# Faulting Length Guard & Canonical CLI Adapter Base (`AdapterKinds`)

Untrusted, proofs only (`Computational/Proofs/`). Exports:
* `faultLenGuardBlk` & `faultLenGuardOK`: 5-instruction self-jumping `AGuardOK` block (zero
  internal `.halt` instructions).
* `adapterBaseMP`: canonical `ModelPrimArgs ℓ X25519Pt` at which the CLI adapter is compiled.
* `adapterCompileIface`: lifted compile interface of the CLI adapter.
-/

public section

set_option autoImplicit false

open ReductionDsl (Sig Iface atomicSig)
open MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMData RAMInstr RAMMacros RAMProgram)

namespace Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds

open OracleComp OracleSpec
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (e2eBhAdapterIface modelPrims realUnreachedPrims)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs cliPrims)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface)
open Computational.Proofs.WordRAM.RamLib.Run (InR runIn runIn_deadline runIn_out)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc condHolds goto goto_pc ramStep_bin
  ramStep_branch ramStep_const ramStep_jump)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs regFp regHp wireSpec)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardExit regs_exit runIn_bin_fault
  runIn_next)

/-- `LenGuard.lenGuardBlk` with `.jump (o + 4)` (1-instruction self-loop) in place of `.halt d d` at
`o + 4`. Satisfies `SpecG.AGuardOK` in 4 steps and contains zero `.halt` instructions. -/
@[expose] def faultLenGuardBlk (o B : Nat) (qlen outLen d k : Fin numRegs) : RAMProgram numRegs :=
  [.bin .sub d outLen qlen, .const k B, .branch (.lt k d) (o + 4), .jump (o + 5), .jump (o + 4)]

private theorem runIn_self_jump {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {lo hi T : Nat} :
    ∀ c : RAMCfg r, InR lo hi c.pc → p[c.pc]? = some (.jump c.pc) →
      runIn (spec := spec) w M p lo hi T c = pure none := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    intro hR hjp
    by_cases hT : c.time < T
    · rw [runIn_next hR hT (ramStep_jump w M p c c.pc hjp) (by simp)]
      exact ih (T - (c.time + 1)) (by omega) (goto c c.pc) rfl (by simpa [goto_pc] using hR)
        (by simpa [goto_pc] using hjp)
    · exact runIn_deadline w M p lo hi T c hR hT

open Classical in
/-- **`faultLenGuardBlk` is `AGuardOK`** (identical parameters to `LenGuard.lenGuardOK`). -/
theorem faultLenGuardOK {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {p : RAMProgram numRegs} {o B : Nat} {qlen out outLen d k : Fin numRegs}
    (ansLen : ∀ g : I.Tag, (I.dom g).denote → (I.cod g).denote → Nat)
    (hA : ∀ g x y, A g x y ↔ ansLen g x y ≤ B)
    (hsplit : ∀ g x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g : I.Tag, (I.dom g).denote)).length + ansLen g x y)
    (hB : Fits w B) (hblk : BlockAt p o (faultLenGuardBlk o B qlen outLen d k))
    (hdk : d ≠ k)
    (hfp : regFp ≠ d ∧ regFp ≠ k) (hhp : regHp ≠ d ∧ regHp ≠ k) (hout : out ≠ d ∧ out ≠ k)
    (hol : outLen ≠ d ∧ outLen ≠ k) (hql : qlen ≠ d ∧ qlen ≠ k) :
    AGuardOK w M A p o 5 qlen out outLen (fun _ => 4) := by
  intro g x y ι spec _ _
  refine ⟨lenGuardExit o B qlen outLen d k, ⟨?_, ?_⟩⟩
  · rintro c ⟨hpc, ⟨hlen, -, -⟩, hq⟩ Tm hTm
    have h0 : p[c.pc]? = some (.bin .sub d outLen qlen) := by
      simpa [hpc, faultLenGuardBlk] using hblk 0 (by simp [faultLenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const k B) := by
      simpa [hpc, faultLenGuardBlk] using hblk 1 (by simp [faultLenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.branch (.lt k d) (o + 4)) := by
      simpa [hpc, faultLenGuardBlk] using hblk 2 (by simp [faultLenGuardBlk])
    have h3 : p[o + 3]? = some (.jump (o + 5)) := by
      simpa [faultLenGuardBlk] using hblk 3 (by simp [faultLenGuardBlk])
    have h4 : p[o + 4]? = some (.jump (o + 4)) := by
      simpa [faultLenGuardBlk] using hblk 4 (by simp [faultLenGuardBlk])
    have hd0 : c.data.regs outLen - c.data.regs qlen = ansLen g x y := by
      have := hsplit g x y; rw [hlen, hq]; omega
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
      · have hlt : B < ansLen g x y := by have := mt (hA g x y).2 hAy; omega
        simp only [hlt, decide_true, ite_true, hAy, ite_false]
        exact runIn_self_jump _ (by simp only [InR, goto_pc]; omega)
          (by simpa [goto_pc] using h4)
    · have hAy : ¬ A g x y := by
        intro hAy; apply hfit
        have := (hA g x y).1 hAy
        simp only [RAMBinOp.eval, hd0, Fits] at hB ⊢; omega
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

/-- Canonical concrete base `ModelPrimArgs ℓ X25519Pt` at which the CLI adapter is compiled
(`sp.decT = x25519DecT`, `sp.encT = x25519EncT`). -/
@[expose] noncomputable def adapterBaseMP (ℓ : ℕ) : ModelPrimArgs ℓ X25519Pt :=
  cliPrims ℓ (modelPrims (realUnreachedPrims (fun _ => ([], []))) realPEParams)

/-- Lifted compile interface of the CLI adapter over `unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)`. -/
noncomputable abbrev adapterCompileIface (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    Iface (atomicSig ℓ X25519Pt) (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) :=
  adapterIface ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ) (e2eBhAdapterIface S ℓ X25519Pt)

end Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
