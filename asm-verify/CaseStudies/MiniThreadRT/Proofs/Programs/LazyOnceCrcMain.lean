/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Arm64.Core.MtWpUnified
public import ProofLib.Arm64.Concurrent.Lib.ElfBridge
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
public import ProofLib.Arm64.Concurrent.Lib.SpinLock
public import ProofLib.Arm64.Concurrent.Lib.FutexBarrier
public import ProofLib.Arm64.Concurrent.Lib.Ipm
public import CaseStudies.MiniThreadRT.Proofs.Pure.Models
public import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcHelpers
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcCrc
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcWorker
public import CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrcMainLoops

import Iris.BI.DerivedLaws

/-!
# Parametric Specification of `c_main` for `lazy_once_crc`

Proved completely parametrically over an abstract
`rt : MiniThreadRTIface Extra lazyOnceCrcAddrs` without importing any concrete
runtime implementation or generated atom files.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep (MachineRegs fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT.Proofs.Pure
open CaseStudies.MiniThreadRT.Proofs.Runtime

local macro "mt_fetch " h:ident ", " base:term ", " ws:term ", " idx:num ", " addr:term ", " w:ident : tactic =>
  `(tactic| (
    mt_apply (entails_cut (codeWords_lookup (pc := $base) (ws := $ws) (addr := $addr) $idx (by rfl) (by decide)))
    mt_splitl []; (focus mt_exact $h); mt_intro #$w))

/-! ## 1. Stack & Global BSS Splitting Helpers -/

private theorem eq_to_entails {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := h ▸ .rfl

private theorem ptsToBytes_peel_u64 {Extra : Nat → Iris.GFunctor}
    (addr nextAddr : BitVec 64) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (hlim : bs.length ≤ 2 ^ 64) (hnext : addr + 8#64 = nextAddr) :
    ptsToBytes (Extra := Extra) addr (.own 1) bs ⊢
      iprop(∃ v : BitVec 64, ptsTo64 addr (.own 1) v ∗
        ptsToBytes nextAddr (.own 1) (bs.drop 8)) := by
  rw [← hnext, ptsToBytes_split_ptsTo64 addr (.own 1) bs h8 hlim]
  mt_start as ⟨h0, h1⟩
  mt_exists (word64OfBytesLE bs 0)
  mt_splitl [h0]; (focus mt_exact h0); mt_exact h1

private theorem split_main_stack80 {Extra : Nat → Iris.GFunctor}
    (sp1 : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 80) :
    ptsToBytes (Extra := Extra) sp1 (.own 1) bs ⊢
      iprop(∃ v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 64,
        ptsTo64 sp1 (.own 1) v0 ∗ ptsTo64 (sp1 + 8#64) (.own 1) v1 ∗
        ptsTo64 (sp1 + 16#64) (.own 1) v2 ∗ ptsTo64 (sp1 + 24#64) (.own 1) v3 ∗
        ptsTo64 (sp1 + 32#64) (.own 1) v4 ∗ ptsTo64 (sp1 + 40#64) (.own 1) v5 ∗
        ptsTo64 (sp1 + 48#64) (.own 1) v6 ∗ ptsTo64 (sp1 + 56#64) (.own 1) v7 ∗
        ptsTo64 (sp1 + 64#64) (.own 1) v8 ∗ ptsTo64 (sp1 + 72#64) (.own 1) v9) := by
  mt_start as hB
  mt_apply (entails_cut (ptsToBytes_peel_u64 sp1 (sp1 + 8#64) bs (by omega) (by omega) rfl))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v0, ⟨h0, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 8#64) (sp1 + 16#64) (bs.drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v1, ⟨h1, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 16#64) (sp1 + 24#64) ((bs.drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v2, ⟨h2, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 24#64) (sp1 + 32#64) (((bs.drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v3, ⟨h3, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 32#64) (sp1 + 40#64) ((((bs.drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v4, ⟨h4, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 40#64) (sp1 + 48#64) (((((bs.drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v5, ⟨h5, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 48#64) (sp1 + 56#64) ((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v6, ⟨h6, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 56#64) (sp1 + 64#64) (((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v7, ⟨h7, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 64#64) (sp1 + 72#64) ((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v8, ⟨h8, hB⟩⟩
  mt_apply (entails_cut (ptsToBytes_peel_u64 (sp1 + 72#64) (sp1 + 80#64) (((((((((bs.drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8) (by simp [hlen]) (by simp [hlen]) (by bv_omega)))
  mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨%v9, ⟨h9, _⟩⟩
  mt_exists v0; mt_exists v1; mt_exists v2; mt_exists v3; mt_exists v4
  mt_exists v5; mt_exists v6; mt_exists v7; mt_exists v8; mt_exists v9
  mt_splitl [h0]; (focus mt_exact h0)
  mt_splitl [h1]; (focus mt_exact h1)
  mt_splitl [h2]; (focus mt_exact h2)
  mt_splitl [h3]; (focus mt_exact h3)
  mt_splitl [h4]; (focus mt_exact h4)
  mt_splitl [h5]; (focus mt_exact h5)
  mt_splitl [h6]; (focus mt_exact h6)
  mt_splitl [h7]; (focus mt_exact h7)
  mt_splitl [h8]; (focus mt_exact h8)
  mt_exact h9

private theorem split_zero24_u64s {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) :
    ptsToBytes (Extra := Extra) addr (.own 1) (zeroBytes 24) ⊢
      iprop(ptsTo64 addr (.own 1) 0#64 ∗ ptsTo64 (addr + 8#64) (.own 1) 0#64 ∗
            ptsTo64 (addr + 16#64) (.own 1) 0#64) := by
  have h1 := eq_to_entails (ptsToBytes_zero_split (Extra := Extra) addr 8 16 (by decide))
  have h2 := eq_to_entails (ptsToBytes_zero_split (Extra := Extra) (addr + 8#64) 8 8 (by decide))
  have ha : (addr + 8#64) + 8#64 = addr + 16#64 := by bv_omega
  mt_start as hB
  mt_apply (entails_cut h1); mt_splitl [hB]; (focus mt_exact hB); mt_intro ⟨h0, h12⟩
  mt_apply (entails_cut h2); mt_splitl [h12]; (focus mt_exact h12); mt_intro ⟨h1, h2⟩
  mt_apply (entails_cut (ptsToBytes_rep8_to_ptsTo64 addr)); mt_splitl [h0]; (focus mt_exact h0); mt_intro h0
  mt_apply (entails_cut (ptsToBytes_rep8_to_ptsTo64 (addr + 8#64))); mt_splitl [h1]; (focus mt_exact h1); mt_intro h1
  mt_apply (entails_cut (show ptsToBytes (Extra := Extra) ((addr + 8#64) + 8#64) (.own 1) (zeroBytes 8) ⊢
      ptsTo64 (addr + 16#64) (.own 1) 0#64 by rw [ha]; exact ptsToBytes_rep8_to_ptsTo64 _))
  mt_splitl [h2]; (focus mt_exact h2); mt_intro h2
  mt_splitl [h0]; (focus mt_exact h0)
  mt_splitl [h1]; (focus mt_exact h1)
  mt_exact h2

private theorem split_spawn_bundles {Extra : Nat → Iris.GFunctor} (workers : Nat)
    (hw_pos : 0 < workers) (hw_le : workers ≤ 4) :
    iprop(ptsToBytes (Extra := Extra) gArgsAddr (.own 1) (zeroBytes 96) ∗
          ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
          ptsToBytes gPartCrcAddr (.own 1) (zeroBytes 16)) ⊢
      bigSepFin workers (fun j => spawnSlotBundle j.val) := by
  have mkB : ∀ (j : Nat) (a0 a1 a2 s p : BitVec 64),
      gArgsAddr + BitVec.ofNat 64 (24 * j) = a0 →
      gArgsAddr + BitVec.ofNat 64 (24 * j) + 8#64 = a1 →
      gArgsAddr + BitVec.ofNat 64 (24 * j) + 16#64 = a2 →
      gStacksAddr + BitVec.ofNat 64 (8192 * j) = s →
      gPartCrcAddr + BitVec.ofNat 64 (4 * j) = p →
      iprop(ptsTo64 (Extra := Extra) a0 (.own 1) 0#64 ∗
            ptsTo64 a1 (.own 1) 0#64 ∗
            ptsTo64 a2 (.own 1) 0#64 ∗
            ptsToBytes s (.own 1) (zeroBytes 8192) ∗
            ptsTo32 p (.own 1) 0#32) ⊢ spawnSlotBundle j := by
    intro j a0 a1 a2 s p ha0 ha1 ha2 hs hp
    unfold spawnSlotBundle; rw [ha2, ha1, ha0, hs, hp]
  mt_start as ⟨hArgs, ⟨hStks, hParts⟩⟩
  -- Split `g_args` (96 = 24 + 24 + 24 + 24)
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) gArgsAddr 24 72 (by decide))))
  mt_splitl [hArgs]; (focus mt_exact hArgs); mt_intro ⟨hA0, hA123⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) (gArgsAddr + 24#64) 24 48 (by decide))))
  mt_splitl [hA123]; (focus mt_exact hA123); mt_intro ⟨hA1, hA23⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) ((gArgsAddr + 24#64) + 24#64) 24 24 (by decide))))
  mt_splitl [hA23]; (focus mt_exact hA23); mt_intro ⟨hA2, hA3⟩
  mt_apply (entails_cut (split_zero24_u64s gArgsAddr)); mt_splitl [hA0]; (focus mt_exact hA0); mt_intro ⟨hA0a, ⟨hA0b, hA0c⟩⟩
  mt_apply (entails_cut (split_zero24_u64s (gArgsAddr + 24#64))); mt_splitl [hA1]; (focus mt_exact hA1); mt_intro ⟨hA1a, ⟨hA1b, hA1c⟩⟩
  mt_apply (entails_cut (split_zero24_u64s ((gArgsAddr + 24#64) + 24#64))); mt_splitl [hA2]; (focus mt_exact hA2); mt_intro ⟨hA2a, ⟨hA2b, hA2c⟩⟩
  mt_apply (entails_cut (split_zero24_u64s (((gArgsAddr + 24#64) + 24#64) + 24#64))); mt_splitl [hA3]; (focus mt_exact hA3); mt_intro ⟨hA3a, ⟨hA3b, hA3c⟩⟩
  -- Split `g_stacks` (32768 = 8192 * 4)
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) gStacksAddr 8192 24576 (by decide))))
  mt_splitl [hStks]; (focus mt_exact hStks); mt_intro ⟨hS0, hS123⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) (gStacksAddr + 8192#64) 8192 16384 (by decide))))
  mt_splitl [hS123]; (focus mt_exact hS123); mt_intro ⟨hS1, hS23⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) ((gStacksAddr + 8192#64) + 8192#64) 8192 8192 (by decide))))
  mt_splitl [hS23]; (focus mt_exact hS23); mt_intro ⟨hS2, hS3⟩
  -- Split `g_part_crc` (16 = 4 * 4)
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) gPartCrcAddr 4 12 (by decide))))
  mt_splitl [hParts]; (focus mt_exact hParts); mt_intro ⟨hP0, hP123⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) (gPartCrcAddr + 4#64) 4 8 (by decide))))
  mt_splitl [hP123]; (focus mt_exact hP123); mt_intro ⟨hP1, hP23⟩
  mt_apply (entails_cut (eq_to_entails (ptsToBytes_zero_split (Extra := Extra) ((gPartCrcAddr + 4#64) + 4#64) 4 4 (by decide))))
  mt_splitl [hP23]; (focus mt_exact hP23); mt_intro ⟨hP2, hP3⟩
  mt_apply (entails_cut (ptsToBytes_rep4_to_ptsTo32 gPartCrcAddr)); mt_splitl [hP0]; (focus mt_exact hP0); mt_intro hP0
  mt_apply (entails_cut (ptsToBytes_rep4_to_ptsTo32 (gPartCrcAddr + 4#64))); mt_splitl [hP1]; (focus mt_exact hP1); mt_intro hP1
  mt_apply (entails_cut (ptsToBytes_rep4_to_ptsTo32 ((gPartCrcAddr + 4#64) + 4#64))); mt_splitl [hP2]; (focus mt_exact hP2); mt_intro hP2
  mt_apply (entails_cut (ptsToBytes_rep4_to_ptsTo32 (((gPartCrcAddr + 4#64) + 4#64) + 4#64))); mt_splitl [hP3]; (focus mt_exact hP3); mt_intro hP3
  -- Pack the 4 concrete bundles once
  mt_apply (entails_cut (mkB 0 gArgsAddr (gArgsAddr + 8#64) (gArgsAddr + 16#64) gStacksAddr gPartCrcAddr
    (by decide) (by decide) (by decide) (by decide) (by decide)))
  mt_splitl [hA0a, hA0b, hA0c, hS0, hP0]
  · mt_splitl [hA0a]; (focus mt_exact hA0a); mt_splitl [hA0b]; (focus mt_exact hA0b)
    mt_splitl [hA0c]; (focus mt_exact hA0c); mt_splitl [hS0]; (focus mt_exact hS0); mt_exact hP0
  mt_intro hB0
  mt_apply (entails_cut (mkB 1 (gArgsAddr + 24#64) (gArgsAddr + 24#64 + 8#64) (gArgsAddr + 24#64 + 16#64)
    (gStacksAddr + 8192#64) (gPartCrcAddr + 4#64)
    (by decide) (by decide) (by decide) (by decide) (by decide)))
  mt_splitl [hA1a, hA1b, hA1c, hS1, hP1]
  · mt_splitl [hA1a]; (focus mt_exact hA1a); mt_splitl [hA1b]; (focus mt_exact hA1b)
    mt_splitl [hA1c]; (focus mt_exact hA1c); mt_splitl [hS1]; (focus mt_exact hS1); mt_exact hP1
  mt_intro hB1
  mt_apply (entails_cut (mkB 2 (gArgsAddr + 24#64 + 24#64) (gArgsAddr + 24#64 + 24#64 + 8#64)
    (gArgsAddr + 24#64 + 24#64 + 16#64) (gStacksAddr + 8192#64 + 8192#64) (gPartCrcAddr + 4#64 + 4#64)
    (by decide) (by decide) (by decide) (by decide) (by decide)))
  mt_splitl [hA2a, hA2b, hA2c, hS2, hP2]
  · mt_splitl [hA2a]; (focus mt_exact hA2a); mt_splitl [hA2b]; (focus mt_exact hA2b)
    mt_splitl [hA2c]; (focus mt_exact hA2c); mt_splitl [hS2]; (focus mt_exact hS2); mt_exact hP2
  mt_intro hB2
  mt_apply (entails_cut (mkB 3 (gArgsAddr + 24#64 + 24#64 + 24#64) (gArgsAddr + 24#64 + 24#64 + 24#64 + 8#64)
    (gArgsAddr + 24#64 + 24#64 + 24#64 + 16#64) (gStacksAddr + 8192#64 + 8192#64 + 8192#64)
    (gPartCrcAddr + 4#64 + 4#64 + 4#64)
    (by decide) (by decide) (by decide) (by decide) (by decide)))
  mt_splitl [hA3a, hA3b, hA3c, hS3, hP3]
  · mt_splitl [hA3a]; (focus mt_exact hA3a); mt_splitl [hA3b]; (focus mt_exact hA3b)
    mt_splitl [hA3c]; (focus mt_exact hA3c); mt_splitl [hS3]; (focus mt_exact hS3); mt_exact hP3
  mt_intro hB3
  -- Assemble the `workers` bundles (`workers ∈ {1, 2, 3, 4}`)
  have hcases : workers = 1 ∨ workers = 2 ∨ workers = 3 ∨ workers = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_zero])
    mt_splitl [hB0]; (focus mt_exact hB0); mt_frame
  · apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_succ, bigSepFin_zero])
    mt_splitl [hB0]; (focus mt_exact hB0)
    mt_splitl [hB1]; (focus mt_exact hB1); mt_frame
  · apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_succ, bigSepFin_succ, bigSepFin_zero])
    mt_splitl [hB0]; (focus mt_exact hB0)
    mt_splitl [hB1]; (focus mt_exact hB1)
    mt_splitl [hB2]; (focus mt_exact hB2); mt_frame
  · apply MtEnvsEntails.rewrite_goal (by rw [bigSepFin_succ, bigSepFin_succ, bigSepFin_succ, bigSepFin_succ, bigSepFin_zero])
    mt_splitl [hB0]; (focus mt_exact hB0)
    mt_splitl [hB1]; (focus mt_exact hB1)
    mt_splitl [hB2]; (focus mt_exact hB2)
    mt_splitl [hB3]; (focus mt_exact hB3); mt_frame

/-! ## 2. Pure-Step Helpers for `c_main` Entry & Setup -/

private theorem eval_cbz_x0 (pc : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx0 : rb.x0 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    evalPureWord? pc 0xb40006e0#32 rb =
      some (if n = 0 then pc + 0xdc#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0xb40006e0#32 = some (.cbz .W64 false .x0 0xdc#64) := by decide
  have hr : rb.readReg .W64 .x0 = BitVec.ofNat 64 n := hx0
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?, hr]
  by_cases h0 : n = 0
  · subst h0; simp
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp [h0, hne]

private theorem eval_cmp_x20_4 (pc pc' : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hx20 : rb.x20 = BitVec.ofNat 64 n) (hpc : pc + 4#64 = pc') :
    evalPureWord? pc 0xf100129f#32 rb =
      some (pc', rb.setPState (AtomSep.subPState (BitVec.ofNat 64 n) 4#64)) := by
  have hdec : Arm64.decode 0xf100129f#32 = some (.addSubImm .W64 .SUBS .xzr .x20 4#12 false) := by decide
  have hr : rb.readReg .W64 .x20 = BitVec.ofNat 64 n := hx20
  have h4 : BitVec.zeroExtend 64 4#12 = 4#64 := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalAddSubImmPure, hr, Bool.false_eq_true, ↓reduceIte, h4,
    AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.writeReg, MachineRegs.writeReg64, hpc]

private theorem eval_csel_lo_min4 (pc pc' : BitVec 64) (rb : MachineRegs) (n : Nat)
    (hn : n ≤ 65536)
    (hx20 : rb.x20 = BitVec.ofNat 64 n)
    (hx8 : rb.x8 = 4#64)
    (hps : rb.pstate = AtomSep.subPState (BitVec.ofNat 64 n) 4#64)
    (hpc : pc + 4#64 = pc') :
    evalPureWord? pc 0x9a883299#32 rb =
      some (pc', rb.writeReg64 .x25 (BitVec.ofNat 64 (min n 4))) := by
  have hdec : Arm64.decode 0x9a883299#32 = some (.condSelect .W64 .CSEL .x25 .x20 .x8 .CC) := by decide
  have hcond : ConditionHolds .CC rb.pstate = decide (n < 4) := by
    rw [hps, AtomSep.conditionHolds_CC_subPState]
    by_cases hlt : n < 4
    · have hbv : BitVec.ofNat 64 n < 4#64 := by
        rw [BitVec.lt_def]; simp; omega
      simp [hlt, hbv]
    · have hbv : ¬(BitVec.ofNat 64 n < 4#64) := by
        rw [BitVec.lt_def]; simp; omega
      simp [hlt, hbv]
  have hmin : (if decide (n < 4) = true then BitVec.ofNat 64 n else 4#64) =
      BitVec.ofNat 64 (min n 4) := by
    by_cases hlt : n < 4
    · simp only [hlt, decide_true, ↓reduceIte]; congr 1; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have : min n 4 = 4 := by omega
      rw [this]
  have hr20 : rb.readReg .W64 .x20 = BitVec.ofNat 64 n := hx20
  have hr8  : rb.readReg .W64 .x8 = 4#64 := hx8
  simp only [evalPureWord?, hdec, isPureRegInstr, ↓reduceIte, AtomSep.evalPureInstr?,
    AtomSep.evalCondSelectPure, hcond, hr20, hr8, hmin, MachineRegs.writeReg, hpc]

/-! ## 3. Parametric `c_main` Specification (`0x1010458` .. `0x1010570`) -/

/-- Parametric specification of `c_main` over abstract `rt : MiniThreadRTIface Extra lazyOnceCrcAddrs`. -/
public theorem c_main_spec {Extra : Nat → Iris.GFunctor}
    (rt : MiniThreadRTIface Extra lazyOnceCrcAddrs)
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid}
    {rb0 : MachineRegs} {r0 : ExclRes}
    {stdinBs stkBs : List (BitVec 8)}
    {dqTp : DFrac} {tp : BitVec 64} {sas : SigAltStack} {sm : BitVec 64}
    (hsp16 : rb0.sp.toNat % 16 = 0)
    (hstk_len : stkBs.length = 80) :
    iprop(rt.RuntimeCode ∗
          codeWords (Extra := Extra) initCrcTablePc initCrcTableWords ∗
          codeWords crc32TableUpdatePc crc32TableUpdateWords ∗
          codeWords crcWorkerPc crcWorkerWords ∗
          codeWords cMainPc cMainWords ∗
          erasedTrace ∗
          singleThread (.own 1) ∗
          regsOwnAt tid rb0 ∗ exclMonAt tid r0 ∗
          tpidrOwnAt tid dqTp tp ∗
          ownMtFrag (atTid tid (fragStdin stdinBs)) ∗
          ownMtFrag (atTid tid (fragSigAltStack sas)) ∗
          ownMtFrag (atTid tid (fragSigMask sm)) ∗
          ptsToBytes (rb0.sp - 80#64) (.own 1) stkBs ∗
          ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024) ∗
          ptsTo32 gOnceAddr (.own 1) 0#32 ∗
          ptsToBytes gPartCrcAddr (.own 1) (zeroBytes 16) ∗
          ptsTo32 gWgAddr (.own 1) 0#32 ∗
          ptsToBytes gDataAddr (.own 1) (zeroBytes 65536) ∗
          ptsToBytes gArgsAddr (.own 1) (zeroBytes 96) ∗
          ptsToBytes gStacksAddr (.own 1) (zeroBytes 32768) ∗
          (∀ rbRet : MachineRegs, regsOwnAt tid rbRet -∗
            wpStop Program.pureMem stop tid ⊤ rb0.x30)) ⊢
      wpStop Program.pureMem stop tid ⊤ cMainPc := by
  mt_start as ⟨#hRT, ⟨#hInitCode, ⟨#hUpdCode, ⟨#hWCode, ⟨#hMainCode, ⟨#hEr, ⟨hST, ⟨hR, ⟨hEx, ⟨hTp,
    ⟨hStdin, ⟨hSas, ⟨hSm, ⟨hStk, ⟨hTbl, ⟨hOnceRaw, ⟨hParts, ⟨hWgRaw, ⟨hData, ⟨hArgs, ⟨hStks, hRetK⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  let sp1 : BitVec 64 := rb0.sp - 80#64
  have hsp1_16 : sp1.toNat % 16 = 0 := by
    have hlt := rb0.sp.isLt
    by_cases h80 : 80 ≤ rb0.sp.toNat
    · have : sp1.toNat = rb0.sp.toNat - 80 := by dsimp only [sp1]; bv_omega
      omega
    · have : sp1.toNat = 2 ^ 64 + rb0.sp.toNat - 80 := by dsimp only [sp1]; bv_omega
      omega
  have hsp1_add : sp1 + 80#64 = rb0.sp := by dsimp only [sp1]; bv_omega
  -- Split 80B stack frame into 10 `ptsTo64` slots
  mt_apply (entails_cut (split_main_stack80 sp1 stkBs hstk_len))
  mt_splitl [hStk]; (focus mt_exact hStk)
  mt_intro ⟨%v0, ⟨%v1, ⟨%v2, ⟨%v3, ⟨%v4, ⟨%v5, ⟨%v6, ⟨%v7, ⟨%v8, ⟨%v9,
    ⟨hS0, ⟨hS1, ⟨hS2, ⟨hS3, ⟨hS4, ⟨hS5, ⟨hS6, ⟨hS7, ⟨hS8, hS9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- 0x1010458: stp x30, x27, [sp, #-0x50]!
  mt_fetch hMainCode, cMainPc, cMainWords, 0, 0x1010458#64, cw0
  have hStp0 := wpOneStep_stp64_preIdx (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := 0x1010458#64) (ea := sp1) (off := -80#64) (word := 0xa9bb6ffe#32)
    (old1 := v0) (old2 := v1) (rn := .sp) (rt1 := .x30) (rt2 := .x27) (rb := rb0) (r := r0)
    (by decide) (by decide) (fun _ => hsp16) (by change rb0.sp + (-80#64) = sp1; bv_omega)
  mt_apply (wpStop_step_run_ipm hStp0); mt_splitl [hR, hEx, hS0, hS1]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS0, hS1⟩⟩⟩
  rw [show (0x1010458#64 : BitVec 64) + 4#64 = 0x101045c#64 by decide]
  let rb1 : MachineRegs := { rb0 with sp := sp1 }
  mt_apply (entails_cut (show regsOwnAt (Extra := Extra) tid (rb0.writeReg64 .sp sp1) ⊢ regsOwnAt tid rb1 by rfl))
  mt_splitl [hR]; (focus mt_exact hR); mt_intro hR
  -- 0x101045c: stp x20, x19, [sp, #0x40]
  mt_fetch hMainCode, cMainPc, cMainWords, 1, 0x101045c#64, cw1
  have hS9c : ptsTo64 (Extra := Extra) (sp1 + 72#64) (.own 1) v9 ⊢
      ptsTo64 (sp1 + 64#64 + 8#64) (.own 1) v9 := by rw [show sp1 + 64#64 + 8#64 = sp1 + 72#64 by bv_omega]
  mt_apply (entails_cut hS9c); mt_splitl [hS9]; (focus mt_exact hS9); mt_intro hS9
  have hStp1 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := 0x101045c#64) (ea := sp1 + 64#64) (off := 64#64) (word := 0xa9044ff4#32)
    (old1 := v8) (old2 := v9) (rn := .sp) (rt1 := .x20) (rt2 := .x19) (rb := rb1) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  mt_apply (wpStop_step_run_ipm hStp1); mt_splitl [hR, hEx, hS8, hS9]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS8, hS9⟩⟩⟩
  rw [show (0x101045c#64 : BitVec 64) + 4#64 = 0x1010460#64 by decide]
  -- 0x1010460..0x101046c: nop; adr x19, g_data; mov x0, x19; mov w1, #0x10000
  mt_fetch hMainCode, cMainPc, cMainWords, 2, 0x1010460#64, cw2
  mt_step using (eval_nop 0x1010460#64 rb1)
  rw [show (0x1010460#64 : BitVec 64) + 4#64 = 0x1010464#64 by decide]
  mt_fetch hMainCode, cMainPc, cMainWords, 3, 0x1010464#64, cw3
  mt_step using (eval_adr 0x1010464#64 0x100829b3#32 .x19 0x10534#64 gDataAddr rb1 (by decide) (by decide))
  rw [show (0x1010464#64 : BitVec 64) + 4#64 = 0x1010468#64 by decide]
  let rb3 : MachineRegs := { rb1 with x19 := gDataAddr }
  mt_fetch hMainCode, cMainPc, cMainWords, 4, 0x1010468#64, cw4
  mt_step using (eval_mov64 0x1010468#64 0x101046c#64 0xaa1303e0#32 .x0 .x19 gDataAddr rb3 (by decide) rfl (by decide))
  let rb4 : MachineRegs := { rb1 with x0 := gDataAddr, x19 := gDataAddr }
  mt_fetch hMainCode, cMainPc, cMainWords, 5, 0x101046c#64, cw5
  mt_step using (eval_movz_w32 0x101046c#64 0x1010470#64 0x52a00021#32 .x1 1#16 16 0x10000#64 rb4 (by decide) (by decide) (by decide))
  let rb5 : MachineRegs := { rb1 with x0 := gDataAddr, x1 := 0x10000#64, x19 := gDataAddr }
  -- 0x1010470: stp x26, x25, [sp, #0x10]
  mt_fetch hMainCode, cMainPc, cMainWords, 6, 0x1010470#64, cw6
  have hS3c : ptsTo64 (Extra := Extra) (sp1 + 24#64) (.own 1) v3 ⊢
      ptsTo64 (sp1 + 16#64 + 8#64) (.own 1) v3 := by rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega]
  mt_apply (entails_cut hS3c); mt_splitl [hS3]; (focus mt_exact hS3); mt_intro hS3
  have hStp6 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := 0x1010470#64) (ea := sp1 + 16#64) (off := 16#64) (word := 0xa90167fa#32)
    (old1 := v2) (old2 := v3) (rn := .sp) (rt1 := .x26) (rt2 := .x25) (rb := rb5) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  mt_apply (wpStop_step_run_ipm hStp6); mt_splitl [hR, hEx, hS2, hS3]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS2, hS3⟩⟩⟩
  rw [show (0x1010470#64 : BitVec 64) + 4#64 = 0x1010474#64 by decide]
  -- 0x1010474: stp x24, x23, [sp, #0x20]
  mt_fetch hMainCode, cMainPc, cMainWords, 7, 0x1010474#64, cw7
  have hS5c : ptsTo64 (Extra := Extra) (sp1 + 40#64) (.own 1) v5 ⊢
      ptsTo64 (sp1 + 32#64 + 8#64) (.own 1) v5 := by rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega]
  mt_apply (entails_cut hS5c); mt_splitl [hS5]; (focus mt_exact hS5); mt_intro hS5
  have hStp7 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := 0x1010474#64) (ea := sp1 + 32#64) (off := 32#64) (word := 0xa9025ff8#32)
    (old1 := v4) (old2 := v5) (rn := .sp) (rt1 := .x24) (rt2 := .x23) (rb := rb5) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  mt_apply (wpStop_step_run_ipm hStp7); mt_splitl [hR, hEx, hS4, hS5]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS4, hS5⟩⟩⟩
  rw [show (0x1010474#64 : BitVec 64) + 4#64 = 0x1010478#64 by decide]
  -- 0x1010478: stp x22, x21, [sp, #0x30]
  mt_fetch hMainCode, cMainPc, cMainWords, 8, 0x1010478#64, cw8
  have hS7c : ptsTo64 (Extra := Extra) (sp1 + 56#64) (.own 1) v7 ⊢
      ptsTo64 (sp1 + 48#64 + 8#64) (.own 1) v7 := by rw [show sp1 + 48#64 + 8#64 = sp1 + 56#64 by bv_omega]
  mt_apply (entails_cut hS7c); mt_splitl [hS7]; (focus mt_exact hS7); mt_intro hS7
  have hStp8 := wpOneStep_stp64_offset (Extra := Extra) (prog := Program.pureMem) (stop := stop)
    (W := wpStop Program.pureMem stop) (tid := tid) (E := ⊤)
    (pc := 0x1010478#64) (ea := sp1 + 48#64) (off := 48#64) (word := 0xa90357f6#32)
    (old1 := v6) (old2 := v7) (rn := .sp) (rt1 := .x22) (rt2 := .x21) (rb := rb5) (r := none)
    (by decide) (by decide) (fun _ => hsp1_16) rfl
  mt_apply (wpStop_step_run_ipm hStp8); mt_splitl [hR, hEx, hS6, hS7]; (focus mt_frame)
  mt_intro ⟨hR, ⟨hEx, ⟨hS6, hS7⟩⟩⟩
  rw [show (0x1010478#64 : BitVec 64) + 4#64 = 0x101047c#64 by decide]
  -- Normalize saved-slot addresses back to `sp1 + 8*k`
  have hS3b : ptsTo64 (Extra := Extra) (sp1 + 16#64 + 8#64) (.own 1) (rb5.readReg64 .x25) ⊢
      ptsTo64 (sp1 + 24#64) (.own 1) rb0.x25 := by rw [show sp1 + 16#64 + 8#64 = sp1 + 24#64 by bv_omega]; exact .rfl
  have hS5b : ptsTo64 (Extra := Extra) (sp1 + 32#64 + 8#64) (.own 1) (rb5.readReg64 .x23) ⊢
      ptsTo64 (sp1 + 40#64) (.own 1) rb0.x23 := by rw [show sp1 + 32#64 + 8#64 = sp1 + 40#64 by bv_omega]; exact .rfl
  have hS7b : ptsTo64 (Extra := Extra) (sp1 + 48#64 + 8#64) (.own 1) (rb5.readReg64 .x21) ⊢
      ptsTo64 (sp1 + 56#64) (.own 1) rb0.x21 := by rw [show sp1 + 48#64 + 8#64 = sp1 + 56#64 by bv_omega]; exact .rfl
  have hS9b : ptsTo64 (Extra := Extra) (sp1 + 64#64 + 8#64) (.own 1) (rb1.readReg64 .x19) ⊢
      ptsTo64 (sp1 + 72#64) (.own 1) rb0.x19 := by rw [show sp1 + 64#64 + 8#64 = sp1 + 72#64 by bv_omega]; exact .rfl
  mt_apply (entails_cut hS3b); mt_splitl [hS3]; (focus mt_exact hS3); mt_intro hS3
  mt_apply (entails_cut hS5b); mt_splitl [hS5]; (focus mt_exact hS5); mt_intro hS5
  mt_apply (entails_cut hS7b); mt_splitl [hS7]; (focus mt_exact hS7); mt_intro hS7
  mt_apply (entails_cut hS9b); mt_splitl [hS9]; (focus mt_exact hS9); mt_intro hS9
  -- 0x101047c: bl mt_read_stdin_limit
  mt_fetch hMainCode, cMainPc, cMainWords, 9, 0x101047c#64, cw9
  mt_step using (eval_bl 0x101047c#64 0x97ffff57#32 (-676#64) readStdinPc rb5 (by decide) (by decide))
  let rb9 : MachineRegs := { rb5 with x30 := 0x101047c#64 + 4#64 }
  -- Call `rt.read_stdin_limit_spec`
  let got : List (BitVec 8) := stdinBs.take 65536
  have hgot_le : got.length ≤ 65536 := by simp only [got, List.length_take]; exact Nat.min_le_left _ _
  have hRd := rt.read_stdin_limit_spec (stop := stop) (tid := tid) (E := ⊤)
    (buf := gDataAddr) (rb := rb9) (rem := stdinBs) (oldBuf := zeroBytes 65536) (limit := 65536) (r := none)
    rfl rfl (by rw [zeroBytes_length]) (by decide) (by rw [zeroBytes_length]; decide)
  dsimp only at hRd
  mt_apply hRd
  mt_splitl []; (focus mt_exact hRT)
  mt_splitl []; (focus mt_exact hEr)
  mt_splitl [hR]; (focus mt_exact hR)
  mt_splitl [hStdin]; (focus mt_exact hStdin)
  mt_splitl [hData]; (focus mt_exact hData)
  mt_splitl [hEx]; (focus mt_exact hEx)
  mt_intro %rb10 %hpair10 hR hStdin hData hEx
  rw [show rb9.x30 = 0x1010480#64 by rfl]
  rcases hpair10 with ⟨hcal10, hx0_10⟩
  have hx19_10 : rb10.x19 = gDataAddr := cal_x19_eq hcal10
  have hsp_10  : rb10.sp  = sp1 := cal_sp_eq hcal10
  -- 0x1010480: cbz x0, 0x101055c
  mt_fetch hMainCode, cMainPc, cMainWords, 10, 0x1010480#64, cw10
  have he10 := eval_cbz_x0 0x1010480#64 rb10 got.length hx0_10 (by omega)
  mt_step using he10
  by_cases hgot0 : got.length = 0
  · -- Empty stdin: jump straight to epilogue `0x101055c`
    simp only [hgot0, ↓reduceIte]
    rw [show (0x1010480#64 : BitVec 64) + 0xdc#64 = 0x101055c#64 by decide]
    mt_apply (c_main_epilogue (rb0 := rb0) (rb := rb10) (sp1 := sp1) hsp_10 hsp1_16 hsp1_add)
    mt_splitl []; (focus mt_exact hMainCode)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hS0]; (focus mt_exact hS0)
    mt_splitl [hS1]; (focus mt_exact hS1)
    mt_splitl [hS2]; (focus mt_exact hS2)
    mt_splitl [hS3]; (focus mt_exact hS3)
    mt_splitl [hS4]; (focus mt_exact hS4)
    mt_splitl [hS5]; (focus mt_exact hS5)
    mt_splitl [hS6]; (focus mt_exact hS6)
    mt_splitl [hS7]; (focus mt_exact hS7)
    mt_splitl [hS8]; (focus mt_exact hS8)
    mt_splitl [hS9]; (focus mt_exact hS9)
    mt_intro %rbRet _ hRRet
    mt_specialize hRetK with %rbRet hRRet
    mt_exact hRetK
  · -- Non-empty stdin (`0 < got.length ≤ 65536`)
    simp only [hgot0, ↓reduceIte]
    rw [show (0x1010480#64 : BitVec 64) + 4#64 = 0x1010484#64 by decide]
    have hgot_pos : 0 < got.length := by omega
    -- Split `g_data[0..got.length)` and persist it to `.discard`
    have hDataSplit : ptsToBytes (Extra := Extra) gDataAddr (.own 1) (got ++ (zeroBytes 65536).drop got.length) ⊢
        iprop(ptsToBytes gDataAddr (.own 1) got ∗
              ptsToBytes (gDataAddr + BitVec.ofNat 64 got.length) (.own 1) ((zeroBytes 65536).drop got.length)) := by
      rw [ptsToBytes_append _ _ _ _ (by simp [zeroBytes_length]; omega)]
    mt_apply (entails_cut hDataSplit); mt_splitl [hData]; (focus mt_exact hData); mt_intro ⟨hDataGot, _⟩
    mt_apply (entails_cut (ptsToBytes_persist gDataAddr (.own 1) got (by omega)))
    mt_splitl [hDataGot]; (focus mt_exact hDataGot); mt_intro hDataMod; mt_mod hDataMod as hDataRO
    mt_cases hDataRO as #hDataRO
    -- 0x1010484: mov x20, x0; 0x1010488: nop; 0x101048c: adr x0, g_once; 0x1010490: bl mt_once_init
    mt_fetch hMainCode, cMainPc, cMainWords, 11, 0x1010484#64, cw11
    mt_step using (eval_mov64 0x1010484#64 0x1010488#64 0xaa0003f4#32 .x20 .x0 (BitVec.ofNat 64 got.length) rb10 (by decide) hx0_10 (by decide))
    let rb11 : MachineRegs := { rb10 with x20 := BitVec.ofNat 64 got.length }
    mt_fetch hMainCode, cMainPc, cMainWords, 12, 0x1010488#64, cw12
    mt_step using (eval_nop 0x1010488#64 rb11)
    rw [show (0x1010488#64 : BitVec 64) + 4#64 = 0x101048c#64 by decide]
    mt_fetch hMainCode, cMainPc, cMainWords, 13, 0x101048c#64, cw13
    mt_step using (eval_adr 0x101048c#64 0x100827a0#32 .x0 0x104f4#64 gOnceAddr rb11 (by decide) (by decide))
    rw [show (0x101048c#64 : BitVec 64) + 4#64 = 0x1010490#64 by decide]
    let rb13 : MachineRegs := { rb11 with x0 := gOnceAddr }
    mt_fetch hMainCode, cMainPc, cMainWords, 14, 0x1010490#64, cw14
    mt_step using (eval_bl 0x1010490#64 0x97ffff8f#32 (-452#64) mtOnceInitPc rb13 (by decide) (by decide))
    let rb14 : MachineRegs := { rb13 with x30 := 0x1010490#64 + 4#64 }
    mt_apply (rt.once_init_spec (stop := stop) (tid := tid) (E := ⊤)
      (pc := mtOnceInitPc) (o := gOnceAddr) (old := 0#32) (rb := rb14) (r := none) rfl rfl)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hOnceRaw]; (focus mt_exact hOnceRaw)
    mt_intro hR hEx hOnceRaw
    rw [show rb14.x30 = 0x1010494#64 by rfl]
    -- Allocate `rt.OnceCell N_once gOnceAddr (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO`
    mt_apply (entails_cut (rt.once_alloc N_once ⊤ (o := gOnceAddr) (ptsToBytes gCrcTblAddr (.own 1) (zeroBytes 1024)) crcTableRO (by decide) (by decide)))
    mt_splitl [hOnceRaw, hTbl]
    · mt_splitl [hOnceRaw]; (focus mt_exact hOnceRaw); mt_exact hTbl
    mt_intro hOnceMod; mt_mod hOnceMod as hOnce; mt_cases hOnce as #hOnce
    -- 0x1010494..0x10104a0: nop; adr x21, g_wg; mov x0, x21; bl mt_wg_init
    mt_fetch hMainCode, cMainPc, cMainWords, 15, 0x1010494#64, cw15
    mt_step using (eval_nop 0x1010494#64 rb14)
    rw [show (0x1010494#64 : BitVec 64) + 4#64 = 0x1010498#64 by decide]
    mt_fetch hMainCode, cMainPc, cMainWords, 16, 0x1010498#64, cw16
    mt_step using (eval_adr 0x1010498#64 0x100827f5#32 .x21 0x104fc#64 gWgAddr rb14 (by decide) (by decide))
    rw [show (0x1010498#64 : BitVec 64) + 4#64 = 0x101049c#64 by decide]
    let rb16 : MachineRegs := { rb14 with x21 := gWgAddr }
    mt_fetch hMainCode, cMainPc, cMainWords, 17, 0x101049c#64, cw17
    mt_step using (eval_mov64 0x101049c#64 0x10104a0#64 0xaa1503e0#32 .x0 .x21 gWgAddr rb16 (by decide) rfl (by decide))
    let rb17 : MachineRegs := { rb16 with x0 := gWgAddr }
    mt_fetch hMainCode, cMainPc, cMainWords, 18, 0x10104a0#64, cw18
    mt_step using (eval_bl 0x10104a0#64 0x97ffff73#32 (-564#64) mtWgInitPc rb17 (by decide) (by decide))
    let rb18 : MachineRegs := { rb17 with x30 := 0x10104a0#64 + 4#64 }
    mt_apply (rt.wg_init_spec (stop := stop) (tid := tid) (E := ⊤)
      (pc := mtWgInitPc) (wg := gWgAddr) (old := 0#32) (rb := rb18) (r := none) rfl rfl)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hWgRaw]; (focus mt_exact hWgRaw)
    mt_intro hR hEx hWgRaw
    rw [show rb18.x30 = 0x10104a4#64 by rfl]
    -- Allocate `rt.WaitGroup N_wg gWgAddr γWg workers (lazyWgPost got workers)`
    let workers : Nat := min got.length 4
    have hw_pos : 0 < workers := by simp [workers]; omega
    have hw_le  : workers ≤ 4 := Nat.min_le_right _ _
    mt_apply (entails_cut (rt.wg_alloc N_wg ⊤ (wg := gWgAddr) workers (lazyWgPost got workers) (by decide) (by decide) (by omega)))
    mt_splitl [hWgRaw]; (focus mt_exact hWgRaw)
    mt_intro hWgMod; mt_mod hWgMod as hWgEx
    mt_cases hWgEx as ⟨%γWg, ⟨#hWg, ⟨hAdder, hWaiter⟩⟩⟩
    -- 0x10104a4..0x10104cc: setup loop registers
    mt_fetch hMainCode, cMainPc, cMainWords, 19, 0x10104a4#64, cw19
    mt_step using (eval_cmp_x20_4 0x10104a4#64 0x10104a8#64 rb18 got.length rfl (by decide))
    let ps19 : PState := AtomSep.subPState (BitVec.ofNat 64 got.length) 4#64
    let rb19 : MachineRegs := { rb18 with pstate := ps19 }
    mt_fetch hMainCode, cMainPc, cMainWords, 20, 0x10104a8#64, cw20
    mt_step using (eval_movz_w32 0x10104a8#64 0x10104ac#64 0x52800088#32 .x8 4#16 0 4#64 rb19 (by decide) (by decide) (by decide))
    let rb20 : MachineRegs := { rb19 with x8 := 4#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 21, 0x10104ac#64, cw21
    mt_step using (eval_mov64 0x10104ac#64 0x10104b0#64 0xaa1f03fa#32 .x26 .xzr 0#64 rb20 (by decide) rfl (by decide))
    let rb21 : MachineRegs := { rb20 with x26 := 0#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 22, 0x10104b0#64, cw22
    mt_step using (eval_mov64 0x10104b0#64 0x10104b4#64 0xaa1f03fb#32 .x27 .xzr 0#64 rb21 (by decide) rfl (by decide))
    let rb22 : MachineRegs := { rb21 with x27 := 0#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 23, 0x10104b4#64, cw23
    mt_step using (eval_nop 0x10104b4#64 rb22)
    rw [show (0x10104b4#64 : BitVec 64) + 4#64 = 0x10104b8#64 by decide]
    mt_fetch hMainCode, cMainPc, cMainWords, 24, 0x10104b8#64, cw24
    mt_step using (eval_adr 0x10104b8#64 0x10102716#32 .x22 0x204e0#64 gArgsAddr rb22 (by decide) (by decide))
    rw [show (0x10104b8#64 : BitVec 64) + 4#64 = 0x10104bc#64 by decide]
    let rb24 : MachineRegs := { rb22 with x22 := gArgsAddr }
    mt_fetch hMainCode, cMainPc, cMainWords, 25, 0x10104bc#64, cw25
    mt_step using (eval_adrp 0x10104bc#64 0xd0000117#32 .x23 0x22000#64 0x1032000#64 rb24 (by decide) (by decide))
    rw [show (0x10104bc#64 : BitVec 64) + 4#64 = 0x10104c0#64 by decide]
    let rb25 : MachineRegs := { rb24 with x23 := 0x1032000#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 26, 0x10104c0#64, cw26
    mt_step using (eval_add64_imm 0x10104c0#64 0x10104c4#64 0x912802f7#32 .x23 .x23 0xa00#12 false
      0x1032000#64 0xa00#64 (gStacksAddr + 8192#64) rb25 (by decide) rfl (by decide) (by decide) (by decide))
    let rb26 : MachineRegs := { rb25 with x23 := gStacksAddr + 8192#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 27, 0x10104c4#64, cw27
    mt_step using (eval_csel_lo_min4 0x10104c4#64 0x10104c8#64 rb26 got.length hgot_le rfl rfl rfl (by decide))
    let rb27 : MachineRegs := { rb26 with x25 := BitVec.ofNat 64 workers }
    mt_fetch hMainCode, cMainPc, cMainWords, 28, 0x10104c8#64, cw28
    mt_step using (eval_nop 0x10104c8#64 rb27)
    rw [show (0x10104c8#64 : BitVec 64) + 4#64 = 0x10104cc#64 by decide]
    mt_fetch hMainCode, cMainPc, cMainWords, 29, 0x10104cc#64, cw29
    mt_step using (eval_adr 0x10104cc#64 0x10fffa18#32 .x24 (-192#64) crcWorkerPc rb27 (by decide) (by decide))
    rw [show (0x10104cc#64 : BitVec 64) + 4#64 = 0x10104d0#64 by decide]
    let rb29 : MachineRegs := { rb27 with x24 := crcWorkerPc }
    -- Split `g_args`, `g_stacks`, `g_part_crc` into `workers` spawn bundles
    mt_apply (entails_cut (split_spawn_bundles workers hw_pos hw_le))
    mt_splitl [hArgs, hStks, hParts]
    · mt_splitl [hArgs]; (focus mt_exact hArgs)
      mt_splitl [hStks]; (focus mt_exact hStks)
      mt_exact hParts
    mt_intro hBundles
    have hBundles0 : bigSepFin (Extra := Extra) workers (fun j => spawnSlotBundle j.val) ⊢
        bigSepFin workers (fun j => spawnSlotBundle (0 + j.val)) := by simp only [Nat.zero_add]; exact .rfl
    mt_apply (entails_cut hBundles0); mt_splitl [hBundles]; (focus mt_exact hBundles); mt_intro hBundles
    have hOrST : singleThread (Extra := Extra) (.own 1) ⊢ iprop(singleThread (.own 1) ∨ multiThreaded) := or_intro_l
    mt_apply (entails_cut hOrST); mt_splitl [hST]; (focus mt_exact hST); mt_intro hOr
    -- Run spawn loop (`0x10104d0` .. `0x101051c`)
    mt_apply (c_main_spawn_loop rt (stop := stop) (tid := tid) (bs := got) (workers := workers) (γWg := γWg)
      (dqTp := dqTp) (tp := tp) (sas := sas) (sm := sm)
      hgot_pos hgot_le hw_pos hw_le workers hw_pos 0 (by omega) rb29 none
      hx19_10 rfl rfl (by change gArgsAddr = _; decide)
      (by change gStacksAddr + 8192#64 = _; decide) rfl rfl (by change 0#64 = _; simp) rfl)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hInitCode)
    mt_splitl []; (focus mt_exact hUpdCode)
    mt_splitl []; (focus mt_exact hWCode)
    mt_splitl []; (focus mt_exact hMainCode)
    mt_splitl []; (focus mt_exact hOnce)
    mt_splitl []; (focus mt_exact hWg)
    mt_splitl []; (focus mt_exact hDataRO)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hOr]; (focus mt_exact hOr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hEx]; (focus mt_exact hEx)
    mt_splitl [hTp]; (focus mt_exact hTp)
    mt_splitl [hSas]; (focus mt_exact hSas)
    mt_splitl [hSm]; (focus mt_exact hSm)
    mt_splitl [hAdder]; (focus mt_exact hAdder)
    mt_splitl [hBundles]; (focus mt_exact hBundles)
    mt_intro %rb49 %hpair49 _ hR _ _ _ _ hAdder hArgsRO
    have hsp_49  : rb49.sp  = sp1 := hpair49.1.trans hsp_10
    have hx25_49 : rb49.x25 = BitVec.ofNat 64 workers := hpair49.2
    -- 0x101051c: nop (mints `hLc : £ 1` for `rt.wg_wait_spec`!)
    mt_fetch hMainCode, cMainPc, cMainWords, 49, 0x101051c#64, cw49
    mt_step using (eval_nop 0x101051c#64 rb49) with hLc
    rw [show (0x101051c#64 : BitVec 64) + 4#64 = 0x1010520#64 by decide]
    -- 0x1010520: adr x0, g_wg; 0x1010524: bl mt_wg_wait
    mt_fetch hMainCode, cMainPc, cMainWords, 50, 0x1010520#64, cw50
    mt_step using (eval_adr 0x1010520#64 0x100823a0#32 .x0 0x10474#64 gWgAddr rb49 (by decide) (by decide))
    rw [show (0x1010520#64 : BitVec 64) + 4#64 = 0x1010524#64 by decide]
    let rb50 : MachineRegs := { rb49 with x0 := gWgAddr }
    mt_fetch hMainCode, cMainPc, cMainWords, 51, 0x1010524#64, cw51
    mt_step using (eval_bl 0x1010524#64 0x97ffff5f#32 (-644#64) mtWgWaitPc rb50 (by decide) (by decide))
    let rb51 : MachineRegs := { rb50 with x30 := 0x1010524#64 + 4#64 }
    -- Call `rt.wg_wait_spec`
    mt_apply (rt.wg_wait_spec (stop := stop) (tid := tid) (N := N_wg) (E := ⊤)
      (pc := mtWgWaitPc) (wg := gWgAddr) (γ := γWg) (M := workers)
      (Q := lazyWgPost got workers) (rb := rb51) rfl (Namespace.sub_top N_wg) rfl)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hWg)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hLc]; (focus mt_exact hLc)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hAdder]; (focus mt_exact hAdder)
    mt_splitl [hWaiter]; (focus mt_exact hWaiter)
    mt_intro %rb52 %hcal52 hR _ hPartsDone
    rw [show rb51.x30 = 0x1010528#64 by rfl]
    have hsp_52  : rb52.sp  = sp1 := (cal_sp_eq hcal52).trans hsp_49
    have hx25_52 : rb52.x25 = BitVec.ofNat 64 workers := (cal_x25_eq hcal52).trans hx25_49
    -- 0x1010528..0x1010534: adrp x19, 0x1030000; add x19, x19, #0x9a8; nop; adr x20, g_part_crc
    mt_fetch hMainCode, cMainPc, cMainWords, 52, 0x1010528#64, cw52
    mt_step using (eval_adrp 0x1010528#64 0x90000113#32 .x19 0x20000#64 0x1030000#64 rb52 (by decide) (by decide))
    rw [show (0x1010528#64 : BitVec 64) + 4#64 = 0x101052c#64 by decide]
    let rb52b : MachineRegs := { rb52 with x19 := 0x1030000#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 53, 0x101052c#64, cw53
    mt_step using (eval_add64_imm 0x101052c#64 0x1010530#64 0x9126a273#32 .x19 .x19 0x9a8#12 false
      0x1030000#64 0x9a8#64 (gArgsAddr + 16#64) rb52b (by decide) rfl (by decide) (by decide) (by decide))
    let rb53 : MachineRegs := { rb52 with x19 := gArgsAddr + 16#64 }
    mt_fetch hMainCode, cMainPc, cMainWords, 54, 0x1010530#64, cw54
    mt_step using (eval_nop 0x1010530#64 rb53)
    rw [show (0x1010530#64 : BitVec 64) + 4#64 = 0x1010534#64 by decide]
    mt_fetch hMainCode, cMainPc, cMainWords, 55, 0x1010534#64, cw55
    mt_step using (eval_adr 0x1010534#64 0x10082294#32 .x20 0x10450#64 gPartCrcAddr rb53 (by decide) (by decide))
    rw [show (0x1010534#64 : BitVec 64) + 4#64 = 0x1010538#64 by decide]
    let rb55 : MachineRegs := { rb53 with x20 := gPartCrcAddr }
    have hParts0 : bigSepFin (Extra := Extra) workers (lazyWgPost got workers) ⊢
        bigSepFin workers (fun j => lazyWgPost got workers ⟨0 + j.val, by omega⟩) := by
      have hfn : (fun j : Fin workers => lazyWgPost (Extra := Extra) got workers ⟨0 + j.val, by omega⟩) =
          lazyWgPost got workers := by
        funext j; congr 1; apply Fin.ext; simp
      rw [hfn]
    mt_apply (entails_cut hParts0); mt_splitl [hPartsDone]; (focus mt_exact hPartsDone); mt_intro hPartsDone
    -- Run verification loop (`0x1010538` .. `0x101055c`)
    mt_apply (c_main_verify_loop rt (stop := stop) (tid := tid) (bs := got) (workers := workers)
      hgot_le hw_le workers hw_pos 0 (by omega) rb55
      (by change gArgsAddr + 16#64 = _; decide) (by change gPartCrcAddr = _; decide) hx25_52)
    mt_splitl []; (focus mt_exact hRT)
    mt_splitl []; (focus mt_exact hMainCode)
    mt_splitl []; (focus mt_exact hDataRO)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hArgsRO]; (focus mt_exact hArgsRO)
    mt_splitl [hPartsDone]; (focus mt_exact hPartsDone)
    mt_intro %rb56 %hsp_56 hR
    have hsp_56' : rb56.sp = sp1 := hsp_56.trans hsp_52
    -- Run epilogue (`0x101055c` .. `0x1010570`)
    mt_apply (c_main_epilogue (rb0 := rb0) (rb := rb56) (sp1 := sp1) hsp_56' hsp1_16 hsp1_add)
    mt_splitl []; (focus mt_exact hMainCode)
    mt_splitl []; (focus mt_exact hEr)
    mt_splitl [hR]; (focus mt_exact hR)
    mt_splitl [hS0]; (focus mt_exact hS0)
    mt_splitl [hS1]; (focus mt_exact hS1)
    mt_splitl [hS2]; (focus mt_exact hS2)
    mt_splitl [hS3]; (focus mt_exact hS3)
    mt_splitl [hS4]; (focus mt_exact hS4)
    mt_splitl [hS5]; (focus mt_exact hS5)
    mt_splitl [hS6]; (focus mt_exact hS6)
    mt_splitl [hS7]; (focus mt_exact hS7)
    mt_splitl [hS8]; (focus mt_exact hS8)
    mt_splitl [hS9]; (focus mt_exact hS9)
    mt_intro %rbRet _ hRRet
    mt_specialize hRetK with %rbRet hRRet
    mt_exact hRetK

end CaseStudies.MiniThreadRT.Proofs.Programs.LazyOnceCrc
