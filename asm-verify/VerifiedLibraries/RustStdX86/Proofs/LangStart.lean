/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.RustStdX86.Generated.RustStdX86Atoms
public import VerifiedLibraries.RustStdX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.LangStartDefs

import ProofLib.X86.Lowering.Placement
import ProofLib.X86.Lowering.CertReloc
import ProofLib.X86.SymExec.StepShapes
import VerifiedLibraries.RustStdX86.Proofs.StepHelpers
import VerifiedLibraries.RustStdX86.Proofs.StepExtras
import VerifiedLibraries.RustStdX86.Proofs.LangStartBase
import VerifiedLibraries.RustStdX86.Proofs.LangStartStages12
import VerifiedLibraries.RustStdX86.Proofs.LangStartStage3
import VerifiedLibraries.RustStdX86.Proofs.LangStartStage4
import VerifiedLibraries.RustStdX86.Proofs.LangStartStage5

/-!
# Verified `std::rt::lang_start_internal` (`RustStdX86.Proofs.LangStart`)

Composes the 5 stage proofs (`LangStartStages12`, `LangStartStage3`, `LangStartStage4`,
`LangStartStage5`) into the public placement-generic `FnSpecAt` theorems for
`std::rt::lang_start_internal`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 2000

namespace VerifiedLibraries.RustStdX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.RustStdX86.Helpers
open scoped X86.SepNotation

/-! ## 4. Top-Level `std::rt::lang_start_internal` `FnSpecAt` Theorem -/


private theorem ls_frame_split_232 (rsp0 : BitVec 64) :
    let rbp := rsp0 - 8#64
    X86.ptsToUninit (rsp0 - 232#64) 232 =
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToUninit (rbp - 0x48#64) 8 ∗
      X86.ptsToUninit (rbp - 0x40#64) 8 ∗
      X86.ptsToUninit (rbp - 0x38#64) 8 ∗
      X86.ptsToUninit (rbp - 0x30#64) 4 ∗
      X86.ptsToUninit (rbp - 0x2c#64) 3 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToUninit (rsp0 - 48#64) 8 ∗
      X86.ptsToUninit (rsp0 - 40#64) 8 ∗
      X86.ptsToUninit (rsp0 - 32#64) 8 ∗
      X86.ptsToUninit (rsp0 - 24#64) 8 ∗
      X86.ptsToUninit (rsp0 - 16#64) 8 ∗
      X86.ptsToUninit (rsp0 - 8#64) 8 := by
  intro rbp
  have h1 := X86.ptsToUninit_add (addr := rsp0 - 232#64) (n := 152) (m := 80) le232_pow64_ls
  have h2 := X86.ptsToUninit_add (addr := rbp - 0x48#64) (n := 8) (m := 72) (Nat.le_trans (by decide) le232_pow64_ls)
  have h3 := X86.ptsToUninit_add (addr := rbp - 0x40#64) (n := 8) (m := 64) (Nat.le_trans (by decide) le232_pow64_ls)
  have h4 := X86.ptsToUninit_add (addr := rbp - 0x38#64) (n := 8) (m := 56) (Nat.le_trans (by decide) le232_pow64_ls)
  have h5 := X86.ptsToUninit_add (addr := rbp - 0x30#64) (n := 4) (m := 52) (Nat.le_trans (by decide) le232_pow64_ls)
  have h6 := X86.ptsToUninit_add (addr := rbp - 0x2c#64) (n := 3) (m := 49) (Nat.le_trans (by decide) le232_pow64_ls)
  have h7 := X86.ptsToUninit_add (addr := rbp - 0x29#64) (n := 1) (m := 48) (Nat.le_trans (by decide) le232_pow64_ls)
  have h8 := X86.ptsToUninit_add (addr := rsp0 - 48#64) (n := 8) (m := 40) (Nat.le_trans (by decide) le232_pow64_ls)
  have h9 := X86.ptsToUninit_add (addr := rsp0 - 40#64) (n := 8) (m := 32) (Nat.le_trans (by decide) le232_pow64_ls)
  have h10 := X86.ptsToUninit_add (addr := rsp0 - 32#64) (n := 8) (m := 24) (Nat.le_trans (by decide) le232_pow64_ls)
  have h11 := X86.ptsToUninit_add (addr := rsp0 - 24#64) (n := 8) (m := 16) (Nat.le_trans (by decide) le232_pow64_ls)
  have h12 := X86.ptsToUninit_add (addr := rsp0 - 16#64) (n := 8) (m := 8) (Nat.le_trans (by decide) le232_pow64_ls)
  rw [show rsp0 - 232#64 + BitVec.ofNat 64 152 = rbp - 0x48#64 by dsimp only [rbp]; bv_omega,
    show rsp0 - 232#64 = rbp - 0xe0#64 by dsimp only [rbp]; bv_omega] at h1
  rw [show rbp - 0x48#64 + BitVec.ofNat 64 8 = rbp - 0x40#64 by bv_omega] at h2
  rw [show rbp - 0x40#64 + BitVec.ofNat 64 8 = rbp - 0x38#64 by bv_omega] at h3
  rw [show rbp - 0x38#64 + BitVec.ofNat 64 8 = rbp - 0x30#64 by bv_omega] at h4
  rw [show rbp - 0x30#64 + BitVec.ofNat 64 4 = rbp - 0x2c#64 by bv_omega] at h5
  rw [show rbp - 0x2c#64 + BitVec.ofNat 64 3 = rbp - 0x29#64 by bv_omega] at h6
  rw [show rbp - 0x29#64 + BitVec.ofNat 64 1 = rsp0 - 48#64 by dsimp only [rbp]; bv_omega] at h7
  rw [show rsp0 - 48#64 + BitVec.ofNat 64 8 = rsp0 - 40#64 by bv_omega] at h8
  rw [show rsp0 - 40#64 + BitVec.ofNat 64 8 = rsp0 - 32#64 by bv_omega] at h9
  rw [show rsp0 - 32#64 + BitVec.ofNat 64 8 = rsp0 - 24#64 by bv_omega] at h10
  rw [show rsp0 - 24#64 + BitVec.ofNat 64 8 = rsp0 - 16#64 by bv_omega] at h11
  rw [show rsp0 - 16#64 + BitVec.ofNat 64 8 = rsp0 - 8#64 by bv_omega] at h12
  rw [show rsp0 - 232#64 = rbp - 0xe0#64 by dsimp only [rbp]; bv_omega, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem ls_epilogue_bupd_232 (rsp0 mainVtable mainData argc : BitVec 64)
    (vRbx vR12 vR13 vR14 vR15 vRbp : BitVec 64) :
    let rbp := rsp0 - 8#64
    (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
     X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
     X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
     X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
     X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗
     X86.ptsToUninit (rbp - 0x2c#64) 3 ∗
     X86.ptsToUninit (rbp - 0x29#64) 1 ∗
     X86.ptsToU64 (rsp0 - 48#64) .full vRbx ∗
     X86.ptsToU64 (rsp0 - 40#64) .full vR12 ∗
     X86.ptsToU64 (rsp0 - 32#64) .full vR13 ∗
     X86.ptsToU64 (rsp0 - 24#64) .full vR14 ∗
     X86.ptsToU64 (rsp0 - 16#64) .full vR15 ∗
     X86.ptsToU64 (rsp0 - 8#64) .full vRbp) ⊢
      |==> X86.ptsToUninit (rsp0 - 232#64) 232 := by
  intro rbp
  have hu64 : ∀ (a v : BitVec 64), X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := fun a v => by
    unfold X86.ptsToU64; exact X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)
  have hu32 : ∀ (a : BitVec 64) (v : BitVec 32), X86.ptsToU32 a .full v ⊢ |==> X86.ptsToUninit a 4 := fun a v => by
    unfold X86.ptsToU32; exact X86.ptsTo_to_uninit a (AsmCore.leBytes32 v)
  have hPair : ∀ {P1 P2 Q1 Q2 : X86.SepProp}, (P1 ⊢ |==> Q1) → (P2 ⊢ |==> Q2) → (P1 ∗ P2 ⊢ |==> (Q1 ∗ Q2)) :=
    fun h1 h2 => X86.Entails.trans (X86.sepConj_mono h1 h2) (X86.bupd_sepConj _ _)
  have hb := hPair (X86.bupd_intro (X86.ptsToUninit (rbp - 0xe0#64) 152))
    (hPair (hu64 (rbp - 0x48#64) mainVtable)
      (hPair (hu64 (rbp - 0x40#64) mainData)
        (hPair (hu64 (rbp - 0x38#64) argc)
          (hPair (hu32 (rbp - 0x30#64) 0#32)
            (hPair (X86.bupd_intro (X86.ptsToUninit (rbp - 0x2c#64) 3))
              (hPair (X86.bupd_intro (X86.ptsToUninit (rbp - 0x29#64) 1))
                (hPair (hu64 (rsp0 - 48#64) vRbx)
                  (hPair (hu64 (rsp0 - 40#64) vR12)
                    (hPair (hu64 (rsp0 - 32#64) vR13)
                      (hPair (hu64 (rsp0 - 24#64) vR14)
                        (hPair (hu64 (rsp0 - 16#64) vR15) (hu64 (rsp0 - 8#64) vRbp))))))))))))
  exact X86.Entails.trans hb (X86.bupd_mono (X86.Entails.of_eq (ls_frame_split_232 rsp0).symm))

/-- Placement-generic `FnSpecAt` proof for `std::rt::lang_start_internal` (`sigpipe = 0#64`),
    parameterized over abstract `MuslRustX86` callee `FnSpecAt`s and an explicit `TlsGdSliceSpec`
    hypothesis for `[0x23..0x33)`, exposing `lsStage5Args` (`ARGC`/`ARGV`) to `hMain`. -/
public theorem lang_start_internal_with_args_fnSpecAt
    {runCfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)} {tlsInv : X86.SepProp}
    {mainData mainVtable mainFnPtr : BitVec 64} {qVtable : Dfrac}
    {argc argv : BitVec 64} {exitCode32 : BitVec 32}
    {tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus argc0 argv0 : BitVec 64}
    {cleanup0 cleanupFin : BitVec 32} {errnoAddr : BitVec 64}
    {P0 P1 P2 P3 P4 : X86.SepProp} {P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp}
    {calleeStackNeed : Nat}
    (deps : LangStartWithArgsDeps runCfg pl ctx tls tlsInv mainData mainVtable mainFnPtr qVtable
      argc argv exitCode32 tlsIdSlotAddr tid0 counter0 pageSize needAlt0 mainAlt0
      oldSegv oldBus cleanup0 cleanupFin errnoAddr P0 P1 P2 P3 P4 P4Post P5Pre P5 P6 P7 P8 Q calleeStackNeed) :
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
      (langStartInternalFnSpecTls mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 cleanup0 ∗ P0)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         (∃ₛ mainAltFin : BitVec 64,
           lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv cleanupFin errnoAddr ∗
           Q mainAltFin))
        (calleeStackNeed + 240) tls) := by
  intro tidFin counterFin needAlt1 needAltFin
  rw [deps.hAddr]
  intro rb0 retAddr cap hAlignEntry hDf0 hCap
  dsimp only [langStartInternalFnSpecTls] at hCap ⊢
  rw [Helpers.readCallConvArgs_sysv6]
  dsimp only [langStartInternalFnSpecTls]
  refine X86.Reaches.bupd_post ?_
  have hCtxDup : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl ∗ ctx :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_left _ deps.hCode)
  refine X86.Reaches.mono_pre (by
    refine X86.Entails.trans (X86.sepConj_mono_left _ hCtxDup) ?_
    sep_perm : _ ⊢ (CodeAtomLoaded langStartInternalAtom pl ∗ _)) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rb0.readReg64 .rsp) cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hRspGeCap hCapLe64 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb0.readReg64 .rdi = mainData ∧ rb0.readReg64 .rsi = mainVtable ∧
          rb0.readReg64 .rdx = argc ∧ rb0.readReg64 .rcx = argv ∧
          rb0.readReg64 .r8 = 0#64⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRdi0, hRsi0, hRdx0, hRcx0, hR8_0⟩ => ?_
  let base := pl.atomAddr langStartInternalAtom.id
  let rsp0 := rb0.readReg64 .rsp
  let rbp := rsp0 - 8#64
  let rsp := rsp0 - 232#64
  let cap' := cap - 232
  have hRsp0GeCap : cap ≤ rsp0.toNat := hRspGeCap
  have h232 : 232 ≤ cap := by omega
  have hCap' : calleeStackNeed + 8 ≤ cap' := by omega
  have hRbpAlign : X86.rspAligned16 rbp :=
    rspAlignedEntry_sub8_aligned16 (rsp := rsp0) hAlignEntry (by omega)
  have hRspAlign : X86.rspAligned16 rsp := by
    have h1 := rspAligned16_sub_aligned16 (k := 224) hRbpAlign (by decide) (by
      have hSub : rbp.toNat = rsp0.toNat - 8 := by
        rw [BitVec.toNat_sub_of_le (by show (8#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 8 ≤ rsp0.toNat by omega))]; rfl
      omega)
    simpa [show rbp - 224#64 = rsp by dsimp only [rbp, rsp]; bv_omega] using h1
  have hRspGe8 : 8 ≤ rsp.toNat := by
    have hSub : rsp.toNat = rsp0.toNat - 232 := by
      rw [BitVec.toNat_sub_of_le (by show (232#64 : BitVec 64).toNat ≤ rsp0.toNat; simpa using (show 232 ≤ rsp0.toNat by omega))]; rfl
    omega
  have hStackSplit : X86.stackBytes rsp0 cap ⊢
      (X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
       X86.ptsToUninit (rbp - 0x48#64) 8 ∗
       X86.ptsToUninit (rbp - 0x40#64) 8 ∗
       X86.ptsToUninit (rbp - 0x38#64) 8 ∗
       X86.ptsToUninit (rbp - 0x30#64) 4 ∗
       X86.ptsToUninit (rbp - 0x2c#64) 3 ∗
       X86.ptsToUninit (rbp - 0x29#64) 1 ∗
       X86.ptsToUninit (rsp0 - 48#64) 8 ∗
       X86.ptsToUninit (rsp0 - 40#64) 8 ∗
       X86.ptsToUninit (rsp0 - 32#64) 8 ∗
       X86.ptsToUninit (rsp0 - 24#64) 8 ∗
       X86.ptsToUninit (rsp0 - 16#64) 8 ∗
       X86.ptsToUninit (rsp0 - 8#64) 8) ∗ X86.stackBytes rsp cap' := by
    rw [← ls_frame_split_232 rsp0]
    refine X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 232) h232) ?_
    rw [show BitVec.ofNat 64 232 = 232#64 from rfl]; sep_perm
  refine X86.Reaches.mono_pre (X86.Entails.trans (by sep_perm : _ ⊢ (X86.stackBytes rsp0 cap ∗ _))
    (X86.sepConj_mono_left _ hStackSplit)) ?_
  -- Prologue 0x00..0x23
  -- 0x00 (1B): push rbp
  have h00 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x55#8]) (src := .rbp) (rb := rb0)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h00
  have hc00 := ls_noReloc hreal 0 1 [0x55#8] (by decide) (by decide)
  rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _] at hc00
  refine ls_bind (step_with_code hc00 h00) (by sep_perm) ?_
  let rb01 := rb0.writeReg64 .rsp rbp
  -- 0x01 (3B): mov rbp, rsp
  have h01 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 1#64)
    (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp) (rb := rb01)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  rw [show rb01.readReg64 .rsp = rbp from readReg64_writeReg64_self _ _ _] at h01
  refine ls_bind (step_with_code (ls_noReloc hreal 1 3 _ (by decide) (by decide)) h01) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 1#64 + BitVec.ofNat 64 3 = base + 4#64 by bv_omega]
  let rb04 := rb01.writeReg64 .rbp rbp
  -- 0x04 (2B): push r15
  have h04 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 4#64) (bs := [0x41#8, 0x57#8])
    (src := .r15) (rb := rb04) (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h04
  rw [show rb04.readReg64 .rsp = rbp by simp [rb04, rb01, readReg64_writeReg64_of_ne, readReg64_writeReg64_self],
    show rbp - 8#64 = rsp0 - 16#64 by dsimp only [rbp]; bv_omega,
    show rb04.readReg64 .r15 = rb0.readReg64 .r15 by simp [rb04, rb01, readReg64_writeReg64_of_ne]] at h04
  refine ls_bind (step_with_code (ls_noReloc hreal 4 2 _ (by decide) (by decide)) h04) (by sep_perm) ?_
  rw [show base + 4#64 + BitVec.ofNat 64 2 = base + 6#64 by bv_omega]
  let rb06 := rb04.writeReg64 .rsp (rsp0 - 16#64)
  -- 0x06 (2B): push r14
  have h06 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 6#64) (bs := [0x41#8, 0x56#8])
    (src := .r14) (rb := rb06) (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h06
  rw [show rb06.readReg64 .rsp = rsp0 - 16#64 from readReg64_writeReg64_self _ _ _,
    show rsp0 - 16#64 - 8#64 = rsp0 - 24#64 by bv_omega,
    show rb06.readReg64 .r14 = rb0.readReg64 .r14 by simp [rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h06
  refine ls_bind (step_with_code (ls_noReloc hreal 6 2 _ (by decide) (by decide)) h06) (by sep_perm) ?_
  rw [show base + 6#64 + BitVec.ofNat 64 2 = base + 8#64 by bv_omega]
  let rb08 := rb06.writeReg64 .rsp (rsp0 - 24#64)
  -- 0x08 (2B): push r13
  have h08 := X86.step_push_reg64 (cfg := runCfg) (pc := base + 8#64) (bs := [0x41#8, 0x55#8])
    (src := .r13) (rb := rb08) (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h08
  rw [show rb08.readReg64 .rsp = rsp0 - 24#64 from readReg64_writeReg64_self _ _ _,
    show rsp0 - 24#64 - 8#64 = rsp0 - 32#64 by bv_omega,
    show rb08.readReg64 .r13 = rb0.readReg64 .r13 by simp [rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h08
  refine ls_bind (step_with_code (ls_noReloc hreal 8 2 _ (by decide) (by decide)) h08) (by sep_perm) ?_
  rw [show base + 8#64 + BitVec.ofNat 64 2 = base + 0xa#64 by bv_omega]
  let rb0a := rb08.writeReg64 .rsp (rsp0 - 32#64)
  -- 0x0a (2B): push r12
  have h0a := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xa#64) (bs := [0x41#8, 0x54#8])
    (src := .r12) (rb := rb0a) (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0a
  rw [show rb0a.readReg64 .rsp = rsp0 - 32#64 from readReg64_writeReg64_self _ _ _,
    show rsp0 - 32#64 - 8#64 = rsp0 - 40#64 by bv_omega,
    show rb0a.readReg64 .r12 = rb0.readReg64 .r12 by simp [rb0a, rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h0a
  refine ls_bind (step_with_code (ls_noReloc hreal 0xa 2 _ (by decide) (by decide)) h0a) (by sep_perm) ?_
  rw [show base + 0xa#64 + BitVec.ofNat 64 2 = base + 0xc#64 by bv_omega]
  let rb0c := rb0a.writeReg64 .rsp (rsp0 - 40#64)
  -- 0x0c (1B): push rbx
  have h0c := X86.step_push_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x53#8])
    (src := .rbx) (rb := rb0c) (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h0c
  rw [show rb0c.readReg64 .rsp = rsp0 - 40#64 from readReg64_writeReg64_self _ _ _,
    show rsp0 - 40#64 - 8#64 = rsp0 - 48#64 by bv_omega,
    show rb0c.readReg64 .rbx = rb0.readReg64 .rbx by simp [rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_writeReg64_of_ne]] at h0c
  refine ls_bind (step_with_code (ls_noReloc hreal 0xc 1 _ (by decide) (by decide)) h0c) (by sep_perm) ?_
  rw [show base + 0xc#64 + BitVec.ofNat 64 1 = base + 0xd#64 by bv_omega]
  let rb0d := rb0c.writeReg64 .rsp (rsp0 - 48#64)
  -- 0x0d (7B): sub rsp, 0xb8
  have h0d := step_sub_reg64_imm (cfg := runCfg) (pc := base + 0xd#64) (imm := 0xb8#64)
    (bs := [0x48#8, 0x81#8, 0xec#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb0d)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0xd 7 _ (by decide) (by decide)) h0d) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0xd#64 + BitVec.ofNat 64 7 = base + 0x14#64 by bv_omega]
  let rf14 := (computeSub .Q64 (rb0d.readReg64 .rsp) 0xb8#64 false rb0d.rflags.df).2
  let rb14 := (rb0d.writeReg64 .rsp (rb0d.readReg64 .rsp - 0xb8#64)).setRFlags rf14
  -- 0x14 (3B): mov r13d, r8d
  have h14 := step_mov_reg32_reg32 (cfg := runCfg) (pc := base + 0x14#64)
    (bs := [0x45#8, 0x89#8, 0xc5#8]) (dst := .r13) (src := .r8) (rb := rb14)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  have hR8_14 : (rb14.readReg64 .r8).truncate 32 = 0#32 := by
    have : rb14.readReg64 .r8 = 0#64 := by
      simp [rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags,
        readReg64_writeReg64_of_ne, hR8_0]
    rw [this]; rfl
  rw [hR8_14, show (0#32 : BitVec 32).zeroExtend 64 = 0#64 from rfl] at h14
  refine ls_bind (step_with_code (ls_noReloc hreal 0x14 3 _ (by decide) (by decide)) h14) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x14#64 + BitVec.ofNat 64 3 = base + 0x17#64 by bv_omega]
  let rb17 := rb14.writeReg64 .r13 0#64
  -- 0x17 (3B): mov r15, rcx
  have h17 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x17#64)
    (bs := [0x49#8, 0x89#8, 0xcf#8]) (dst := .r15) (src := .rcx) (rb := rb17)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  have hRcx17 : rb17.readReg64 .rcx = argv := by
    simp [rb17, rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRcx0]
  rw [hRcx17] at h17
  refine ls_bind (step_with_code (ls_noReloc hreal 0x17 3 _ (by decide) (by decide)) h17) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x17#64 + BitVec.ofNat 64 3 = base + 0x1a#64 by bv_omega]
  let rb1a := rb17.writeReg64 .r15 argv
  -- 0x1a (3B): mov r12, rdx
  have h1a := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1a#64)
    (bs := [0x49#8, 0x89#8, 0xd4#8]) (dst := .r12) (src := .rdx) (rb := rb1a)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  have hRdx1a : rb1a.readReg64 .rdx = argc := by
    simp [rb1a, rb17, rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRdx0]
  rw [hRdx1a] at h1a
  refine ls_bind (step_with_code (ls_noReloc hreal 0x1a 3 _ (by decide) (by decide)) h1a) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x1a#64 + BitVec.ofNat 64 3 = base + 0x1d#64 by bv_omega]
  let rb1d := rb1a.writeReg64 .r12 argc
  -- 0x1d (3B): mov rbx, rsi
  have h1d := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x1d#64)
    (bs := [0x48#8, 0x89#8, 0xf3#8]) (dst := .rbx) (src := .rsi) (rb := rb1d)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  have hRsi1d : rb1d.readReg64 .rsi = mainVtable := by
    simp [rb1d, rb1a, rb17, rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRsi0]
  rw [hRsi1d] at h1d
  refine ls_bind (step_with_code (ls_noReloc hreal 0x1d 3 _ (by decide) (by decide)) h1d) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x1d#64 + BitVec.ofNat 64 3 = base + 0x20#64 by bv_omega]
  let rb20 := rb1d.writeReg64 .rbx mainVtable
  -- 0x20 (3B): mov r14, rdi
  have h20 := step_mov_reg64_reg64 (cfg := runCfg) (pc := base + 0x20#64)
    (bs := [0x49#8, 0x89#8, 0xfe#8]) (dst := .r14) (src := .rdi) (rb := rb20)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  have hRdi20 : rb20.readReg64 .rdi = mainData := by
    simp [rb20, rb1d, rb1a, rb17, rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04, rb01, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRdi0]
  rw [hRdi20] at h20
  refine ls_bind (step_with_code (ls_noReloc hreal 0x20 3 _ (by decide) (by decide)) h20) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x20#64 + BitVec.ofNat 64 3 = base + 0x23#64 by bv_omega]
  let rb23 := rb20.writeReg64 .r14 mainData
  have hDf23 : rb23.rflags.df = false := by
    change rf14.df = false; exact hDf0
  have hRsp23 : rb23.readReg64 .rsp = rsp := by
    have hSub : rb0d.readReg64 .rsp - 0xb8#64 = rsp := by
      rw [show rb0d.readReg64 .rsp = rsp0 - 48#64 from readReg64_writeReg64_self _ _ _]
      dsimp only [rsp]; bv_omega
    simp [rb23, rb20, rb1d, rb1a, rb17, rb14, readReg64_setRFlags, readReg64_writeReg64_of_ne,
      readReg64_writeReg64_self, hSub]
  have hRbp23 : rb23.readReg64 .rbp = rbp := by
    simp [rb23, rb20, rb1d, rb1a, rb17, rb14, rb0d, rb0c, rb0a, rb08, rb06, rb04,
      readReg64_setRFlags, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hRbx23 : rb23.readReg64 .rbx = mainVtable := by
    simp [rb23, rb20, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hR12_23 : rb23.readReg64 .r12 = argc := by
    simp [rb23, rb20, rb1d, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hR13_23 : rb23.readReg64 .r13 = 0#64 := by
    simp [rb23, rb20, rb1d, rb1a, rb17, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  have hR14_23 : rb23.readReg64 .r14 = mainData := readReg64_writeReg64_self _ _ _
  have hR15_23 : rb23.readReg64 .r15 = argv := by
    simp [rb23, rb20, rb1d, rb1a, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]
  -- Bundle the 6 saved callee-saved stack slots + 3-byte pad + return address slot as opaque `savedFrame`
  let savedFrame : X86.SepProp :=
    X86.ptsToUninit (rbp - 0x2c#64) 3 ∗
    X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
    X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
    X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
    X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
    X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
    X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp) ∗
    X86.ptsToU64 rsp0 .full retAddr
  -- TLSGD-to-LE slice [0x23..0x33) via `deps.hTlsGd`
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv default ∗
      X86.stackBytes rsp cap' ∗ savedFrame ∗
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToUninit (rbp - 0x48#64) 8 ∗
      X86.ptsToUninit (rbp - 0x40#64) 8 ∗
      X86.ptsToUninit (rbp - 0x38#64) 8 ∗
      X86.ptsToUninit (rbp - 0x30#64) 4 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
      lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 cleanup0 ∗ P0)
    (by dsimp only [savedFrame, X86.retSlot]; sep_perm)
    (deps.hTlsGd.step rb23 hDf23) fun rb33 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb33.readReg64 .rax = tlsIdSlotAddr ∧ rb33.rflags.df = false ∧
          (∀ reg : Reg64,
            reg = .rsp ∨ reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ reg = .r13 ∨ reg = .r14 ∨ reg = .r15 →
            rb33.readReg64 reg = rb23.readReg64 reg)⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRax33, hDf33, hPres33⟩ => ?_
  dsimp only [lsGlobalsPre]
  -- Stage 1 [0x33..0x86): thread ID, MAIN_0, & spill mainVtable/mainData/argc/sigpipe
  have hS1 := ls_stage1_tid (runCfg := runCfg) (pl := pl) (slice := slice)
    (rb1 := rb33) (rbp := rbp) (mainData := mainData) (mainVtable := mainVtable)
    (argc := argc) (argv := argv) (tlsIdSlotAddr := tlsIdSlotAddr)
    (tid0 := tid0) (counter0 := counter0) (mainTid0 := mainTid0)
    deps.hNoExt hreal deps.hCounterNe hRax33
    (by rw [hPres33 .rbp (by simp)]; exact hRbp23)
    (by rw [hPres33 .rbx (by simp)]; exact hRbx23)
    (by rw [hPres33 .r12 (by simp)]; exact hR12_23)
    (by rw [hPres33 .r13 (by simp)]; exact hR13_23)
    (by rw [hPres33 .r14 (by simp)]; exact hR14_23)
    (by rw [hPres33 .r15 (by simp)]; exact hR15_23)
    hDf33
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ tlsInv ∗ x86V4Arch.ditInv default ∗
      X86.stackBytes rsp cap' ∗ savedFrame ∗
      X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0 ∗
      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAlt0] ∗
      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAlt0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
      X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
      X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64 ∗ P0)
    (by sep_perm) hS1 fun rb2 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb2.readReg64 .rsp = rb33.readReg64 .rsp ∧ rb2.readReg64 .rbp = rbp ∧
          rb2.readReg64 .r13 = argv ∧ rb2.rflags.df = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp2, hRbp2, hR13_2, hDf2⟩ => ?_
  -- Stage 2 [0x86..0x1f1): poll(fds, 3, 0) & sanitize_stdio
  have hS2 := ls_stage2_poll (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx) (tls := tls)
    (rb2 := rb2) (rsp := rsp) (rbp := rbp) (argc := argc) (argv := argv)
    (P0 := P0) (P1 := P1) (cap' := cap') (calleeStackNeed := calleeStackNeed)
    deps.hNoExt hreal deps.hRoPoll deps.hGotPoll deps.hGotErrno deps.hDefPoll deps.hDefErrno deps.hPoll
    (by rw [hRsp2, hPres33 .rsp (by simp)]; exact hRsp23) hRbp2 hR13_2 hDf2 hRspAlign hRspGe8 hCap'
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ tlsInv ∗ x86V4Arch.ditInv default ∗
      savedFrame ∗
      X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
      X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
      X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
      X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
      X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
      X86.ptsToU64 (pl.atomAddr lsPageSizeAtomId) .full pageSize0 ∗
      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAlt0] ∗
      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAlt0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
      X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
      X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
    (by sep_perm) hS2 fun rb3 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb3.readReg64 .rsp = rsp ∧ rb3.readReg64 .rbp = rbp ∧
          rb3.readReg64 .r12 = argc ∧ rb3.readReg64 .r13 = 0#64 ∧
          rb3.readReg64 .r15 = argv ∧ rb3.rflags.df = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp3, hRbp3, hR12_3, hR13_3, hR15_3, hDf3⟩ => ?_
  -- Stage 3 [0x1f1..0x314): sigpipe=0, signal(13, 1), sysconf(0x1e), zero 152B sigaction buf
  have hS3 := ls_stage3_sigpipe_sysconf (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx) (tls := tls)
    (rb3 := rb3) (rsp := rsp) (rbp := rbp) (mainData := mainData) (mainVtable := mainVtable)
    (argc := argc) (argv := argv) (pageSize0 := pageSize0) (pageSize := pageSize)
    (cap' := cap') (calleeStackNeed := calleeStackNeed) (P1 := P1) (P2 := P2) (P3 := P3)
    deps.hNoExt hreal deps.hRoJtbl deps.hGotSignal deps.hGotSysconf deps.hDefSignal deps.hDefSysconf
    deps.hSignal deps.hSysconf hRsp3 hRbp3 hRbpAlign hR12_3 hR13_3 hR15_3 hDf3 hRspAlign hRspGe8 hCap'
  refine step_call_bind_frame_ls
    (PFrame := X86.codeAt base slice ∗ ctx ∗ tlsRes tls ∗ tlsInv ∗ x86V4Arch.ditInv default ∗
      savedFrame ∗
      X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
      X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
      X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
      X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
      X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAlt0] ∗
      X86.ptsToU64 (pl.atomAddr lsMainAltstackAtomId) .full mainAlt0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
      X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
      X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
    (by sep_perm) hS3 fun rb4 => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb4.readReg64 .rsp = rsp ∧ rb4.readReg64 .rbp = rbp ∧
          rb4.readReg64 .rbx = mainVtable ∧ rb4.readReg64 .r12 = argc ∧
          rb4.readReg64 .r14 = mainData ∧ rb4.readReg64 .r15 = argv ∧
          rb4.rflags.df = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp4, hRbp4, hRbx4, hR12_4, hR14_4, hR15_4, hDf4⟩ => ?_
  -- Stage 4 [0x314..0x3e8): SIGSEGV & SIGBUS handlers
  have hBufNe : rbp - 0xe0#64 ≠ 0#64 := by
    rw [show rbp - 0xe0#64 = rsp by dsimp only [rbp, rsp]; bv_omega]
    intro h0; rw [h0] at hRspGe8; exact absurd hRspGe8 (by decide)
  have hS4 := ls_stage4_sigaction (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx) (tls := tls)
    (rb4 := rb4) (rsp := rsp) (rbp := rbp) (mainVtable := mainVtable) (argc := argc)
    (mainData := mainData) (argv := argv) (needAlt0 := needAlt0) (mainAlt0 := mainAlt0)
    (oldSegv := oldSegv) (oldBus := oldBus) (pageSize := pageSize)
    (P3 := P3) (P4 := P4) (P4Post := P4Post) (P5Pre := P5Pre) (P5 := P5)
    (cap' := cap') (calleeStackNeed := calleeStackNeed)
    deps.hNoExt hreal deps.hDefSigaction deps.hGotSigaction
    (deps.hSigactionSegvQuery (rbp - 0xe0#64)) deps.hMakeHandlerSegv deps.hNoMakeHandlerSegv
    (fun h0 mainAlt1 => deps.hSigactionSegvInstall h0 mainAlt1 (rbp - 0xe0#64))
    (fun mainAlt1 => deps.hSigactionBusQuery mainAlt1 (rbp - 0xe0#64))
    deps.hMakeHandlerBus deps.hNoMakeHandlerBus
    (fun h0 mainAltFin => deps.hSigactionBusInstall h0 mainAltFin (rbp - 0xe0#64))
    hRsp4 hRbp4 hRbx4 hR12_4 hR14_4 hR15_4 hDf4 hRspAlign hRspGe8 hCap' hBufNe
  refine step_call_bind_frame_ls
    (PFrame := tlsInv ∗ savedFrame ∗
      X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
      X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
      X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
      X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗
      X86.ptsToUninit (rbp - 0x29#64) 1 ∗
      X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
      X86.ptsToU64 tlsIdSlotAddr .full tidFin ∗
      X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
      X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
      X86.ptsToU64 (pl.atomAddr lsArgcAtomId) .full argc0 ∗
      X86.ptsToU64 (pl.atomAddr lsArgvAtomId) .full argv0 ∗
      X86.ptsToU32 (pl.atomAddr lsCleanupAtomId) .full cleanup0 ∗
      X86.ptsToU64 (pl.atomAddr lsExitingTidAtomId) .full 0#64)
    (by sep_perm) hS4 fun rb5 => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun mainAltFin => ?_
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb5.readReg64 .rsp = rsp ∧ rb5.readReg64 .rbp = rbp ∧
          rb5.readReg64 .rbx = mainVtable ∧ rb5.readReg64 .r12 = argc ∧
          rb5.readReg64 .r14 = mainData ∧ rb5.readReg64 .r15 = argv ∧
          rb5.rflags.df = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp5, hRbp5, hRbx5, hR12_5, hR14_5, hR15_5, hDf5⟩ => ?_
  -- Stage 5 [0x3e8..0x422): store ARGC/ARGV, call main, cleanup, lock cmpxchg EXITING_THREAD_ID
  let sh5 := lsStage5Shared pl tlsInv tlsIdSlotAddr tidFin pageSize mainAltFin
  have hErrno5 : FnSpecAt runCfg (pl.symAddr "__errno_location") ctx
      (lsErrnoLocFnSpec errnoAddr (sh5 ∗ P7 mainAltFin) (sh5 ∗ P8 mainAltFin) calleeStackNeed tls) :=
    FnSpec.weaken (s := (lsErrnoLocFnSpec errnoAddr (P7 mainAltFin) (P8 mainAltFin) calleeStackNeed tls).withFrame sh5)
      (pre' := fun _ => sh5 ∗ P7 mainAltFin)
      (post' := fun _ rets => ⌜rets = [.int .w64 errnoAddr]⌝ ∗ (sh5 ∗ P8 mainAltFin))
      (stackNeed' := calleeStackNeed) (Nat.le_refl _)
      (fun _ => by dsimp only [FnSpec.withFrame, lsErrnoLocFnSpec]; sep_perm)
      (fun _ _ => by dsimp only [FnSpec.withFrame, lsErrnoLocFnSpec]; sep_perm)
      (FnSpec.frame sh5 (deps.hErrnoLoc mainAltFin))
  have hMain5 : FnSpecAt runCfg mainFnPtr ctx
      (langStartMainFnSpec mainData exitCode32
        (lsStage5Args pl argc argv ∗ (sh5 ∗ P5 mainAltFin))
        (lsStage5Args pl argc argv ∗ (sh5 ∗ P6 mainAltFin))
        calleeStackNeed tls) :=
    FnSpec.weaken
      (s := langStartMainFnSpec mainData exitCode32
        (sh5 ∗ lsStage5Args pl argc argv ∗ P5 mainAltFin)
        (sh5 ∗ lsStage5Args pl argc argv ∗ P6 mainAltFin)
        calleeStackNeed tls)
      (stackNeed' := calleeStackNeed) (Nat.le_refl _)
      (fun args => by
        dsimp only [langStartMainFnSpec]
        split
        · sep_perm
        · exact X86.Entails.rfl)
      (fun _ rets => by
        dsimp only [langStartMainFnSpec]
        split
        · sep_perm
        · exact X86.Entails.rfl)
      (deps.hMain mainAltFin)
  have hS5 := ls_stage5_main_exit (runCfg := runCfg) (pl := pl) (slice := slice) (ctx := ctx) (tls := tls)
    (rb5 := rb5) (rsp := rsp) (rbp := rbp) (mainVtable := mainVtable) (mainFnPtr := mainFnPtr)
    (argc := argc) (argv := argv) (mainData := mainData) (qVtable := qVtable)
    (exitCode32 := exitCode32) (argc0 := argc0) (argv0 := argv0)
    (cleanup0 := cleanup0) (cleanupFin := cleanupFin) (errnoAddr := errnoAddr)
    (P5 := sh5 ∗ P5 mainAltFin) (P6 := sh5 ∗ P6 mainAltFin) (P7 := sh5 ∗ P7 mainAltFin) (P8 := sh5 ∗ P8 mainAltFin)
    (cap' := cap') (calleeStackNeed := calleeStackNeed)
    deps.hNoExt hreal deps.hDefOnceCall deps.hGotOnceCall deps.hDefErrno deps.hGotErrno
    hMain5 (fun hne => deps.hOnceCall hne mainAltFin (rbp - 0xe0#64) (rbp - 0x29#64))
    (fun h0 => ⟨(deps.hCleanupZero h0).1, X86.sepConj_mono_right _ ((deps.hCleanupZero h0).2 mainAltFin)⟩) hErrno5
    hRsp5 hRbp5 hRbx5 hR12_5 hR14_5 hR15_5 hDf5 hRspAlign hRspGe8 hCap'
  refine step_call_bind_frame_ls
    (PFrame := savedFrame ∗
      X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
      X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
      X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
      X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗
      X86.ptsToU64 (pl.atomAddr lsCounterAtomId) .full counterFin ∗
      X86.ptsToU64 (pl.atomAddr lsMainTidAtomId) .full tidFin ∗
      X86.ptsTo (pl.atomAddr lsNeedAltstackAtomId) .full [needAltFin])
    (by dsimp only [sh5, lsStage5Shared]; sep_perm) hS5 fun rb422 => ?_
  dsimp only [sh5, lsStage5Shared]
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ (⌜rb422.readReg64 .rsp = rsp ∧ rb422.readReg64 .rbp = rbp ∧
          rb422.readReg64 .rax = exitCode32.signExtend 64 ∧ rb422.rflags.df = false⌝ ∗ _)) ?_
  refine X86.reaches_pure_elim fun ⟨hRsp422, hRbp422, hRax422, hDf422⟩ => ?_
  -- Unpack `savedFrame` for epilogue [0x422..0x433]
  dsimp only [savedFrame]
  -- 0x422 (7B): add rsp, 0xb8
  have h422 := step_add_reg64_imm (cfg := runCfg) (pc := base + 0x422#64) (imm := 0xb8#64)
    (bs := [0x48#8, 0x81#8, 0xc4#8, 0xb8#8, 0x00#8, 0x00#8, 0x00#8]) (r := .rsp) (rb := rb422)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  refine ls_bind (step_with_code (ls_noReloc hreal 0x422 7 _ (by decide) (by decide)) h422) (by sep_perm) ?_
  dsimp only [List.length]; rw [show base + 0x422#64 + BitVec.ofNat 64 7 = base + 0x429#64 by bv_omega]
  let rf429 := (computeAdd .Q64 (rb422.readReg64 .rsp) 0xb8#64 false rb422.rflags.df).2
  let rb429 := (rb422.writeReg64 .rsp (rb422.readReg64 .rsp + 0xb8#64)).setRFlags rf429
  have hRsp429 : rb429.readReg64 .rsp = rsp0 - 48#64 := by
    change rb422.readReg64 .rsp + 0xb8#64 = rsp0 - 48#64; rw [hRsp422]; dsimp only [rsp]; bv_omega
  -- 0x429 (1B): pop rbx
  have h429 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x429#64)
    (bs := [0x5b#8]) (dst := .rbx) (rb := rb429) (v := rb0.readReg64 .rbx)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h429; rw [hRsp429] at h429
  refine ls_bind (step_with_code (ls_noReloc hreal 0x429 1 _ (by decide) (by decide)) h429) (by sep_perm) ?_
  rw [show base + 0x429#64 + BitVec.ofNat 64 1 = base + 0x42a#64 by bv_omega]
  let rb42a := (rb429.writeReg64 .rsp (rsp0 - 48#64 + 8#64)).writeReg64 .rbx (rb0.readReg64 .rbx)
  -- 0x42a (2B): pop r12
  have h42a := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x42a#64)
    (bs := [0x41#8, 0x5c#8]) (dst := .r12) (rb := rb42a) (v := rb0.readReg64 .r12)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h42a
  rw [show rb42a.readReg64 .rsp = rsp0 - 40#64 by simp [rb42a, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h42a
  refine ls_bind (step_with_code (ls_noReloc hreal 0x42a 2 _ (by decide) (by decide)) h42a) (by sep_perm) ?_
  rw [show base + 0x42a#64 + BitVec.ofNat 64 2 = base + 0x42c#64 by bv_omega]
  let rb42c := (rb42a.writeReg64 .rsp (rsp0 - 40#64 + 8#64)).writeReg64 .r12 (rb0.readReg64 .r12)
  -- 0x42c (2B): pop r13
  have h42c := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x42c#64)
    (bs := [0x41#8, 0x5d#8]) (dst := .r13) (rb := rb42c) (v := rb0.readReg64 .r13)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h42c
  rw [show rb42c.readReg64 .rsp = rsp0 - 32#64 by simp [rb42c, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h42c
  refine ls_bind (step_with_code (ls_noReloc hreal 0x42c 2 _ (by decide) (by decide)) h42c) (by sep_perm) ?_
  rw [show base + 0x42c#64 + BitVec.ofNat 64 2 = base + 0x42e#64 by bv_omega]
  let rb42e := (rb42c.writeReg64 .rsp (rsp0 - 32#64 + 8#64)).writeReg64 .r13 (rb0.readReg64 .r13)
  -- 0x42e (2B): pop r14
  have h42e := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x42e#64)
    (bs := [0x41#8, 0x5e#8]) (dst := .r14) (rb := rb42e) (v := rb0.readReg64 .r14)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h42e
  rw [show rb42e.readReg64 .rsp = rsp0 - 24#64 by simp [rb42e, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h42e
  refine ls_bind (step_with_code (ls_noReloc hreal 0x42e 2 _ (by decide) (by decide)) h42e) (by sep_perm) ?_
  rw [show base + 0x42e#64 + BitVec.ofNat 64 2 = base + 0x430#64 by bv_omega]
  let rb430 := (rb42e.writeReg64 .rsp (rsp0 - 24#64 + 8#64)).writeReg64 .r14 (rb0.readReg64 .r14)
  -- 0x430 (2B): pop r15
  have h430 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x430#64)
    (bs := [0x41#8, 0x5f#8]) (dst := .r15) (rb := rb430) (v := rb0.readReg64 .r15)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h430
  rw [show rb430.readReg64 .rsp = rsp0 - 16#64 by simp [rb430, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h430
  refine ls_bind (step_with_code (ls_noReloc hreal 0x430 2 _ (by decide) (by decide)) h430) (by sep_perm) ?_
  rw [show base + 0x430#64 + BitVec.ofNat 64 2 = base + 0x432#64 by bv_omega]
  let rb432 := (rb430.writeReg64 .rsp (rsp0 - 16#64 + 8#64)).writeReg64 .r15 (rb0.readReg64 .r15)
  -- 0x432 (1B): pop rbp
  have h432 := X86.step_pop_reg64 (q := .full) (cfg := runCfg) (pc := base + 0x432#64)
    (bs := [0x5d#8]) (dst := .rbp) (rb := rb432) (v := rb0.readReg64 .rbp)
    (deps.hNoExt _) (by decide) (by decide) (by decide)
  dsimp only [List.length] at h432
  rw [show rb432.readReg64 .rsp = rsp0 - 8#64 by simp [rb432, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega] at h432
  refine ls_bind (step_with_code (ls_noReloc hreal 0x432 1 _ (by decide) (by decide)) h432) (by sep_perm) ?_
  rw [show base + 0x432#64 + BitVec.ofNat 64 1 = base + 0x433#64 by bv_omega]
  let rb433 := (rb432.writeReg64 .rsp (rsp0 - 8#64 + 8#64)).writeReg64 .rbp (rb0.readReg64 .rbp)
  have hRsp433 : rb433.readReg64 .rsp = rsp0 := by
    simp [rb433, readReg64_writeReg64_of_ne, readReg64_writeReg64_self]; bv_omega
  -- Reclaim 232-byte stack frame via bupd and rejoin with stackBytes rsp cap' -> stackBytes rsp0 cap
  refine X86.Reaches.mono_pre (by sep_perm :
    _ ⊢ ((X86.ptsToUninit (rbp - 0xe0#64) 152 ∗
          X86.ptsToU64 (rbp - 0x48#64) .full mainVtable ∗
          X86.ptsToU64 (rbp - 0x40#64) .full mainData ∗
          X86.ptsToU64 (rbp - 0x38#64) .full argc ∗
          X86.ptsToU32 (rbp - 0x30#64) .full 0#32 ∗
          X86.ptsToUninit (rbp - 0x2c#64) 3 ∗
          X86.ptsToUninit (rbp - 0x29#64) 1 ∗
          X86.ptsToU64 (rsp0 - 48#64) .full (rb0.readReg64 .rbx) ∗
          X86.ptsToU64 (rsp0 - 40#64) .full (rb0.readReg64 .r12) ∗
          X86.ptsToU64 (rsp0 - 32#64) .full (rb0.readReg64 .r13) ∗
          X86.ptsToU64 (rsp0 - 24#64) .full (rb0.readReg64 .r14) ∗
          X86.ptsToU64 (rsp0 - 16#64) .full (rb0.readReg64 .r15) ∗
          X86.ptsToU64 (rsp0 - 8#64) .full (rb0.readReg64 .rbp)) ∗ _)) ?_
  refine ls_bupd_step (ls_epilogue_bupd_232 rsp0 mainVtable mainData argc
    (rb0.readReg64 .rbx) (rb0.readReg64 .r12) (rb0.readReg64 .r13)
    (rb0.readReg64 .r14) (rb0.readReg64 .r15) (rb0.readReg64 .rbp)) ?_
  have hStackJoin : (X86.ptsToUninit (rsp0 - 232#64) 232 ∗ X86.stackBytes rsp cap') ⊢
      X86.stackBytes rsp0 cap := by
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToUninit (rsp0 - 232#64) 232 ∗ X86.stackBytes rsp cap') ⊢
        (X86.stackBytes rsp cap' ∗ X86.ptsToUninit (rsp0 - 232#64) 232)) ?_
    have h := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 232) h232 hCapLe64
    simpa [rsp, cap', show BitVec.ofNat 64 232 = 232#64 from rfl] using h
  refine X86.Reaches.mono_pre
    (X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsToUninit (rsp0 - 232#64) 232 ∗ X86.stackBytes rsp cap') ∗ _))
      (X86.sepConj_mono_left _ hStackJoin)) ?_
  -- 0x433 (1B): ret
  have h433 := X86.step_ret (q := .full) (cfg := runCfg) (pc := base + 0x433#64)
    (rb := rb433) (retAddr := retAddr) (deps.hNoExt _)
  dsimp only at h433; rw [hRsp433] at h433
  refine ls_bind (step_with_code (ls_noReloc hreal 0x433 1 _ (by decide) (by decide)) h433) (by sep_perm) ?_
  let rbOut := rb433.writeReg64 .rsp (rsp0 + 8#64)
  have hPresOut : SysvPreserved sysv6Cc rb0 rbOut := by
    refine ⟨by simp [rbOut, readReg64_writeReg64_self, rsp0],
      by rw [hDf0]; change rf429.df = false; exact hDf422, ?_⟩
    intro loc hmem
    simp only [sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [x86LocEnv]; congr 1
    · simp only [x86LocEnv]; congr 1
    · simp only [x86LocEnv]; congr 1
    · simp only [x86LocEnv]; congr 1
    · simp only [x86LocEnv]; congr 1
    · simp only [x86LocEnv]; congr 1
  have hRaxOut : rbOut.readReg64 .rax = exitCode32.signExtend 64 := by
    simp [rbOut, rb433, rb432, rb430, rb42e, rb42c, rb42a, rb429, readReg64_setRFlags,
      readReg64_writeReg64_of_ne, hRax422]
  refine X86.Reaches.conseq ?_ (fun _ => X86.bupd_intro _)
    (X86.Reaches.refl runCfg retAddr
      (∃ₛ rb' : X86Regs,
        ⌜SysvPreserved sysv6Cc rb0 rb'⌝ ∗ X86.regsOwn rb' ∗ X86.retSlot rsp0 retAddr ∗
        X86.stackBytes rsp0 cap ∗
        (⌜readCallConvRets sysv6Cc rb' = [Val.int .w64 (exitCode32.signExtend 64)]⌝ ∗
          (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
           (∃ₛ mainAltFin' : BitVec 64,
             lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin' argc argv cleanupFin errnoAddr ∗
             Q mainAltFin')))))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rbOut)
  rw [Helpers.readCallConvRets_sysv6, hRaxOut]
  refine X86.pure_sepConj_intro_left hPresOut ?_
  refine X86.Entails.trans ?_
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))
  refine X86.Entails.trans (by dsimp only [lsGlobalsPost, X86.retSlot]; sep_perm :
    _ ⊢ (X86.regsOwn rbOut ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
         (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
          (lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv cleanupFin errnoAddr ∗
           P8 mainAltFin)))) ?_
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))
  exact X86.Entails.trans (X86.sepConj_mono_right _ (deps.hPostEq mainAltFin))
    (X86.sepExists_intro
      (fun m => lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin m argc argv cleanupFin errnoAddr ∗ Q m)
      mainAltFin)

/-- Placement-generic `FnSpecAt` proof for `std::rt::lang_start_internal` (`sigpipe = 0#64`),
    parameterized over abstract `MuslRustX86` callee `FnSpecAt`s and an explicit `TlsGdSliceSpec`
    hypothesis for `[0x23..0x33)`. -/
public theorem lang_start_internal_fnSpecAt
    {runCfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tls : Option (BitVec 64)} {tlsInv : X86.SepProp}
    {mainData mainVtable mainFnPtr : BitVec 64} {qVtable : Dfrac}
    {argc argv : BitVec 64} {exitCode32 : BitVec 32}
    {tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus argc0 argv0 : BitVec 64}
    {cleanup0 cleanupFin : BitVec 32} {errnoAddr : BitVec 64}
    {P0 P1 P2 P3 P4 : X86.SepProp} {P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp}
    {calleeStackNeed : Nat}
    (deps : LangStartDeps runCfg pl ctx tls tlsInv mainData mainVtable mainFnPtr qVtable
      argc argv exitCode32 tlsIdSlotAddr tid0 counter0 pageSize needAlt0 mainAlt0
      oldSegv oldBus cleanup0 cleanupFin errnoAddr P0 P1 P2 P3 P4 P4Post P5Pre P5 P6 P7 P8 Q calleeStackNeed) :
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
      (langStartInternalFnSpecTls mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 cleanup0 ∗ P0)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         (∃ₛ mainAltFin : BitVec 64,
           lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv cleanupFin errnoAddr ∗
           Q mainAltFin))
        (calleeStackNeed + 240) tls) :=
  lang_start_internal_with_args_fnSpecAt (mainTid0 := mainTid0) (pageSize0 := pageSize0)
    (argc0 := argc0) (argv0 := argv0)
    { hAddr := deps.hAddr
      hCode := deps.hCode
      hRoPoll := deps.hRoPoll
      hRoJtbl := deps.hRoJtbl
      hGotPoll := deps.hGotPoll
      hGotErrno := deps.hGotErrno
      hGotSignal := deps.hGotSignal
      hGotSysconf := deps.hGotSysconf
      hGotSigaction := deps.hGotSigaction
      hGotOnceCall := deps.hGotOnceCall
      hDefPoll := deps.hDefPoll
      hDefErrno := deps.hDefErrno
      hDefSignal := deps.hDefSignal
      hDefSysconf := deps.hDefSysconf
      hDefSigaction := deps.hDefSigaction
      hDefOnceCall := deps.hDefOnceCall
      hNoExt := deps.hNoExt
      hCounterNe := deps.hCounterNe
      hTlsGd := deps.hTlsGd
      hPoll := deps.hPoll
      hSignal := deps.hSignal
      hSysconf := deps.hSysconf
      hSigactionSegvQuery := deps.hSigactionSegvQuery
      hMakeHandlerSegv := deps.hMakeHandlerSegv
      hNoMakeHandlerSegv := deps.hNoMakeHandlerSegv
      hSigactionSegvInstall := deps.hSigactionSegvInstall
      hSigactionBusQuery := deps.hSigactionBusQuery
      hMakeHandlerBus := deps.hMakeHandlerBus
      hNoMakeHandlerBus := deps.hNoMakeHandlerBus
      hSigactionBusInstall := deps.hSigactionBusInstall
      hMain := fun mainAltFin =>
        FnSpec.weaken
          (s := (langStartMainFnSpec mainData exitCode32
            (lsStage5Shared pl tlsInv tlsIdSlotAddr (if tid0 = 0#64 then counter0 + 1#64 else tid0) pageSize mainAltFin ∗ P5 mainAltFin)
            (lsStage5Shared pl tlsInv tlsIdSlotAddr (if tid0 = 0#64 then counter0 + 1#64 else tid0) pageSize mainAltFin ∗ P6 mainAltFin)
            calleeStackNeed tls).withFrame (lsStage5Args pl argc argv))
          (stackNeed' := calleeStackNeed) (Nat.le_refl _)
          (fun args => by
            dsimp only [FnSpec.withFrame, langStartMainFnSpec]
            split
            · sep_perm
            · exact X86.pure_elim False.elim)
          (fun _ rets => by
            dsimp only [FnSpec.withFrame, langStartMainFnSpec]
            split
            · sep_perm
            · exact X86.pure_false_elim _ _)
          (FnSpec.frame (lsStage5Args pl argc argv) (deps.hMain mainAltFin))
      hOnceCall := deps.hOnceCall
      hCleanupZero := deps.hCleanupZero
      hErrnoLoc := deps.hErrnoLoc
      hPostEq := deps.hPostEq }

/-- Specialization of `lang_start_internal_fnSpecAt` to `tls = none`, matching
    `Spec.langStartInternalFnSpec` directly. -/
public theorem lang_start_internal_spec_fnSpecAt
    {runCfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tlsInv : X86.SepProp}
    {mainData mainVtable mainFnPtr : BitVec 64} {qVtable : Dfrac}
    {argc argv : BitVec 64} {exitCode32 : BitVec 32}
    {tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 pageSize : BitVec 64}
    {needAlt0 : BitVec 8} {mainAlt0 oldSegv oldBus argc0 argv0 : BitVec 64}
    {cleanup0 cleanupFin : BitVec 32} {errnoAddr : BitVec 64}
    {P0 P1 P2 P3 P4 : X86.SepProp} {P4Post P5Pre P5 P6 P7 P8 Q : BitVec 64 → X86.SepProp}
    {calleeStackNeed : Nat}
    (deps : LangStartDeps runCfg pl ctx none tlsInv mainData mainVtable mainFnPtr qVtable
      argc argv exitCode32 tlsIdSlotAddr tid0 counter0 pageSize needAlt0 mainAlt0
      oldSegv oldBus cleanup0 cleanupFin errnoAddr P0 P1 P2 P3 P4 P4Post P5Pre P5 P6 P7 P8 Q calleeStackNeed) :
    let tidFin := if tid0 = 0#64 then counter0 + 1#64 else tid0
    let counterFin := if tid0 = 0#64 then counter0 + 1#64 else counter0
    let needAlt1 := if oldSegv = 0#64 then (if needAlt0 = 0#8 then 1#8 else needAlt0) else needAlt0
    let needAltFin := if oldBus = 0#64 then (if needAlt1 = 0#8 then 1#8 else needAlt1) else needAlt1
    FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
      (langStartInternalFnSpec mainData mainVtable argc argv 0#64 (exitCode32.signExtend 64)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         lsGlobalsPre pl tlsIdSlotAddr tid0 counter0 mainTid0 pageSize0 needAlt0 mainAlt0 argc0 argv0 cleanup0 ∗ P0)
        (tlsInv ∗ X86.ptsToU64 (mainVtable + 0x28#64) qVtable mainFnPtr ∗
         (∃ₛ mainAltFin : BitVec 64,
           lsGlobalsPost pl tlsIdSlotAddr tidFin counterFin pageSize needAltFin mainAltFin argc argv cleanupFin errnoAddr ∗
           Q mainAltFin))
        (calleeStackNeed + 240)) :=
  lang_start_internal_fnSpecAt deps

end VerifiedLibraries.RustStdX86
