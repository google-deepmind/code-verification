/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V2.CliHelpers
import ProofLib.Arm64.V5
import CaseStudies.Hashbrown.Generated.PrintBoolDecomp
import CaseStudies.Hashbrown.Generated.PrintU64Decomp

/-!
# Unified `Stdout` Literal, `print_bool`, & `print_u64` Contracts (`CaseStudies.Hashbrown.Proofs.CliPrint`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of CLI `Stdout` output
across both cold-start (`sc = true`, borrowing the 1024-byte `LineWriter` allocation from
`HashbrownTableAlloc.Pool`) and steady-state (`sc = false`, reusing `StdoutInstanceReady pl m []`):
1. `stdio_print_lit_cli_ok` (plus specializations for `"true\n"`, `"false\n"`, `"none\n"`).
2. `print_bool_sym_ok` (`printBoolAtom`, `@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli10print_bool"]`).
3. `print_u64_sym_ok` (`printU64Atom`, `@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64"]`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.V2

open CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.PrintBoolDecomp
open CaseStudies.Hashbrown.Generated.PrintU64Decomp

/-! ## 1. Unified Static-Literal `stdio::_print` (`"true\n"`, `"false\n"`, `"none\n"`) -/

private theorem stdoutGlobal_rwInit_bounds {pl : LinkPlacement} {P R : SepProp}
    (hperm : P ⊢ RWDataAtomInit stdoutGlobalAtom pl ∗ R) :
    P ⊢ ⌜(stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48⌝ := by
  refine Entails.trans hperm (Entails.trans (sepConj_elim_left _ _) ?_)
  exact Entails.trans (stdoutGlobal_rwInit_split pl) (sepConj_elim_left _ _)

/-- Unified `stdio::_print` contract for a relocation-free `.rodata` newline-terminated literal
    `atom` (`bs.length = 5` or `6`), transitioning `(StdoutCliOwn ... sc, ta.Pool ... sc)` to
    `(StdoutCliOwn ... false, ta.Pool ... false)` for both `sc = true` and `sc = false`. -/
@[expose] def stdioPrintLitCliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (atom : ObjDataAtom) (bs : List (BitVec 8))
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr atom.id ∧
      rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ bs) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames stdioPrintLitCliSpec

attribute [local simp] stdioPrintLitCliSpec_frameX16 stdioPrintLitCliSpec_frameX30

theorem stdio_print_lit_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (atom : ObjDataAtom) (bs : List (BitVec 8))
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes)
    (hnorel : atom.relocs = [] := by rfl)
    (hasize : atom.bytes.length = atom.size := by decide)
    (hbs : atom.bytes = bs := by decide)
    (hlen_cases : bs.length = 5 ∨ bs.length = 6 := by decide)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1) := by decide) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintLitCliSpec pl m ta rs atom bs tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdioPrintLitCliSpec, StdoutCliEnv, StdoutCliOwn]
  apply Reaches.assert_pure
    (φ := rb.x0 = pl.atomAddr atom.id ∧
      rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
      StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hstd_ne, htid_ne, htls_al⟩
  refine reaches_with_roDataAtom atom pl hro hnorel hasize fun hstr_bnd0 => ?_
  have hstr_bnd : (pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64 := by rw [← hbs]; exact hstr_bnd0
  rw [hbs]
  cases sc
  · -- Steady state (`sc = false`): `StdoutInstanceReady pl m []`
    simp only [Bool.false_eq_true, ↓reduceIte, StdoutInstanceReady]
    refine reaches_unpack_stdoutPayloadReady m [] (by sep_frame; exact Entails.rfl) ?_
    intro bufPtr _hstd_ne0 hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
    let fmtPre : SepProp :=
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs ∗
      stdoutStream outBytes
    let fmtPost : SepProp :=
      stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs ∗
      stdoutStream (outBytes ++ bs)
    have hready := rs.stdio_print_ready_ok hrs
      (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) tp tid
      dqCap .full dqTp dqTid dqLse lseFlag 256 fmtPre fmtPost hlse
      (fun adapterPtr lockPtr _ had_al hlk_al => by
        have hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
          ⟨had_al, hlk_al, hstd_al, by omega,
            by simpa [RustStd.Pure.STDOUT_BUF_CAP] using hbuf_bnd64, by decide⟩
        have hfw := core_fmt_write_literal_stdout_ok adapterPtr lockPtr bufPtr
          (pl.atomAddr atom.id) .discarded bs outBytes hlen_cases hlast hstr_bnd hab hfwd
        refine AbiCallOk.conseq (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hfw
        · dsimp only [coreFmtWriteTargetSpec, fmtPre]; sep_cancel
        · dsimp only [coreFmtWriteTargetSpec, fmtPost]; sep_cancel)
    let frameRest : SepProp :=
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr RustStd.Pure.STDOUT_BUF_CAP ∗
      ptsTo (stdoutGlobalAddr pl + 60#64) .full (List.replicate 4 0#8) ∗
      ta.Pool netBudget liveUsed liveTables false
    have hneed : 224 + 256 ≤ stdioPrintCliStackNeed rs := by
      dsimp only [stdioPrintCliStackNeed]
      have h576 : 576 ≤ Nat.max (176 + rs.allocStackNeed) 576 := Nat.le_max_right _ _
      omega
    have hrun := ReachesAt.frame frameRest (hready rb (stdioPrintCliStackNeed rs) hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · dsimp only [stdioPrintReadySpec, fmtPre, frameRest]
      have hinvs : StdioPrintReadyInvs pl tp tid := ⟨htid_ne, htls_al, hstd_al, hstd_bnd48⟩
      have hp : ⌜rb.x0 = pl.atomAddr atom.id ∧
          rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
          StdioPrintReadyInvs pl tp tid⌝ = (emp : SepProp) := by
        simp only [hx0, hx1, hinvs, and_self, pure_true]
      rw [hp]; sep_cancel
    · intro pc'
      apply sepConj_mono_right
      rw [sepExists_sepConj_left]
      apply sepExists_mono; intro rb'
      dsimp only [stdioPrintReadySpec, fmtPost, frameRest, StdoutInstanceReady]
      simp only [sepConj_assoc]
      apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
      refine pack_stdoutPayloadReady m bufPtr []
        hstd_ne hstd_al hstd_bnd48 hbuf_ne0 hbuf_al16 hbuf_va hbuf_bnd64 hbuf_inv
        (by sep_frame; exact Entails.rfl) ?_
      sep_frame
  · -- Cold start (`sc = true`): `RWDataAtomInit stdoutGlobalAtom pl`, borrow `m.Heap` from `ta.Pool`
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Reaches.assert_pure
      (φ := (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
      (stdoutGlobal_rwInit_bounds (by sep_frame; exact Entails.rfl))
    rintro ⟨hstd_al, hstd_bnd48⟩
    apply Reaches.bupd_left
      (Q := ctx ∗ (∃ₛ pa sa,
        ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
        m.Heap pa sa ∗ ta.StdoutBorrow netBudget liveUsed liveTables pa sa) ∗
        (ptsTo (pl.atomAddr atom.id) .discarded bs ∗ regsOwn rb ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outBytes))
    · refine Entails.trans ?_
        (Entails.trans (sepConj_mono_right ctx (bupd_frame_r _ _)) (bupd_frame_l ctx _))
      refine Entails.trans ?_
        (sepConj_mono_right ctx (sepConj_mono_left _
          (ta.borrow_stdout_heap netBudget liveUsed liveTables)))
      sep_cancel
    · conv =>
        arg 3
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa => ?_
      refine Reaches.exists_left fun sa => ?_
      apply Reaches.assert_pure
        (φ := Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa)
        (by sep_frame)
      rintro ⟨hpa, hsa⟩
      let fmtPre : SepProp :=
        ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream outBytes
      let fmtPost : SepProp :=
        ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream (outBytes ++ bs)
      have hfirst := rs.stdio_print_first_ok hrs
        (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) tp tid
        dqCap dqTp dqTid dqLse lseFlag pa sa 256 [] fmtPre fmtPost hlse
        (fun adapterPtr lockPtr bufPtr _ had_al hlk_al _ _ hbuf_bnd => by
          have hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr :=
            ⟨had_al, hlk_al, hstd_al, by omega,
              by simpa [RustStd.Pure.STDOUT_BUF_CAP] using hbuf_bnd, by decide⟩
          have hfw := core_fmt_write_literal_stdout_ok adapterPtr lockPtr bufPtr
            (pl.atomAddr atom.id) .discarded bs outBytes hlen_cases hlast hstr_bnd hab hfwd
          refine AbiCallOk.conseq
            (spec := coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl)
              (pl.atomAddr atom.id) (BitVec.ofNat 64 (2 * bs.length + 1)) 256
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream outBytes)
              (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
                stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
                ptsTo (pl.atomAddr atom.id) .discarded bs ∗ stdoutStream (outBytes ++ bs))
              0#32)
            (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_) hfw
          · dsimp only [coreFmtWriteTargetSpec, fmtPre]; sep_cancel
          · dsimp only [coreFmtWriteTargetSpec, fmtPost]
            apply sepConj_mono_right
            exact pure_sepConj_intro_left (RustStd.Pure.LineWriterBufInv_init _) (by sep_cancel))
      have hneed : 96 + Nat.max (176 + rs.allocStackNeed) (128 + 256) ≤ stdioPrintCliStackNeed rs := by
        dsimp only [stdioPrintCliStackNeed]
        exact Nat.add_le_add_left (Nat.max_le.mpr
          ⟨Nat.le_max_left _ _, Nat.le_trans (by decide) (Nat.le_max_right _ _)⟩) 96
      have hrun0 := ReachesAt.frame (ta.StdoutBorrow netBudget liveUsed liveTables pa sa)
        (hfirst rb (stdioPrintCliStackNeed rs) hsp hneed)
      apply Reaches.bupd_post
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun0)
      · dsimp only [stdioPrintFirstSpec, fmtPre]
        have hinvs : StdioPrintFirstInvs pl tp tid pa sa :=
          ⟨hstd_ne, htid_ne, htls_al, hpa, hsa⟩
        have hp : ⌜rb.x0 = pl.atomAddr atom.id ∧
            rb.x1 = BitVec.ofNat 64 (2 * bs.length + 1) ∧
            StdioPrintFirstInvs pl tp tid pa sa⌝ = (emp : SepProp) := by
          simp only [hx0, hx1, hinvs, and_self, pure_true]
        rw [hp]; sep_cancel
      · intro pc'
        refine Entails.trans ?_ (bupd_frame_l ⌜pc' = rb.x30⌝ _)
        apply sepConj_mono_right
        rw [sepExists_sepConj_left]
        refine Entails.trans ?_ (bupd_sepExists _)
        apply sepExists_mono; intro rb'
        dsimp only [stdioPrintFirstSpec, fmtPost, RustStd.Pure.STDOUT_BUF_CAP]
        let kept : SepProp :=
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutInstanceReady pl m [] ∗
          stdoutStream (outBytes ++ bs)
        refine Entails.trans
          (Q := kept ∗
            (m.Heap (pa - Mallocng.Pure.mallocPhysCost 1024)
              (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
              ta.StdoutBorrow netBudget liveUsed liveTables pa sa))
          (by dsimp only [kept]; sep_frame) ?_
        refine Entails.trans
          (sepConj_mono_right kept (ta.return_stdout_heap netBudget liveUsed liveTables pa sa)) ?_
        refine Entails.trans (bupd_frame_l kept _) ?_
        apply bupd_mono
        dsimp only [kept]; sep_cancel

/-- Specialization of `stdio_print_lit_cli_ok` to `"none\n"` (`noneLitAtom`, `args = 11#64`),
    used directly by `hashbrown_cli::main`'s `Get` → `None` arm. -/
theorem stdio_print_none_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hro : ctx ⊢ RODataAtomLoaded noneLitAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintLitCliSpec pl m ta rs noneLitAtom (bytesOfString "none\n") tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) :=
  stdio_print_lit_cli_ok m ta rs noneLitAtom (bytesOfString "none\n") tp tid
    dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes hro hrs hlse hfwd

/-! ## 2. `hashbrown_cli::print_bool` (`printBoolAtom`, `@[fn_spec]`) -/

/-- Unified AAPCS64 contract for `hashbrown_cli::print_bool(b: bool)`, appending
    `Pure.formatBoolOut b` (`"true\n"` or `"false\n"`) across `sc = true` and `sc = false`. -/
@[expose] def printBoolCliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = (if b then 1#64 else 0#64) ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ formatBoolOut b) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames printBoolCliSpec

attribute [local simp] printBoolCliSpec_frameX16 printBoolCliSpec_frameX30

section PrintBoolV5

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

theorem print_bool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded printBoolAtom pl)
    (htrue : ctx ⊢ RODataAtomLoaded trueLitAtom pl)
    (hfalse : ctx ⊢ RODataAtomLoaded falseLitAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes)
    (hven_t : pl.veneerAt printBoolAtom.id 0x10 = none)
    (hven_f : pl.veneerAt printBoolAtom.id 0x20 = none) :
    AbiCallOk onExit (pl.atomAddr printBoolAtom.id) ctx
      (printBoolCliSpec pl m ta rs b tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded printBoolAtom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        have hall : printBoolAtom.relocs.all (fun r =>
            (r.kind != .call26 && r.kind != .jump26) ||
              r.offset ∈ ([0x10, 0x20] : List Nat)) = true := by decide
        have hmem := List.all_eq_true.mp hall r hr
        have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
          rcases hkind with h | h <;> rw [h] <;> rfl
        rw [hnot, Bool.false_or, decide_eq_true_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;> rw [h]
        · exact hven_t
        · exact hven_f
  let litAtom : ObjDataAtom := if b then trueLitAtom else falseLitAtom
  let litBs : List (BitVec 8) := formatBoolOut b
  have hCallee :
      AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
        (stdioPrintLitCliSpec pl m ta rs litAtom litBs tp tid
          dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
    cases b
    · exact stdio_print_lit_cli_ok m ta rs falseLitAtom (bytesOfString "false\n")
        tp tid dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes
        hfalse hrs hlse hfwd
    · exact stdio_print_lit_cli_ok m ta rs trueLitAtom (bytesOfString "true\n")
        tp tid dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes
        htrue hrs hlse hfwd
  let callees : List (Arm64ExtCallee onExit ctx cliPrintBool_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 1 1 2 0 (pl.symAddr stdioPrintSym)
        (fun xs =>
          ⌜xs.getD 0 0#64 = pl.atomAddr litAtom.id ∧
            xs.getD 1 0#64 = BitVec.ofNat 64 (2 * litBs.length + 1) ∧
            StdoutCliInvs pl tp tid⌝ ∗
          StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
          StdoutCliOwn pl m sc outBytes ∗
          ta.Pool netBudget liveUsed liveTables sc)
        (fun _ _ =>
          StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
          StdoutCliOwn pl m false (outBytes ++ litBs) ∗
          ta.Pool netBudget liveUsed liveTables false)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hCallee ]
  let extraSymAddr (s : SymId) : BitVec 64 :=
    match cliPrintBool_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64
  have hNodup : (callees.map (·.sym)).Nodup := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hSelfNotIn : (100 : SymId) ∉ callees.map (·.sym) := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hEntryCc : cliPrintBool_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 100) (entryCcId := 0) (entryAddr := pl.atomAddr printBoolAtom.id)
    (entryStack := cliPrintBool_hints.frameSize + stdioPrintCliStackNeed rs)
    (cc := aapcs64CallConv 1 0 0 0 false)
    (fn := cliPrintBool_l2)
    (abPred := FrameChunksAbLayout cliPrintBool_hints.frameSize cliPrintBool_hints.chunks)
    (callees := callees) (extraSymAddr := extraSymAddr)
    hEntryCc hNodup hSelfNotIn
    (fun envCtx hSym _ _ hEnvCalls =>
      cliPrintBool_lowerSoundWith onExit pl ctx envCtx (stdioPrintCliStackNeed rs)
        (fun d => Arm64ExtCallee.stackOf 100 (cliPrintBool_hints.frameSize + stdioPrintCliStackNeed rs) callees d.sym)
        hcode hvenLoaded
        (by
          intro d hd
          simp only [cliPrintBool_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          dsimp only [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            stdioPrintLitCliSpec]
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliPrintBool_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero,
              stdioPrintSym]⟩))
        (by
          intro d hd
          rw [hSym]
          simp only [cliPrintBool_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              extraSymAddr, cliPrintBool_hints]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 1) (nRets := 0)
    (tp := 0#64) (abiSpec := printBoolCliSpec pl m ta rs b tp tid
      dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by
      have hst : Arm64ExtCallee.stackOf 100 (cliPrintBool_hints.frameSize + stdioPrintCliStackNeed rs) callees 100 =
          cliPrintBool_hints.frameSize + stdioPrintCliStackNeed rs := by
        simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk]
      rw [hst]; dsimp only [cliPrintBool_hints, printBoolCliSpec]; omega)
    (fun xs =>
      ⌜xs.getD 0 0#64 = (if b then 1#64 else 0#64) ∧ StdoutCliInvs pl tp tid⌝ ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outBytes ∗
      ta.Pool netBudget liveUsed liveTables sc)
    (fun _ _ =>
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outBytes ++ formatBoolOut b) ∗
      ta.Pool netBudget liveUsed liveTables false)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [x0] =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hinvs⟩ => ?_
        rw [hx0]
        prog_inline; intro ab _
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          prog_steps_block
          prog_ext_call! => _
          · refine ⟨?_, ?_, hinvs⟩
            · change pl.resolveTarget (.atom falseLitAtom.id 0) 0 = pl.atomAddr falseLitAtom.id
              exact LinkPlacement.resolveTarget_atom_zero pl _
            · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some]
              dsimp only [litBs, formatBoolOut]; decide
          · dsimp only [matchGprList, litBs]; sep_perm
        · simp only [↓reduceIte]
          prog_steps_block
          prog_steps_block
          prog_ext_call! => _
          · refine ⟨?_, ?_, hinvs⟩
            · change pl.resolveTarget (.atom trueLitAtom.id 0) 0 = pl.atomAddr trueLitAtom.id
              exact LinkPlacement.resolveTarget_atom_zero pl _
            · simp only [List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.getD_some]
              dsimp only [litBs, formatBoolOut]; decide
          · dsimp only [matchGprList, litBs]; sep_perm)
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printBoolAtom.id) callees extraSymAddr).symAddr 100 =
        pl.atomAddr printBoolAtom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
      Arm64ExtCallee.ofAbiCallOk]
  rwa [hEntryAddr] at hRes

end PrintBoolV5

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli10print_bool"]
theorem print_bool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (b : Bool) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hfwd : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr printBoolSym) ctx
      (printBoolCliSpec pl m ta rs b tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  rw [hpl.sym_print_bool]
  have hcode : ctx ⊢ CodeAtomLoaded printBoolAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have htrue : ctx ⊢ RODataAtomLoaded trueLitAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hfalse : ctx ⊢ RODataAtomLoaded falseLitAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  exact print_bool_atom_ok m ta rs b tp tid dqCap dqTp dqTid dqLse lseFlag
    netBudget liveUsed liveTables sc outBytes hcode htrue hfalse hrs hlse hfwd
    hpl.ven_print_bool_t hpl.ven_print_bool_f

/-! ## 3. `hashbrown_cli::print_u64` (`printU64Atom`, `@[fn_spec]`) -/

/-- Unified `stdio::_print` contract for `u64FmtTemplateAtom` (`"{}\n"`) across `sc = true` and
    `sc = false`, appending `formatDecimalNat v.toNat ++ bytesOfString "\n"` to `stdoutStream`. -/
@[expose] def stdioPrintU64CliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (argsPtr valPtr v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
      rb.x1 = argsPtr ∧
      argsPtr.toNat % 8 = 0 ∧
      valPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid⌝ ∗
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsToU64 valPtr .full v ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsToU64 valPtr .full v ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
    ta.Pool netBudget liveUsed liveTables false

private #derive_abi_frames stdioPrintU64CliSpec

attribute [local simp] stdioPrintU64CliSpec_frameX16 stdioPrintU64CliSpec_frameX30

private theorem stdio_print_u64_cli_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (argsPtr valPtr v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
      (stdioPrintU64CliSpec pl m ta rs argsPtr valPtr v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdioPrintU64CliSpec, StdoutCliEnv, StdoutCliOwn]
  apply Reaches.assert_pure
    (φ := rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
      rb.x1 = argsPtr ∧
      argsPtr.toNat % 8 = 0 ∧
      valPtr.toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid)
    (by sep_frame)
  rintro ⟨hx0, hx1, hargs_al, hval_al, hstd_ne, htid_ne, htls_al⟩
  refine reaches_with_roDataAtom u64FmtTemplateAtom pl hstr (by rfl) (by decide) fun hstr_bnd0 => ?_
  have hstr_bnd : (pl.atomAddr u64FmtTemplateAtom.id).toNat + 4 ≤ 2 ^ 64 := hstr_bnd0
  have hstr_bs : u64FmtTemplateAtom.bytes = [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] := by decide
  rw [hstr_bs]
  cases sc
  · -- Steady state (`sc = false`)
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hready := rs.stdio_print_u64_ready_ok_in_ctx hrs
      (pl.atomAddr u64FmtTemplateAtom.id) .discarded argsPtr valPtr (pl.symAddr displayU64Sym)
      .full .full v tp tid dqCap dqTp dqTid dqLse lseFlag outBytes rfl hlse
    have hneed : 672 ≤ stdioPrintCliStackNeed rs := by
      dsimp only [stdioPrintCliStackNeed]
      have h576 : 576 ≤ Nat.max (176 + rs.allocStackNeed) 576 := Nat.le_max_right _ _
      omega
    have hrun := ReachesAt.frame (ta.Pool netBudget liveUsed liveTables false)
      (hready rb (stdioPrintCliStackNeed rs) hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun)
    · dsimp only [stdioPrintU64ReadySpec]
      have hinvs : StdioPrintU64ReadyInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
          argsPtr valPtr tp tid :=
        ⟨hstr_bnd, hargs_al, hval_al, htid_ne, htls_al⟩
      have hp : ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
          rb.x1 = argsPtr ∧
          StdioPrintU64ReadyInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
            argsPtr valPtr tp tid⌝ = (emp : SepProp) := by
        simp only [hx0, hx1, hinvs, and_self, pure_true]
      rw [hp]; sep_cancel
    · intro pc'
      apply sepConj_mono_right
      rw [sepExists_sepConj_left]
      apply sepExists_mono; intro rb'
      dsimp only [stdioPrintU64ReadySpec]
      have hnl : ([0x0a#8] : List (BitVec 8)) = bytesOfString "\n" := rfl
      rw [hnl]
      sep_frame
  · -- Cold start (`sc = true`)
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Reaches.bupd_left
      (Q := ctx ∗ (∃ₛ pa sa,
        ⌜Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa⌝ ∗
        m.Heap pa sa ∗ ta.StdoutBorrow netBudget liveUsed liveTables pa sa) ∗
        (ptsTo (pl.atomAddr u64FmtTemplateAtom.id) .discarded [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
          regsOwn rb ∗ StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
          ptsToU64 valPtr .full v ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdoutGlobalAtom pl ∗ stdoutStream outBytes))
    · refine Entails.trans ?_
        (Entails.trans (sepConj_mono_right ctx (bupd_frame_r _ _)) (bupd_frame_l ctx _))
      refine Entails.trans ?_
        (sepConj_mono_right ctx (sepConj_mono_left _
          (ta.borrow_stdout_heap netBudget liveUsed liveTables)))
      sep_cancel
    · conv =>
        arg 3
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun pa => ?_
      refine Reaches.exists_left fun sa => ?_
      apply Reaches.assert_pure
        (φ := Mallocng.Pure.mallocPhysCost 1024 ≤ pa ∧ Mallocng.Pure.mallocSlotsCost 1024 ≤ sa)
        (by sep_frame)
      rintro ⟨hpa, hsa⟩
      have hfirst := rs.stdio_print_u64_first_ok_in_ctx hrs
        (pl.atomAddr u64FmtTemplateAtom.id) .discarded argsPtr valPtr (pl.symAddr displayU64Sym)
        .full .full v tp tid dqCap dqTp dqTid dqLse lseFlag pa sa outBytes rfl hlse
      have hrun0 := ReachesAt.frame (ta.StdoutBorrow netBudget liveUsed liveTables pa sa)
        (hfirst rb (stdioPrintCliStackNeed rs) hsp (Nat.le_refl _))
      apply Reaches.bupd_post
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hrun0)
      · dsimp only [stdioPrintU64FirstSpec]
        have hinvs : StdioPrintU64FirstInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
            argsPtr valPtr tp tid pa sa :=
          ⟨hstd_ne, hstr_bnd, hargs_al, hval_al, htid_ne, htls_al, hpa, hsa⟩
        have hp : ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
            rb.x1 = argsPtr ∧
            StdioPrintU64FirstInvs pl (pl.atomAddr u64FmtTemplateAtom.id)
              argsPtr valPtr tp tid pa sa⌝ = (emp : SepProp) := by
          simp only [hx0, hx1, hinvs, and_self, pure_true]
        rw [hp]; sep_cancel
      · intro pc'
        refine Entails.trans ?_ (bupd_frame_l ⌜pc' = rb.x30⌝ _)
        apply sepConj_mono_right
        rw [sepExists_sepConj_left]
        refine Entails.trans ?_ (bupd_sepExists _)
        apply sepExists_mono; intro rb'
        dsimp only [stdioPrintU64FirstSpec, RustStd.Pure.STDOUT_BUF_CAP]
        have hnl : ([0x0a#8] : List (BitVec 8)) = bytesOfString "\n" := rfl
        rw [hnl]
        let kept : SepProp :=
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp (stdioPrintCliStackNeed rs) ∗
          ptsTo argsPtr .full (leBytes64 valPtr ++ leBytes64 (pl.symAddr displayU64Sym)) ∗
          ptsToU64 valPtr .full v ∗
          ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
          tpidrOwn dqTp tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          StdoutInstanceReady pl m [] ∗
          stdoutStream (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n"))
        refine Entails.trans
          (Q := kept ∗
            (m.Heap (pa - Mallocng.Pure.mallocPhysCost 1024)
              (sa - Mallocng.Pure.mallocSlotsCost 1024) ∗
              ta.StdoutBorrow netBudget liveUsed liveTables pa sa))
          (by dsimp only [kept]; sep_frame) ?_
        refine Entails.trans
          (sepConj_mono_right kept (ta.return_stdout_heap netBudget liveUsed liveTables pa sa)) ?_
        refine Entails.trans (bupd_frame_l kept _) ?_
        apply bupd_mono
        dsimp only [kept]; sep_cancel

/-- Unified AAPCS64 contract for `hashbrown_cli::print_u64(v: u64)`, appending
    `formatDecimalNat v.toNat ++ bytesOfString "\n"` across `sc = true` and `sc = false`. -/
@[expose] def printU64CliSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 48 + stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = v ∧
      StdoutCliInvs pl tp tid⌝ ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun _ _ =>
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
    ta.Pool netBudget liveUsed liveTables false

#derive_abi_frames printU64CliSpec

attribute [local simp] printU64CliSpec_frameX16 printU64CliSpec_frameX30

section PrintU64V5

open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5

private def stdioPrintU64AnyPtrSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool)
    (outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := stdioPrintCliStackNeed rs
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
      rb.x1.toNat % 8 = 0 ∧
      (rb.x1 - 8#64).toNat % 8 = 0 ∧
      StdoutCliInvs pl tp tid⌝ ∗
    ptsTo rb.x1 .full (leBytes64 (rb.x1 - 8#64)) ∗
    ptsTo (rb.x1 + 8#64) .full (leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsTo (rb.x1 - 8#64) .full (leBytes64 v) ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m sc outBytes ∗
    ta.Pool netBudget liveUsed liveTables sc
  post := fun rb _ =>
    ptsTo rb.x1 .full (leBytes64 (rb.x1 - 8#64)) ∗
    ptsTo (rb.x1 + 8#64) .full (leBytes64 (pl.symAddr displayU64Sym)) ∗
    ptsTo (rb.x1 - 8#64) .full (leBytes64 v) ∗
    StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
    StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
    ta.Pool netBudget liveUsed liveTables false

private theorem print_u64_ab0_align8 {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout cliPrintU64_hints.frameSize cliPrintU64_hints.chunks ab) :
    (ab 0).toNat % 8 = 0 := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  dsimp only [frameChunksAb, cliPrintU64_hints]
  change (sp0 + BitVec.ofInt 64 (-48)).toNat % 8 = 0
  have hsub : sp0 + BitVec.ofInt 64 (-48) = sp0 - 48#64 := by bv_omega
  rw [hsub, BitVec.toNat_sub]
  have := sp0.isLt
  change (2 ^ 64 - 48 + sp0.toNat) % 2 ^ 64 % 8 = 0
  omega

theorem print_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded printU64Atom pl)
    (hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag)
    (hven : pl.veneerAt printU64Atom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr printU64Atom.id) ctx
      (printU64CliSpec pl m ta rs v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  have hvenLoaded : ctx ⊢ AtomVeneersLoaded printU64Atom pl :=
    Entails.trans (affine_elim ctx) <|
      atomVeneersLoaded_of_relocs fun r hr hkind => by
        have hall : printU64Atom.relocs.all (fun r =>
            (r.kind != .call26 && r.kind != .jump26) || r.offset == 0x2c) = true := by decide
        have hmem := List.all_eq_true.mp hall r hr
        have hnot : (r.kind != .call26 && r.kind != .jump26) = false := by
          rcases hkind with h | h <;> rw [h] <;> rfl
        rw [hnot, Bool.false_or, beq_iff_eq] at hmem
        rw [hmem]; exact hven
  have hCalleeAny :
      AbiCallOk onExit (pl.symAddr stdioPrintSym) ctx
        (stdioPrintU64AnyPtrSpec pl m ta rs v tp tid
          dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) :=
    AbiCallOk.def_iff.mpr fun rb cap hsp hcap => by
      have h1 := AbiCallOk.def_iff.mp
        (stdio_print_u64_cli_ok m ta rs rb.x1 (rb.x1 - 8#64) v tp tid
          dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes hstr hrs hlse)
        rb cap hsp hcap
      have hmerge :
          (ptsTo rb.x1 .full (leBytes64 (rb.x1 - 8#64)) ∗
            ptsTo (rb.x1 + 8#64) .full (leBytes64 (pl.symAddr displayU64Sym))) =
          ptsTo rb.x1 .full
            (leBytes64 (rb.x1 - 8#64) ++ leBytes64 (pl.symAddr displayU64Sym)) := by
        rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ h1)
      · dsimp only [stdioPrintU64AnyPtrSpec, stdioPrintU64CliSpec, ptsToU64]
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine pure_sepConj_elim_left fun ⟨hx0, h1al, h2al, hinvs⟩ => ?_
        refine pure_sepConj_intro_left ⟨hx0, rfl, h1al, h2al, hinvs⟩ ?_
        rw [← hmerge]; sep_perm
      · intro pc'
        apply sepConj_mono_right
        apply sepExists_mono; intro rb'
        dsimp only [stdioPrintU64AnyPtrSpec, stdioPrintU64CliSpec, ptsToU64]
        rw [← hmerge]; sep_perm
  let callees : List (Arm64ExtCallee onExit ctx cliPrintU64_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 2 1 2 0 (pl.symAddr stdioPrintSym)
        (fun xs => match xs with
          | [x0, x1] =>
              ⌜x0 = pl.atomAddr u64FmtTemplateAtom.id ∧
                x1.toNat % 8 = 0 ∧
                (x1 - 8#64).toNat % 8 = 0 ∧
                StdoutCliInvs pl tp tid⌝ ∗
              ptsTo x1 .full (leBytes64 (x1 - 8#64)) ∗
              ptsTo (x1 + 8#64) .full (leBytes64 (pl.symAddr displayU64Sym)) ∗
              ptsTo (x1 - 8#64) .full (leBytes64 v) ∗
              StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
              StdoutCliOwn pl m sc outBytes ∗
              ta.Pool netBudget liveUsed liveTables sc
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [_, x1] =>
              ptsTo x1 .full (leBytes64 (x1 - 8#64)) ∗
              ptsTo (x1 + 8#64) .full (leBytes64 (pl.symAddr displayU64Sym)) ∗
              ptsTo (x1 - 8#64) .full (leBytes64 v) ∗
              StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
              StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
              ta.Pool netBudget liveUsed liveTables false
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl)
        hCalleeAny ]
  let extraSymAddr (s : SymId) : BitVec 64 :=
    match cliPrintU64_hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64
  have hNodup : (callees.map (·.sym)).Nodup := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hSelfNotIn : (100 : SymId) ∉ callees.map (·.sym) := by
    dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide
  have hEntryCc : cliPrintU64_ccTable.lookup 0 = some (aapcs64CallConv 1 0 0 0 false) := by decide
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 100) (entryCcId := 0) (entryAddr := pl.atomAddr printU64Atom.id)
    (entryStack := cliPrintU64_hints.frameSize + stdioPrintCliStackNeed rs)
    (cc := aapcs64CallConv 1 0 0 0 false)
    (fn := cliPrintU64_l2)
    (abPred := FrameChunksAbLayout cliPrintU64_hints.frameSize cliPrintU64_hints.chunks)
    (callees := callees) (extraSymAddr := extraSymAddr)
    hEntryCc hNodup hSelfNotIn
    (fun envCtx hSym _ _ hEnvCalls =>
      cliPrintU64_lowerSoundWith onExit pl ctx envCtx (stdioPrintCliStackNeed rs)
        (fun d => Arm64ExtCallee.stackOf 100 (cliPrintU64_hints.frameSize + stdioPrintCliStackNeed rs) callees d.sym)
        hcode hvenLoaded
        (by
          intro d hd
          simp only [cliPrintU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          dsimp only [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
            stdioPrintU64AnyPtrSpec]
          exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliPrintU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          subst hd
          exact ⟨rfl, rfl, by
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero,
              stdioPrintSym]⟩))
        (by
          intro d hd
          rw [hSym]
          simp only [cliPrintU64_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;>
            simp [callees, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              extraSymAddr, cliPrintU64_hints]))
  have hRes := abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 1) (nRets := 0)
    (tp := 0#64) (abiSpec := printU64CliSpec pl m ta rs v tp tid
      dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; exact hEntryCc)
    (by
      have hst : Arm64ExtCallee.stackOf 100 (cliPrintU64_hints.frameSize + stdioPrintCliStackNeed rs) callees 100 =
          cliPrintU64_hints.frameSize + stdioPrintCliStackNeed rs := by
        simp [callees, Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk]
      rw [hst]; dsimp only [cliPrintU64_hints, printU64CliSpec]; omega)
    (fun xs =>
      ⌜xs.getD 0 0#64 = v ∧ StdoutCliInvs pl tp tid⌝ ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m sc outBytes ∗
      ta.Pool netBudget liveUsed liveTables sc)
    (fun _ _ =>
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m false (outBytes ++ (formatDecimalNat v.toNat ++ bytesOfString "\n")) ∗
      ta.Pool netBudget liveUsed liveTables false)
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [x0] =>
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        refine Entails.trans (sepConj_elim_right ctx _) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hinvs⟩ => ?_
        rw [hx0]
        prog_inline; intro ab hAb
        have hab0_al : (ab 0).toNat % 8 = 0 := print_u64_ab0_align8 hAb
        have hval_al : (ab 0 + 8#64).toNat % 8 = 0 := by
          rw [BitVec.toNat_add]
          change ((ab 0).toNat + 8) % 2 ^ 64 % 8 = 0
          omega
        have hargs_al : (ab 0 + 16#64).toNat % 8 = 0 := by
          rw [BitVec.toNat_add]
          change ((ab 0).toNat + 16) % 2 ^ 64 % 8 = 0
          omega
        have hMid : midAllocaRes instIpmLogicAtomSep cliPrintU64_l2.allocas ab =
            (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp) := rfl
        conv => lhs; rw [hMid]
        prog_alloca_split (ab 0) into [8, 8, 8, 8]
        prog_steps_block
        have hsub8 : (ab 0 + 16#64) - 8#64 = ab 0 + 8#64 := by bv_omega
        have hadd24 : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by rw [BitVec.add_assoc]; rfl
        have hSymFmt :
            (progArch arm64V4Arch .erased
              (Arm64ExtCallee.progOf 100 0 cliPrintU64_l2
                (FrameChunksAbLayout cliPrintU64_hints.frameSize cliPrintU64_hints.chunks))
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printU64Atom.id) callees extraSymAddr)
              { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printU64Atom.id) callees extraSymAddr) 1 =
              pl.atomAddr u64FmtTemplateAtom.id := by
          change pl.resolveTarget (.atom u64FmtTemplateAtom.id 0) 0 =
            pl.atomAddr u64FmtTemplateAtom.id
          exact LinkPlacement.resolveTarget_atom_zero pl _
        have hSymDisp :
            (progArch arm64V4Arch .erased
              (Arm64ExtCallee.progOf 100 0 cliPrintU64_l2
                (FrameChunksAbLayout cliPrintU64_hints.frameSize cliPrintU64_hints.chunks))
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printU64Atom.id) callees extraSymAddr)
              { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr
              (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printU64Atom.id) callees extraSymAddr) 0 =
              pl.symAddr displayU64Sym := by
          change pl.resolveTarget (.sym displayU64Sym false) 0 = pl.symAddr displayU64Sym
          simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero]
        dsimp only [Val.encodeLE, Val.as64]
        rw [hSymFmt, hSymDisp]
        conv => lhs; rw [← hsub8, ← hadd24]
        prog_ext_call! => _
        · rw [hsub8]; exact ⟨rfl, hargs_al, hval_al, hinvs⟩
        · rw [hsub8, hadd24]
          prog_steps_block
          prog_reclaim
          dsimp only [matchGprList]
          sep_perm)
  have hEntryAddr :
      (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr printU64Atom.id) callees extraSymAddr).symAddr 100 =
        pl.atomAddr printU64Atom.id := by
    simp [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
      Arm64ExtCallee.ofAbiCallOk]
  rwa [hEntryAddr] at hRes

end PrintU64V5

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64"]
theorem print_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m)
    (rs : RustStdIface onExit pl m)
    (v tp tid : BitVec 64) (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8)
    (netBudget liveUsed liveTables : Nat) (sc : Bool) (outBytes : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl)
    (hrs : ctx ⊢ rs.Ctx)
    (hlse : ctx ⊢ lseFlagGuard lseFlag) :
    AbiCallOk onExit (pl.symAddr printU64Sym) ctx
      (printU64CliSpec pl m ta rs v tp tid
        dqCap dqTp dqTid dqLse lseFlag netBudget liveUsed liveTables sc outBytes) := by
  rw [hpl.sym_print_u64]
  have hcode : ctx ⊢ CodeAtomLoaded printU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  have hstr : ctx ⊢ RODataAtomLoaded u64FmtTemplateAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_frame)
  exact print_u64_atom_ok m ta rs v tp tid dqCap dqTp dqTid dqLse lseFlag
    netBudget liveUsed liveTables sc outBytes hcode hstr hrs hlse hpl.ven_print_u64

end CaseStudies.Hashbrown.Proofs.V2

end
