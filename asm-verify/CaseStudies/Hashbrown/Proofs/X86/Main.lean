/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base

import CaseStudies.Hashbrown.Proofs.X86.StepHelpers
import ProofLib.Core.ABI.RodataRelocCore
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 Proofs of `hashbrown_cli` Rust Entry Shims (`CaseStudies.Hashbrown.Proofs.X86.Main`)

Proves all 5 non-SIMD Rust runtime entry shims in `CaseStudies/Hashbrown` (parameterized cleanly
over abstract `RustStdX86` `lang_start_internal` and `hashbrown_cli::main` `FnSpecAt`s):
1. `vtable_slots_ptsTo`: extracts the three `.abs64` vtable slots (`+0x18`, `+0x20`, `+0x28`)
   from `RODataAtomLoaded vtableAtom pl`,
2. `rust_begin_short_backtrace_fnSpecAt`: `std::sys::backtrace::__rust_begin_short_backtrace`
   (4 instructions, 5 bytes),
3. `lang_start_closure_fnSpecAt`: `std::rt::lang_start::{{closure}}` (6 instructions, 14 bytes),
4. `lang_start_vtable_shim_fnSpecAt`: `FnOnce::call_once{{vtable.shim}}` (6 instructions, 14 bytes),
5. `lang_start_fnSpecAt`: `std::rt::lang_start` (10 instructions, 29 bytes),
6. `main_fnSpecAt`: C entry `main` (10 instructions, 33 bytes).
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86
open _root_.X86.Reaches (step_code_in_ctx bind_at)
open _root_.X86.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  x86RelocArch)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

public section

/-! ## 1. Canonical Mangled Symbols, Atom Aliases, & Abstract Entry `FnSpec`s -/

/-- Mangled symbol name for `hashbrown_cli::main`. -/
abbrev rustMainSym : String := "_RNvCsbrTBXTtLVdp_13hashbrown_cli4main"

/-- Read-only closure vtable atom referenced by `main` and `std::rt::lang_start`. -/
abbrev vtableAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_0Atom

/-- Contract for `std::rt::lang_start_internal(mainData, mainVtable, argc, argv, sigpipe)`
    (matches `VerifiedLibraries.RustStdX86.langStartInternalFnSpec` by `rfl`). -/
@[expose] def langStartInternalFnSpec (mainData mainVtable argc argv sigpipe exitCode : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: .int .w64 a4 :: _ =>
          ⌜a0 = mainData ∧ a1 = mainVtable ∧ a2 = argc ∧ a3 = argv ∧ a4 = sigpipe⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 exitCode]⌝ ∗ Q }

/-- Abstract `ABI.FnSpec` for `hashbrown_cli::main() -> ExitCode` returning exit byte `code`. -/
@[expose] def rustMainFnSpec (P Q : X86.SepProp) (stackNeed : Nat)
    (code : BitVec 8 := 0#8) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun _ => P
      post := fun _ rets => ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = code⌝ ∗ Q }

/-- `ABI.FnSpec` for `std::rt::lang_start(mainFn, argc, argv, sigpipe)`. -/
@[expose] def langStartFnSpec (mainFn argc argv sigpipe exitCode : BitVec 64)
    (P Q : X86.SepProp) (internalStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16 + internalStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: .int .w64 a2 :: .int .w64 a3 :: _ =>
          ⌜a0 = mainFn ∧ a1 = argc ∧ a2 = argv ∧ a3 = sigpipe⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 exitCode]⌝ ∗ Q }

/-- `ABI.FnSpec` for C entry `main(argc, argv)`. -/
@[expose] def cMainFnSpec (argc argv exitCode : BitVec 64)
    (P Q : X86.SepProp) (internalStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 16 + internalStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        match args with
        | .int .w64 a0 :: .int .w64 a1 :: _ => ⌜a0 = argc ∧ a1 = argv⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 exitCode]⌝ ∗ Q }

/-! ## 2. Vtable Read-Only Slot Extraction -/

/-- Extract the three relocated `.abs64` function pointers (`call_once` shim at `+0x18`,
    closure at `+0x20` and `+0x28`) from `RODataAtomLoaded vtableAtom pl`. -/
theorem vtable_slots_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded vtableAtom pl ⊢
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x18#64) .discarded
        (pl.atomAddr langStartVtableShimAtom.id) ∗
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) ∗
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
  have h18 : RODataAtomLoaded vtableAtom pl ⊢
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x18#64) .discarded
        (pl.atomAddr langStartVtableShimAtom.id) := by
    have h := AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (Prop_ := X86.SepProp)
      x86RelocArch vtableAtom pl 0x18 X86.Obj.RelocKind.abs64
      (.atom langStartVtableShimAtom.id 0) 0 rfl (by decide) (by decide)
    dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo, X86.ObjLink.instIpmLogicX86] at h
    simpa [RODataAtomLoaded, X86.ptsToU64, X86.ObjLink.LinkPlacement.resolveTarget,
      X86.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have h20 : RODataAtomLoaded vtableAtom pl ⊢
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
    have h := AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (Prop_ := X86.SepProp)
      x86RelocArch vtableAtom pl 0x20 X86.Obj.RelocKind.abs64
      (.atom langStartClosureAtom.id 0) 0 rfl (by decide) (by decide)
    dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo, X86.ObjLink.instIpmLogicX86] at h
    simpa [RODataAtomLoaded, X86.ptsToU64, X86.ObjLink.LinkPlacement.resolveTarget,
      X86.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have h28 : RODataAtomLoaded vtableAtom pl ⊢
      X86.ptsToU64 (pl.atomAddr vtableAtom.id + 0x28#64) .discarded
        (pl.atomAddr langStartClosureAtom.id) := by
    have h := AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (Prop_ := X86.SepProp)
      x86RelocArch vtableAtom pl 0x28 X86.Obj.RelocKind.abs64
      (.atom langStartClosureAtom.id 0) 0 rfl (by decide) (by decide)
    dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo, X86.ObjLink.instIpmLogicX86] at h
    simpa [RODataAtomLoaded, X86.ptsToU64, X86.ObjLink.LinkPlacement.resolveTarget,
      X86.ObjLink.LinkPlacement.targetBase, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (RODataAtomLoaded vtableAtom pl))) ?_
  refine X86.sepConj_mono h18 ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (RODataAtomLoaded vtableAtom pl))) ?_
  exact X86.sepConj_mono h20 h28

/-! ## 3. Shared Stack-Bound Extraction Helper -/

private theorem rsp_ge_of_stackBytes_va {rsp : BitVec 64} {cap : Nat}
    (hVa : (rsp - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat) :
    cap ≤ rsp.toNat := by
  have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
  by_cases hle : cap ≤ rsp.toNat
  · exact hle
  · have hwrap : (rsp - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp.toNat - cap := by
      rw [BitVec.toNat_sub]
      simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
      omega
    omega

private theorem sub8_ge_of_le {rsp : BitVec 64} {k : Nat} (hle : k + 8 ≤ rsp.toNat) :
    k ≤ (rsp - 8#64).toNat := by
  rw [BitVec.toNat_sub]; simp; omega

private theorem pop_rejoin_8 {rsp0 v : BitVec 64} {cap : Nat}
    (h8 : 8 ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (X86.stackBytes (rsp0 - 8#64) (cap - 8) ∗ X86.ptsToU64 (rsp0 - 8#64) .full v) ⊢
      |==> X86.stackBytes rsp0 cap := by
  have h1 := X86.ptsTo_to_uninit (addr := rsp0 - 8#64) (bs := AsmCore.leBytes64 v)
  have h2 := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 8) h8 h264
  change (X86.stackBytes (rsp0 - 8#64) (cap - 8) ∗
    X86.ptsTo (rsp0 - 8#64) .full (AsmCore.leBytes64 v)) ⊢ _
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl h1) ?_
  refine X86.Entails.trans (X86.bupd_frame_l _ _) (X86.bupd_mono ?_)
  simpa [show (AsmCore.leBytes64 v).length = 8 from rfl] using h2

private theorem extract_pure_from_ctx {cfg : X86.RunCfg} {pc : BitVec 64} {ctx R : X86.SepProp}
    [X86.SepPersistent ctx] {φ : Prop} {C : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ctx ⊢ ⌜φ⌝ ∗ C) (hcont : φ → X86.Reaches cfg pc (ctx ∗ C ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ R) post :=
  reaches_conseq (P' := ⌜φ⌝ ∗ (ctx ∗ C ∗ R))
    (X86.Entails.trans (X86.sepConj_mono
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono X86.Entails.rfl h))
      X86.Entails.rfl) (by sep_perm))
    (fun _ => X86.Entails.rfl) (reaches_pure_elim hcont)

/-! ## 4. `__rust_begin_short_backtrace` -/

/-- Placement-generic x86-64 proof of
    `std::sys::backtrace::__rust_begin_short_backtrace<fn() -> ExitCode, ExitCode>`:
    `push rax; call *rdi; pop rcx; ret`. -/
theorem rust_begin_short_backtrace_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (fnPtr : BitVec 64) (P : X86.SepProp) (Q : List Val → X86.SepProp) (calleeStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded backtraceAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hFn : FnSpecAt runCfg fnPtr ctx
      { cc := sysv6Cc, stackNeed := calleeStackNeed, tls := tls,
        spec := { cc := ccSysv6, pre := fun _ => P, post := fun _ rets => Q rets } }) :
    FnSpecAt runCfg (pl.atomAddr backtraceAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 16 + calleeStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | .int .w64 a0 :: _ => ⌜a0 = fnPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ rets => Q rets } } := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr backtraceAtom.id
  let rsp0 := rb.readReg64 .rsp
  let sp := rsp0 - 8#64
  refine reaches_conseq (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      ⌜rb.readReg64 .rdi = fnPtr⌝ ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ P)) (by
    have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
    have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono
          (X86.Entails.trans hlen (X86.sepConj_mono X86.Entails.rfl hva)) X86.Entails.rfl)))))) ?_
    dsimp only [rsp0]; sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun h264 => reaches_pure_elim fun hVa => reaches_pure_elim fun hRdi => ?_
  have hCapLeRsp : cap ≤ rsp0.toNat := rsp_ge_of_stackBytes_va hVa
  have hSpAlign : X86.rspAligned16 sp := X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
  have hSpGe8 : 8 ≤ sp.toNat := sub8_ge_of_le (by omega)
  -- Step 1 (+0x00): `push rax` (`50`)
  have hc0 : ctx ⊢ X86.codeAt base [0x50#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := backtraceAtom) (pl := pl) (off := 0) (len := 1) (by decide) (by decide))
    rwa [show pl.atomAddr backtraceAtom.id + BitVec.ofNat 64 0 = base by simp [base],
      show (backtraceAtom.bytes.drop 0).take 1 = [0x50#8] by decide] at h
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsp sp
  have hSplit8 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 8) (by omega)
  refine reaches_conseq (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hSplit8 X86.Entails.rfl)))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc0 hs0 ?_)
  -- Step 2 (+0x01): `call *rdi` (`ff d7`)
  have hc1 : ctx ⊢ X86.codeAt (base + 1#64) [0xff#8, 0xd7#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := backtraceAtom) (pl := pl) (off := 1) (len := 2) (by decide) (by decide))
  have hrb1_rdi : rb1.readReg64 .rdi = fnPtr := hRdi
  have hrb1_rsp : rb1.readReg64 .rsp = sp := rfl
  have hs1 := call_ind_reg_fnSpecAt (runCfg := runCfg) (pc := base + 1#64)
    (bs := [0xff#8, 0xd7#8]) (tgt := .rdi) (ctx := ctx)
    (fnSpec := {
      cc := sysv6Cc
      stackNeed := calleeStackNeed
      tls := tls
      spec := { cc := ccSysv6, pre := fun _ => P, post := fun _ rets => Q rets } })
    (rb := rb1) (cap := cap - 8)
    (hNoExt _) (by decide) (by decide) (by decide)
    (by simp [sysv6Cc, mkX86Cc]) (by rw [hrb1_rsp]; exact hSpAlign)
    (by rw [hrb1_rsp]; exact hSpGe8) hDf (by dsimp only; omega) (by rw [hrb1_rdi]; exact hFn)
  rw [hrb1_rsp, show ([0xff#8, 0xd7#8] : List (BitVec 8)).length = 2 by decide] at hs1
  dsimp only at hs1
  rw [show base + BitVec.ofNat 64 [0x50#8].length = base + 1#64 by rfl]
  refine reaches_conseq (by
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    have hdup2 := X86.Entails.trans hdup (X86.sepConj_mono X86.Entails.rfl
      (X86.Entails.trans hdup (X86.sepConj_mono hc1 X86.Entails.rfl)))
    refine X86.Entails.trans (X86.sepConj_mono hdup2 X86.Entails.rfl) ?_
    sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs1)) ?_)
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun rb2 => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun ⟨hrb2_rsp, hrb2_pres⟩ => ?_
  -- Step 3 (+0x03): `pop rcx` (`59`)
  have hc3 : ctx ⊢ X86.codeAt (base + 3#64) [0x59#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := backtraceAtom) (pl := pl) (off := 3) (len := 1) (by decide) (by decide))
  have hs3 := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 3#64) (bs := [0x59#8])
    (dst := .rcx) (rb := rb2) (q := .full) (v := rb.readReg64 .rax)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs3
  rw [hrb2_rsp, show sp + 8#64 = rsp0 by dsimp only [sp]; bv_omega] at hs3
  let rb3 := (rb2.writeReg64 .rsp rsp0).writeReg64 .rcx (rb.readReg64 .rax)
  rw [show base + 1#64 + 2#64 = base + 3#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc3 hs3 ?_)
  -- Rejoin 8-byte slot into `stackBytes rsp0 cap`.
  refine reaches_bupd (Q := ctx ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗ Q (readCallConvRets sysv6Cc rb2)) (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _)
                  (X86.sepConj_elim_right _ _))))))))) ?_
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (X86.regsOwn rb3 ∗ X86.ptsToU64 sp .full (rb.readReg64 .rax)) ∗
        X86.stackBytes sp (cap - 8) ∗ Q (readCallConvRets sysv6Cc rb2) ∗
        X86.retSlot rsp0 retAddr) ⊢
      ((X86.stackBytes sp (cap - 8) ∗ X86.ptsToU64 sp .full (rb.readReg64 .rax)) ∗
        (ctx ∗ X86.regsOwn rb3 ∗ X86.retSlot rsp0 retAddr ∗ Q (readCallConvRets sysv6Cc rb2)))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (pop_rejoin_8 (by omega) h264) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
  -- Step 4 (+0x04): `ret` (`c3`)
  have hc4 : ctx ⊢ X86.codeAt (base + 4#64) [0xc3#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := backtraceAtom) (pl := pl) (off := 4) (len := 1) (by decide) (by decide))
  have hs4 := X86.step_ret (cfg := runCfg) (pc := base + 4#64) (retAddr := retAddr)
    (rb := rb3) (q := .full) (hNoExt _)
  have hrb3_rsp : rb3.readReg64 .rsp = rsp0 := rfl
  dsimp only at hs4
  rw [hrb3_rsp, show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm] at hs4
  rw [show base + 3#64 + BitVec.ofNat 64 [0x59#8].length = base + 4#64 by
    change base + 3#64 + 1#64 = base + 4#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc4 hs4 ?_)
  let rb4 := rb3.writeReg64 .rsp (rsp0 + 8#64)
  have hRetEq : readCallConvRets sysv6Cc rb4 = readCallConvRets sysv6Cc rb2 := rfl
  have hGprs := SysvPreserved.sysv_gprs lookup_sysv6Cc hrb2_pres
  have hPres : SysvPreserved sysv6Cc rb rb4 := by
    refine sysvPreserved_of_regs rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change rb2.rflags.df = rb.rflags.df; exact hrb2_pres.2.1
    · exact hGprs.1
    · exact hGprs.2.1
    · exact hGprs.2.2.1
    · exact hGprs.2.2.2.1
    · exact hGprs.2.2.2.2.1
    · exact hGprs.2.2.2.2.2
  rw [← hRetEq]
  refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) (reaches_refl runCfg retAddr _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb4)
  exact X86.pure_sepConj_intro_left hPres (by dsimp only [rsp0]; sep_perm)

/-! ## 5. Shared Proof for `lang_start::{{closure}}` & `FnOnce::call_once{{vtable.shim}}` -/

private theorem closure_or_vtable_shim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (atom : CodeAtom) (dataPtr fnPtr : BitVec 64) (qData : Dfrac)
    (P : X86.SepProp) (Q : BitVec 8 → X86.SepProp) (btStackNeed : Nat)
    (hBytes : atom.bytes = [0x50#8, 0x48#8, 0x8b#8, 0x3f#8, 0xe8#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8,
      0x0f#8, 0xb6#8, 0xc0#8, 0x59#8, 0xc3#8])
    (hRelocs : atom.relocs = [
      { offset := 5
        kind := .plt32
        target := .atom backtraceAtom.id 0
        addend := -4 }])
    (hCode : ctx ⊢ CodeAtomLoaded atom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hBt : FnSpecAt runCfg (pl.atomAddr backtraceAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | .int .w64 a0 :: _ => ⌜a0 = fnPtr⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗ Q b } }) :
    FnSpecAt runCfg (pl.atomAddr atom.id) ctx
      { cc := sysv6Cc
        stackNeed := 16 + btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ X86.ptsToU64 dataPtr qData fnPtr ∗ P
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜rets = [.int .w64 (b.zeroExtend 64)]⌝ ∗
                X86.ptsToU64 dataPtr qData fnPtr ∗ Q b } } := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr atom.id
  let rsp0 := rb.readReg64 .rsp
  let sp := rsp0 - 8#64
  refine reaches_conseq (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      ⌜rb.readReg64 .rdi = dataPtr⌝ ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗
        X86.ptsToU64 dataPtr qData fnPtr ∗ P)) (by
    have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
    have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono
          (X86.Entails.trans hlen (X86.sepConj_mono X86.Entails.rfl hva)) X86.Entails.rfl)))))) ?_
    dsimp only [rsp0]; sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun h264 => reaches_pure_elim fun hVa => reaches_pure_elim fun hRdi => ?_
  have hCapLeRsp : cap ≤ rsp0.toNat := rsp_ge_of_stackBytes_va hVa
  have hSpAlign : X86.rspAligned16 sp := X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
  have hSpGe8 : 8 ≤ sp.toNat := sub8_ge_of_le (by omega)
  have hRelCall := X86.Entails.trans hCode
    (codeAtomLoaded_call_plt32 (atom := atom) (pl := pl) (off := 4)
      (r := { offset := 5, kind := .plt32, target := .atom backtraceAtom.id 0, addend := -4 })
      (by rw [hRelocs]; simp) rfl rfl rfl
      (by rw [hRelocs]; intro r1 hr1; simp at hr1; subst hr1; simp)
      (by rw [hRelocs]; decide)
      (by rw [hBytes]; decide) (by rw [hBytes]; decide))
  refine extract_pure_from_ctx hRelCall fun hCallEq => ?_
  -- Step 1 (+0x00): `push rax` (`50`)
  have hc0 : ctx ⊢ X86.codeAt base [0x50#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := atom) (pl := pl) (off := 0) (len := 1)
        (by rw [hRelocs]; decide) (by rw [hBytes]; decide))
    rw [hBytes] at h
    rwa [show pl.atomAddr atom.id + BitVec.ofNat 64 0 = base by simp [base]] at h
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsp sp
  have hSplit8 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 8) (by omega)
  refine reaches_conseq (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
          (X86.sepConj_mono hSplit8 X86.Entails.rfl))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc0 hs0 ?_)
  -- Step 2 (+0x01): `mov rdi, [rdi]` (`48 8b 3f`)
  have hc1 : ctx ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x8b#8, 0x3f#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := atom) (pl := pl) (off := 1) (len := 3)
        (by rw [hRelocs]; decide) (by rw [hBytes]; decide))
    rw [hBytes] at h; simpa [base] using h
  have hs1 := step_load64_baseDisp (cfg := runCfg) (pc := base + 1#64) (disp := 0#64)
    (bs := [0x48#8, 0x8b#8, 0x3f#8]) (base := .rdi) (dst := .rdi) (rb := rb1)
    (q := qData) (v := fnPtr) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb1_rdi : rb1.readReg64 .rdi = dataPtr := hRdi
  rw [hrb1_rdi, BitVec.add_zero] at hs1
  let rb2 := rb1.writeReg64 .rdi fnPtr
  rw [show base + BitVec.ofNat 64 [0x50#8].length = base + 1#64 by rfl]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1 hs1 ?_)
  -- Step 3 (+0x04): `call backtraceAtom` (`e8 <plt32>`)
  let dispCall := X86.Obj.relocWord32 .plt32 (base + 4#64 + 1#64)
    (pl.codeTargetBase (.atom backtraceAtom.id 0)) (-4)
  have hCallTgt : base + 4#64 + 5#64 + dispCall.signExtend 64 = pl.atomAddr backtraceAtom.id := by
    have : pl.codeTargetBase (.atom backtraceAtom.id 0) = pl.atomAddr backtraceAtom.id := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
        X86.ObjLink.LinkPlacement.isUndefWeakTarget]
    rw [← this]; exact hCallEq
  have hrb2_rsp : rb2.readReg64 .rsp = sp := rfl
  have hs4 := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 4#64)
    (disp := dispCall.signExtend 64) (bs := 0xe8#8 :: X86.Obj.leBytes32 dispCall)
    (ctx := ctx)
    (fnSpec := {
      cc := sysv6Cc
      stackNeed := btStackNeed
      tls := tls
      spec := {
        cc := ccSysv6
        pre := fun args => match args with | .int .w64 a0 :: _ => ⌜a0 = fnPtr⌝ ∗ P | _ => ⌜False⌝
        post := fun _ rets =>
          ∃ₛ b : BitVec 8, ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗ Q b } })
    (rb := rb2) (cap := cap - 8)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_call_rel_leBytes32 dispCall)
    (by simp [sysv6Cc, mkX86Cc]) (by rw [hrb2_rsp]; exact hSpAlign)
    (by rw [hrb2_rsp]; exact hSpGe8) hDf (by dsimp only; omega)
    (by rw [show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32], hCallTgt]; exact hBt)
  rw [hrb2_rsp, show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32]] at hs4
  dsimp only at hs4
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hs4
  have hrb2_rdi : rb2.readReg64 .rdi = fnPtr := rfl
  rw [hrb2_rdi] at hs4
  simp only [X86.pure_true, X86.emp_sepConj] at hs4
  rw [show base + 1#64 + BitVec.ofNat 64 [0x48#8, 0x8b#8, 0x3f#8].length = base + 4#64 by
    change base + 1#64 + 3#64 = base + 4#64; bv_omega]
  refine reaches_conseq (by
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (X86.sepConj_mono hdup X86.Entails.rfl) ?_
    sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs4)) ?_)
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun rb3 => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun ⟨hrb3_rsp, hrb3_pres⟩ => ?_
  refine reaches_conseq (P' := (∃ₛ b : BitVec 8, ⌜∃ v : BitVec 64,
      readCallConvRets sysv6Cc rb3 = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗ Q b) ∗
      (ctx ∗ X86.regsOwn rb3 ∗ X86.stackBytes sp (cap - 8) ∗
        X86.ptsToU64 sp .full (rb.readReg64 .rax) ∗ X86.ptsToU64 dataPtr qData fnPtr ∗
        X86.retSlot rsp0 retAddr)) (by
    dsimp only [sysv6Cc, mkX86Cc, sp, rsp0]
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.sepConj_mono X86.Entails.rfl
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.sepConj_mono X86.Entails.rfl
                (X86.Entails.trans (X86.sepConj_elim_right _ _)
                  (X86.Entails.trans (X86.sepConj_elim_right _ _)
                    (X86.sepConj_elim_right _ _))))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) ?_
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun b => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun hbRet => ?_
  have hrb3_al : rb3.readReg8 .al = b := by
    rcases hbRet with ⟨v, hvEq, hvT⟩
    simp [readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv] at hvEq
    subst hvEq
    exact hvT
  -- Step 4 (+0x09): `movzx eax, al` (`0f b6 c0`)
  have hc9 : ctx ⊢ X86.codeAt (base + 9#64) [0x0f#8, 0xb6#8, 0xc0#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := atom) (pl := pl) (off := 9) (len := 3)
        (by rw [hRelocs]; decide) (by rw [hBytes]; decide))
    rw [hBytes] at h; simpa [base] using h
  have hs9 := step_movzx32_8_reg (cfg := runCfg) (pc := base + 9#64) (bs := [0x0f#8, 0xb6#8, 0xc0#8])
    (dst := .rax) (src := .al) (rb := rb3) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb3_al] at hs9
  let rb4 := rb3.writeReg64 .rax (b.zeroExtend 64)
  rw [show base + 4#64 + 5#64 = base + 9#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc9 hs9 ?_)
  -- Step 5 (+0x0c): `pop rcx` (`59`)
  have hcc : ctx ⊢ X86.codeAt (base + 0xc#64) [0x59#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := atom) (pl := pl) (off := 0xc) (len := 1)
        (by rw [hRelocs]; decide) (by rw [hBytes]; decide))
    rw [hBytes] at h; simpa [base] using h
  have hsc := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0xc#64) (bs := [0x59#8])
    (dst := .rcx) (rb := rb4) (q := .full) (v := rb.readReg64 .rax)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hrb4_rsp : rb4.readReg64 .rsp = sp := hrb3_rsp
  dsimp only at hsc
  rw [hrb4_rsp, show sp + 8#64 = rsp0 by dsimp only [sp]; bv_omega] at hsc
  let rb5 := (rb4.writeReg64 .rsp rsp0).writeReg64 .rcx (rb.readReg64 .rax)
  rw [show base + 9#64 + BitVec.ofNat 64 [0x0f#8, 0xb6#8, 0xc0#8].length = base + 0xc#64 by
    change base + 9#64 + 3#64 = base + 0xc#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hcc hsc ?_)
  -- Rejoin 8-byte stack slot into `stackBytes rsp0 cap`.
  refine reaches_bupd (Q := ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗ X86.ptsToU64 dataPtr qData fnPtr ∗ Q b) (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_elim_right _ _))))) ?_
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (X86.regsOwn rb5 ∗ X86.ptsToU64 sp .full (rb.readReg64 .rax)) ∗
        Q b ∗ X86.stackBytes sp (cap - 8) ∗ X86.ptsToU64 dataPtr qData fnPtr ∗
        X86.retSlot rsp0 retAddr) ⊢
      ((X86.stackBytes sp (cap - 8) ∗ X86.ptsToU64 sp .full (rb.readReg64 .rax)) ∗
        (ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗
          X86.ptsToU64 dataPtr qData fnPtr ∗ Q b))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (pop_rejoin_8 (by omega) h264) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
  -- Step 6 (+0x0d): `ret` (`c3`)
  have hcd : ctx ⊢ X86.codeAt (base + 0xd#64) [0xc3#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := atom) (pl := pl) (off := 0xd) (len := 1)
        (by rw [hRelocs]; decide) (by rw [hBytes]; decide))
    rw [hBytes] at h; simpa [base] using h
  have hsd := X86.step_ret (cfg := runCfg) (pc := base + 0xd#64) (retAddr := retAddr)
    (rb := rb5) (q := .full) (hNoExt _)
  have hrb5_rsp : rb5.readReg64 .rsp = rsp0 := rfl
  dsimp only at hsd
  rw [hrb5_rsp, show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm] at hsd
  rw [show base + 0xc#64 + BitVec.ofNat 64 [0x59#8].length = base + 0xd#64 by
    change base + 0xc#64 + 1#64 = base + 0xd#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hcd hsd ?_)
  let rb6 := rb5.writeReg64 .rsp (rsp0 + 8#64)
  have hRet : readCallConvRets sysv6Cc rb6 = [.int .w64 (b.zeroExtend 64)] := rfl
  have hGprs := SysvPreserved.sysv_gprs lookup_sysv6Cc hrb3_pres
  have hPres : SysvPreserved sysv6Cc rb rb6 := by
    refine sysvPreserved_of_regs rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change rb3.rflags.df = rb.rflags.df; exact hrb3_pres.2.1
    · exact hGprs.1
    · exact hGprs.2.1
    · exact hGprs.2.2.1
    · exact hGprs.2.2.2.1
    · exact hGprs.2.2.2.2.1
    · exact hGprs.2.2.2.2.2
  refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) (reaches_refl runCfg retAddr _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb6)
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [sysv6Cc, mkX86Cc] at hRet
  rw [hRet]
  refine X86.Entails.trans ?_ (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl (X86.sepExists_intro _ b))))
  exact X86.Entails.trans (by dsimp only [rsp0]; sep_perm)
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))

/-- Placement-generic x86-64 proof of `std::rt::lang_start::{{closure}}`. -/
theorem lang_start_closure_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (dataPtr fnPtr : BitVec 64) (qData : Dfrac) (P : X86.SepProp) (Q : BitVec 8 → X86.SepProp)
    (btStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded langStartClosureAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hBt : FnSpecAt runCfg (pl.atomAddr backtraceAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with | .int .w64 a0 :: _ => ⌜a0 = fnPtr⌝ ∗ P | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗ Q b } }) :
    FnSpecAt runCfg (pl.atomAddr langStartClosureAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 16 + btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ X86.ptsToU64 dataPtr qData fnPtr ∗ P
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜rets = [.int .w64 (b.zeroExtend 64)]⌝ ∗
                X86.ptsToU64 dataPtr qData fnPtr ∗ Q b } } :=
  closure_or_vtable_shim_fnSpecAt langStartClosureAtom dataPtr fnPtr qData P Q btStackNeed
    rfl rfl hCode hNoExt hBt

/-- Placement-generic x86-64 proof of `FnOnce::call_once{{vtable.shim}}`. -/
theorem lang_start_vtable_shim_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (dataPtr fnPtr : BitVec 64) (qData : Dfrac) (P : X86.SepProp) (Q : BitVec 8 → X86.SepProp)
    (btStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded langStartVtableShimAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hBt : FnSpecAt runCfg (pl.atomAddr backtraceAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with | .int .w64 a0 :: _ => ⌜a0 = fnPtr⌝ ∗ P | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = b⌝ ∗ Q b } }) :
    FnSpecAt runCfg (pl.atomAddr langStartVtableShimAtom.id) ctx
      { cc := sysv6Cc
        stackNeed := 16 + btStackNeed
        tls := tls
        spec :=
          { cc := ccSysv6
            pre := fun args => match args with
              | .int .w64 a0 :: _ => ⌜a0 = dataPtr⌝ ∗ X86.ptsToU64 dataPtr qData fnPtr ∗ P
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ b : BitVec 8, ⌜rets = [.int .w64 (b.zeroExtend 64)]⌝ ∗
                X86.ptsToU64 dataPtr qData fnPtr ∗ Q b } } :=
  closure_or_vtable_shim_fnSpecAt langStartVtableShimAtom dataPtr fnPtr qData P Q btStackNeed
    rfl rfl hCode hNoExt hBt

/-! ## 6. `std::rt::lang_start` -/

/-- Placement-generic x86-64 proof of `std::rt::lang_start`:
    spills `mainFn` to `[rsp]`, forwards `(&mainSlot, &vtable, argc, argv, sigpipe.zext32)`
    to `std::rt::lang_start_internal`, reclaims the stack slot, and returns `exitCode`. -/
theorem lang_start_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (mainFn argc argv sigpipe exitCode : BitVec 64) (P Q : X86.SepProp)
    (internalStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded langStartAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hIntDef : pl.isUndefWeakTarget (.sym langStartInternalSym false) = false)
    (hInternal : ∀ mainSlot : BitVec 64,
      FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
        (langStartInternalFnSpec mainSlot (pl.atomAddr vtableAtom.id) argc argv
          ((sigpipe.truncate 32).zeroExtend 64) exitCode
          (X86.ptsToU64 mainSlot .full mainFn ∗ P)
          (X86.ptsToU64 mainSlot .full mainFn ∗ Q) internalStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr langStartAtom.id) ctx
      (langStartFnSpec mainFn argc argv sigpipe exitCode P Q internalStackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [langStartFnSpec] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr langStartAtom.id
  let rsp0 := rb.readReg64 .rsp
  let sp := rsp0 - 8#64
  refine reaches_conseq (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      ⌜rb.readReg64 .rdi = mainFn ∧ rb.readReg64 .rsi = argc ∧
        rb.readReg64 .rdx = argv ∧ rb.readReg64 .rcx = sigpipe⌝ ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ P)) (by
    have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
    have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono
          (X86.Entails.trans hlen (X86.sepConj_mono X86.Entails.rfl hva)) X86.Entails.rfl)))))) ?_
    dsimp only [rsp0]; sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun h264 => reaches_pure_elim fun hVa =>
    reaches_pure_elim fun ⟨hRdi, hRsi, hRdx, hRcx⟩ => ?_
  have hCapLeRsp : cap ≤ rsp0.toNat := rsp_ge_of_stackBytes_va hVa
  have hSpAlign : X86.rspAligned16 sp := X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
  have hSpGe8 : 8 ≤ sp.toNat := sub8_ge_of_le (by omega)
  have hClean : ∀ r' ∈ langStartAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [langStartAtom,
      rINvNtCsiaXzZB6mOEP_3std2rt10lang_startNtNtB4_7process8ExitCodeECsbrTBXTtLVdp_13hashbrown_cliAtom] at hr'
    rcases hr' with rfl | rfl <;> decide
  have hRelVt := X86.Entails.trans hCode
    (codeAtomLoaded_mov_imm32 (atom := langStartAtom) (pl := pl) (off := 0x11) (op := 0xbe#8)
      (r := { offset := 0x12, kind := .abs32, target := .atom vtableAtom.id 0, addend := 0 })
      (by decide) rfl rfl rfl hClean (by decide) (by decide) (by decide))
  have hRelCall := X86.Entails.trans hCode
    (codeAtomLoaded_call_plt32 (atom := langStartAtom) (pl := pl) (off := 0x16)
      (r := { offset := 0x17, kind := .plt32, target := .sym langStartInternalSym false, addend := -4 })
      (by decide) rfl rfl rfl
      (fun r1 hr1 => ⟨fun h => absurd h (hClean r1 hr1).2.1, fun h => absurd h (hClean r1 hr1).2.2⟩)
      (by decide) (by decide) (by decide))
  refine extract_pure_from_ctx hRelVt fun hVtEq => extract_pure_from_ctx hRelCall fun hCallEq => ?_
  -- Step 1 (+0x00): `push rax` (`50`)
  have hc0 : ctx ⊢ X86.codeAt base [0x50#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 0) (len := 1) (by decide) (by decide))
    rwa [show pl.atomAddr langStartAtom.id + BitVec.ofNat 64 0 = base by simp [base],
      show (langStartAtom.bytes.drop 0).take 1 = [0x50#8] by decide] at h
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsp sp
  have hSplit8 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 8) (by omega)
  refine reaches_conseq (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
          (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hSplit8 X86.Entails.rfl)))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc0 hs0 ?_)
  -- Step 2 (+0x01): `mov r8d, ecx` (`41 89 c8`)
  have hc1 : ctx ⊢ X86.codeAt (base + 1#64) [0x41#8, 0x89#8, 0xc8#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 1) (len := 3) (by decide) (by decide))
  have hs1 := step_mov32_reg (cfg := runCfg) (pc := base + 1#64) (bs := [0x41#8, 0x89#8, 0xc8#8])
    (dst := .r8) (src := .rcx) (rb := rb1) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb1_rcx : rb1.readReg64 .rcx = sigpipe := hRcx
  rw [hrb1_rcx] at hs1
  let rb2 := rb1.writeReg64 .r8 ((sigpipe.truncate 32).zeroExtend 64)
  rw [show base + BitVec.ofNat 64 [0x50#8].length = base + 1#64 by rfl]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1 hs1 ?_)
  -- Step 3 (+0x04): `mov rcx, rdx` (`48 89 d1`)
  have hc4 : ctx ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x89#8, 0xd1#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 4) (len := 3) (by decide) (by decide))
  have hs4 := step_mov64_reg (cfg := runCfg) (pc := base + 4#64) (bs := [0x48#8, 0x89#8, 0xd1#8])
    (dst := .rcx) (src := .rdx) (rb := rb2) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb2_rdx : rb2.readReg64 .rdx = argv := hRdx
  rw [hrb2_rdx] at hs4
  let rb3 := rb2.writeReg64 .rcx argv
  rw [show base + 1#64 + BitVec.ofNat 64 [0x41#8, 0x89#8, 0xc8#8].length = base + 4#64 by
    change base + 1#64 + 3#64 = base + 4#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc4 hs4 ?_)
  -- Step 4 (+0x07): `mov rdx, rsi` (`48 89 f2`)
  have hc7 : ctx ⊢ X86.codeAt (base + 7#64) [0x48#8, 0x89#8, 0xf2#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 7) (len := 3) (by decide) (by decide))
  have hs7 := step_mov64_reg (cfg := runCfg) (pc := base + 7#64) (bs := [0x48#8, 0x89#8, 0xf2#8])
    (dst := .rdx) (src := .rsi) (rb := rb3) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb3_rsi : rb3.readReg64 .rsi = argc := hRsi
  rw [hrb3_rsi] at hs7
  let rb4 := rb3.writeReg64 .rdx argc
  rw [show base + 4#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xd1#8].length = base + 7#64 by
    change base + 4#64 + 3#64 = base + 7#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc7 hs7 ?_)
  -- Step 5 (+0x0a): `mov [rsp], rdi` (`48 89 3c 24`)
  have hca : ctx ⊢ X86.codeAt (base + 0xa#64) [0x48#8, 0x89#8, 0x3c#8, 0x24#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 0xa) (len := 4) (by decide) (by decide))
  have hsa := step_store64_reg_ptsTo (cfg := runCfg) (pc := base + 0xa#64) (disp := 0#64)
    (bs := [0x48#8, 0x89#8, 0x3c#8, 0x24#8]) (base := .rsp) (src := .rdi) (rb := rb4)
    (vOld := rb.readReg64 .rax) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb4_rsp : rb4.readReg64 .rsp = sp := rfl
  have hrb4_rdi : rb4.readReg64 .rdi = mainFn := hRdi
  rw [hrb4_rsp, hrb4_rdi, BitVec.add_zero] at hsa
  rw [show base + 7#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xf2#8].length = base + 0xa#64 by
    change base + 7#64 + 3#64 = base + 0xa#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hca hsa ?_)
  -- Step 6 (+0x0e): `mov rdi, rsp` (`48 89 e7`)
  have hce : ctx ⊢ X86.codeAt (base + 0xe#64) [0x48#8, 0x89#8, 0xe7#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 0xe) (len := 3) (by decide) (by decide))
  have hse := step_mov64_reg (cfg := runCfg) (pc := base + 0xe#64) (bs := [0x48#8, 0x89#8, 0xe7#8])
    (dst := .rdi) (src := .rsp) (rb := rb4) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb4_rsp] at hse
  let rb5 := rb4.writeReg64 .rdi sp
  rw [show base + 0xa#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x3c#8, 0x24#8].length = base + 0xe#64 by
    change base + 0xa#64 + 4#64 = base + 0xe#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hce hse ?_)
  -- Step 7 (+0x11): `mov esi, vtableAtom` (`be <abs32>`)
  let wVt := X86.Obj.relocWord32 .abs32 (base + 0x11#64 + 1#64)
    (pl.codeTargetBase (.atom vtableAtom.id 0)) 0
  have hVtAddr : wVt.zeroExtend 64 = pl.atomAddr vtableAtom.id := by
    have : pl.codeTargetBase (.atom vtableAtom.id 0) = pl.atomAddr vtableAtom.id := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
        X86.ObjLink.LinkPlacement.isUndefWeakTarget]
    rw [← this]; exact hVtEq
  have hs11 := step_mov32_imm (cfg := runCfg) (pc := base + 0x11#64) (v := wVt.zeroExtend 64)
    (bs := 0xbe#8 :: X86.Obj.leBytes32 wVt) (dst := .rsi) (rb := rb5)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_mov_esi_imm32 wVt) (by bv_omega)
  rw [hVtAddr, show (0xbe#8 :: X86.Obj.leBytes32 wVt).length = 5 by simp [X86.Obj.leBytes32]] at hs11
  let rb6 := rb5.writeReg64 .rsi (pl.atomAddr vtableAtom.id)
  rw [show base + 0xe#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe7#8].length = base + 0x11#64 by
    change base + 0xe#64 + 3#64 = base + 0x11#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs11)) ?_)
  -- Step 8 (+0x16): `call lang_start_internal` (`e8 <plt32>`)
  let dispCall := X86.Obj.relocWord32 .plt32 (base + 0x16#64 + 1#64)
    (pl.codeTargetBase (.sym langStartInternalSym false)) (-4)
  have hCallTgt : base + 0x16#64 + 5#64 + dispCall.signExtend 64 = pl.symAddr langStartInternalSym := by
    have : pl.codeTargetBase (.sym langStartInternalSym false) = pl.symAddr langStartInternalSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hIntDef]
    rw [← this]; exact hCallEq
  have hrb6_rsp : rb6.readReg64 .rsp = sp := rfl
  have hs16 := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0x16#64)
    (disp := dispCall.signExtend 64) (bs := 0xe8#8 :: X86.Obj.leBytes32 dispCall)
    (ctx := ctx)
    (fnSpec := langStartInternalFnSpec sp (pl.atomAddr vtableAtom.id) argc argv
      ((sigpipe.truncate 32).zeroExtend 64) exitCode
      (X86.ptsToU64 sp .full mainFn ∗ P) (X86.ptsToU64 sp .full mainFn ∗ Q) internalStackNeed tls)
    (rb := rb6) (cap := cap - 8)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_call_rel_leBytes32 dispCall)
    (by simp [langStartInternalFnSpec, sysv6Cc, mkX86Cc]) (by rw [hrb6_rsp]; exact hSpAlign)
    (by rw [hrb6_rsp]; exact hSpGe8) hDf (by change internalStackNeed + 8 ≤ cap - 8; omega)
    (by rw [show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32], hCallTgt]; exact hInternal sp)
  rw [hrb6_rsp, show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32]] at hs16
  dsimp only [langStartInternalFnSpec] at hs16
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hs16
  have hrb6_args : rb6.readReg64 .rdi = sp ∧ rb6.readReg64 .rsi = pl.atomAddr vtableAtom.id ∧
      rb6.readReg64 .rdx = argc ∧ rb6.readReg64 .rcx = argv ∧
      rb6.readReg64 .r8 = (sigpipe.truncate 32).zeroExtend 64 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  rw [hrb6_args.1, hrb6_args.2.1, hrb6_args.2.2.1, hrb6_args.2.2.2.1, hrb6_args.2.2.2.2] at hs16
  simp only [and_self, X86.pure_true, X86.emp_sepConj] at hs16
  rw [show base + 0x11#64 + 5#64 = base + 0x16#64 by bv_omega]
  refine reaches_conseq (by
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hdup X86.Entails.rfl)) ?_
    sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs16)) ?_)
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun rb7 => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun ⟨hrb7_rsp, hrb7_pres⟩ => ?_
  refine reaches_conseq (P' := ⌜readCallConvRets sysv6Cc rb7 = [.int .w64 exitCode]⌝ ∗
      (ctx ∗ X86.regsOwn rb7 ∗ X86.stackBytes sp (cap - 8) ∗
        X86.ptsToU64 sp .full mainFn ∗ Q ∗ X86.retSlot rsp0 retAddr)) (by
    dsimp only [sysv6Cc, mkX86Cc]
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _)
                  (X86.Entails.trans (X86.sepConj_elim_right _ _)
                    (X86.Entails.trans (X86.sepConj_elim_right _ _)
                      (X86.sepConj_elim_right _ _)))))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun hRet7 => ?_
  -- Step 9 (+0x1b): `pop rcx` (`59`)
  have hc1b : ctx ⊢ X86.codeAt (base + 0x1b#64) [0x59#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 0x1b) (len := 1) (by decide) (by decide))
  have hs1b := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x1b#64) (bs := [0x59#8])
    (dst := .rcx) (rb := rb7) (q := .full) (v := mainFn)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs1b
  rw [hrb7_rsp, show sp + 8#64 = rsp0 by dsimp only [sp]; bv_omega] at hs1b
  let rb8 := (rb7.writeReg64 .rsp rsp0).writeReg64 .rcx mainFn
  rw [show base + 0x16#64 + 5#64 = base + 0x1b#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1b hs1b ?_)
  -- Rejoin 8-byte stack slot into `stackBytes rsp0 cap`.
  refine reaches_bupd (Q := ctx ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗ Q) (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_elim_right _ _))) ?_
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (X86.regsOwn rb8 ∗ X86.ptsToU64 sp .full mainFn) ∗
        X86.stackBytes sp (cap - 8) ∗ Q ∗ X86.retSlot rsp0 retAddr) ⊢
      ((X86.stackBytes sp (cap - 8) ∗ X86.ptsToU64 sp .full mainFn) ∗
        (ctx ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp0 retAddr ∗ Q))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (pop_rejoin_8 (by omega) h264) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
  -- Step 10 (+0x1c): `ret` (`c3`)
  have hc1c : ctx ⊢ X86.codeAt (base + 0x1c#64) [0xc3#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := langStartAtom) (pl := pl) (off := 0x1c) (len := 1) (by decide) (by decide))
  have hs1c := X86.step_ret (cfg := runCfg) (pc := base + 0x1c#64) (retAddr := retAddr)
    (rb := rb8) (q := .full) (hNoExt _)
  have hrb8_rsp : rb8.readReg64 .rsp = rsp0 := rfl
  dsimp only at hs1c
  rw [hrb8_rsp, show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm] at hs1c
  rw [show base + 0x1b#64 + BitVec.ofNat 64 [0x59#8].length = base + 0x1c#64 by
    change base + 0x1b#64 + 1#64 = base + 0x1c#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1c hs1c ?_)
  let rb9 := rb8.writeReg64 .rsp (rsp0 + 8#64)
  have hRet9 : readCallConvRets sysv6Cc rb9 = [.int .w64 exitCode] := hRet7
  have hGprs := SysvPreserved.sysv_gprs lookup_sysv6Cc hrb7_pres
  have hPres : SysvPreserved sysv6Cc rb rb9 := by
    refine sysvPreserved_of_regs rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change rb7.rflags.df = rb.rflags.df; exact hrb7_pres.2.1
    · exact hGprs.1
    · exact hGprs.2.1
    · exact hGprs.2.2.1
    · exact hGprs.2.2.2.1
    · exact hGprs.2.2.2.2.1
    · exact hGprs.2.2.2.2.2
  refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) (reaches_refl runCfg retAddr _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb9)
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [sysv6Cc, mkX86Cc] at hRet9
  rw [hRet9]
  exact X86.Entails.trans (by dsimp only [rsp0]; sep_perm)
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))

/-! ## 7. C Entry `main` -/

/-- Placement-generic x86-64 proof of C entry `main(argc, argv)`:
    stores `&hashbrown_cli::main` in `[rsp]`, forwards `(&mainSlot, &vtable, sext32(argc), argv, 0)`
    to `std::rt::lang_start_internal`, reclaims `[rsp]`, and returns `exitCode`. -/
theorem main_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (argc argv exitCode : BitVec 64) (P Q : X86.SepProp) (internalStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hMainDef : pl.isUndefWeakTarget (.sym rustMainSym false) = false)
    (hIntDef : pl.isUndefWeakTarget (.sym langStartInternalSym false) = false)
    (hInternal : ∀ mainSlot : BitVec 64,
      FnSpecAt runCfg (pl.symAddr langStartInternalSym) ctx
        (langStartInternalFnSpec mainSlot (pl.atomAddr vtableAtom.id)
          ((argc.truncate 32).signExtend 64) argv 0#64 exitCode
          (X86.ptsToU64 mainSlot .full (pl.symAddr rustMainSym) ∗ P)
          (X86.ptsToU64 mainSlot .full (pl.symAddr rustMainSym) ∗ Q) internalStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr mainAtom.id) ctx
      (cMainFnSpec argc argv exitCode P Q internalStackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [cMainFnSpec] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr mainAtom.id
  let rsp0 := rb.readReg64 .rsp
  let sp := rsp0 - 8#64
  refine reaches_conseq (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      ⌜rb.readReg64 .rdi = argc ∧ rb.readReg64 .rsi = argv⌝ ∗
      (ctx ∗ tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
        X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ P)) (by
    have hlen := X86.extract_pers (X86.stackBytes_length_le rsp0 cap)
    have hva := X86.extract_pers (X86.stackBytes_va_bound (rsp := rsp0) (cap := cap) (by omega))
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono
          (X86.Entails.trans hlen (X86.sepConj_mono X86.Entails.rfl hva)) X86.Entails.rfl)))))) ?_
    dsimp only [rsp0]; sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun h264 => reaches_pure_elim fun hVa =>
    reaches_pure_elim fun ⟨hRdi, hRsi⟩ => ?_
  have hCapLeRsp : cap ≤ rsp0.toNat := rsp_ge_of_stackBytes_va hVa
  have hSpAlign : X86.rspAligned16 sp := X86.rspAlignedEntry_sub_frame hAlign (by decide) (by omega)
  have hSpGe8 : 8 ≤ sp.toNat := sub8_ge_of_le (by omega)
  have hClean : ∀ r' ∈ mainAtom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [mainAtom] at hr'
    rcases hr' with rfl | rfl | rfl <;> decide
  have hRelMain := X86.Entails.trans hCode
    (codeAtomLoaded_movq_imm32s (atom := mainAtom) (pl := pl) (off := 7)
      (pfx := [0x48#8, 0xc7#8, 0x04#8, 0x24#8])
      (r := { offset := 0xb, kind := .abs32s, target := .sym rustMainSym false, addend := 0 })
      (by decide) rfl rfl rfl hClean (by decide) (by decide) (by decide))
  have hRelVt := X86.Entails.trans hCode
    (codeAtomLoaded_mov_imm32 (atom := mainAtom) (pl := pl) (off := 0x12) (op := 0xbe#8)
      (r := { offset := 0x13, kind := .abs32, target := .atom vtableAtom.id 0, addend := 0 })
      (by decide) rfl rfl rfl hClean (by decide) (by decide) (by decide))
  have hRelCall := X86.Entails.trans hCode
    (codeAtomLoaded_call_plt32 (atom := mainAtom) (pl := pl) (off := 0x1a)
      (r := { offset := 0x1b, kind := .plt32, target := .sym langStartInternalSym false, addend := -4 })
      (by decide) rfl rfl rfl
      (fun r1 hr1 => ⟨fun h => absurd h (hClean r1 hr1).2.1, fun h => absurd h (hClean r1 hr1).2.2⟩)
      (by decide) (by decide) (by decide))
  refine extract_pure_from_ctx hRelMain fun hMainEq =>
    extract_pure_from_ctx hRelVt fun hVtEq =>
    extract_pure_from_ctx hRelCall fun hCallEq => ?_
  -- Step 1 (+0x00): `push rax` (`50`)
  have hc0 : ctx ⊢ X86.codeAt base [0x50#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 0) (len := 1) (by decide) (by decide))
    rwa [show pl.atomAddr mainAtom.id + BitVec.ofNat 64 0 = base by simp [base],
      show (mainAtom.bytes.drop 0).take 1 = [0x50#8] by decide] at h
  have hs0 := X86.step_push_reg64 (cfg := runCfg) (pc := base) (bs := [0x50#8]) (src := .rax) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  let rb1 := rb.writeReg64 .rsp sp
  have hSplit8 := X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 8) (by omega)
  refine reaches_conseq (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
          (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono hSplit8 X86.Entails.rfl))))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc0 hs0 ?_)
  -- Step 2 (+0x01): `mov rcx, rsi` (`48 89 f1`)
  have hc1 : ctx ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xf1#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 1) (len := 3) (by decide) (by decide))
  have hs1 := step_mov64_reg (cfg := runCfg) (pc := base + 1#64) (bs := [0x48#8, 0x89#8, 0xf1#8])
    (dst := .rcx) (src := .rsi) (rb := rb1) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb1_rsi : rb1.readReg64 .rsi = argv := hRsi
  rw [hrb1_rsi] at hs1
  let rb2 := rb1.writeReg64 .rcx argv
  rw [show base + BitVec.ofNat 64 [0x50#8].length = base + 1#64 by rfl]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1 hs1 ?_)
  -- Step 3 (+0x04): `movsxd rdx, edi` (`48 63 d7`)
  have hc4 : ctx ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x63#8, 0xd7#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 4) (len := 3) (by decide) (by decide))
  have hs4 := step_movsxd64_reg (cfg := runCfg) (pc := base + 4#64) (bs := [0x48#8, 0x63#8, 0xd7#8])
    (dst := .rdx) (src := .rdi) (rb := rb2) (hNoExt _) (by decide) (by decide) (by decide)
  have hrb2_rdi : rb2.readReg64 .rdi = argc := hRdi
  rw [hrb2_rdi] at hs4
  let rb3 := rb2.writeReg64 .rdx ((argc.truncate 32).signExtend 64)
  rw [show base + 1#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xf1#8].length = base + 4#64 by
    change base + 1#64 + 3#64 = base + 4#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc4 hs4 ?_)
  -- Step 4 (+0x07): `movq [rsp], rustMainSym`
  let wMain := X86.Obj.relocWord32 .abs32s (base + 7#64 + 4#64)
    (pl.codeTargetBase (.sym rustMainSym false)) 0
  have hMainSym : wMain.signExtend 64 = pl.symAddr rustMainSym := by
    have : pl.codeTargetBase (.sym rustMainSym false) = pl.symAddr rustMainSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hMainDef]
    rw [← this]; exact hMainEq
  have hs7 := step_store64_imm_ptsTo (cfg := runCfg) (pc := base + 7#64) (disp := 0#64)
    (vOld := rb.readReg64 .rax) (v := wMain.signExtend 64)
    (bs := [0x48#8, 0xc7#8, 0x04#8, 0x24#8] ++ X86.Obj.leBytes32 wMain)
    (base := .rsp) (rb := rb3) (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_movq_rsp0_imm32s wMain)
  have hrb3_rsp : rb3.readReg64 .rsp = sp := rfl
  rw [hrb3_rsp, BitVec.add_zero, hMainSym,
    show ([0x48#8, 0xc7#8, 0x04#8, 0x24#8] ++ X86.Obj.leBytes32 wMain).length = 8 by
      simp [X86.Obj.leBytes32]] at hs7
  rw [show base + 4#64 + BitVec.ofNat 64 [0x48#8, 0x63#8, 0xd7#8].length = base + 7#64 by
    change base + 4#64 + 3#64 = base + 7#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs7)) ?_)
  -- Step 5 (+0x0f): `mov rdi, rsp` (`48 89 e7`)
  have hcf : ctx ⊢ X86.codeAt (base + 0xf#64) [0x48#8, 0x89#8, 0xe7#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 0xf) (len := 3) (by decide) (by decide))
  have hsf := step_mov64_reg (cfg := runCfg) (pc := base + 0xf#64) (bs := [0x48#8, 0x89#8, 0xe7#8])
    (dst := .rdi) (src := .rsp) (rb := rb3) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb3_rsp] at hsf
  let rb4 := rb3.writeReg64 .rdi sp
  rw [show base + 7#64 + 8#64 = base + 0xf#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hcf hsf ?_)
  -- Step 6 (+0x12): `mov esi, vtableAtom` (`be <abs32>`)
  let wVt := X86.Obj.relocWord32 .abs32 (base + 0x12#64 + 1#64)
    (pl.codeTargetBase (.atom vtableAtom.id 0)) 0
  have hVtAddr : wVt.zeroExtend 64 = pl.atomAddr vtableAtom.id := by
    have : pl.codeTargetBase (.atom vtableAtom.id 0) = pl.atomAddr vtableAtom.id := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
        X86.ObjLink.LinkPlacement.isUndefWeakTarget]
    rw [← this]; exact hVtEq
  have hs12 := step_mov32_imm (cfg := runCfg) (pc := base + 0x12#64) (v := wVt.zeroExtend 64)
    (bs := 0xbe#8 :: X86.Obj.leBytes32 wVt) (dst := .rsi) (rb := rb4)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_mov_esi_imm32 wVt) (by bv_omega)
  rw [hVtAddr, show (0xbe#8 :: X86.Obj.leBytes32 wVt).length = 5 by simp [X86.Obj.leBytes32]] at hs12
  let rb5 := rb4.writeReg64 .rsi (pl.atomAddr vtableAtom.id)
  rw [show base + 0xf#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe7#8].length = base + 0x12#64 by
    change base + 0xf#64 + 3#64 = base + 0x12#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs12)) ?_)
  -- Step 7 (+0x17): `xor r8d, r8d` (`45 31 c0`)
  have hc17 : ctx ⊢ X86.codeAt (base + 0x17#64) [0x45#8, 0x31#8, 0xc0#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 0x17) (len := 3) (by decide) (by decide))
  have hs17 := step_xor32_self (cfg := runCfg) (pc := base + 0x17#64) (bs := [0x45#8, 0x31#8, 0xc0#8])
    (r := .r8) (rb := rb5) (hNoExt _) (by decide) (by decide) (by decide)
  rw [show base + 0x12#64 + 5#64 = base + 0x17#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc17 hs17 ?_)
  rw [X86.sepExists_sepConj_left, X86.sepExists_sepConj_right]
  refine reaches_exists_elim fun rb6 => ?_
  refine reaches_conseq (P' := ⌜X86Regs.agreeExcept 0#16 { af := true }
      ((rb5.writeReg64 .r8 0#64).setRFlags (X86.computeLogicFlags .D32 0#64 rb5.rflags.df).1) rb6⌝ ∗ _)
    (by sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun hAg6 => ?_
  have hrb6_get : ∀ r : Reg64, rb6.readReg64 r = (rb5.writeReg64 .r8 0#64).readReg64 r :=
    fun r => (hAg6.1 r (by simp)).symm
  have hrb6_rsp : rb6.readReg64 .rsp = sp := hrb6_get .rsp
  have hrb6_df : rb6.rflags.df = false := by
    have hfl := hAg6.2.2.1.2.2.2.2.2.2
    exact hfl.symm.trans hDf
  -- Step 8 (+0x1a): `call lang_start_internal` (`e8 <plt32>`)
  let dispCall := X86.Obj.relocWord32 .plt32 (base + 0x1a#64 + 1#64)
    (pl.codeTargetBase (.sym langStartInternalSym false)) (-4)
  have hCallTgt : base + 0x1a#64 + 5#64 + dispCall.signExtend 64 = pl.symAddr langStartInternalSym := by
    have : pl.codeTargetBase (.sym langStartInternalSym false) = pl.symAddr langStartInternalSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hIntDef]
    rw [← this]; exact hCallEq
  have hs1a := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0x1a#64)
    (disp := dispCall.signExtend 64) (bs := 0xe8#8 :: X86.Obj.leBytes32 dispCall)
    (ctx := ctx)
    (fnSpec := langStartInternalFnSpec sp (pl.atomAddr vtableAtom.id)
      ((argc.truncate 32).signExtend 64) argv 0#64 exitCode
      (X86.ptsToU64 sp .full (pl.symAddr rustMainSym) ∗ P)
      (X86.ptsToU64 sp .full (pl.symAddr rustMainSym) ∗ Q) internalStackNeed tls)
    (rb := rb6) (cap := cap - 8)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_call_rel_leBytes32 dispCall)
    (by simp [langStartInternalFnSpec, sysv6Cc, mkX86Cc]) (by rw [hrb6_rsp]; exact hSpAlign)
    (by rw [hrb6_rsp]; exact hSpGe8) hrb6_df (by change internalStackNeed + 8 ≤ cap - 8; omega)
    (by rw [show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32], hCallTgt]; exact hInternal sp)
  rw [hrb6_rsp, show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32]] at hs1a
  dsimp only [langStartInternalFnSpec] at hs1a
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hs1a
  have hrb6_args : rb6.readReg64 .rdi = sp ∧ rb6.readReg64 .rsi = pl.atomAddr vtableAtom.id ∧
      rb6.readReg64 .rdx = (argc.truncate 32).signExtend 64 ∧ rb6.readReg64 .rcx = argv ∧
      rb6.readReg64 .r8 = 0#64 :=
    ⟨hrb6_get .rdi, hrb6_get .rsi, hrb6_get .rdx, hrb6_get .rcx, hrb6_get .r8⟩
  rw [hrb6_args.1, hrb6_args.2.1, hrb6_args.2.2.1, hrb6_args.2.2.2.1, hrb6_args.2.2.2.2] at hs1a
  simp only [and_self, X86.pure_true, X86.emp_sepConj] at hs1a
  rw [show base + 0x17#64 + BitVec.ofNat 64 [0x45#8, 0x31#8, 0xc0#8].length = base + 0x1a#64 by
    change base + 0x17#64 + 3#64 = base + 0x1a#64; bv_omega]
  refine reaches_conseq (by
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (X86.sepConj_mono hdup X86.Entails.rfl) ?_
    sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs1a)) ?_)
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun rb7 => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun ⟨hrb7_rsp, hrb7_pres⟩ => ?_
  refine reaches_conseq (P' := ⌜readCallConvRets sysv6Cc rb7 = [.int .w64 exitCode]⌝ ∗
      (ctx ∗ X86.regsOwn rb7 ∗ X86.stackBytes sp (cap - 8) ∗
        X86.ptsToU64 sp .full (pl.symAddr rustMainSym) ∗ Q ∗ X86.retSlot rsp0 retAddr)) (by
    dsimp only [sysv6Cc, mkX86Cc]
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _)
                  (X86.Entails.trans (X86.sepConj_elim_right _ _)
                    (X86.Entails.trans (X86.sepConj_elim_right _ _)
                      (X86.Entails.trans (X86.sepConj_elim_right _ _)
                        (X86.Entails.trans (X86.sepConj_elim_right _ _)
                          (X86.Entails.trans (X86.sepConj_elim_right _ _)
                            (X86.sepConj_elim_right _ _))))))))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) ?_
  refine reaches_pure_elim fun hRet7 => ?_
  -- Step 9 (+0x1f): `pop rcx` (`59`)
  have hc1f : ctx ⊢ X86.codeAt (base + 0x1f#64) [0x59#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 0x1f) (len := 1) (by decide) (by decide))
  have hs1f := X86.step_pop_reg64 (cfg := runCfg) (pc := base + 0x1f#64) (bs := [0x59#8])
    (dst := .rcx) (rb := rb7) (q := .full) (v := pl.symAddr rustMainSym)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs1f
  rw [hrb7_rsp, show sp + 8#64 = rsp0 by dsimp only [sp]; bv_omega] at hs1f
  let rb8 := (rb7.writeReg64 .rsp rsp0).writeReg64 .rcx (pl.symAddr rustMainSym)
  rw [show base + 0x1a#64 + 5#64 = base + 0x1f#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc1f hs1f ?_)
  -- Rejoin 8-byte stack slot into `stackBytes rsp0 cap`.
  refine reaches_bupd (Q := ctx ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp0 retAddr ∗
      X86.stackBytes rsp0 cap ∗ Q) (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_elim_right _ _))) ?_
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ (X86.regsOwn rb8 ∗ X86.ptsToU64 sp .full (pl.symAddr rustMainSym)) ∗
        X86.stackBytes sp (cap - 8) ∗ Q ∗ X86.retSlot rsp0 retAddr) ⊢
      ((X86.stackBytes sp (cap - 8) ∗ X86.ptsToU64 sp .full (pl.symAddr rustMainSym)) ∗
        (ctx ∗ X86.regsOwn rb8 ∗ X86.retSlot rsp0 retAddr ∗ Q))) ?_
    refine X86.Entails.trans (X86.sepConj_mono (pop_rejoin_8 (by omega) h264) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))) ?_
  -- Step 10 (+0x20): `ret` (`c3`)
  have hc20 : ctx ⊢ X86.codeAt (base + 0x20#64) [0xc3#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := mainAtom) (pl := pl) (off := 0x20) (len := 1) (by decide) (by decide))
  have hs20 := X86.step_ret (cfg := runCfg) (pc := base + 0x20#64) (retAddr := retAddr)
    (rb := rb8) (q := .full) (hNoExt _)
  have hrb8_rsp : rb8.readReg64 .rsp = rsp0 := rfl
  dsimp only at hs20
  rw [hrb8_rsp, show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm] at hs20
  rw [show base + 0x1f#64 + BitVec.ofNat 64 [0x59#8].length = base + 0x20#64 by
    change base + 0x1f#64 + 1#64 = base + 0x20#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc20 hs20 ?_)
  let rb9 := rb8.writeReg64 .rsp (rsp0 + 8#64)
  have hRet9 : readCallConvRets sysv6Cc rb9 = [.int .w64 exitCode] := hRet7
  have hGprs := SysvPreserved.sysv_gprs lookup_sysv6Cc hrb7_pres
  have hPres : SysvPreserved sysv6Cc rb rb9 := by
    refine sysvPreserved_of_regs rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change rb7.rflags.df = rb.rflags.df; rw [hrb7_pres.2.1.trans hrb6_df, hDf]
    · exact hGprs.1.trans (hrb6_get .rbx)
    · exact hGprs.2.1.trans (hrb6_get .rbp)
    · exact hGprs.2.2.1.trans (hrb6_get .r12)
    · exact hGprs.2.2.2.1.trans (hrb6_get .r13)
    · exact hGprs.2.2.2.2.1.trans (hrb6_get .r14)
    · exact hGprs.2.2.2.2.2.trans (hrb6_get .r15)
  refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) (reaches_refl runCfg retAddr _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb9)
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [sysv6Cc, mkX86Cc] at hRet9
  rw [hRet9]
  exact X86.Entails.trans (by dsimp only [rsp0]; sep_perm)
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.pure_sepConj_intro_left rfl X86.Entails.rfl))))

end

end CaseStudies.Hashbrown.X86
