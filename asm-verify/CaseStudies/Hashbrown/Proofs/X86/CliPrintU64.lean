/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base

import CaseStudies.Hashbrown.Proofs.X86.StepHelpers
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 Proof of `hashbrown_cli::print_u64` (`CaseStudies.Hashbrown.Proofs.X86.CliPrintU64`)

Proves the 10-instruction, 45-byte `print_u64(v : u64)` CLI helper:
1. Allocates 24 bytes on the stack (`sub rsp, 0x18`),
2. Stores `v` at `[rsp]`, builds the 16-byte `core::fmt::rt::Argument` pair
   `(&v, <u64 as Display>::fmt)` at `[rsp + 8 .. rsp + 24)`,
3. Loads `rsi := rsp + 8` and `edi := &hashbrown_cli_bin_str1_1Atom` (`[0xc0, 0x01, 0x0a, 0x00]`),
4. Calls `std::io::stdio::_print`, reclaims the 24-byte stack frame, and returns.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86
open _root_.X86.Reaches (step_code_in_ctx bind_at)
open _root_.X86.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs roDataAtomLoaded_bounds)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped X86.SepNotation

public section

/-- Mangled symbol name for `<u64 as core::fmt::Display>::fmt` (`RustStdX86.displayUsizeSym`). -/
abbrev displayUsizeSym : String :=
  "_RNvXsd_NtNtNtCs9L9tuJX2du2_4core3fmt3num3impyNtB9_7Display3fmt"

/-- Read-only 4-byte format template atom referenced by `print_u64`. -/
abbrev printU64StrAtom : ObjDataAtom := hashbrown_cli_bin_str1_1Atom

/-- Format template bytes of `.rodata.str1.1` (`"{v}\n"` in Rust 1.98 `core::fmt::Arguments`). -/
@[expose] def printU64TemplateBytes : List (BitVec 8) := [0xc0#8, 0x01#8, 0x0a#8, 0x00#8]

/-- Extract the read-only 4-byte format template `[0xc0, 0x01, 0x0a, 0x00]` from
    `RODataAtomLoaded printU64StrAtom pl`. -/
theorem printU64StrAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded printU64StrAtom pl ⊢
      ⌜(pl.atomAddr printU64StrAtom.id).toNat + 4 ≤ 2 ^ 64⌝ ∗
      X86.ptsTo (pl.atomAddr printU64StrAtom.id) .discarded printU64TemplateBytes := by
  have h1 := roDataAtomLoaded_bounds printU64StrAtom pl
  have h2 := roDataAtomLoaded_noRelocs (atom := printU64StrAtom) (pl := pl) (by decide) (by decide)
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup (RODataAtomLoaded printU64StrAtom pl))) ?_
  refine X86.Entails.trans (X86.sepConj_mono h1 h2) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, hUb⟩ => ?_
  exact X86.pure_sepConj_intro_left (by change _ + 4 ≤ 2 ^ 48 at hUb; omega) X86.Entails.rfl

/-- Abstract `ABI.FnSpec` for `std::io::stdio::_print(templatePtr, argsPtr)` invoked with
    `templatePtr = pl.atomAddr printU64StrAtom.id` (`[0xc0, 0x01, 0x0a, 0x00]`) and a 16-byte
    `fmt::rt::Argument` at `argsPtr` pointing to `(valPtr, displayUsizeSym)` where `valPtr ↦ v`,
    transforming caller I/O state `P` into `Q`. -/
@[expose] def rustPrintU64FnSpec (pl : LinkPlacement) (valPtr argsPtr v : BitVec 64)
    (P Q : X86.SepProp) (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 aTmpl :: .int .w64 aArgs :: _ =>
          ⌜aTmpl = pl.atomAddr printU64StrAtom.id ∧ aArgs = argsPtr⌝ ∗
          X86.ptsTo (pl.atomAddr printU64StrAtom.id) .discarded printU64TemplateBytes ∗
          X86.ptsToU64 valPtr .full v ∗
          X86.ptsToU64 argsPtr .full valPtr ∗
          X86.ptsToU64 (argsPtr + 8#64) .full (pl.symAddr displayUsizeSym) ∗ P
        | _ => ⌜False⌝
      post := fun _ _ =>
        X86.ptsToU64 valPtr .full v ∗
        X86.ptsToU64 argsPtr .full valPtr ∗
        X86.ptsToU64 (argsPtr + 8#64) .full (pl.symAddr displayUsizeSym) ∗ Q }

/-- `ABI.FnSpec` for `hashbrown_cli::print_u64(v)`: transforms caller I/O state `P` to `Q`. -/
@[expose] def printU64FnSpec (v : BitVec 64) (P Q : X86.SepProp)
    (printStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Cc
  stackNeed := 32 + printStackNeed
  tls := tls
  spec :=
    { cc := ccSysv6
      pre := fun args => match args with
        | .int .w64 a0 :: _ => ⌜a0 = v⌝ ∗ P
        | _ => ⌜False⌝
      post := fun _ _ => Q }

/-- Concrete stdout decimal-formatting specialization of `printU64FnSpec`. -/
@[expose] def printU64StdoutFnSpec (v : BitVec 64) (oldOut : List (BitVec 8))
    (printStackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec :=
  printU64FnSpec v (X86.stdoutOwn oldOut)
    (X86.stdoutOwn (oldOut ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8])) printStackNeed tls

private theorem reclaim_24 (sp v0 v1 v2 : BitVec 64) :
    (X86.ptsToU64 sp .full v0 ∗ X86.ptsToU64 (sp + 8#64) .full v1 ∗
      X86.ptsToU64 (sp + 16#64) .full v2) ⊢ |==> X86.ptsToUninit sp 24 := by
  have h0 := X86.ptsTo_to_uninit (addr := sp) (bs := AsmCore.leBytes64 v0)
  have h1 := X86.ptsTo_to_uninit (addr := sp + 8#64) (bs := AsmCore.leBytes64 v1)
  have h2 := X86.ptsTo_to_uninit (addr := sp + 16#64) (bs := AsmCore.leBytes64 v2)
  change (X86.ptsTo sp .full (AsmCore.leBytes64 v0) ∗
    X86.ptsTo (sp + 8#64) .full (AsmCore.leBytes64 v1) ∗
    X86.ptsTo (sp + 16#64) .full (AsmCore.leBytes64 v2)) ⊢ _
  refine X86.Entails.trans (X86.sepConj_mono h0 (X86.sepConj_mono h1 h2)) ?_
  simp only [show (AsmCore.leBytes64 v0).length = 8 from rfl,
    show (AsmCore.leBytes64 v1).length = 8 from rfl,
    show (AsmCore.leBytes64 v2).length = 8 from rfl]
  refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.bupd_sepConj _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  have hj1 := X86.stackFrame_join_uninit_pair (base := sp + 8#64) (addr2 := sp + 16#64)
    (m := 8) (n := 8) (outSz := 16) (by bv_omega) rfl (by decide)
  have hj2 := X86.stackFrame_join_uninit_pair (base := sp) (addr2 := sp + 8#64)
    (m := 8) (n := 16) (outSz := 24) (by bv_omega) rfl (by decide)
  rw [hj1, hj2]; exact X86.Entails.rfl

private theorem split_24 (sp : BitVec 64) :
    X86.ptsToUninit sp 24 ⊢
      X86.ptsToUninit sp 8 ∗ X86.ptsToUninit (sp + 8#64) 8 ∗ X86.ptsToUninit (sp + 16#64) 8 := by
  have h1 := X86.stackFrame_split_step (base := sp) (nextAddr := sp + 8#64)
    (sz := 8) (cap := 24) (rem := 16) (by omega) rfl (by bv_omega)
  have h2 := X86.stackFrame_split_step (base := sp + 8#64) (nextAddr := sp + 16#64)
    (sz := 8) (cap := 16) (rem := 8) (by omega) rfl (by bv_omega)
  exact X86.Entails.trans h1 (X86.sepConj_mono X86.Entails.rfl h2)

private theorem extract_pure_from_ctx {cfg : X86.RunCfg} {pc : BitVec 64} {ctx R : X86.SepProp}
    [X86.SepPersistent ctx] {φ : Prop} {C : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : ctx ⊢ ⌜φ⌝ ∗ C) (hcont : φ → X86.Reaches cfg pc (ctx ∗ C ∗ R) post) :
    X86.Reaches cfg pc (ctx ∗ R) post :=
  reaches_conseq (P' := ⌜φ⌝ ∗ (ctx ∗ C ∗ R))
    (X86.Entails.trans (X86.sepConj_mono
      (X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono X86.Entails.rfl h))
      X86.Entails.rfl) (by sep_perm))
    (fun _ => X86.Entails.rfl) (reaches_pure_elim hcont)

/-- Placement-generic x86-64 proof of `hashbrown_cli::print_u64`, exposing the 8-byte stack
    alignment (`argsPtr &&& 1#64 = 0#64`) required by `std::io::stdio::_print`. -/
theorem print_u64_even_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (v : BitVec 64) (P Q : X86.SepProp) (printStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded printU64Atom pl)
    (hStr : ctx ⊢ RODataAtomLoaded printU64StrAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDispDef : pl.isUndefWeakTarget (.sym displayUsizeSym false) = false)
    (hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hPrint : ∀ valPtr argsPtr, argsPtr &&& 1#64 = 0#64 →
      FnSpecAt runCfg (pl.symAddr printSym) ctx
        (rustPrintU64FnSpec pl valPtr argsPtr v P Q printStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr printU64Atom.id) ctx (printU64FnSpec v P Q printStackNeed tls) := by
  intro rb retAddr cap hAlign hDf hCap
  dsimp only [printU64FnSpec] at hCap ⊢
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
  let base := pl.atomAddr printU64Atom.id
  let rsp0 := rb.readReg64 .rsp
  let sp := rsp0 - 24#64
  -- Extract `cap ≤ 2^64` and `24 ≤ rsp0.toNat` from `stackBytes` + `a0 = v` from pre.
  refine reaches_conseq (P' := ⌜cap ≤ 2 ^ 64⌝ ∗
      ⌜(rsp0 - BitVec.ofNat 64 cap).toNat + cap ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
      ⌜rb.readReg64 .rdi = v⌝ ∗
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
  have hcapLe : cap ≤ rsp0.toNat := by
    have hlim : X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    by_cases hle : cap ≤ rsp0.toNat
    · exact hle
    · have hwrap : (rsp0 - BitVec.ofNat 64 cap).toNat = 2 ^ 64 + rsp0.toNat - cap := by
        rw [BitVec.toNat_sub]; simp [Nat.mod_eq_of_lt (show cap < 2 ^ 64 by omega)]
        omega
      omega
  have hRspGe24 : 24 ≤ rsp0.toNat := by omega
  have hSpAlign16 : X86.rspAligned16 sp := X86.rspAlignedEntry_sub_frame hAlign (by decide) hRspGe24
  have hSpGe8 : 8 ≤ sp.toNat := by
    have hspToNat : sp.toNat = rsp0.toNat - 24 := by
      change (rsp0 - 24#64).toNat = _; rw [BitVec.toNat_sub]; simp; omega
    omega
  -- Extract relocation facts and template bytes from `ctx`.
  have hStrPts : ctx ⊢ ⌜(pl.atomAddr printU64StrAtom.id).toNat + 4 ≤ 2 ^ 64⌝ ∗
      X86.ptsTo (pl.atomAddr printU64StrAtom.id) .discarded printU64TemplateBytes :=
    X86.Entails.trans hStr (printU64StrAtom_ptsTo pl)
  have hClean : ∀ r' ∈ printU64Atom.relocs,
      r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld := by
    intro r' hr'; simp [printU64Atom, rNvCsbrTBXTtLVdp_13hashbrown_cli9print_u64Atom] at hr'
    rcases hr' with rfl | rfl | rfl <;> decide
  have hRelDisp := X86.Entails.trans hCode
    (codeAtomLoaded_movq_imm32s (atom := printU64Atom) (pl := pl) (off := 0x10)
      (pfx := [0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x10#8])
      (r := { offset := 0x15, kind := .abs32s, target := .sym displayUsizeSym false, addend := 0 })
      (by decide) rfl rfl rfl hClean (by decide) (by decide) (by decide))
  have hRelStr := X86.Entails.trans hCode
    (codeAtomLoaded_mov_imm32 (atom := printU64Atom) (pl := pl) (off := 0x1e) (op := 0xbf#8)
      (r := { offset := 0x1f, kind := .abs32, target := .atom printU64StrAtom.id 0, addend := 0 })
      (by decide) rfl rfl rfl hClean (by decide) (by decide) (by decide))
  have hRelCall := X86.Entails.trans hCode
    (codeAtomLoaded_call_plt32 (atom := printU64Atom) (pl := pl) (off := 0x23)
      (r := { offset := 0x24, kind := .plt32, target := .sym printSym false, addend := -4 })
      (by decide) rfl rfl rfl
      (fun r1 hr1 => ⟨fun h => absurd h (hClean r1 hr1).2.1, fun h => absurd h (hClean r1 hr1).2.2⟩)
      (by decide) (by decide) (by decide))
  -- Extract pure relocation equations + persistent code slices into the Lean context.
  refine extract_pure_from_ctx hRelDisp fun hDispEq =>
    extract_pure_from_ctx hRelStr fun hStrEq =>
    extract_pure_from_ctx hRelCall fun hCallEq =>
    extract_pure_from_ctx hStrPts fun _ => ?_
  -- Split 24-byte stack frame from `stackBytes rsp0 cap`.
  have hSplit24 := X86.Entails.trans (X86.stackBytes_split (rsp := rsp0) (cap := cap) (frame := 24) (by omega))
    (X86.sepConj_mono X86.Entails.rfl (split_24 sp))
  -- Step 1 (+0x00): `sub rsp, 0x18` (`48 83 ec 18`)
  have hc0 : ctx ⊢ X86.codeAt base [0x48#8, 0x83#8, 0xec#8, 0x18#8] := by
    have h := X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 0) (len := 4) (by decide) (by decide))
    rwa [show pl.atomAddr printU64Atom.id + BitVec.ofNat 64 0 = base by simp [base],
      show (printU64Atom.bytes.drop 0).take 4 = [0x48#8, 0x83#8, 0xec#8, 0x18#8] by decide] at h
  have hs0 := step_sub64_imm (cfg := runCfg) (pc := base) (imm := 24#64)
    (bs := [0x48#8, 0x83#8, 0xec#8, 0x18#8]) (dst := .rsp) (rb := rb)
    (hNoExt _) (by decide) (by decide) (by decide)
  let rb1 := (rb.writeReg64 .rsp sp).setRFlags (X86.computeSub .Q64 rsp0 24#64 false rb.rflags.df).2
  have hrb1_rsp : rb1.readReg64 .rsp = sp := rfl
  have hrb1_rdi : rb1.readReg64 .rdi = v := hRdi
  have hrb1_df : rb1.rflags.df = false := by simp [rb1, X86Regs.setRFlags, X86.computeSub, hDf]
  refine reaches_conseq (by
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
      (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
        (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
          (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hSplit24 X86.Entails.rfl)))))))))) ?_
    sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc0 hs0 ?_)
  -- Step 2 (+0x04): `mov [rsp], rdi` (`48 89 3c 24`)
  have hc4 : ctx ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x89#8, 0x3c#8, 0x24#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 4) (len := 4) (by decide) (by decide))
  have hs4 := step_store64_reg_uninit (cfg := runCfg) (pc := base + 4#64) (disp := 0#64)
    (bs := [0x48#8, 0x89#8, 0x3c#8, 0x24#8]) (base := .rsp) (src := .rdi) (rb := rb1)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb1_rsp, hrb1_rdi, BitVec.add_zero] at hs4
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc4 hs4 ?_)
  -- Step 3 (+0x08): `mov rax, rsp` (`48 89 e0`)
  have hc8 : ctx ⊢ X86.codeAt (base + 8#64) [0x48#8, 0x89#8, 0xe0#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 8) (len := 3) (by decide) (by decide))
  have hs8 := step_mov64_reg (cfg := runCfg) (pc := base + 8#64) (bs := [0x48#8, 0x89#8, 0xe0#8])
    (dst := .rax) (src := .rsp) (rb := rb1) (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb1_rsp] at hs8
  dsimp only [List.length_cons, List.length_nil]
  rw [show base + 4#64 + BitVec.ofNat 64 (0 + 1 + 1 + 1 + 1) = base + 8#64 by bv_omega]
  let rb2 := rb1.writeReg64 .rax sp
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc8 hs8 ?_)
  -- Step 4 (+0x0b): `mov [rsp + 8], rax` (`48 89 44 24 08`)
  have hcb : ctx ⊢ X86.codeAt (base + 0xb#64) [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 0xb) (len := 5) (by decide) (by decide))
  have hsb := step_store64_reg_uninit (cfg := runCfg) (pc := base + 0xb#64) (disp := 8#64)
    (bs := [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8]) (base := .rsp) (src := .rax) (rb := rb2)
    (hNoExt _) (by decide) (by decide) (by decide)
  have hrb2_rsp : rb2.readReg64 .rsp = sp := hrb1_rsp
  have hrb2_rax : rb2.readReg64 .rax = sp := rfl
  rw [hrb2_rsp, hrb2_rax] at hsb
  rw [show base + 8#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0xe0#8].length = base + 0xb#64 by
    change base + 8#64 + 3#64 = base + 0xb#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hcb hsb ?_)
  -- Step 5 (+0x10): `movq [rsp + 0x10], displayUsizeSym`
  let wDisp := X86.Obj.relocWord32 .abs32s (base + 0x10#64 + 5#64)
    (pl.codeTargetBase (.sym displayUsizeSym false)) 0
  have hDispSym : wDisp.signExtend 64 = pl.symAddr displayUsizeSym := by
    have : pl.codeTargetBase (.sym displayUsizeSym false) = pl.symAddr displayUsizeSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hDispDef]
    rw [← this]; exact hDispEq
  have hs10 := step_store64_imm_uninit (cfg := runCfg) (pc := base + 0x10#64) (disp := 0x10#64)
    (v := wDisp.signExtend 64) (bs := [0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x10#8] ++ X86.Obj.leBytes32 wDisp)
    (base := .rsp) (rb := rb2) (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_movq_rsp10_imm32s wDisp)
  rw [hrb2_rsp, hDispSym, show ([0x48#8, 0xc7#8, 0x44#8, 0x24#8, 0x10#8] ++ X86.Obj.leBytes32 wDisp).length = 9 by
    simp [X86.Obj.leBytes32]] at hs10
  rw [show base + 0xb#64 + BitVec.ofNat 64 [0x48#8, 0x89#8, 0x44#8, 0x24#8, 0x08#8].length = base + 0x10#64 by
    change base + 0xb#64 + 5#64 = base + 0x10#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs10)) ?_)
  -- Step 6 (+0x19): `lea rsi, [rsp + 8]` (`48 8d 74 24 08`)
  have hc19 : ctx ⊢ X86.codeAt (base + 0x19#64) [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x08#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 0x19) (len := 5) (by decide) (by decide))
  have hs19 := step_lea64_baseDisp (cfg := runCfg) (pc := base + 0x19#64) (disp := 8#64)
    (bs := [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x08#8]) (base := .rsp) (dst := .rsi) (rb := rb2)
    (hNoExt _) (by decide) (by decide) (by decide)
  rw [hrb2_rsp] at hs19
  let rb3 := rb2.writeReg64 .rsi (sp + 8#64)
  rw [show base + 0x10#64 + 9#64 = base + 0x19#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc19 hs19 ?_)
  -- Step 7 (+0x1e): `mov edi, printU64StrAtom` (`bf <abs32>`)
  let wStr := X86.Obj.relocWord32 .abs32 (base + 0x1e#64 + 1#64)
    (pl.codeTargetBase (.atom printU64StrAtom.id 0)) 0
  have hStrAddr : wStr.zeroExtend 64 = pl.atomAddr printU64StrAtom.id := by
    have : pl.codeTargetBase (.atom printU64StrAtom.id 0) = pl.atomAddr printU64StrAtom.id := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase,
        X86.ObjLink.LinkPlacement.isUndefWeakTarget]
    rw [← this]; exact hStrEq
  have hs1e := step_mov32_imm (cfg := runCfg) (pc := base + 0x1e#64) (v := wStr.zeroExtend 64)
    (bs := 0xbf#8 :: X86.Obj.leBytes32 wStr) (dst := .rdi) (rb := rb3)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_mov_edi_imm32 wStr) (by bv_omega)
  rw [hStrAddr, show (0xbf#8 :: X86.Obj.leBytes32 wStr).length = 5 by simp [X86.Obj.leBytes32]] at hs1e
  let rb4 := rb3.writeReg64 .rdi (pl.atomAddr printU64StrAtom.id)
  rw [show base + 0x19#64 + BitVec.ofNat 64 [0x48#8, 0x8d#8, 0x74#8, 0x24#8, 0x08#8].length = base + 0x1e#64 by
    change base + 0x19#64 + 5#64 = base + 0x1e#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs1e)) ?_)
  -- Step 8 (+0x23): `call std::io::stdio::_print` (`e8 <plt32>`)
  let dispCall := X86.Obj.relocWord32 .plt32 (base + 0x23#64 + 1#64)
    (pl.codeTargetBase (.sym printSym false)) (-4)
  have hCallTgt : base + 0x23#64 + 5#64 + dispCall.signExtend 64 = pl.symAddr printSym := by
    have : pl.codeTargetBase (.sym printSym false) = pl.symAddr printSym := by
      simp [X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase, hPrintDef]
    rw [← this]; exact hCallEq
  have hrb4_rsp : rb4.readReg64 .rsp = sp := hrb2_rsp
  have hrb4_df : rb4.rflags.df = false := hrb1_df
  have hArgsEven : (sp + 8#64) &&& 1#64 = 0#64 := by
    have hMod : sp.toNat % 16 = 0 := hSpAlign16
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl]
    omega
  have hPrintInst := hPrint sp (sp + 8#64) hArgsEven
  rw [← hCallTgt] at hPrintInst
  have hs23 := FnSpecAt.call_rel (runCfg := runCfg) (pc := base + 0x23#64)
    (disp := dispCall.signExtend 64) (bs := 0xe8#8 :: X86.Obj.leBytes32 dispCall)
    (ctx := ctx) (fnSpec := rustPrintU64FnSpec pl sp (sp + 8#64) v P Q printStackNeed tls)
    (rb := rb4) (cap := cap - 24)
    (hNoExt _) (by simp [X86.Obj.leBytes32]) (by simp [X86.Obj.leBytes32])
    (by simpa [X86.Obj.leBytes32] using decode_call_rel_leBytes32 dispCall)
    (by simp [rustPrintU64FnSpec, sysv6Cc, mkX86Cc]) (by rw [hrb4_rsp]; exact hSpAlign16)
    (by rw [hrb4_rsp]; exact hSpGe8) hrb4_df (by change printStackNeed + 8 ≤ cap - 24; omega)
    (by simpa [show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32]] using hPrintInst)
  rw [hrb4_rsp, show (0xe8#8 :: X86.Obj.leBytes32 dispCall).length = 5 by simp [X86.Obj.leBytes32]] at hs23
  dsimp only [rustPrintU64FnSpec] at hs23
  simp only [readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map] at hs23
  have hrb4_rdi : rb4.readReg64 .rdi = pl.atomAddr printU64StrAtom.id := rfl
  have hrb4_rsi : rb4.readReg64 .rsi = sp + 8#64 := rfl
  rw [hrb4_rdi, hrb4_rsi, show sp + 8#64 + 8#64 = sp + 16#64 by bv_omega] at hs23
  simp only [and_self, X86.pure_true, X86.emp_sepConj] at hs23
  rw [show base + 0x1e#64 + 5#64 = base + 0x23#64 by bv_omega]
  refine reaches_conseq (by
    have hdup := X86.Entails.of_eq (X86.pers_dup ctx)
    refine X86.Entails.trans (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono hdup X86.Entails.rfl)) ?_
    sep_perm) (fun _ => X86.Entails.rfl)
    (bind_at (reaches_conseq X86.Entails.rfl
      (fun _ => X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) (reaches_frame _ hs23)) ?_)
  rw [X86.sepExists_sepConj_left]
  refine reaches_exists_elim fun rb5 => ?_
  rw [X86.sepConj_assoc]
  refine reaches_pure_elim fun ⟨hrb5_rsp, hrb5_pres⟩ => ?_
  -- Drop unused persistent code/rodata duplicates from the frame, keeping `ctx` and `retSlot rsp0 retAddr`.
  refine reaches_conseq (P' :=
    ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes sp (cap - 24) ∗
      X86.ptsToU64 sp .full v ∗ X86.ptsToU64 (sp + 8#64) .full sp ∗
      X86.ptsToU64 (sp + 16#64) .full (pl.symAddr displayUsizeSym) ∗ Q) (by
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
  -- Reclaim 24-byte stack frame back into `stackBytes rsp0 cap`.
  refine reaches_bupd (Q :=
    ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes rsp0 cap ∗ Q) (by
    have hrec := reclaim_24 sp v sp (pl.symAddr displayUsizeSym)
    have hjoin := X86.stackBytes_join_entails (rsp := rsp0) (cap := cap) (frame := 24) (by omega) h264
    refine X86.Entails.trans (by sep_perm :
      (ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗ X86.stackBytes sp (cap - 24) ∗
        X86.ptsToU64 sp .full v ∗ X86.ptsToU64 (sp + 8#64) .full sp ∗
        X86.ptsToU64 (sp + 16#64) .full (pl.symAddr displayUsizeSym) ∗ Q) ⊢
      ((X86.ptsToU64 sp .full v ∗ X86.ptsToU64 (sp + 8#64) .full sp ∗
        X86.ptsToU64 (sp + 16#64) .full (pl.symAddr displayUsizeSym)) ∗
        (ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗
          X86.stackBytes sp (cap - 24) ∗ Q))) ?_
    refine X86.Entails.trans (X86.sepConj_mono hrec X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.Entails.trans (by sep_perm :
      (X86.ptsToUninit sp 24 ∗ ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗
        X86.stackBytes sp (cap - 24) ∗ Q) ⊢
      ((X86.stackBytes sp (cap - 24) ∗ X86.ptsToUninit sp 24) ∗
        (ctx ∗ X86.regsOwn rb5 ∗ X86.retSlot rsp0 retAddr ∗ Q))) ?_
    refine X86.Entails.trans (X86.sepConj_mono hjoin X86.Entails.rfl) (by sep_perm)) ?_
  -- Step 9 (+0x28): `add rsp, 0x18` (`48 83 c4 18`)
  have hc28 : ctx ⊢ X86.codeAt (base + 0x28#64) [0x48#8, 0x83#8, 0xc4#8, 0x18#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 0x28) (len := 4) (by decide) (by decide))
  have hs28 := step_add64_imm (cfg := runCfg) (pc := base + 0x28#64) (imm := 24#64)
    (bs := [0x48#8, 0x83#8, 0xc4#8, 0x18#8]) (dst := .rsp) (rb := rb5)
    (hNoExt _) (by decide) (by decide) (by decide)
  dsimp only at hs28
  rw [hrb5_rsp, show sp + 24#64 = rsp0 by dsimp only [sp]; bv_omega] at hs28
  let rb6 := (rb5.writeReg64 .rsp rsp0).setRFlags (X86.computeAdd .Q64 sp 24#64 false rb5.rflags.df).2
  rw [show base + 0x23#64 + 5#64 = base + 0x28#64 by bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl) (step_code_in_ctx hc28 hs28 ?_)
  -- Step 10 (+0x2c): `ret` (`c3`)
  have hc2c : ctx ⊢ X86.codeAt (base + 0x2c#64) [0xc3#8] :=
    X86.Entails.trans hCode
      (codeAtomLoaded_slice_noReloc (atom := printU64Atom) (pl := pl) (off := 0x2c) (len := 1) (by decide) (by decide))
  have hs2c := X86.step_ret (cfg := runCfg) (pc := base + 0x2c#64) (retAddr := retAddr)
    (rb := rb6) (q := .full) (hNoExt _)
  have hrb6_rsp : rb6.readReg64 .rsp = rsp0 := rfl
  dsimp only at hs2c
  rw [hrb6_rsp, show X86.ptsToU64 rsp0 .full retAddr = X86.retSlot rsp0 retAddr from
    (X86.retSlot_eq_ptsTo rsp0 retAddr).symm] at hs2c
  rw [show base + 0x28#64 + BitVec.ofNat 64 [0x48#8, 0x83#8, 0xc4#8, 0x18#8].length = base + 0x2c#64 by
    change base + 0x28#64 + 4#64 = base + 0x2c#64; bv_omega]
  refine reaches_conseq (by sep_perm) (fun _ => X86.Entails.rfl)
    (step_code_in_ctx hc2c hs2c ?_)
  -- Close postcondition with `SysvPreserved`
  let rb7 := rb6.writeReg64 .rsp (rsp0 + 8#64)
  have hGprs := SysvPreserved.sysv_gprs lookup_sysv6Cc hrb5_pres
  have hrb5_df : rb5.rflags.df = false := hrb5_pres.2.1.trans hrb4_df
  have hPres : SysvPreserved sysv6Cc rb rb7 := by
    refine sysvPreserved_of_regs rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change rb5.rflags.df = rb.rflags.df; rw [hrb5_df, hDf]
    · exact hGprs.1
    · exact hGprs.2.1
    · exact hGprs.2.2.1
    · exact hGprs.2.2.2.1
    · exact hGprs.2.2.2.2.1
    · exact hGprs.2.2.2.2.2
  refine reaches_conseq ?_ (fun _ => X86.Entails.rfl) (reaches_refl runCfg retAddr _)
  refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb7)
  exact X86.pure_sepConj_intro_left hPres (by dsimp only [rsp0]; sep_perm)

/-- Placement-generic x86-64 proof of `hashbrown_cli::print_u64`. -/
theorem print_u64_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (v : BitVec 64) (P Q : X86.SepProp) (printStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded printU64Atom pl)
    (hStr : ctx ⊢ RODataAtomLoaded printU64StrAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDispDef : pl.isUndefWeakTarget (.sym displayUsizeSym false) = false)
    (hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hPrint : ∀ valPtr argsPtr,
      FnSpecAt runCfg (pl.symAddr printSym) ctx
        (rustPrintU64FnSpec pl valPtr argsPtr v P Q printStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr printU64Atom.id) ctx (printU64FnSpec v P Q printStackNeed tls) :=
  print_u64_even_fnSpecAt v P Q printStackNeed hCode hStr hNoExt hDispDef hPrintDef
    (fun valPtr argsPtr _ => hPrint valPtr argsPtr)

/-- Concrete stdout specialization of `print_u64_fnSpecAt`. -/
theorem print_u64_stdout_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (v : BitVec 64) (oldOut : List (BitVec 8)) (printStackNeed : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded printU64Atom pl)
    (hStr : ctx ⊢ RODataAtomLoaded printU64StrAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hDispDef : pl.isUndefWeakTarget (.sym displayUsizeSym false) = false)
    (hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hPrint : ∀ valPtr argsPtr,
      FnSpecAt runCfg (pl.symAddr printSym) ctx
        (rustPrintU64FnSpec pl valPtr argsPtr v
          (X86.stdoutOwn oldOut)
          (X86.stdoutOwn (oldOut ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]))
          printStackNeed tls)) :
    FnSpecAt runCfg (pl.atomAddr printU64Atom.id) ctx
      (printU64StdoutFnSpec v oldOut printStackNeed tls) :=
  print_u64_fnSpecAt v (X86.stdoutOwn oldOut)
    (X86.stdoutOwn (oldOut ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]))
    printStackNeed hCode hStr hNoExt hDispDef hPrintDef hPrint

end

end CaseStudies.Hashbrown.X86
