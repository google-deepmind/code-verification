/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase

/-!
# Musl `syscall(SYS_gettid)` & `unix::Stderr` I/O Leaves (`Cli.LinkPanicHookIo`)

Verifies the syscall and `stderr` leaf contracts used by `std::panicking::default_hook` in
[LibsignalBinary](../../../README.md):
1. Musl `syscall(SYS_gettid = 178)` returning `SIM_TID = 1#64`,
2. Musl `write(2, buf, count)` appending up to `MAX_RW_COUNT` bytes to `stderrStream`,
3. `<unix::Stderr as io::Write>::write_all` multi-chunk loop,
4. `drop_glue<Result<(), io::Error>>` on `Ok(())` (`x0 = 0#64`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkPanicHookIo

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk CalleeSavedPreserved Dfrac Entails GotSlotFrozen MachineRegs
  Reaches SepPersistent SepProp StackBelow
  codeAt codeAtomLoaded_word_noReloc
  ptsTo ptsToUninit ptsTo_append regsOwn sbfm64_sxtw sepConj_elim_left sepConj_elim_right
  sepExists stderrStream svc0InstrWord
)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement relocSiteAt)
open VerifiedLibraries.MuslRust (
  syscallAtom syscallErrThreshold syscallRetOkSpec_frameX16
  syscallRetOkSpec_frameX30 syscall_cpAtom syscall_cp_cAtom
  syscall_retAtom syscall_ret_sym_fast_ok writeAtom
)
open VerifiedLibraries.RustStd (
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
)

attribute [local simp] syscallRetOkSpec_frameX16 syscallRetOkSpec_frameX30

/-! ## 1. Musl `syscall(SYS_gettid)` & `write(2, ...)` (`stderr`) -/

/-- Contract for `syscall(SYS_gettid = 178)` returning `SIM_TID` (`1#64`). -/
@[expose] def syscallGettidSpec : AbiSpec where
  stackNeed := 128
  pre := fun rb => ⌜rb.x0 = SYS_GETTID⌝
  post := fun _ rb' => ⌜rb'.x0 = SIM_TID⌝

@[local simp] theorem syscallGettidSpec_frameX16 : syscallGettidSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem syscallGettidSpec_frameX30 : syscallGettidSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_trans_at {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ Q))
    (h2 : Reaches onExit nextPc Q post) :
    Reaches onExit pc P post :=
  Reaches.trans h1 fun _ => Reaches.pure_left fun hpc => hpc ▸ h2

private theorem with_atom_svc {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {ctx Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hcode_ctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hk : (ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ Q) post := by
  have hw0 := Entails.trans hcode_ctx
    (codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) hoff_align hoff_bound hnone halign_atom)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode : ctx ⊢ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) := by
    rw [← hw]; exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

theorem syscall_gettid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded syscallAtom pl)
    (hret_code : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym : pl.symAddr "syscall" = pl.atomAddr syscallAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_ret : pl.veneerAt syscallAtom.id 0x50 = none) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx syscallGettidSpec := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [syscallGettidSpec]
  apply Reaches.mono_pre (P' := ⌜rb.x0 = SYS_GETTID⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 128))
    (by sep_perm)
  apply Reaches.pure_left; intro hx0
  have hret := AbiCallOk.mono_ctx hret_code (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  sym_stack_alloc 96
  sym_steps 19
  refine with_atom_svc syscallAtom 0x4c hcode fun hsvc halign => ?_
  let rbSvc := (let s := rb.sp - 96#64;
    { rb with x0 := rb.x1, x1 := rb.x2, x2 := rb.x3, x3 := rb.x4, x4 := rb.x5, x5 := rb.x6,
              x7 := 0xfffffff8#64, x8 := rb.x0, x9 := s + 48#64, x10 := rb.sp,
              x29 := s, sp := s })
  refine reaches_trans_at (nextPc := (pl.atomAddr syscallAtom.id + BitVec.ofNat 64 0x4c) + 4#64)
    (Q := ctx ∗ regsOwn { rbSvc with x0 := SIM_TID } ∗
      (StackBelow (rb.sp - 96#64) 32 ∗
        ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 16#64) .full (leBytes64 rb.sp ++ leBytes64 rb.sp) ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 (rb.sp - 96#64 + 48#64)) ∗
        ptsTo (rb.sp - 96#64 + 40#64) .full (leBytes32 0xfffffff8#32 ++ leBytes32 0#32) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
        ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x3 ++ leBytes64 rb.x4) ∗
        ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x5) ∗
        ptsTo (rb.sp - 96#64 + 88#64) .full (leBytes64 rb.x6))) ?_ ?_
  · refine Reaches.mono_pre (P' := (codeAt (pl.atomAddr syscallAtom.id + BitVec.ofNat 64 0x4c)
        (leBytes32 svc0InstrWord) ∗ regsOwn rbSvc) ∗
        (ctx ∗ StackBelow (rb.sp - 96#64) 32 ∗
          ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
          ptsTo (rb.sp - 96#64 + 16#64) .full (leBytes64 rb.sp ++ leBytes64 rb.sp) ∗
          ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 (rb.sp - 96#64 + 48#64)) ∗
          ptsTo (rb.sp - 96#64 + 40#64) .full (leBytes32 0xfffffff8#32 ++ leBytes32 0#32) ∗
          ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x1 ++ leBytes64 rb.x2) ∗
          ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x3 ++ leBytes64 rb.x4) ∗
          ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x5) ∗
          ptsTo (rb.sp - 96#64 + 88#64) .full (leBytes64 rb.x6)))
      (by sep_cancel; exact hsvc) ?_
    refine Reaches.mono_post (fun _ => by sep_perm)
      (Reaches.frame _ (Reaches.step_sys_tid halign (Or.inr (Or.inr hx0))))
  · have hpc : (pl.atomAddr syscallAtom.id + BitVec.ofNat 64 0x4c) + 4#64 =
        pl.atomAddr syscallAtom.id + 80#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpc]
    have hlt_ret : SIM_TID < syscallErrThreshold := by decide
    sym_call hret
    apply Reaches.assert_pure (φ := rb_ret.x0 = SIM_TID) (by sep_frame); intro _hx0_ret
    sym_steps
    sym_stack_free
    sym_ret

/-- Contract for `__syscall_cp(SYS_write, 2, buf, count, ...)` on `stderrStream errBytes`. -/
@[expose] def sccpWriteStderrSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
      (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x2 dq bs ∗ stderrStream errBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x2 dq bs ∗ stderrStream (errBytes ++ bs.take n)

@[local simp] theorem sccpWriteStderrSpec_frameX16 (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    (sccpWriteStderrSpec dq bs errBytes).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem sccpWriteStderrSpec_frameX30 (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    (sccpWriteStderrSpec dq bs errBytes).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Contract for Musl `write(2, buf, count)` appending up to `MAX_RW_COUNT` bytes to `stderrStream`. -/
@[expose] def muslStderrWriteSpec (dq : Dfrac) (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧
      rb.x2 < syscallErrThreshold ∧ (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
    ptsTo rb.x1 dq bs ∗ stderrStream errBytes
  post := fun rb rb' =>
    let n := min bs.length MAX_RW_COUNT
    ⌜rb'.x0 = BitVec.ofNat 64 n⌝ ∗
    ptsTo rb.x1 dq bs ∗ stderrStream (errBytes ++ bs.take n)

@[local simp] theorem muslStderrWriteSpec_frameX16 (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    (muslStderrWriteSpec dq bs errBytes).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem muslStderrWriteSpec_frameX30 (dq : Dfrac) (bs errBytes : List (BitVec 8)) :
    (muslStderrWriteSpec dq bs errBytes).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem sccp_write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx (sccpWriteStderrSpec dq bs errBytes) := by
  have hc_ok : AbiCallOk onExit (pl.symAddr "__syscall_cp_c") ctx
      (sccpWriteStderrSpec dq bs errBytes) := by
    rw [hsym_cp_c]; apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [sccpWriteStderrSpec]
    apply Reaches.mono_pre
      (P' := ⌜rb.x0 = 64#64 ∧ rb.x1.truncate 32 = 2#32 ∧ rb.x3.toNat = bs.length ∧
        (bs = [] → rb.x2.toNat ≤ USER_VA_LIMIT)⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ ptsTo rb.x2 dq bs ∗ stderrStream errBytes))
      (by sep_perm)
    apply Reaches.pure_left; rintro ⟨hx0, hx1, hlen, hzero⟩
    sym_steps
    refine with_atom_svc syscall_cp_cAtom 0x1c hcp_c fun hsvc halign => ?_
    let rbSvc : MachineRegs :=
      { rb with x0 := rb.x1, x1 := rb.x2, x2 := rb.x3, x3 := rb.x4,
                x4 := rb.x5, x5 := rb.x6, x8 := rb.x0 }
    let n := min bs.length MAX_RW_COUNT
    refine reaches_trans_at (nextPc := (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64)
      (Q := ctx ∗ regsOwn { rbSvc with x0 := BitVec.ofNat 64 n } ∗ StackBelow rb.sp 0 ∗
        ptsTo rb.x2 dq bs ∗ stderrStream (errBytes ++ bs.take n)) ?_ ?_
    · refine Reaches.mono_pre
        (P' := (codeAt (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) (leBytes32 svc0InstrWord) ∗
          regsOwn rbSvc ∗ ptsTo rbSvc.x1 dq bs ∗ stderrStream errBytes) ∗
          (ctx ∗ StackBelow rb.sp 0))
        (by sep_cancel; exact hsvc) ?_
      refine Reaches.mono_post (fun _ => by sep_perm)
        (Reaches.frame _ (Reaches.step_sys_write_stderr_clamped halign hx0 hx1 hlen hzero))
    · have hpc : (pl.atomAddr syscall_cp_cAtom.id + BitVec.ofNat 64 0x1c) + 4#64 =
          pl.atomAddr syscall_cp_cAtom.id + 32#64 := by rw [BitVec.add_assoc]; rfl
      rw [hpc]; sym_steps; sym_ret
  rw [hsym_cp]; intro rb cap hsp hcap
  have _ := hndef_cp_c
  sym_jump
  exact hc_ok rb cap hsp hcap

theorem write_stderr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hw : ctx ⊢ CodeAtomLoaded writeAtom pl)
    (hcp : ctx ⊢ CodeAtomLoaded syscall_cpAtom pl)
    (hcp_c : ctx ⊢ CodeAtomLoaded syscall_cp_cAtom pl)
    (hret_c : ctx ⊢ CodeAtomLoaded syscall_retAtom pl)
    (hsym_w : pl.symAddr "write" = pl.atomAddr writeAtom.id)
    (hsym_cp : pl.symAddr "__syscall_cp" = pl.atomAddr syscall_cpAtom.id)
    (hsym_cp_c : pl.symAddr "__syscall_cp_c" = pl.atomAddr syscall_cp_cAtom.id)
    (hndef_cp_c : pl.undefWeak "__syscall_cp_c" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_cp_c : pl.veneerAt syscall_cpAtom.id 0x00 = none)
    (hven_cp : pl.veneerAt writeAtom.id 0x28 = none)
    (hven_ret : pl.veneerAt writeAtom.id 0x30 = none) :
    AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq bs errBytes) := by
  rw [hsym_w]; apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [muslStderrWriteSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x0.truncate 32 = 2#32 ∧ rb.x2.toNat = bs.length ∧
      rb.x2 < syscallErrThreshold ∧ (bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes))
    (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hfd, hlen, _hcnt, hzero⟩
  have hcp_ok := sccp_write_stderr_sym_ok (onExit := onExit) dq bs errBytes hcp hcp_c
    hsym_cp hsym_cp_c hndef_cp_c hven_cp_c
  have hret_ok := AbiCallOk.mono_ctx hret_c (syscall_ret_sym_fast_ok (onExit := onExit) hsym_ret)
  let n := min bs.length MAX_RW_COUNT
  sym_stack_alloc 16
  sym_steps
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 2#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_call hcp_ok
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 n) (by sep_frame); intro hx0
  rw [hx0]; sym_steps; sym_stack_free
  have hlt_ret : BitVec.ofNat 64 n < syscallErrThreshold := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_right _ _)) (by decide)
  sym_call hret_ok

/-! ## 2. `<unix::Stderr as Write>::write_all` & `drop_glue<io::Result>` -/

/-- Contract for `<unix::Stderr as io::Write>::write_all(self : x0, bufPtr : x1, len : x2)`. -/
@[expose] def unixStderrWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs errBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsTo bufPtr dq bs ∗ stderrStream errBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)

@[local simp] theorem unixStderrWriteAllSpec_frameX16 (p : BitVec 64) (d : Dfrac) (b e : List (BitVec 8)) :
    (unixStderrWriteAllSpec p d b e).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem unixStderrWriteAllSpec_frameX30 (p : BitVec 64) (d : Dfrac) (b e : List (BitVec 8)) :
    (unixStderrWriteAllSpec p d b e).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

abbrev stderrWriteAllAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom

private def stderrStackSaved112 (rb : MachineRegs) : SepProp :=
  ptsToUninit (rb.sp - 112#64) 16 ∗
  ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem stp_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by rw [BitVec.add_assoc]; rfl
private theorem stp_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem stp_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem stp_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem unix_stderr_write_all_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (Q : SepProp) (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat) (hsp2 : rb2.sp = rb.sp - 112#64)
    (hcode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl)
    (hcs2 : CalleeSavedPreserved
      { rb with x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21, x22 := rb2.x22,
                x23 := rb2.x23, x24 := rb2.x24, x25 := rb2.x25, x26 := rb2.x26,
                x27 := rb2.x27, x28 := rb2.x28, x29 := rb2.x29, sp := rb.sp - 112#64 } rb2) :
    Reaches onExit (pl.atomAddr stderrWriteAllAtom.id + BitVec.ofNat 64 200)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ stderrStackSaved112 rb ∗ Q)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗ ⌜rb'.x0 = 0#64⌝ ∗ Q) := by
  dsimp only [stderrStackSaved112]
  have hrb2 : rb2 = { rb2 with sp := rb.sp - 112#64 } := by rw [← hsp2]
  conv => arg 3; rw [hrb2]
  sym_steps; sym_stack_free; sym_ret

private theorem unix_stderr_write_all_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hlen_err : bs.length < syscallErrThreshold.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl)
    (hven_write : pl.veneerAt stderrWriteAllAtom.id 0x64 = none)
    (hwrite : ∀ (s err : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq s err))
    (fuel : Nat) (acc rem : List (BitVec 8)) (rb1 : MachineRegs)
    (hbs_split : acc ++ rem = bs) (hrem_pos : 0 < rem.length) (hfuel : rem.length ≤ fuel)
    (hx0 : rb1.x0 = 2#64) (hx1 : rb1.x1 = bufPtr + BitVec.ofNat 64 acc.length)
    (hx2 : rb1.x2 = BitVec.ofNat 64 rem.length) (hx20 : rb1.x20 = BitVec.ofNat 64 rem.length)
    (hx21 : rb1.x21 = bufPtr + BitVec.ofNat 64 acc.length) (hsp1 : rb1.sp = rb.sp - 112#64)
    (hcs1 : CalleeSavedPreserved
      { rb with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x22 := rb1.x22,
                x23 := rb1.x23, x24 := rb1.x24, x25 := rb1.x25, x26 := rb1.x26,
                x27 := rb1.x27, x28 := rb1.x28, x29 := rb1.x29, sp := rb1.sp } rb1) :
    Reaches onExit (pl.atomAddr stderrWriteAllAtom.id + BitVec.ofNat 64 100)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 112#64) 32 ∗ stderrStackSaved112 rb ∗
        ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ acc))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
          ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs)) := by
  induction fuel generalizing acc rem rb1 with
  | zero => omega
  | succ fuel ih =>
    have hrb1 : rb1 = { rb1 with
        x0 := 2#64, x1 := bufPtr + BitVec.ofNat 64 acc.length,
        x2 := BitVec.ofNat 64 rem.length, x20 := BitVec.ofNat 64 rem.length,
        x21 := bufPtr + BitVec.ofNat 64 acc.length, sp := rb.sp - 112#64 } := by
      let mk6 (a b c d e f : BitVec 64) : MachineRegs :=
        { rb1 with x0 := a, x1 := b, x2 := c, x20 := d, x21 := e, sp := f }
      change mk6 rb1.x0 rb1.x1 rb1.x2 rb1.x20 rb1.x21 rb1.sp = mk6 _ _ _ _ _ _
      rw [hx0, hx1, hx2, hx20, hx21, hsp1]
    conv => arg 3; rw [hrb1]
    have hsp112 : (rb.sp - 112#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; exact hsp_bound)]
      change (rb.sp.toNat - 112) % 16 = 0; omega
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hmax_pos : 0 < MAX_RW_COUNT := by decide
    have hacc_rem_len : acc.length + rem.length = bs.length := by rw [← List.length_append, hbs_split]
    have hbs_u64 : bs.length < 2 ^ 64 := by
      have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
      omega
    have hacc_u64 : acc.length < 2 ^ 64 := by omega
    have hrem_u64 : rem.length < 2 ^ 64 := by omega
    have hrem_err : rem.length < syscallErrThreshold.toNat := by omega
    have hacc_toNat : (BitVec.ofNat 64 acc.length).toNat = acc.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_u64]
    have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_u64]
    have hrem_lt_thr : BitVec.ofNat 64 rem.length < syscallErrThreshold := by
      rw [BitVec.lt_def, hrem_toNat]; exact hrem_err
    have hvac : rem = [] → (bufPtr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT := by
      intro h; rw [h] at hrem_pos; cases hrem_pos
    have hsplit_pts : ptsTo bufPtr dq bs =
        (ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem) := by
      rw [← hbs_split]; exact ptsTo_append (by omega)
    conv => arg 3; rw [hsplit_pts]
    sym_call (hwrite rem (errBytes ++ acc))
    have hcs_w := hcs
    have hn_pos : 0 < min rem.length MAX_RW_COUNT := by omega
    have hn_le : min rem.length MAX_RW_COUNT ≤ rem.length := Nat.min_le_left _ _
    have hn_u64 : min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
    have hn_toNat : (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)).toNat = min rem.length MAX_RW_COUNT := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_u64]
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)) (by sep_frame)
    intro hret_w; sym_steps; sym_branch hcmn
    · exfalso; rw [hret_w] at hcmn
      have hv := congrArg BitVec.toNat (eq_of_beq hcmn)
      rw [BitVec.toNat_add, hn_toNat] at hv
      have hlt64 : min rem.length MAX_RW_COUNT + 1 < 2 ^ 64 := by
        have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      change (min rem.length MAX_RW_COUNT + 1) % 2 ^ 64 = 0 at hv
      rw [Nat.mod_eq_of_lt hlt64] at hv; omega
    · sym_branch hcbz0
      · exfalso; rw [hret_w] at hcbz0
        have hv := congrArg BitVec.toNat (eq_of_beq hcbz0)
        rw [hn_toNat] at hv; change min rem.length MAX_RW_COUNT = 0 at hv; omega
      · sym_steps; sym_branch hlo
        · exfalso; rw [hret_w, decide_eq_true_eq, BitVec.lt_def, hrem_toNat, hn_toNat] at hlo; omega
        · have hsub_rem :
              BitVec.ofNat 64 rem.length - BitVec.ofNat 64 (min rem.length MAX_RW_COUNT) =
                BitVec.ofNat 64 (rem.length - min rem.length MAX_RW_COUNT) := by
            apply BitVec.eq_of_toNat_eq
            have hd_u64 : rem.length - min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn_toNat, hrem_toNat]; exact hn_le),
              hrem_toNat, hn_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_u64]
          sym_steps; sym_branch hdone
          · rw [hret_w, hsub_rem] at hdone
            have hd0 : rem.length - min rem.length MAX_RW_COUNT = 0 := by
              have hv := congrArg BitVec.toNat (eq_of_beq hdone)
              have hd_u64 : rem.length - min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_u64] at hv; exact hv
            have hn_eq_rem : min rem.length MAX_RW_COUNT = rem.length := by omega
            have herr_eq : (errBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) = errBytes ++ bs := by
              rw [hn_eq_rem, List.take_length, List.append_assoc, hbs_split]
            refine Reaches.mono_pre ?hpre_ep
              (unix_stderr_write_all_epilogue (ptsTo bufPtr dq bs ∗ stderrStream (errBytes ++ bs))
                rb ?rb_ep hsp hsp_bound ?hsp_ep hcode ?hcs_ep)
            case hpre_ep =>
              rw [hsplit_pts, ← herr_eq]
              sep_cancel; exact sepConj_elim_right _ _
            case hsp_ep => rfl
            case hcs_ep =>
              exact {
                d8_eq := hcs_w.d8_eq.trans hcs1.d8_eq
                d9_eq := hcs_w.d9_eq.trans hcs1.d9_eq
                d10_eq := hcs_w.d10_eq.trans hcs1.d10_eq
                d11_eq := hcs_w.d11_eq.trans hcs1.d11_eq
                d12_eq := hcs_w.d12_eq.trans hcs1.d12_eq
                d13_eq := hcs_w.d13_eq.trans hcs1.d13_eq
                d14_eq := hcs_w.d14_eq.trans hcs1.d14_eq
                d15_eq := hcs_w.d15_eq.trans hcs1.d15_eq }
          · rw [hret_w, hsub_rem] at hdone
            have hd_pos : 0 < rem.length - min rem.length MAX_RW_COUNT := by
              cases hdz : rem.length - min rem.length MAX_RW_COUNT with
              | zero => rw [hdz] at hdone; simp at hdone
              | succ _ => omega
            sym_steps
            let acc' := acc ++ rem.take (min rem.length MAX_RW_COUNT)
            let rem' := rem.drop (min rem.length MAX_RW_COUNT)
            have hacc'_len : acc'.length = acc.length + min rem.length MAX_RW_COUNT := by
              change (acc ++ rem.take (min rem.length MAX_RW_COUNT)).length = _
              rw [List.length_append, List.length_take]; omega
            have hrem'_len : rem'.length = rem.length - min rem.length MAX_RW_COUNT := List.length_drop
            have hptr_next :
                bufPtr + BitVec.ofNat 64 acc.length + rb_ret.x0 =
                  bufPtr + BitVec.ofNat 64 acc'.length := by
              rw [hret_w, hacc'_len, BitVec.add_assoc]
              congr 1; apply BitVec.eq_of_toNat_eq
              have hsum_u64 : acc.length + min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
              rw [BitVec.toNat_add, hacc_toNat, hn_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hsum_u64]
            have hcnt_next :
                BitVec.ofNat 64 rem.length - rb_ret.x0 = BitVec.ofNat 64 rem'.length := by
              rw [hret_w, hsub_rem, ← hrem'_len]
            refine Reaches.mono_pre ?hpre_ih
              (ih acc' rem' ?rb_next
                (by change (acc ++ rem.take _) ++ rem.drop _ = bs
                    rw [List.append_assoc, List.take_append_drop, hbs_split])
                (by rw [hrem'_len]; exact hd_pos)
                (by rw [hrem'_len]; omega)
                ?hx0_ih ?hx1_ih ?hx2_ih ?hx20_ih ?hx21_ih ?hsp_ih ?hcs_ih)
            case hpre_ih =>
              have herr_assoc :
                  (errBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) = errBytes ++ acc' :=
                List.append_assoc _ _ _
              rw [hsplit_pts, herr_assoc]
              sep_cancel; exact sepConj_elim_right _ _
            case hx0_ih => rfl
            case hx1_ih => exact hptr_next
            case hx2_ih => exact hcnt_next
            case hx20_ih => exact hcnt_next
            case hx21_ih => exact hptr_next
            case hsp_ih => rfl
            case hcs_ih =>
              exact {
                d8_eq := hcs_w.d8_eq.trans hcs1.d8_eq
                d9_eq := hcs_w.d9_eq.trans hcs1.d9_eq
                d10_eq := hcs_w.d10_eq.trans hcs1.d10_eq
                d11_eq := hcs_w.d11_eq.trans hcs1.d11_eq
                d12_eq := hcs_w.d12_eq.trans hcs1.d12_eq
                d13_eq := hcs_w.d13_eq.trans hcs1.d13_eq
                d14_eq := hcs_w.d14_eq.trans hcs1.d14_eq
                d15_eq := hcs_w.d15_eq.trans hcs1.d15_eq }

theorem unix_stderr_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs errBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stderrWriteAllAtom pl)
    (hgot_osf : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hven_write : pl.veneerAt stderrWriteAllAtom.id 0x64 = none)
    (hwrite : ∀ (s err : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStderrWriteSpec dq s err)) :
    AbiCallOk onExit (pl.atomAddr stderrWriteAllAtom.id) ctx
      (unixStderrWriteAllSpec bufPtr dq bs errBytes) := by
  have _ := hgot_osf
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [unixStderrWriteAllSpec]
  apply Reaches.mono_pre
    (P' := ⌜rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗ ptsTo bufPtr dq bs ∗ stderrStream errBytes))
    (by sep_perm)
  apply Reaches.pure_left; rintro ⟨hx1, hx2, _hbuf_bound, hlen_err⟩
  subst hx1
  have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
  have hlen_u64 : bs.length < 2 ^ 64 := by
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  sym_stack_alloc 112
  sym_steps
  simp only [stp_off_48, stp_off_64, stp_off_80, stp_off_96, hx2]
  sym_branch hcbz_init
  · have hbs_nil : bs = [] := by
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by
        have h := congrArg BitVec.toNat (eq_of_beq hcbz_init)
        simpa using h
      rw [hlen_toNat] at hz
      exact List.eq_nil_of_length_eq_zero hz
    subst hbs_nil
    refine Reaches.mono_pre ?hpre0
      (unix_stderr_write_all_epilogue (ptsTo rb.x1 dq [] ∗ stderrStream (errBytes ++ []))
        rb ?rb0 hsp hsp_bound ?hsp0 hcode ?hcs0)
    case hpre0 =>
      dsimp only [stderrStackSaved112]
      simp only [List.append_nil]
      sep_cancel; exact sepConj_elim_right _ _
    case hsp0 => rfl
    case hcs0 => exact {}
  · have hbs_pos : 0 < bs.length := by
      cases hlen0 : bs.length with
      | zero => rw [hlen0] at hcbz_init; simp at hcbz_init
      | succ _ => omega
    sym_steps
    refine Reaches.mono_pre ?hpre1
      (unix_stderr_write_all_loop rb.x1 dq bs errBytes rb hsp hsp_bound hlen_err
        hcode hven_write hwrite bs.length [] bs ?rb_init
        rfl hbs_pos (Nat.le_refl _)
        ?hx0_1 ?hx1_1 ?hx2_1 ?hx20_1 ?hx21_1 ?hsp_1 ?hcs_1)
    case hpre1 =>
      dsimp only [stderrStackSaved112]
      simp only [List.append_nil]
      sep_cancel; exact sepConj_elim_right _ _
    case hx0_1 => rfl
    case hx1_1 => exact (BitVec.add_zero rb.x1).symm
    case hx2_1 => rfl
    case hx20_1 => rfl
    case hx21_1 => exact (BitVec.add_zero rb.x1).symm
    case hsp_1 => rfl
    case hcs_1 => exact {}

/-- Contract for `drop_glue<Result<(), io::Error>>(x0 = 0#64)` (`Ok(())` fast path: `cbz x0, #72; ret`). -/
@[expose] def dropIoResultOkSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = 0#64⌝
  post := fun _ _ => ⌜True⌝

@[local simp] theorem dropIoResultOkSpec_frameX16 : dropIoResultOkSpec.FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
@[local simp] theorem dropIoResultOkSpec_frameX30 : dropIoResultOkSpec.FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem drop_io_result_ok_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id)
      ctx dropIoResultOkSpec := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [dropIoResultOkSpec]
  apply Reaches.mono_pre (P' := ⌜rb.x0 = 0#64⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0))
    (by sep_perm)
  apply Reaches.pure_left; intro hx0
  sym_branch h0
  · sym_ret
  · rw [hx0] at h0; simp at h0

end LibsignalBinary.Proofs.Cli.LinkPanicHookIo
