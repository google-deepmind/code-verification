/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslX86.Proofs.Spec
import VerifiedLibraries.MuslX86.Proofs.StepHelpers
import VerifiedLibraries.MuslX86.Proofs.Leaves

/-!
# Musl x86-64 Process Termination Proofs (`VerifiedLibraries.MuslX86.Proofs.Exit`)

Proves `ExitTerminatesAt` for stock x86-64 musl 1.2.5 `_Exit` (`exit_exitAtom`) and
`exit` (`exitAtom` calling `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, `_Exit`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslX86

open AtomSep (Dfrac)
open X86 X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.MuslX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Stack-Bound & Alignment Helpers -/

/-- Any `X86.stackBytes rsp cap` entails `cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64` (no user hypotheses). -/
theorem stackBytes_cap_le_rsp (rsp : BitVec 64) (cap : Nat) :
    X86.stackBytes rsp cap ⊢ ⌜cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64⌝ := by
  by_cases h0 : cap = 0
  · subst h0
    rw [X86.stackBytes_zero]
    exact X86.pure_intro ⟨Nat.zero_le _, by decide⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero h0
    refine X86.Entails.trans (X86.extract_pers (X86.stackBytes_length_le rsp cap)) ?_
    refine X86.pure_sepConj_elim_left fun h264 => ?_
    refine X86.Entails.trans (X86.stackBytes_va_bound hpos) ?_
    refine X86.pure_elim fun hva => X86.pure_intro ⟨?_, h264⟩
    have hlim : X86.X86_USER_VA_LIMIT.toNat < 2 ^ 64 := by decide
    have hlt := rsp.isLt
    have hsub : (rsp - BitVec.ofNat 64 cap).toNat =
        (2 ^ 64 - cap % 2 ^ 64 + rsp.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hcapLt : cap < 2 ^ 64 := by omega
    have hmod : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt hcapLt
    rw [hmod] at hsub
    by_cases hle : cap ≤ rsp.toNat
    · exact hle
    · have hwrap : (2 ^ 64 - cap + rsp.toNat) % 2 ^ 64 = 2 ^ 64 - cap + rsp.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hwrap] at hsub
      omega

theorem reaches_stackBytes_bounds {cfg : RunCfg} {pc rsp : BitVec 64} {cap : Nat}
    {R : X86.SepProp} {post : BitVec 64 → X86.SepProp}
    (h : cap ≤ rsp.toNat → cap ≤ 2 ^ 64 → X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post) :
    X86.Reaches cfg pc (X86.stackBytes rsp cap ∗ R) post := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _
    (X86.extract_pers (stackBytes_cap_le_rsp rsp cap))) ?_
  rw [X86.sepConj_assoc]
  exact X86.reaches_pure_elim fun hb => h hb.1 hb.2

theorem dup_pers_pre {cfg : RunCfg} {pc : BitVec 64} {P Q R : X86.SepProp} [X86.SepPersistent Q]
    {post : BitVec 64 → X86.SepProp}
    (hpre : P ⊢ Q ∗ R)
    (hk : X86.Reaches cfg pc (Q ∗ Q ∗ R) post) :
    X86.Reaches cfg pc P post := by
  rw [← X86.pers_dup_left Q R] at hk
  exact X86.Reaches.mono_pre hpre hk

theorem step_bind_exists_pure {cfg : RunCfg} {pc pcNext : BitVec 64} {α : Type}
    {C Csub P F : X86.SepProp} {p : α → Prop} {Q : α → X86.SepProp} {P0 : X86.SepProp}
    {post : BitVec 64 → X86.SepProp} [X86.SepPersistent C]
    (hc : C ⊢ Csub)
    (hstep : X86.Reaches cfg pc (Csub ∗ P) (fun pc' => ⌜pc' = pcNext⌝ ∗ ∃ₛ x : α, ⌜p x⌝ ∗ Q x))
    (hpre : P0 ⊢ C ∗ P ∗ F)
    (hk : ∀ x : α, p x → X86.Reaches cfg pcNext (C ∗ Q x ∗ F) post) :
    X86.Reaches cfg pc P0 post := by
  refine step_bind hc hstep hpre ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ ((∃ₛ x : α, ⌜p x⌝ ∗ Q x) ∗ (C ∗ F))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.reaches_exists_elim fun x => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (⌜p x⌝ ∗ (C ∗ Q x ∗ F))) ?_
  exact X86.reaches_pure_elim (hk x)

private theorem codeAt_subslice_eq {base : BitVec 64} {bs sub : List (BitVec 8)}
    {off len : Nat} (hsub : off + len ≤ bs.length) (h264 : bs.length ≤ 2 ^ 64)
    (heq : (bs.drop off).take len = sub) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact ProofLib.X86.Lowering.codeAt_subslice hsub h264

private theorem codeAt_atom_noReloc_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice sub : List (BitVec 8)} (hreal : codeAtomRealizesSlice atom pl slice = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) (heq : (atom.bytes.drop off).take len = sub) :
    X86.codeAt (pl.atomAddr atom.id) slice ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) sub := by
  rw [← heq]; exact codeAt_atom_slice_of_noReloc hreal hno hoff

private theorem bv64_sub_sub_8 (x : BitVec 64) (k : Nat) :
    x - BitVec.ofNat 64 k - 8#64 = x - BitVec.ofNat 64 (k + 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_toNat_sub_of_le {x : BitVec 64} {k : Nat} (hle : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  have hlt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]
  omega

private theorem truncate32_zeroExtend64 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

/-! ## 2. `_Exit` (`exit_exitAtom`) -/

/-- `_Exit(code)` terminates the process via `exit_group(signExtend64 (code.truncate 32))`. -/
theorem exit_exit_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement} :
    ExitTerminatesAt onExit oom onFault
      (pl.atomAddr exit_exitAtomId) (CodeAtomLoaded exit_exitAtom pl) 16 := by
  intro rb retAddr cap outBs errBs qFs entries post _ _ hcap hexit
  have h8 : 8 ≤ cap := by omega
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr exit_exitAtomId
  let rsp := rb.readReg64 .rsp
  let rsp1 := rsp - 8#64
  have hcodeAll : CodeAtomLoaded exit_exitAtom pl ⊢ X86.codeAt base exit_exitAtom.bytes :=
    codeAtomLoaded_bytes_noReloc rfl
  have hc0 : X86.codeAt base exit_exitAtom.bytes ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_subslice_eq (base := base) (bs := exit_exitAtom.bytes)
      (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base exit_exitAtom.bytes ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_subslice_eq (base := base) (bs := exit_exitAtom.bytes) (off := 1) (len := 3)
      (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base exit_exitAtom.bytes ⊢ X86.codeAt (base + 4#64) [0x48#8, 0x63#8, 0xff#8] :=
    codeAt_subslice_eq (base := base) (bs := exit_exitAtom.bytes) (off := 4) (len := 3)
      (by decide) (by decide) (by decide)
  have hc7 : X86.codeAt base exit_exitAtom.bytes ⊢
      X86.codeAt (base + 7#64) [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] :=
    codeAt_subslice_eq (base := base) (bs := exit_exitAtom.bytes) (off := 7) (len := 5)
      (by decide) (by decide) (by decide)
  have hc12 : X86.codeAt base exit_exitAtom.bytes ⊢ X86.codeAt (base + 12#64) X86.Reaches.syscallBytes :=
    codeAt_subslice_eq (base := base) (bs := exit_exitAtom.bytes) (off := 12) (len := 2)
      (by decide) (by decide) (by decide)
  refine X86.Reaches.mono_pre (X86.sepConj_mono_left _ hcodeAll) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_cap fun h264 => ?_
  refine split_stackBytes_pre h8 h264 ?_
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb2) := by
    have hr1 : rb1.readReg64 .rsp = rsp1 := rfl
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [hr1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 4: movsxd rdi, edi
  let codeExt := ((rb.readReg64 .rdi).truncate 32).signExtend 64
  let rb3 := rb2.writeReg64 .rdi codeExt
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x48#8, 0x63#8, 0xff#8] ∗ X86.regsOwn rb2)
      (fun pc' => ⌜pc' = base + 7#64⌝ ∗ X86.regsOwn rb3) := by
    have hr2 : rb2.readReg64 .rdi = rb.readReg64 .rdi := rfl
    have h := step_movsxd_reg64_reg32 (cfg := cfg) (pc := base + 4#64)
      (bs := [0x48#8, 0x63#8, 0xff#8]) (dst := .rdi) (src := .rdi)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hr2] at h; simpa [rb3, codeExt, bv64_add_ofNat] using h
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- 7: mov eax, 0xe7 (__NR_exit_group)
  let rb4 := rb3.writeReg64 .rax 0xe7#64
  have hs3 : X86.Reaches cfg (base + 7#64)
      (X86.codeAt (base + 7#64) [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8] ∗ X86.regsOwn rb3)
      (fun pc' => ⌜pc' = base + 12#64⌝ ∗ X86.regsOwn rb4) := by
    have h := step_mov_reg32_imm (cfg := cfg) (pc := base + 7#64)
      (bs := [0xb8#8, 0xe7#8, 0x00#8, 0x00#8, 0x00#8]) (dst := .rax) (imm := 0xe7#64)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc7 hs3 (by sep_perm) ?_
  -- 12: syscall (exit_group)
  have hnr : rb4.regs.get .rax = X86.__NR_exit_group := by
    simp [rb4, X86.__NR_exit_group, X86Regs.writeReg64, RegFile.get, RegFile.set]
  have hrdi : rb4.regs.get .rdi = codeExt := by
    simp [rb4, rb3, X86Regs.writeReg64, RegFile.get, RegFile.set]
  have hsys := X86.Reaches.step_syscall_exit_group (onExit := onExit) (oom := oom)
    (onFault := onFault) (pc := base + 12#64) (rb := rb4) (outBs := outBs) (errBs := errBs)
    (qFs := qFs) (entries := entries) (post := post) hnr (by rw [hrdi]; exact hexit)
  refine X86.Reaches.mono_pre ?_ hsys
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.codeAt base exit_exitAtom.bytes ∗ X86.regsOwn rb4 ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _)) ?_
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  exact X86.sepConj_mono_left _ hc12

/-! ## 3. `exit` (`exitAtom`) -/

/-- Loaded code bundle required by `exitAtom` (`exit`). -/
@[expose] def exitCodeBundle (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded exitAtom pl ∗
  CodeAtomLoaded funcs_on_exitAtom pl ∗
  CodeAtomLoaded libc_exit_finiAtom pl ∗
  CodeAtomLoaded exit_exitAtom pl

instance sepPersistent_exitCodeBundle (pl : LinkPlacement) :
    X86.SepPersistent (exitCodeBundle pl) := by
  unfold exitCodeBundle; infer_instance

/-- `exit(code)` runs `__funcs_on_exit`, `__libc_exit_fini`, `__stdio_exit`, and terminates
    via `_Exit(code)`. -/
theorem exit_terminates {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop} {pl : LinkPlacement}
    (hpl : MuslX86ExitPlacement pl) :
    ExitTerminatesAt onExit oom onFault
      (pl.atomAddr exitAtomId) (exitCodeBundle pl) 96 := by
  intro rb retAddr cap outBs errBs qFs entries post halign hdf hcap hexit
  let cfg := pureMemCfg onExit oom onFault
  have hext : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  let base := pl.atomAddr exitAtom.id
  let rsp := rb.readReg64 .rsp
  -- Extract `cap ≤ rsp.toNat ∧ cap ≤ 2 ^ 64` from `stackBytes`.
  dsimp only [exitCodeBundle]
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine reaches_stackBytes_bounds fun hcapRsp h264 => ?_
  -- Open `CodeAtomLoaded exitAtom pl`.
  refine X86.Reaches.mono_pre (by sep_perm :
      _ ⊢ (CodeAtomLoaded exitAtom pl ∗
        (CodeAtomLoaded funcs_on_exitAtom pl ∗ CodeAtomLoaded libc_exit_finiAtom pl ∗
          CodeAtomLoaded exit_exitAtom pl ∗ X86.regsOwn rb ∗ X86.retSlot rsp retAddr ∗
          X86.stackBytes rsp cap ∗ X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗
          X86.fsOwn qFs entries))) ?_
  refine reaches_of_codeAtomLoaded fun slice hreal => ?_
  have hb := codeAtomRealizesSlice_bounds hreal
  have h32 : slice.length = 32 := hb.1
  have hPcFuncs : (base + BitVec.ofNat 64 13) + (X86.Obj.word32OfBytesLE slice 9).signExtend 64 =
      pl.atomAddr funcs_on_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x9, kind := .plt32, target := .sym "__funcs_on_exit" true, addend := -4 })
      (by simp [exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.funcs_on_exit_def 13
    simpa [base, LinkPlacement.targetBase, hpl.funcs_on_exit_addr] using h
  have hPcFini : (base + BitVec.ofNat 64 18) + (X86.Obj.word32OfBytesLE slice 14).signExtend 64 =
      pl.atomAddr libc_exit_finiAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0xe, kind := .plt32, target := .sym "__libc_exit_fini" true, addend := -4 })
      (by simp [exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.libc_exit_fini_def 18
    simpa [base, LinkPlacement.targetBase, hpl.libc_exit_fini_addr] using h
  have hPcStdio : (base + BitVec.ofNat 64 25) + (X86.Obj.word32OfBytesLE slice 21).signExtend 64 =
      pl.atomAddr funcs_on_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x15, kind := .plt32, target := .sym "__stdio_exit" true, addend := -4 })
      (by simp [exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.stdio_exit_def 25
    simpa [base, LinkPlacement.targetBase, hpl.stdio_exit_addr] using h
  have hPcExit : (base + BitVec.ofNat 64 32) + (X86.Obj.word32OfBytesLE slice 28).signExtend 64 =
      pl.atomAddr exit_exitAtomId := by
    have h := codeAtomRealizesSlice_pc32_plt32_targetBase hreal
      (r := { offset := 0x1c, kind := .plt32, target := .sym "_Exit" false, addend := -4 })
      (by simp [exitAtom]) (Or.inr rfl)
      (fun r1 hr1 => by simp [exitAtom] at hr1; rcases hr1 with rfl | rfl | rfl | rfl <;> decide)
      hpl.exit_exit_def 32
    simpa [base, LinkPlacement.targetBase, hpl.exit_exit_addr] using h
  obtain ⟨a0, a1, a2, a3, hABs, hAW⟩ := slice_word32_take4 (slice := slice) (off := 9) (by omega)
  obtain ⟨b0, b1, b2, b3, hBBs, hBW⟩ := slice_word32_take4 (slice := slice) (off := 14) (by omega)
  obtain ⟨c0, c1, c2, c3, hCBs, hCW⟩ := slice_word32_take4 (slice := slice) (off := 21) (by omega)
  obtain ⟨d0, d1, d2, d3, hDBs, hDW⟩ := slice_word32_take4 (slice := slice) (off := 28) (by omega)
  -- Subslices of `exitAtom`
  have hc0 : X86.codeAt base slice ⊢ X86.codeAt base [0x55#8] := by
    simpa [BitVec.add_zero] using codeAt_atom_noReloc_eq hreal (off := 0) (len := 1) (by decide) (by decide) (by decide)
  have hc1 : X86.codeAt base slice ⊢ X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] :=
    codeAt_atom_noReloc_eq hreal (off := 1) (len := 3) (by decide) (by decide) (by decide)
  have hc4 : X86.codeAt base slice ⊢ X86.codeAt (base + 4#64) [0x53#8] :=
    codeAt_atom_noReloc_eq hreal (off := 4) (len := 1) (by decide) (by decide) (by decide)
  have hc5 : X86.codeAt base slice ⊢ X86.codeAt (base + 5#64) [0x50#8] :=
    codeAt_atom_noReloc_eq hreal (off := 5) (len := 1) (by decide) (by decide) (by decide)
  have hc6 : X86.codeAt base slice ⊢ X86.codeAt (base + 6#64) [0x89#8, 0xfb#8] :=
    codeAt_atom_noReloc_eq hreal (off := 6) (len := 2) (by decide) (by decide) (by decide)
  have hc8 : X86.codeAt base slice ⊢ X86.codeAt (base + 8#64) [0xe8#8, a0, a1, a2, a3] := by
    have h := codeAt_atom_subslice hreal (off := 8) (len := 5) (by decide)
    have hsplit : (slice.drop 8).take 5 = (slice.drop 8).take 1 ++ (slice.drop 9).take 4 := list_take_split slice 8 1 4
    have hop : (slice.drop 8).take 1 = [0xe8#8] := by
      simpa [exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 8) (len := 1) (by decide)
    rw [hsplit, hop, hABs] at h; simpa [base] using h
  have hc13 : X86.codeAt base slice ⊢ X86.codeAt (base + 13#64) [0xe8#8, b0, b1, b2, b3] := by
    have h := codeAt_atom_subslice hreal (off := 13) (len := 5) (by decide)
    have hsplit : (slice.drop 13).take 5 = (slice.drop 13).take 1 ++ (slice.drop 14).take 4 := list_take_split slice 13 1 4
    have hop : (slice.drop 13).take 1 = [0xe8#8] := by
      simpa [exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 13) (len := 1) (by decide)
    rw [hsplit, hop, hBBs] at h; simpa [base] using h
  have hc18 : X86.codeAt base slice ⊢ X86.codeAt (base + 18#64) [0x31#8, 0xc0#8] :=
    codeAt_atom_noReloc_eq hreal (off := 18) (len := 2) (by decide) (by decide) (by decide)
  have hc20 : X86.codeAt base slice ⊢ X86.codeAt (base + 20#64) [0xe8#8, c0, c1, c2, c3] := by
    have h := codeAt_atom_subslice hreal (off := 20) (len := 5) (by decide)
    have hsplit : (slice.drop 20).take 5 = (slice.drop 20).take 1 ++ (slice.drop 21).take 4 := list_take_split slice 20 1 4
    have hop : (slice.drop 20).take 1 = [0xe8#8] := by
      simpa [exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 20) (len := 1) (by decide)
    rw [hsplit, hop, hCBs] at h; simpa [base] using h
  have hc25 : X86.codeAt base slice ⊢ X86.codeAt (base + 25#64) [0x89#8, 0xdf#8] :=
    codeAt_atom_noReloc_eq hreal (off := 25) (len := 2) (by decide) (by decide) (by decide)
  have hc27 : X86.codeAt base slice ⊢ X86.codeAt (base + 27#64) [0xe8#8, d0, d1, d2, d3] := by
    have h := codeAt_atom_subslice hreal (off := 27) (len := 5) (by decide)
    have hsplit : (slice.drop 27).take 5 = (slice.drop 27).take 1 ++ (slice.drop 28).take 4 := list_take_split slice 27 1 4
    have hop : (slice.drop 27).take 1 = [0xe8#8] := by
      simpa [exitAtom] using codeAtomRealizesSlice_slice_eq_of_bool hreal (off := 27) (len := 1) (by decide)
    rw [hsplit, hop, hDBs] at h; simpa [base] using h
  -- Split 3 push slots from `stackBytes rsp cap`.
  let rsp1 := rsp - 8#64
  let rsp2 := rsp - 16#64
  let rsp3 := rsp - 24#64
  have h8 : 8 ≤ cap := by omega
  have h16 : 8 ≤ cap - 8 := by omega
  have h24 : 8 ≤ cap - 16 := by omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp cap ∗ _)) ?_
  refine split_stackBytes_pre h8 h264 ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp1 (cap - 8) ∗ _)) ?_
  refine split_stackBytes_pre h16 (by omega) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes (rsp1 - 8#64) (cap - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre h24 (by omega) ?_
  have hrsp2Eq : rsp1 - 8#64 = rsp2 := by dsimp only [rsp1, rsp2]; exact bv64_sub_sub_8 rsp 8
  have hrsp3Eq : rsp2 - 8#64 = rsp3 := by dsimp only [rsp2, rsp3]; exact bv64_sub_sub_8 rsp 16
  rw [hrsp2Eq, hrsp3Eq]
  -- 0: push rbp
  let rb1 := rb.writeReg64 .rsp rsp1
  refine step_bind hc0 (step_push_reg64 (cfg := cfg) (pc := base) (src := .rbp) (rb := rb)
    (hext _) (by decide) (by decide) (by decide)) (by sep_perm) ?_
  -- 1: mov rbp, rsp
  let rb2 := rb1.writeReg64 .rbp rsp1
  have hs1 : X86.Reaches cfg (base + 1#64)
      (X86.codeAt (base + 1#64) [0x48#8, 0x89#8, 0xe5#8] ∗ X86.regsOwn rb1)
      (fun pc' => ⌜pc' = base + 4#64⌝ ∗ X86.regsOwn rb2) := by
    have hr1 : rb1.readReg64 .rsp = rsp1 := rfl
    have h := step_mov_reg64_reg64 (cfg := cfg) (pc := base + 1#64)
      (bs := [0x48#8, 0x89#8, 0xe5#8]) (dst := .rbp) (src := .rsp)
      (rb := rb1) (hext _) (by decide) (by decide) (by decide)
    rw [hr1] at h; simpa [rb2, bv64_add_ofNat] using h
  refine step_bind hc1 hs1 (by sep_perm) ?_
  -- 4: push rbx
  let rb3 := rb2.writeReg64 .rsp rsp2
  have hs2 : X86.Reaches cfg (base + 4#64)
      (X86.codeAt (base + 4#64) [0x53#8] ∗ X86.regsOwn rb2 ∗ X86.ptsToUninit rsp2 8)
      (fun pc' => ⌜pc' = base + 5#64⌝ ∗ X86.regsOwn rb3 ∗ X86.ptsToU64 rsp2 .full (rb2.readReg64 .rbx)) := by
    have hr2 : rb2.readReg64 .rsp = rsp1 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 4#64) (bs := [0x53#8]) (src := .rbx)
      (rb := rb2) (hext _) (by decide) (by decide) (by decide)
    rw [hr2, hrsp2Eq] at h; simpa [rb3, bv64_add_ofNat] using h
  refine step_bind hc4 hs2 (by sep_perm) ?_
  -- 5: push rax
  let rb4 := rb3.writeReg64 .rsp rsp3
  have hs3 : X86.Reaches cfg (base + 5#64)
      (X86.codeAt (base + 5#64) [0x50#8] ∗ X86.regsOwn rb3 ∗ X86.ptsToUninit rsp3 8)
      (fun pc' => ⌜pc' = base + 6#64⌝ ∗ X86.regsOwn rb4 ∗ X86.ptsToU64 rsp3 .full (rb3.readReg64 .rax)) := by
    have hr3 : rb3.readReg64 .rsp = rsp2 := rfl
    have h := step_push_reg64 (cfg := cfg) (pc := base + 5#64) (bs := [0x50#8]) (src := .rax)
      (rb := rb3) (hext _) (by decide) (by decide) (by decide)
    rw [hr3, hrsp3Eq] at h; simpa [rb4, bv64_add_ofNat] using h
  refine step_bind hc5 hs3 (by sep_perm) ?_
  -- 6: mov ebx, edi
  let codeZ := ((rb.readReg64 .rdi).truncate 32).zeroExtend 64
  let rb5 := rb4.writeReg64 .rbx codeZ
  have hs4 : X86.Reaches cfg (base + 6#64)
      (X86.codeAt (base + 6#64) [0x89#8, 0xfb#8] ∗ X86.regsOwn rb4)
      (fun pc' => ⌜pc' = base + 8#64⌝ ∗ X86.regsOwn rb5) := by
    have hr4 : rb4.readReg64 .rdi = rb.readReg64 .rdi := rfl
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 6#64)
      (bs := [0x89#8, 0xfb#8]) (dst := .rbx) (src := .rdi)
      (rb := rb4) (hext _) (by decide) (by decide) (by decide)
    rw [hr4] at h; simpa [rb5, codeZ, bv64_add_ofNat] using h
  refine step_bind hc6 hs4 (by sep_perm) ?_
  -- Alignment & bounds at `rsp3 = rsp - 24`
  have hAlign3 : X86.rspAligned16 rsp3 :=
    X86.rspAlignedEntry_sub_frame halign (by decide) (by omega)
  have hRsp3Ge : 8 ≤ rsp3.toNat := by
    dsimp only [rsp3]; rw [bv64_toNat_sub_of_le (by omega)]; omega
  have hCap3 : 32 + 8 ≤ cap - 8 - 8 - 8 := by omega
  -- 8: call __funcs_on_exit
  have hCallFuncs := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 8#64)
    (disp := (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64)
    (bs := [0xe8#8, a0, a1, a2, a3]) (ctx := CodeAtomLoaded funcs_on_exitAtom pl)
    (fnSpec := dummyFnSpec 32) (rb := rb5) (cap := cap - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 a0 a1 a2 a3)
    rsp_not_in_sysv6Cc_argLocs hAlign3 hRsp3Ge hdf hCap3
    (by
      have htgt : base + 8#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length +
          (X86.Obj.word32OfBytesLE [a0, a1, a2, a3] 0).signExtend 64 = pl.atomAddr funcs_on_exitAtomId := by
        simp only [List.length_cons, List.length_nil, hAW, bv64_add_ofNat]; exact hPcFuncs
      rw [htgt]; exact funcs_on_exit_fnSpecAt rfl)
  have hrsp5 : rb5.readReg64 .rsp = rsp3 := rfl
  have hCallFuncs' : X86.Reaches cfg (base + 8#64)
      (X86.codeAt (base + 8#64) [0xe8#8, a0, a1, a2, a3] ∗ CodeAtomLoaded funcs_on_exitAtom pl ∗
        X86.regsOwn rb5 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8))
      (fun pc' => ⌜pc' = base + 13#64⌝ ∗
        ∃ₛ rb6 : X86Regs,
          ⌜rb6.readReg64 .rsp = rsp3 ∧ SysvPreserved sysv6Cc (rb5.writeReg64 .rsp (rsp3 - 8#64)) rb6⌝ ∗
          X86.regsOwn rb6 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8)) := by
    rw [hrsp5] at hCallFuncs
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCallFuncs
    · dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · dsimp only [dummyFnSpec]
      have hpc : base + 8#64 + BitVec.ofNat 64 [0xe8#8, a0, a1, a2, a3].length = base + 13#64 := by
        simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
      rw [hpc]
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb6 => ?_)
      sep_perm
  -- Duplicate persistent `funcs_on_exitAtom` (needed again for `__libc_exit_fini` and `__stdio_exit`).
  refine dup_pers_pre (Q := CodeAtomLoaded funcs_on_exitAtom pl) (by sep_perm) ?_
  refine step_bind_exists_pure hc8 hCallFuncs' (by sep_perm) fun rb6 ⟨hrsp6, hpres6⟩ => ?_
  have hrbx6 : rb6.readReg64 .rbx = codeZ := by
    have := hpres6.sysv_gprs lookup_sysv6Cc
    exact this.1
  have hdf6 : rb6.rflags.df = false := hpres6.2.1.trans hdf
  -- 13: call __libc_exit_fini
  have hCallFini := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 13#64)
    (disp := (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)
    (bs := [0xe8#8, b0, b1, b2, b3])
    (ctx := CodeAtomLoaded libc_exit_finiAtom pl ∗ CodeAtomLoaded funcs_on_exitAtom pl)
    (fnSpec := dummyFnSpec 32) (rb := rb6) (cap := cap - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 b0 b1 b2 b3)
    rsp_not_in_sysv6Cc_argLocs (hrsp6 ▸ hAlign3) (hrsp6 ▸ hRsp3Ge) hdf6 hCap3
    (by
      have htgt : base + 13#64 + BitVec.ofNat 64 [0xe8#8, b0, b1, b2, b3].length +
          (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 = pl.atomAddr libc_exit_finiAtomId := by
        simp only [List.length_cons, List.length_nil, hBW, bv64_add_ofNat]; exact hPcFini
      rw [htgt]; exact libc_exit_fini_fnSpecAt rfl hpl)
  have hCallFini' : X86.Reaches cfg (base + 13#64)
      (X86.codeAt (base + 13#64) [0xe8#8, b0, b1, b2, b3] ∗
        CodeAtomLoaded libc_exit_finiAtom pl ∗ CodeAtomLoaded funcs_on_exitAtom pl ∗
        X86.regsOwn rb6 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8))
      (fun pc' => ⌜pc' = base + 18#64⌝ ∗
        ∃ₛ rb7 : X86Regs,
          ⌜rb7.readReg64 .rsp = rsp3 ∧ SysvPreserved sysv6Cc (rb6.writeReg64 .rsp (rsp3 - 8#64)) rb7⌝ ∗
          X86.regsOwn rb7 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8)) := by
    rw [hrsp6] at hCallFini
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCallFini
    · dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · dsimp only [dummyFnSpec]
      have hpc : base + 13#64 + BitVec.ofNat 64 [0xe8#8, b0, b1, b2, b3].length = base + 18#64 := by
        simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
      rw [hpc]
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb7 => ?_)
      sep_perm
  refine dup_pers_pre (Q := CodeAtomLoaded funcs_on_exitAtom pl) (by sep_perm) ?_
  refine step_bind_exists_pure hc13 hCallFini' (by sep_perm) fun rb7 ⟨hrsp7, hpres7⟩ => ?_
  have hrbx7 : rb7.readReg64 .rbx = codeZ := by
    rw [← hrbx6]; exact (hpres7.sysv_gprs lookup_sysv6Cc).1
  have hdf7 : rb7.rflags.df = false := hpres7.2.1.trans hdf6
  -- 18: xor eax, eax
  let rb8Base := (rb7.writeReg64 .rax 0#64).setRFlags (computeLogicFlags .D32 0#64 rb7.rflags.df).1
  have hs18 : X86.Reaches cfg (base + 18#64)
      (X86.codeAt (base + 18#64) [0x31#8, 0xc0#8] ∗ X86.regsOwn rb7)
      (fun pc' => ⌜pc' = base + 20#64⌝ ∗
        ∃ₛ rb8 : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb8Base rb8⌝ ∗ X86.regsOwn rb8) := by
    have h := step_xor_reg32_self (cfg := cfg) (pc := base + 18#64) (bs := [0x31#8, 0xc0#8])
      (r := .rax) (rb := rb7) (hext _) (by decide) (by decide) (by decide)
    simpa [rb8Base, bv64_add_ofNat] using h
  refine step_bind_exists_pure hc18 hs18 (by sep_perm) fun rb8 hag8 => ?_
  have hrsp8 : rb8.readReg64 .rsp = rsp3 := by
    rw [agreeExcept_af_regs hag8 .rsp]; exact hrsp7
  have hrbx8 : rb8.readReg64 .rbx = codeZ := by
    rw [agreeExcept_af_regs hag8 .rbx]; exact hrbx7
  have hdf8 : rb8.rflags.df = false := by
    rw [agreeExcept_af_df hag8]; exact hdf7
  -- 20: call __stdio_exit
  have hCallStdio := FnSpecAt.call_rel (runCfg := cfg) (pc := base + 20#64)
    (disp := (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64)
    (bs := [0xe8#8, c0, c1, c2, c3]) (ctx := CodeAtomLoaded funcs_on_exitAtom pl)
    (fnSpec := dummyFnSpec 32) (rb := rb8) (cap := cap - 8 - 8 - 8)
    (hext _) (by simp) (by simp) (decode_callRel_5 c0 c1 c2 c3)
    rsp_not_in_sysv6Cc_argLocs (hrsp8 ▸ hAlign3) (hrsp8 ▸ hRsp3Ge) hdf8 hCap3
    (by
      have htgt : base + 20#64 + BitVec.ofNat 64 [0xe8#8, c0, c1, c2, c3].length +
          (X86.Obj.word32OfBytesLE [c0, c1, c2, c3] 0).signExtend 64 = pl.atomAddr funcs_on_exitAtomId := by
        simp only [List.length_cons, List.length_nil, hCW, bv64_add_ofNat]; exact hPcStdio
      rw [htgt]; exact funcs_on_exit_fnSpecAt rfl)
  have hCallStdio' : X86.Reaches cfg (base + 20#64)
      (X86.codeAt (base + 20#64) [0xe8#8, c0, c1, c2, c3] ∗ CodeAtomLoaded funcs_on_exitAtom pl ∗
        X86.regsOwn rb8 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8))
      (fun pc' => ⌜pc' = base + 25#64⌝ ∗
        ∃ₛ rb9 : X86Regs,
          ⌜rb9.readReg64 .rsp = rsp3 ∧ SysvPreserved sysv6Cc (rb8.writeReg64 .rsp (rsp3 - 8#64)) rb9⌝ ∗
          X86.regsOwn rb9 ∗ X86.stackBytes rsp3 (cap - 8 - 8 - 8)) := by
    rw [hrsp8] at hCallStdio
    refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCallStdio
    · dsimp only [dummyFnSpec, tlsRes, x86V4Arch, x86V4ArchWith]; sep_perm
    · dsimp only [dummyFnSpec]
      have hpc : base + 20#64 + BitVec.ofNat 64 [0xe8#8, c0, c1, c2, c3].length = base + 25#64 := by
        simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
      rw [hpc]
      refine X86.sepConj_mono_right _ (X86.sepExists_mono fun rb9 => ?_)
      sep_perm
  refine step_bind_exists_pure hc20 hCallStdio' (by sep_perm) fun rb9 ⟨hrsp9, hpres9⟩ => ?_
  have hrbx9 : rb9.readReg64 .rbx = codeZ := by
    rw [← hrbx8]; exact (hpres9.sysv_gprs lookup_sysv6Cc).1
  have hdf9 : rb9.rflags.df = false := hpres9.2.1.trans hdf8
  -- 25: mov edi, ebx
  let rb10 := rb9.writeReg64 .rdi codeZ
  have hs25 : X86.Reaches cfg (base + 25#64)
      (X86.codeAt (base + 25#64) [0x89#8, 0xdf#8] ∗ X86.regsOwn rb9)
      (fun pc' => ⌜pc' = base + 27#64⌝ ∗ X86.regsOwn rb10) := by
    have h := step_mov_reg32_reg32 (cfg := cfg) (pc := base + 25#64)
      (bs := [0x89#8, 0xdf#8]) (dst := .rdi) (src := .rbx)
      (rb := rb9) (hext _) (by decide) (by decide) (by decide)
    rw [hrbx9] at h
    have hzz : (codeZ.truncate 32).zeroExtend 64 = codeZ := by
      dsimp only [codeZ]; rw [truncate32_zeroExtend64]
    rw [hzz] at h; simpa [rb10, bv64_add_ofNat] using h
  refine step_bind hc25 hs25 (by sep_perm) ?_
  -- 27: call _Exit
  have hSplit4 : 8 ≤ cap - 8 - 8 - 8 := by omega
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢ (X86.stackBytes rsp3 (cap - 8 - 8 - 8) ∗ _)) ?_
  refine split_stackBytes_pre hSplit4 (by omega) ?_
  let rb11 := rb10.writeReg64 .rsp (rsp3 - 8#64)
  have hs27 : X86.Reaches cfg (base + 27#64)
      (X86.codeAt (base + 27#64) [0xe8#8, d0, d1, d2, d3] ∗ X86.regsOwn rb10 ∗
        X86.ptsToUninit (rsp3 - 8#64) 8)
      (fun pc' => ⌜pc' = pl.atomAddr exit_exitAtomId⌝ ∗ X86.regsOwn rb11 ∗
        X86.retSlot (rsp3 - 8#64) (base + 32#64)) := by
    have hr10 : rb10.readReg64 .rsp = rsp3 := hrsp9
    have h := X86.step_call_rel (cfg := cfg) (pc := base + 27#64)
      (disp := (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64)
      (bs := [0xe8#8, d0, d1, d2, d3]) (rb := rb10)
      (hext _) (by simp) (by simp) (decode_callRel_5 d0 d1 d2 d3)
    rw [hr10] at h
    have htgt : base + 27#64 + BitVec.ofNat 64 [0xe8#8, d0, d1, d2, d3].length +
        (X86.Obj.word32OfBytesLE [d0, d1, d2, d3] 0).signExtend 64 = pl.atomAddr exit_exitAtomId := by
      simp only [List.length_cons, List.length_nil, hDW, bv64_add_ofNat]; exact hPcExit
    have hret : base + 27#64 + BitVec.ofNat 64 [0xe8#8, d0, d1, d2, d3].length = base + 32#64 := by
      simp only [List.length_cons, List.length_nil, bv64_add_ofNat]
    dsimp only at h
    rw [htgt, hret] at h
    simpa [rb11, X86.retSlot] using h
  refine step_bind hc27 hs27 (by sep_perm) ?_
  -- Close via `exit_exit_terminates`
  have hAlignExit : X86.rspAlignedEntry (rb11.readReg64 .rsp) :=
    X86.rspAligned16_sub8_entry hAlign3 hRsp3Ge
  have hExitCode : ((rb11.readReg64 .rdi).truncate 32).signExtend 64 =
      ((rb.readReg64 .rdi).truncate 32).signExtend 64 := by
    have hrdi11 : rb11.readReg64 .rdi = codeZ := rfl
    rw [hrdi11]; dsimp only [codeZ]; rw [truncate32_zeroExtend64]
  have hTerm := exit_exit_terminates (onExit := onExit) (oom := oom) (onFault := onFault)
    (pl := pl) rb11 (base + 32#64) (cap - 8 - 8 - 8 - 8) outBs errBs qFs entries post
    hAlignExit hdf9 (by omega) (by rw [hExitCode]; exact hexit)
  have hrsp11 : rb11.readReg64 .rsp = rsp3 - 8#64 := rfl
  rw [hrsp11] at hTerm
  refine X86.Reaches.mono_pre ?_ hTerm
  refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((CodeAtomLoaded exit_exitAtom pl ∗ X86.regsOwn rb11 ∗
        X86.retSlot (rsp3 - 8#64) (base + 32#64) ∗ X86.stackBytes (rsp3 - 8#64) (cap - 8 - 8 - 8 - 8) ∗
        X86.stdoutOwn outBs ∗ X86.stderrOwn errBs ∗ X86.fsOwn qFs entries) ∗ _)) ?_
  exact X86.sepConj_elim_left _ _

end VerifiedLibraries.MuslX86

end
