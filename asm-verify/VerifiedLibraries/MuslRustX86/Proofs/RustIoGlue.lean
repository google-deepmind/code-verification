/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.MuslRustX86.Proofs.ReadWrite
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps
public import VerifiedLibraries.MuslRustX86.Proofs.Getauxval
public import X86.Trusted.Process

import ProofLib.X86.Sep.Tactics

/-!
# Reusable x86-64 Musl I/O, `ExecveStackLayout`, & `FnSpecAt` Glue (`VerifiedLibraries.MuslRustX86.Proofs.RustIoGlue`)

Pure `MuslRustX86` / `X86` adapter lemmas shared across static `x86_64-unknown-linux-musl`
executables:
- `FnSpecAt` consequence, framing, and TLS-lifting combinators (`fnSpecAt_withTls`,
  `fnSpecAt_conseq_frame_ctx`, `fnSpecAt_conseq_frame`).
- Memory no-wrap, `ExecveStackLayout` → `AuxvMem` / `AT_RANDOM` / `AT_MINSIGSTKSZ`,
  `LibcPostInitCtx` flag projection, and `.tbss` zero-word extraction.
- High-level POSIX `read` / `write` / `memcpy` / `memmove` adapters over split buffers.
-/

set_option autoImplicit false
set_option maxRecDepth 4000

public section

namespace VerifiedLibraries.MuslRustX86

open AtomSep (Dfrac)
open AsmCore AsmCore.Process ElfInitCore _root_.X86 _root_.X86.Process _root_.X86.ObjLink
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open scoped _root_.X86.SepNotation

/-! ## 1. `FnSpecAt` Consequence, Framing, & TLS Lifting -/

/-- Lift any `tls = none` `FnSpecAt` to an arbitrary `tls : Option (BitVec 64)` by framing
    `tlsRes tls`. -/
theorem fnSpecAt_withTls {runCfg : X86.RunCfg} {addr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} (hTls : s.tls = none) (tls : Option (BitVec 64))
    (h : FnSpecAt runCfg addr ctx s) :
    FnSpecAt runCfg addr ctx { s with tls := tls } := by
  intro rb retAddr cap hSp hDf hCap
  have hRun := h rb retAddr cap hSp hDf hCap
  rw [hTls] at hRun
  have hF := X86.Reaches.frame (tlsRes tls) hRun
  refine X86.Reaches.conseq ?_ (fun _ => ?_) hF
  · change _ ⊢ ((ctx ∗ X86.emp ∗ _) ∗ tlsRes tls)
    rw [X86.emp_sepConj]; sep_perm
  · dsimp only; exact X86.sepConj_elim_left _ _

/-- Strengthen/weaken a `FnSpecAt` with persistent `ctx` available during entry view-shift,
    a register-indexed frame `F rb`, and a pure precondition fact `Φ rb`. -/
theorem fnSpecAt_conseq_frame_ctx {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {s s' : FnSpec}
    (hOk : FnSpecAt runCfg entryAddr ctx s)
    (Φ : X86Regs → Prop) (F : X86Regs → X86.SepProp)
    (hCc : s'.cc = s.cc) (hLm : s'.lm = s.lm) (hTls : s'.tls = s.tls)
    (hStack : s.stackNeed ≤ s'.stackNeed)
    (hPre : ∀ rb, (ctx ∗ s'.spec.pre (readCallConvArgs s.cc rb)) ⊢
      |==> (⌜Φ rb⌝ ∗ s.spec.pre (readCallConvArgs s.cc rb) ∗ F rb))
    (hPost : ∀ rb rb', Φ rb →
      (s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb') ∗ F rb) ⊢
        |==> s'.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) :
    FnSpecAt runCfg entryAddr ctx s' := by
  intro rb retAddr cap hAl hDf hCap
  rw [hCc, hLm, hTls]
  have hDup : (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      s'.spec.pre (readCallConvArgs s.cc rb)) ⊢
      ((ctx ∗ s'.spec.pre (readCallConvArgs s.cc rb)) ∗
       (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗ X86.regsOwn rb ∗
        X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)) := by
    refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq (X86.pers_dup ctx))) ?_
    sep_perm
  refine X86.Reaches.mono_pre hDup ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hPre rb)) (X86.bupd_frame_r _ _)) ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜Φ rb⌝ ∗ (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗ X86.regsOwn rb ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      s.spec.pre (readCallConvArgs s.cc rb)) ∗ F rb) ?_
  refine X86.Reaches.pure_left fun hΦ => ?_
  have hFrame := X86.Reaches.frame (F rb) (hOk rb retAddr cap hAl hDf (Nat.le_trans hStack hCap))
  refine X86.Reaches.trans hFrame fun pc' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜pc' = retAddr⌝ ∗
    (∃ₛ rb' : X86Regs,
      ⌜SysvPreserved s.cc rb rb'⌝ ∗ X86.regsOwn rb' ∗
      X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
      s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) ∗ F rb) ?_
  refine X86.Reaches.pure_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.Reaches.exists_left fun rb' => ?_
  refine X86.Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜SysvPreserved s.cc rb rb'⌝ ∗
    (s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb') ∗ F rb) ∗
    (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap)) ?_
  refine X86.Reaches.pure_left fun hPres => ?_
  refine X86.Reaches.bupd_left
    (X86.Entails.trans (X86.sepConj_mono_left _ (hPost rb rb' hΦ)) (X86.bupd_frame_r _ _)) ?_
  refine X86.Reaches.mono_post (fun pc'' => ?_) (X86.Reaches.refl runCfg pc' _)
  refine X86.pure_sepConj_elim_left fun hEq => ?_
  rw [hEq]
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  exact X86.pure_sepConj_intro_left hPres (by sep_perm)

/-- Strengthen/weaken a `FnSpecAt` with a register-indexed frame `F rb`, a pure precondition
    fact `Φ rb`, and view-shifts (`|==>`) on both entry and exit (without requiring persistent `ctx`). -/
theorem fnSpecAt_conseq_frame {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} {s s' : FnSpec}
    (hOk : FnSpecAt runCfg entryAddr ctx s)
    (Φ : X86Regs → Prop) (F : X86Regs → X86.SepProp)
    (hCc : s'.cc = s.cc) (hLm : s'.lm = s.lm) (hTls : s'.tls = s.tls)
    (hStack : s.stackNeed ≤ s'.stackNeed)
    (hPre : ∀ rb, s'.spec.pre (readCallConvArgs s.cc rb) ⊢
      |==> (⌜Φ rb⌝ ∗ s.spec.pre (readCallConvArgs s.cc rb) ∗ F rb))
    (hPost : ∀ rb rb', Φ rb →
      (s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb') ∗ F rb) ⊢
      |==> s'.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) :
    FnSpecAt runCfg entryAddr ctx s' := by
  intro rb retAddr cap hAlign hDf hCap
  rw [hCc, hLm, hTls]
  have h1 := hOk rb retAddr cap hAlign hDf (by omega)
  let args := readCallConvArgs s.cc rb
  let base := ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
    X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb.readReg64 .rsp) cap
  have hPreStep : (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ s'.spec.pre args) ⊢
      |==> (⌜Φ rb⌝ ∗
        ((ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
          X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          X86.stackBytes (rb.readReg64 .rsp) cap ∗ s.spec.pre args) ∗ F rb)) := by
    have h1' : (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗
        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        X86.stackBytes (rb.readReg64 .rsp) cap ∗ s'.spec.pre args) ⊢
        base ∗ s'.spec.pre args := by
      dsimp only [base]; sep_perm
    refine X86.Entails.trans h1' ?_
    refine X86.Entails.trans (X86.sepConj_mono_right base (hPre rb)) ?_
    refine X86.Entails.trans (X86.bupd_frame_l base _) (X86.bupd_mono ?_)
    dsimp only [base]; sep_perm
  refine X86.Reaches.bupd_left hPreStep ?_
  refine X86.Reaches.pure_left fun hΦ => ?_
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) (X86.Reaches.frame (F rb) h1))
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hPc => ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_elim fun rb' => ?_
  refine X86.Entails.trans (by sep_perm) ?_
  refine X86.pure_sepConj_elim_left fun hPres => ?_
  have hP := hPost rb rb' hΦ
  let postFrame := X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
    X86.stackBytes (rb.readReg64 .rsp) cap
  have h2' : (X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
      X86.stackBytes (rb.readReg64 .rsp) cap ∗ s.spec.post args (readCallConvRets s.cc rb') ∗ F rb) ⊢
      postFrame ∗ (s.spec.post args (readCallConvRets s.cc rb') ∗ F rb) := by
    dsimp only [postFrame]; sep_perm
  refine X86.Entails.trans h2' ?_
  refine X86.Entails.trans (X86.sepConj_mono_right postFrame hP) ?_
  refine X86.Entails.trans (X86.bupd_frame_l postFrame _) (X86.bupd_mono ?_)
  refine X86.pure_sepConj_intro_left hPc ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ rb')
  refine X86.pure_sepConj_intro_left hPres ?_
  dsimp only [postFrame]; sep_perm

/-! ## 2. Address No-Wrap, `ExecveStackLayout` → `AuxvMem`, & TLS/CRT Helpers -/

theorem ptsTo_no_wrap {addr : BitVec 64} {q : Dfrac} {bs : List (BitVec 8)} :
    X86.ptsTo addr q bs ⊢ ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ X86.ptsTo addr q bs := by
  by_cases hne : bs = []
  · subst hne
    exact X86.pure_sepConj_intro_left (by have := addr.isLt; simp; omega) X86.Entails.rfl
  · have h := X86.extract_pers (X86.ptsTo_va_bound (addr := addr) (q := q) (bs := bs) hne)
    refine X86.Entails.trans h ?_
    exact X86.sepConj_mono_left _ (X86.pure_elim fun hva =>
      X86.pure_intro (Nat.le_trans hva (by decide : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64)))

theorem ptsToUninit_no_wrap {addr : BitVec 64} {n : Nat} :
    X86.ptsToUninit addr n ⊢ ⌜addr.toNat + n ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit addr n := by
  by_cases h0 : n = 0
  · subst h0
    exact X86.pure_sepConj_intro_left (by have := addr.isLt; omega) X86.Entails.rfl
  · have h := X86.extract_pers (X86.ptsToUninit_va_bound (addr := addr) (n := n) (by omega))
    refine X86.Entails.trans h ?_
    exact X86.sepConj_mono_left _ (X86.pure_elim fun hva =>
      X86.pure_intro (Nat.le_trans hva (by decide : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64)))

/-- Demote two adjacent 16-byte zeroed slots into a 32-byte uninitialized buffer. -/
theorem ptsToU128_pair_to_uninit_32 (bufPtr : BitVec 64) :
    (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128) ⊢
      |==> X86.ptsToUninit bufPtr 32 := by
  have h1 := X86.ptsTo_to_uninit (addr := bufPtr) (bs := AsmCore.leBytes128 0#128)
  have h2 := X86.ptsTo_to_uninit (addr := bufPtr + 16#64) (bs := AsmCore.leBytes128 0#128)
  refine X86.Entails.trans (X86.sepConj_mono h1 h2) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  simp only [show (AsmCore.leBytes128 0#128).length = 16 from rfl]
  rw [← X86.ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64)]
  exact X86.Entails.rfl

private theorem auxvMem_suffix_of_execve (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor X86.Process.x86Assumptions inputs.init.auxv) :
    let pairs := X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr
    ∀ k ≤ pairs.length,
      X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        AuxvMem (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) (pairs.drop k) := by
  intro pairs k hk
  have hnz : ∀ p ∈ pairs, p.1 ≠ 0#64 :=
    execveAuxvEntries_tag_ne_zero_for phdrAddr phent phnum entryAddr hauxv
  suffices h : ∀ d, d ≤ pairs.length →
      X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        AuxvMem (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - d)))
          (pairs.drop (pairs.length - d)) by
    have := h (pairs.length - k) (by omega)
    rwa [show pairs.length - (pairs.length - k) = k by omega] at this
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero, List.drop_length]
    exact X86.Entails.trans X86.Process.ExecveStackLayout.auxv_null_ptsTo
      (X86.sepConj_elim_left _ _)
  | succ d ih =>
    have hidx : pairs.length - (d + 1) < pairs.length := by omega
    have hdrop : pairs.drop (pairs.length - (d + 1)) =
        pairs[pairs.length - (d + 1)] :: pairs.drop (pairs.length - d) := by
      rw [List.drop_eq_getElem_cons hidx]
      congr 2; omega
    rw [hdrop]
    unfold AuxvMem
    have hne : (pairs[pairs.length - (d + 1)]).1 ≠ 0#64 := hnz _ (List.getElem_mem hidx)
    have hent : X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        X86.ptsToU64
          (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - (d + 1))))
          .discarded (pairs[pairs.length - (d + 1)]).1 ∗
        X86.ptsToU64
          (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - (d + 1)) + 8))
          .discarded (pairs[pairs.length - (d + 1)]).2 :=
      X86.Process.ExecveStackLayout.auxv_entry_ptsTo (sp := sp) (inputs := inputs)
        (phdrAddr := phdrAddr) (phent := phent) (phnum := phnum) (entryAddr := entryAddr) hidx
    have hrest := ih (by omega)
    have haddr8 : execveAuxvPtr sp inputs +
        BitVec.ofNat 64 (16 * (pairs.length - (d + 1)) + 8) =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - (d + 1))) + 8#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have haddr : execveAuxvPtr sp inputs +
        BitVec.ofNat 64 (16 * (pairs.length - (d + 1))) + 16#64 =
        execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (pairs.length - d)) := by
      have : 16 * (pairs.length - (d + 1)) + 16 = 16 * (pairs.length - d) := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
    rw [haddr8] at hent
    rw [haddr]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) ?_
    refine X86.Entails.trans (X86.sepConj_mono hent hrest) ?_
    refine X86.pure_sepConj_intro_left hne ?_
    sep_perm

/-- Extract `MuslRustX86.AuxvMem` directly from `ExecveStackLayout`. -/
theorem execveStackLayout_muslAuxvMem (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor X86.Process.x86Assumptions inputs.init.auxv) :
    X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      AuxvMem (execveAuxvPtr sp inputs)
        (X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr) := by
  have h := auxvMem_suffix_of_execve sp inputs phdrAddr phent phnum entryAddr hauxv 0 (Nat.zero_le _)
  simpa using h

/-- Uniqueness of `AT_RANDOM` (`25#64`) in `execveAuxvEntries`. -/
theorem execveAuxvEntries_atRandom_unique (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor X86.Process.x86Assumptions inputs.init.auxv) :
    ∀ v : BitVec 64, (25#64, v) ∈ X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr →
      v = X86.Process.execveRandomAddr inputs := by
  intro v hmem
  have hpw := execveAuxvEntries_pairwise_tags_for
    (cfg := X86.Process.x86ElfCfg) (assump := X86.Process.x86Assumptions)
    phdrAddr phent phnum entryAddr hauxv
  have hmemRand : (25#64, X86.Process.execveRandomAddr inputs) ∈
      X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr := by
    simp [X86.Process.execveAuxvEntries, X86.Process.execveRandomAddr,
      execveAuxvEntriesFor, execveFixedAuxvEntriesFor, AuxvTag.random]
  have hscan1 := scanAuxvPairs_of_mem_pairwise hpw hmem
  have hscan2 := scanAuxvPairs_of_mem_pairwise hpw hmemRand
  exact hscan1.symm.trans hscan2

private theorem auxvLookup_mem {k v : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    (h : auxvLookup k pairs = some v) : (k, v) ∈ pairs := by
  induction pairs with
  | nil => simp [auxvLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [auxvLookup] at h
    split at h
    · rename_i heq; injection h with hv; subst heq; subst hv; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Upper bound `≤ 524288` on optional `AT_MINSIGSTKSZ` (`51#64`) lookup in `execveAuxvEntries`. -/
theorem execveAuxvEntries_minSigStkSz_le (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValidFor X86.Process.x86Assumptions inputs.init.auxv) :
    ((auxvLookup 51#64
      (X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr)).getD 0#64).toNat
      ≤ 524288 := by
  cases h : auxvLookup 51#64
      (X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr) with
  | none => simp
  | some v =>
    have hmem := auxvLookup_mem h
    simp only [X86.Process.execveAuxvEntries, execveAuxvEntriesFor, List.mem_append] at hmem
    rcases hmem with hfix | hextra
    · exfalso
      simp [execveFixedAuxvEntriesFor, AuxvTag.phdr, AuxvTag.phent, AuxvTag.phnum,
        AuxvTag.pagesz, AuxvTag.flags, AuxvTag.entry, AuxvTag.uid, AuxvTag.euid,
        AuxvTag.gid, AuxvTag.egid, AuxvTag.platform, AuxvTag.hwcap, AuxvTag.clktck,
        AuxvTag.secure, AuxvTag.random, AuxvTag.hwcap2, AuxvTag.execfn, AuxvTag.base] at hfix
    · simpa [X86.Process.x86Assumptions] using hauxv.minsigstksz_bound (51#64, v) hextra rfl

/-- Project the persistent `__libc.need_locks = 0` byte at `libcAddr + 3` from `LibcPostInitCtx`. -/
theorem libcPostInitCtx_need_locks (libcAddr auxvPtr : BitVec 64) (secureByte : BitVec 8) :
    LibcPostInitCtx libcAddr auxvPtr secureByte ⊢
      (LibcPostInitCtx libcAddr auxvPtr secureByte ∗
       X86.ptsTo (libcAddr + 3#64) .discarded [0#8]) := by
  refine X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup _)) ?_
  refine X86.sepConj_mono_right _ ?_
  unfold LibcPostInitCtx
  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
  have hSp : X86.ptsTo (libcAddr + 2#64) .discarded ([secureByte] ++ [0#8]) =
      (X86.ptsTo (libcAddr + 2#64) .discarded [secureByte] ∗
       X86.ptsTo ((libcAddr + 2#64) + 1#64) .discarded [0#8]) :=
    X86.ptsTo_append (by simp)
  change X86.ptsTo (libcAddr + 2#64) .discarded ([secureByte] ++ [0#8]) ⊢ _
  rw [hSp, show (libcAddr + 2#64) + 1#64 = libcAddr + 3#64 by bv_omega]
  exact X86.sepConj_elim_right _ _

/-- Extract a zero-initialized 64-bit word from the `.tbss` tail of a `PT_TLS` image. -/
theorem tbss_u64_zero_extract (tp : BitVec 64) (tdataBytes : List (BitVec 8))
    (memsz tidOff : Nat) (hLo : tdataBytes.length ≤ tidOff) (hHi : tidOff + 8 ≤ memsz)
    (hMemszLt : memsz < 2 ^ 64) :
    X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full
        (tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8) ⊢
      X86.ptsToU64 ((tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff) .full 0#64 := by
  let bs := tdataBytes ++ List.replicate (memsz - tdataBytes.length) 0#8
  have hLen : bs.length = memsz := by simp [bs]; omega
  have hPreLen : (bs.take tidOff).length = tidOff := by simp [hLen]; omega
  have hDropLen : (bs.drop tidOff).length = memsz - tidOff := by simp [hLen]
  have hMidEq : (bs.drop tidOff).take 8 = AsmCore.leBytes64 0#64 := by
    have hDrop : bs.drop tidOff = List.replicate (memsz - tidOff) 0#8 := by
      dsimp only [bs]
      rw [List.drop_append, List.drop_of_length_le hLo, List.nil_append, List.drop_replicate]
      congr 1; omega
    rw [hDrop, List.take_replicate, Nat.min_eq_left (by omega)]
    decide
  have hSplit1 : bs = bs.take tidOff ++ bs.drop tidOff := (List.take_append_drop tidOff bs).symm
  have hSplit2 : bs.drop tidOff = (bs.drop tidOff).take 8 ++ (bs.drop tidOff).drop 8 :=
    (List.take_append_drop 8 (bs.drop tidOff)).symm
  have h1 : X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full bs =
      (X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full (bs.take tidOff) ∗
       X86.ptsTo ((tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff) .full (bs.drop tidOff)) := by
    have h := X86.ptsTo_append (addr := tp - BitVec.ofNat 64 memsz) (q := .full)
      (bs1 := bs.take tidOff) (bs2 := bs.drop tidOff) (by omega)
    rwa [hPreLen, ← hSplit1] at h
  have h2 : X86.ptsTo ((tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff) .full (bs.drop tidOff) =
      (X86.ptsToU64 ((tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff) .full 0#64 ∗
       X86.ptsTo (((tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff) + 8#64) .full
         ((bs.drop tidOff).drop 8)) := by
    have h8 : ((bs.drop tidOff).take 8).length = 8 := by rw [hMidEq]; decide
    have hRem : ((bs.drop tidOff).drop 8).length = memsz - tidOff - 8 := by simp [hLen]; omega
    have h := X86.ptsTo_append (addr := (tp - BitVec.ofNat 64 memsz) + BitVec.ofNat 64 tidOff)
      (q := .full) (bs1 := (bs.drop tidOff).take 8) (bs2 := (bs.drop tidOff).drop 8) (by omega)
    rw [← hSplit2, h8, hMidEq] at h
    exact h
  change X86.ptsTo (tp - BitVec.ofNat 64 memsz) .full bs ⊢ _
  rw [h1, h2]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

/-! ## 3. High-Level `read` / `write` / `memcpy` / `memmove` Adapters -/

/-- `read(0, bufPtr, 32)` into a pair of zeroed 16-byte slots, returning `n = min 32 rem.length`. -/
theorem read_stdin_probe32_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hIoPl : MuslRustX86IoPlacement pl) (hIoCtx : ctx ⊢ ioCodeBundle pl)
    (bufPtr : BitVec 64) (rem : List (BitVec 8)) (P : X86.SepProp)
    (calleeStack : Nat) (hSt : 48 ≤ calleeStack) :
    let n := min 32 rem.length
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "read") ctx
      { cc := sysv6Cc
        stackNeed := calleeStack
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 fd :: .int .w64 buf :: .int .w64 req :: _ =>
                ⌜fd = 0#64 ∧ buf = bufPtr ∧ req = BitVec.ofNat 64 32⌝ ∗
                (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128 ∗
                  X86.stdinOwn rem ∗ P)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
              (X86.ptsTo bufPtr .full (rem.take n) ∗
                X86.ptsToUninit (bufPtr + BitVec.ofNat 64 n) (32 - n) ∗
                X86.stdinOwn (rem.drop n) ∗ P) } } := by
  intro n
  have hBase := (read_stdin_uninit_clamped_fnSpecAt (onExit := onExit) (oom := oom)
    (onFault := onFault) (buf := bufPtr) (bufLen := 32) (rem := rem) hIoPl).mono_ctx hIoCtx
  rw [hIoPl.read_addr]
  have hMin : min 32 AsmCore.MAX_RW_COUNT = 32 := by decide
  have hChunkLen : (rem.take (min 32 AsmCore.MAX_RW_COUNT)).length = n := by
    rw [hMin, List.length_take]
  have hTakeEq : rem.take 32 = rem.take n := by
    by_cases h : 32 ≤ rem.length
    · have : n = 32 := by omega
      rw [this]
    · have : n = rem.length := by omega
      rw [this, List.take_of_length_le (by omega), List.take_of_length_le (Nat.le_refl _)]
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => P) rfl rfl rfl hSt
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [readStdinUninitClampedFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hfd, hbuf, hcnt⟩ => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToU128 bufPtr .full 0#128 ∗ X86.ptsToU128 (bufPtr + 16#64) .full 0#128) ∗
      (X86.stdinOwn rem ∗ P)) ?_
    refine X86.Entails.trans (X86.sepConj_mono_left _ (ptsToU128_pair_to_uninit_32 bufPtr)) ?_
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ (X86.ptsToUninit bufPtr 32 ∗ X86.stdinOwn rem) ∗ P) ?_
    exact X86.sepConj_mono_left P
      (X86.pure_sepConj_intro_left ⟨by rw [hfd]; rfl, hbuf, by rw [hcnt]; decide, fun h => by omega⟩
        X86.Entails.rfl)
  · dsimp only [readStdinUninitClampedFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜[Val.int W.w64 (rb'.readReg64 .rax)] =
        [Val.int W.w64 (BitVec.ofNat 64 (rem.take (min 32 AsmCore.MAX_RW_COUNT)).length)]⌝ ∗
      (X86.ptsTo bufPtr .full (rem.take (min 32 AsmCore.MAX_RW_COUNT)) ∗
       X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (rem.take (min 32 AsmCore.MAX_RW_COUNT)).length)
         (32 - (rem.take (min 32 AsmCore.MAX_RW_COUNT)).length) ∗
       X86.stdinOwn (rem.drop (rem.take (min 32 AsmCore.MAX_RW_COUNT)).length) ∗ P)) ?_
    refine X86.pure_sepConj_elim_left fun hret => ?_
    rw [hChunkLen] at hret ⊢
    rw [hMin, hTakeEq]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    exact X86.pure_sepConj_intro_left hret (by sep_perm)

/-- `read(0, bufPtr, reqLen)` into the prefix of an uninitialized `tailLen`-byte buffer
    (`0 < reqLen ≤ tailLen < 2 ^ 64`), returning `n = min (min reqLen MAX_RW_COUNT) rem.length`
    and rejoining the unread suffix into `ptsToUninit (bufPtr + n) (tailLen - n)`. -/
theorem read_stdin_bulk_split_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hIoPl : MuslRustX86IoPlacement pl) (hIoCtx : ctx ⊢ ioCodeBundle pl)
    (bufPtr : BitVec 64) (reqLen tailLen : Nat) (rem : List (BitVec 8)) (P : X86.SepProp)
    (calleeStack : Nat) (hReqPos : 0 < reqLen) (hReqLe : reqLen ≤ tailLen)
    (hTailLt : tailLen < 2 ^ 64) (hSt : 48 ≤ calleeStack) :
    let n := min (min reqLen AsmCore.MAX_RW_COUNT) rem.length
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "read") ctx
      { cc := sysv6Cc
        stackNeed := calleeStack
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 fd :: .int .w64 buf :: .int .w64 req :: _ =>
                ⌜fd = 0#64 ∧ buf = bufPtr ∧ req = BitVec.ofNat 64 reqLen⌝ ∗
                (X86.ptsToUninit bufPtr tailLen ∗ X86.stdinOwn rem ∗ P)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ⌜rets = [.int .w64 (BitVec.ofNat 64 n)]⌝ ∗
              (X86.ptsTo bufPtr .full (rem.take n) ∗
                X86.ptsToUninit (bufPtr + BitVec.ofNat 64 n) (tailLen - n) ∗
                X86.stdinOwn (rem.drop n) ∗ P) } } := by
  intro n
  have hBase := (read_stdin_uninit_clamped_fnSpecAt (onExit := onExit) (oom := oom)
    (onFault := onFault) (buf := bufPtr) (bufLen := reqLen) (rem := rem) hIoPl).mono_ctx hIoCtx
  rw [hIoPl.read_addr]
  have hChunkLen : (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length = n := by
    rw [List.length_take]
  have hTakeEq : rem.take (min reqLen AsmCore.MAX_RW_COUNT) = rem.take n := by
    by_cases h : min reqLen AsmCore.MAX_RW_COUNT ≤ rem.length
    · have : n = min reqLen AsmCore.MAX_RW_COUNT := by omega
      rw [this]
    · have : n = rem.length := by omega
      rw [this, List.take_of_length_le (by omega), List.take_of_length_le (Nat.le_refl _)]
  let remUninit := X86.ptsToUninit (bufPtr + BitVec.ofNat 64 reqLen) (tailLen - reqLen)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => remUninit ∗ P) rfl rfl rfl hSt
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [readStdinUninitClampedFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hfd, hbuf, hcnt⟩ => ?_
    have hSplit : X86.ptsToUninit bufPtr tailLen = (X86.ptsToUninit bufPtr reqLen ∗ remUninit) := by
      have := X86.ptsToUninit_add (addr := bufPtr) (n := reqLen) (m := tailLen - reqLen) (by omega)
      rwa [show reqLen + (tailLen - reqLen) = tailLen by omega] at this
    rw [hSplit]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit bufPtr reqLen ∗ X86.stdinOwn rem) ∗ (remUninit ∗ P)) ?_
    have hReqLt : reqLen < 2 ^ 64 := by omega
    exact X86.sepConj_mono_left _ (X86.pure_sepConj_intro_left
      ⟨by rw [hfd]; rfl, hbuf,
       by rw [hcnt]; change (BitVec.ofNat 64 reqLen).toNat = reqLen
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReqLt],
       fun h => by omega⟩ X86.Entails.rfl)
  · dsimp only [readStdinUninitClampedFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜[Val.int W.w64 (rb'.readReg64 .rax)] =
        [Val.int W.w64 (BitVec.ofNat 64 (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length)]⌝ ∗
      (X86.ptsTo bufPtr .full (rem.take (min reqLen AsmCore.MAX_RW_COUNT)) ∗
       (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length)
         (reqLen - (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length) ∗ remUninit) ∗
       X86.stdinOwn (rem.drop (rem.take (min reqLen AsmCore.MAX_RW_COUNT)).length) ∗ P)) ?_
    refine X86.pure_sepConj_elim_left fun hret => ?_
    rw [hChunkLen] at hret ⊢
    rw [hTakeEq]
    have hJoin : (X86.ptsToUninit (bufPtr + BitVec.ofNat 64 n) (reqLen - n) ∗ remUninit) =
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 n) (tailLen - n) := by
      have hnLe : n ≤ reqLen := Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
      have hAdd := X86.ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 n)
        (n := reqLen - n) (m := tailLen - reqLen) (by omega)
      have hSum : (reqLen - n) + (tailLen - reqLen) = tailLen - n := by omega
      have hAddr : bufPtr + BitVec.ofNat 64 n + BitVec.ofNat 64 (reqLen - n) =
          bufPtr + BitVec.ofNat 64 reqLen := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (reqLen - n) = reqLen by omega]
      rw [hSum, hAddr] at hAdd
      exact hAdd.symm
    rw [hJoin]
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    exact X86.pure_sepConj_intro_left hret (by sep_perm)

/-- `memcpy(dst, src, chunk.length)` into the prefix of an uninitialized `avail`-byte buffer
    (`chunk.length ≤ avail < 2 ^ 64`). -/
theorem memcpy_uninit_split_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hMemcpyCode : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (dst src : BitVec 64) (chunk : List (BitVec 8)) (avail : Nat)
    (hLe : chunk.length ≤ avail) (hAvailLt : avail < 2 ^ 64) (calleeStack : Nat) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "memcpy") ctx
      { cc := sysv6Cc
        stackNeed := calleeStack
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 aDst :: .int .w64 aSrc :: .int .w64 aLen :: _ =>
                ⌜aDst = dst ∧ aSrc = src ∧ aLen = BitVec.ofNat 64 chunk.length⌝ ∗
                (X86.ptsTo src .full chunk ∗ X86.ptsToUninit dst avail)
              | _ => ⌜False⌝
            post := fun _ _ =>
              X86.ptsTo src .full chunk ∗ X86.ptsTo dst .full chunk ∗
              X86.ptsToUninit (dst + BitVec.ofNat 64 chunk.length) (avail - chunk.length) } } := by
  have hBase := (memcpy_uninit_fnSpecAt (cfg := pureMemCfg onExit oom onFault)
    (pl := pl) dst src .full chunk rfl).mono_ctx hMemcpyCode
  rw [hMemcpySym]
  let tail := X86.ptsToUninit (dst + BitVec.ofNat 64 chunk.length) (avail - chunk.length)
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => tail) rfl rfl rfl (Nat.zero_le _)
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [memcpyUninitFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hdst, hsrc, hlen⟩ => ?_
    have hSplit : X86.ptsToUninit dst avail = (X86.ptsToUninit dst chunk.length ∗ tail) := by
      have := X86.ptsToUninit_add (addr := dst) (n := chunk.length) (m := avail - chunk.length) (by omega)
      rwa [show chunk.length + (avail - chunk.length) = avail by omega] at this
    rw [hSplit]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      X86.ptsToUninit dst chunk.length ∗ X86.ptsTo src .full chunk ∗ tail) ?_
    refine X86.Entails.trans (X86.sepConj_mono ptsToUninit_no_wrap (X86.sepConj_mono_left tail ptsTo_no_wrap)) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜dst.toNat + chunk.length ≤ 2 ^ 64⌝ ∗ ⌜src.toNat + chunk.length ≤ 2 ^ 64⌝ ∗
      (X86.ptsToUninit dst chunk.length ∗ X86.ptsTo src .full chunk) ∗ tail) ?_
    refine X86.pure_sepConj_elim_left fun hDstWrap => X86.pure_sepConj_elim_left fun hSrcWrap => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    refine X86.sepConj_mono_left tail ?_
    have hChunkLt : chunk.length < 2 ^ 64 := by omega
    exact X86.pure_sepConj_intro_left
      ⟨hdst, hsrc, by rw [hlen]; change (BitVec.ofNat 64 chunk.length).toNat = chunk.length
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hChunkLt],
       hDstWrap, hSrcWrap⟩ X86.Entails.rfl
  · dsimp only [memcpyUninitFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜[Val.int W.w64 (rb'.readReg64 .rax)] = [Val.int W.w64 dst]⌝ ∗
      (X86.ptsTo src .full chunk ∗ X86.ptsTo dst .full chunk ∗ tail)) ?_
    refine X86.pure_sepConj_elim_left fun _ => X86.bupd_intro _

/-- Partial-write POSIX `write(1, ptr, chunk.length)` adapter backed by `write_stdout_clamped_fnSpecAt`. -/
theorem write_stdout_partial_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hIoPl : MuslRustX86IoPlacement pl) (hIoCtx : ctx ⊢ ioCodeBundle pl)
    (tp : BitVec 64) {dq : Dfrac} (ptr : BitVec 64) (outCur chunk : List (BitVec 8))
    (hPos : 0 < chunk.length) (hLt : chunk.length < 2 ^ 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "write") ctx
      { cc := sysv6Cc
        stackNeed := 48
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
                ⌜a0 = 1#64 ∧ a1 = ptr ∧ a2 = BitVec.ofNat 64 chunk.length ∧
                  0 < (BitVec.ofNat 64 chunk.length).toNat⌝ ∗
                (X86.stdoutOwn outCur ∗ X86.ptsTo ptr dq chunk)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ∃ₛ n : BitVec 64,
                ⌜rets = [.int .w64 n] ∧ 1 ≤ n.toNat ∧ n.toNat ≤ (BitVec.ofNat 64 chunk.length).toNat⌝ ∗
                (X86.stdoutOwn (outCur ++ chunk.take n.toNat) ∗ X86.ptsTo ptr dq chunk) } } := by
  let n := Nat.min chunk.length AsmCore.MAX_RW_COUNT
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((write_stdout_clamped_fnSpecAt (onExit := onExit) (oom := oom) (onFault := onFault)
      (buf := ptr) (q := dq) (bufBs := chunk) (oldOut := outCur) hIoPl).mono_ctx hIoCtx)
  rw [hIoPl.write_addr]
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => X86.emp) rfl rfl rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [writeStdoutClampedFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hfd, hptr, hlen, _⟩ => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    rw [X86.sepConj_emp]
    refine X86.pure_sepConj_intro_left
      ⟨by rw [hfd]; rfl, hptr,
       by rw [hlen]; change (BitVec.ofNat 64 chunk.length).toNat = chunk.length
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt],
       fun hNil => by rw [hNil] at hPos; exact absurd hPos (by decide)⟩ (by sep_perm)
  · dsimp only [writeStdoutClampedFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    rw [X86.sepConj_emp]
    refine X86.pure_sepConj_elim_left fun hret => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (BitVec.ofNat 64 n))
    have hnPos : 1 ≤ n := Nat.le_min.mpr ⟨hPos, by decide⟩
    have hnLe : n ≤ chunk.length := Nat.min_le_left _ _
    have hToNat : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLenNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]
    rw [hToNat, hLenNat]
    exact X86.pure_sepConj_intro_left ⟨hret, hnPos, hnLe⟩ (by sep_perm)

/-- Generic `memcpy(dst, src, srcBs.length)` adapter with automatic no-wrap extraction and TLS. -/
theorem memcpy_generic_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hMemcpyCode : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (tp : BitVec 64) {dq : Dfrac} (dst src : BitVec 64) (dstOld srcBs : List (BitVec 8))
    (hLen : dstOld.length = srcBs.length) (hLt : srcBs.length < 2 ^ 64) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "memcpy") ctx
      { cc := sysv6Cc
        stackNeed := 0
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
                ⌜a0 = dst ∧ a1 = src ∧ a2 = BitVec.ofNat 64 srcBs.length⌝ ∗
                (X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs)
              | _ => ⌜False⌝
            post := fun _ rets =>
              ⌜rets = [.int .w64 dst]⌝ ∗
              (X86.ptsTo dst .full srcBs ∗ X86.ptsTo src dq srcBs) } } := by
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((memcpy_fnSpecAt (cfg := pureMemCfg onExit oom onFault)
      (pl := pl) dst src dq srcBs dstOld rfl).mono_ctx hMemcpyCode)
  rw [hMemcpySym]
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => X86.emp) rfl rfl rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [memcpyFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hd, hs, hl⟩ => ?_
    refine X86.Entails.trans (X86.sepConj_mono ptsTo_no_wrap ptsTo_no_wrap) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜dst.toNat + dstOld.length ≤ 2 ^ 64⌝ ∗ ⌜src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      X86.ptsTo dst .full dstOld ∗ X86.ptsTo src dq srcBs) ?_
    refine X86.pure_sepConj_elim_left fun hDstWrap => X86.pure_sepConj_elim_left fun hSrcWrap => ?_
    rw [hLen] at hDstWrap
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    rw [X86.sepConj_emp]
    exact X86.pure_sepConj_intro_left
      ⟨hd, hs, by rw [hl]; change (BitVec.ofNat 64 srcBs.length).toNat = srcBs.length
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt],
       hLen, hDstWrap, hSrcWrap⟩ X86.Entails.rfl
  · dsimp only [memcpyFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    rw [X86.sepConj_emp]
    exact X86.bupd_intro _

/-- Zero-length `memmove(dst, src, 0)` no-op adapter with arbitrary frame `P` and TLS. -/
theorem memmove_zero_fnSpecAt {onExit : ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (hMemPl : MuslRustX86MemPlacement pl)
    (hMemmoveSym : pl.symAddr "memmove" = pl.atomAddr memmoveAtomId)
    (hMemmoveCode : ctx ⊢ CodeAtomLoaded memmoveAtom pl ∗ CodeAtomLoaded memcpyAtom pl)
    (tp : BitVec 64) (dst src : BitVec 64) (P : X86.SepProp) :
    FnSpecAt (pureMemCfg onExit oom onFault) (pl.symAddr "memmove") ctx
      { cc := sysv6Cc
        stackNeed := 0
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | [.int .w64 a0, .int .w64 a1, .int .w64 a2, _, _, _] =>
                ⌜a0 = dst ∧ a1 = src ∧ a2 = 0#64⌝ ∗ P
              | _ => ⌜False⌝
            post := fun _ rets => ⌜rets = [.int .w64 dst]⌝ ∗ P } } := by
  have hBase := fnSpecAt_withTls rfl (some tp)
    ((memmove_fnSpecAt (cfg := pureMemCfg onExit oom onFault)
      (pl := pl) dst src .full [] [] rfl hMemPl).mono_ctx hMemmoveCode)
  rw [hMemmoveSym]
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => P) rfl rfl rfl (Nat.le_refl _)
    (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [memmoveFnSpec, memcpyFnSpec, readCallConvArgs, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine X86.pure_sepConj_elim_left fun ⟨hd, hs, hl⟩ => ?_
    refine X86.Entails.trans ?_ (X86.bupd_intro _)
    refine X86.pure_sepConj_intro_left trivial ?_
    simp only [X86.ptsTo_nil, X86.emp_sepConj]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj P).symm) ?_
    refine X86.sepConj_mono_left P ?_
    have hD : dst.toNat + 0 ≤ 2 ^ 64 := by have := dst.isLt; omega
    have hS : src.toNat + 0 ≤ 2 ^ 64 := by have := src.isLt; omega
    exact X86.pure_sepConj_intro_left ⟨hd, hs, by rw [hl]; decide, trivial, hD, hS⟩ X86.Entails.rfl
  · dsimp only [memmoveFnSpec, memcpyFnSpec, readCallConvRets, sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    simp only [X86.ptsTo_nil, X86.sepConj_emp]
    exact X86.bupd_intro _

end VerifiedLibraries.MuslRustX86

end
