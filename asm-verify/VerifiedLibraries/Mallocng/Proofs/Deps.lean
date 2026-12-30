/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts

/-!
# `Mallocng` External Dependency Interface (`VerifiedLibraries.Mallocng.Proofs.Deps`)

Extends `VerifiedLibraries.MuslRust.MuslAllocDepsIface` with:
1. Zero-initialized anonymous `PROT_READ | PROT_WRITE` `mmap` (`mmapAnonRwZeroSpec`), matching Linux
   `MAP_ANONYMOUS` semantics relied upon by `mallocng` (`g->active_idx == 0` and `[slot - 4] == 0`
   canaries on newly mapped group pages).
2. Read-without-initializing over `ptsToUninit` (`read_uninit_in_ctx`), needed for C bitfield
   read-modify-write sequences (`ldr + bfi/and/orr + str`) on `m->flags` and `g->active_idx` and
   cycling-offset seed reads on newly carved nested-group slots.
3. Persistent `AuxvRandomCtx` capturing post-init `__libc` (`LibcPostInitCtx`), the auxiliary vector
   `encodeAuxvPairs pairs`, and the persistent 16-byte `AT_RANDOM` (`25`) buffer when present.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`),
    producing Linux's zero-filled `ptsTo rb'.x0 .full (List.replicate pgLen 0#8)` pages. -/
abbrev mmapAnonRwZeroSpec : AbiSpec := VerifiedLibraries.MuslRust.mmapAnonRwZeroSpec

#derive_abi_frames mmapAnonRwZeroSpec

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`),
    producing Linux's zero-filled `ptsTo rb'.x0 .full (List.replicate pgLen 0#8)` pages together
    with `vmaToken rb'.x0 pgLen`. -/
abbrev mmapAnonRwZeroVmaSpec : AbiSpec := VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpec

#derive_abi_frames mmapAnonRwZeroVmaSpec

/-- Persistent post-`__init_libc` context required by `mallocng`:
    - `LibcPostInitCtx libcAddr auxvPtr secureByte` (`need_locks = 0`, `auxv = auxvPtr`, `page_size = 4096`),
    - `ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)` with non-zero tags,
    - `ptsTo randPtr .discarded rand16` (`rand16.length = 16`, `randPtr.toNat + 16 ≤ 2 ^ 64`)
      backing any `(25#64, randPtr)` (`AT_RANDOM`) entry in `pairs`. -/
def MallocngLibcAuxvCtx (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) : SepProp :=
  ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (∀ p ∈ pairs, p.1 = 25#64 → p.2 = randPtr) ∧
    auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    rand16.length = 16 ∧
    randPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  LibcPostInitCtx libcAddr auxvPtr secureByte ∗
  ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
  ptsTo randPtr .discarded rand16

instance instSepPersistentMallocngLibcAuxvCtx
    (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) :
    SepPersistent (MallocngLibcAuxvCtx libcAddr auxvPtr pairs randPtr rand16 secureByte) := by
  unfold MallocngLibcAuxvCtx
  infer_instance

private theorem encodeAuxvPairs_length_deps (pairs : List (BitVec 64 × BitVec 64)) :
    (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => decide
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [VerifiedLibraries.MuslRust.encodeAuxvPairs, List.length_append,
      AtomSep.Pure.leBytes64_length, ih, List.length_cons]
    omega

private theorem execveAuxvPtr_bound_deps {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) (hsp : sp0 = AtomSep.Process.execveInitialSp inputs) :
    let pairs := AtomSep.Process.execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (AtomSep.Process.execveAuxvPtr sp0 inputs).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    (AtomSep.Process.execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by
  intro pairs
  have hb := AtomSep.Process.execve_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hpairs_len : pairs.length = 18 + inputs.init.auxv.extra.length :=
    AtomSep.Process.length_execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hextra_le : inputs.init.auxv.extra.length ≤ 6 := hv.2.1.1.extra_le
  have harg_le : 8 * (inputs.argv.length + inputs.envp.length) ≤ 128 * 1024 * 1024 := by
    have htot := hv.1.total
    have hceil := hv.2.1.2.1.size_ceil
    unfold argBytes argLimit STK_LIM ARG_MAX at htot
    unfold STACK_SIZE_MAX at hceil
    omega
  have hauxv_nat :
      (AtomSep.Process.execveAuxvPtr sp0 inputs).toNat =
        AtomSep.Process.execveInitialSpNat inputs + 8 * (inputs.argv.length + inputs.envp.length + 3) := by
    subst hsp
    unfold AtomSep.Process.execveAuxvPtr
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    have hlt1 : 8 * (inputs.argv.length + inputs.envp.length + 3) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega⟩

private theorem execveStackLayout_encodeAuxvPairs_drop_deps {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) (hsp : sp0 = AtomSep.Process.execveInitialSp inputs) :
    ∀ (rem k : Nat),
      k + rem = (AtomSep.Process.execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length →
      AtomSep.Process.ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
        ptsTo (AtomSep.Process.execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (VerifiedLibraries.MuslRust.encodeAuxvPairs
            ((AtomSep.Process.execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k)) := by
  let pairs := AtomSep.Process.execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let auxvPtr := AtomSep.Process.execveAuxvPtr sp0 inputs
  let E := AtomSep.Process.ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hbnd := (execveAuxvPtr_bound_deps (phdrAddr := phdrAddr) (phnum := phnum)
    (entryAddr := entryAddr) hv hsp).1
  intro rem
  induction rem with
  | zero =>
    intro k hk_rem
    have hk_eq : k = pairs.length := by omega
    have hdrop : pairs.drop k = [] := by rw [hk_eq, List.drop_length]
    rw [hdrop, hk_eq]
    dsimp only [VerifiedLibraries.MuslRust.encodeAuxvPairs]
    have hnull :
        E ⊢ ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64 ∗
          ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * pairs.length + 8)) .discarded 0#64 :=
      AtomSep.Process.ExecveStackLayout.auxv_null_ptsTo
    dsimp only [ptsToU64] at hnull
    have haddr :
        (auxvPtr + BitVec.ofNat 64 (16 * pairs.length)) +
          BitVec.ofNat 64 (leBytes64 0#64).length =
          auxvPtr + BitVec.ofNat 64 (16 * pairs.length + 8) := by
      rw [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ptsTo_append (by decide), haddr]
    exact hnull
  | succ rem' ih =>
    intro k hk_rem
    have hk : k < pairs.length := by dsimp only [pairs]; omega
    have hdrop : pairs.drop k = pairs[k] :: pairs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]
    rcases he : pairs[k] with ⟨tag, val⟩
    dsimp only [VerifiedLibraries.MuslRust.encodeAuxvPairs]
    have hentry :
        E ⊢ ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (pairs[k]'hk).1 ∗
          ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * k + 8)) .discarded (pairs[k]'hk).2 :=
      AtomSep.Process.ExecveStackLayout.auxv_entry_ptsTo hk
    rw [he] at hentry
    dsimp only [ptsToU64] at hentry
    have haddr8 :
        (auxvPtr + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 (leBytes64 tag).length =
          auxvPtr + BitVec.ofNat 64 (16 * k + 8) := by
      rw [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp16 :
        E ⊢ ptsTo (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (leBytes64 tag ++ leBytes64 val) := by
      rw [ptsTo_append (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide),
        haddr8]
      exact hentry
    have htail := ih (k + 1) (by omega)
    have hcomb :
        E ⊢ ptsTo (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (leBytes64 tag ++ leBytes64 val) ∗
          ptsTo (auxvPtr + BitVec.ofNat 64 (16 * (k + 1))) .discarded
            (VerifiedLibraries.MuslRust.encodeAuxvPairs (pairs.drop (k + 1))) :=
      Entails.trans (sepAnd_intro hp16 htail) (Entails.of_eq (pers_and_eq_sepConj _ _))
    have h16_len : (leBytes64 tag ++ leBytes64 val).length = 16 := by
      rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
    have haddr16 :
        (auxvPtr + BitVec.ofNat 64 (16 * k)) +
          BitVec.ofNat 64 (leBytes64 tag ++ leBytes64 val).length =
          auxvPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [h16_len, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (auxvPtr + BitVec.ofNat 64 ·) (by omega)
    have htot_len :
        (leBytes64 tag ++ leBytes64 val).length +
          (VerifiedLibraries.MuslRust.encodeAuxvPairs (pairs.drop (k + 1))).length ≤ 2 ^ 64 := by
      rw [h16_len, encodeAuxvPairs_length_deps, List.length_drop]
      dsimp only [pairs] at hbnd hk_rem ⊢
      omega
    rw [ptsTo_append htot_len, haddr16]
    exact hcomb

/-- Combine persistent `ExecveStackLayout` and `LibcPostInitCtx` into `MallocngLibcAuxvCtx`. -/
theorem mallocngLibcAuxvCtx_of_execve (libcAddr sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let pairs := AtomSep.Process.execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (AtomSep.Process.ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      VerifiedLibraries.MuslRust.LibcPostInitCtx libcAddr (AtomSep.Process.execveAuxvPtr sp0 inputs) 0#8) ⊢
    (AtomSep.Process.ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      MallocngLibcAuxvCtx
        libcAddr (AtomSep.Process.execveAuxvPtr sp0 inputs) pairs
        (AtomSep.Process.execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8) := by
  intro pairs
  let E := AtomSep.Process.ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hvalid_dup : E ⊢ ⌜inputs.Valid ∧ sp0 = AtomSep.Process.execveInitialSp inputs ∧ sp0.toNat % 16 = 0⌝ ∗ E :=
    Entails.trans (Entails.of_eq (pers_dup E)) (sepConj_mono_left E AtomSep.Process.ExecveStackLayout.valid_and_sp)
  refine Entails.trans (sepConj_mono_left _ hvalid_dup) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv, hsp, _⟩ => ?_
  have hbnd := execveAuxvPtr_bound_deps (phdrAddr := phdrAddr) (phnum := phnum)
    (entryAddr := entryAddr) hv hsp
  have htag_nz : ∀ p ∈ pairs, p.1 ≠ 0#64 :=
    AtomSep.Process.execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1
  have htag_rand : ∀ p ∈ pairs, p.1 = 25#64 → p.2 = AtomSep.Process.execveRandomAddr inputs := by
    have hpw := AtomSep.Process.execveAuxvEntries_pairwise_tags phdrAddr 56 phnum entryAddr hv.2.1.1
    have hscan :=
      (AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro p hp hp1
    have hmem : (25#64, p.2) ∈ pairs := by
      rcases p with ⟨t, v⟩
      dsimp only at hp1
      subst hp1
      exact hp
    have h1 := AtomSep.Process.scanAuxvPairs_of_mem_pairwise hpw hmem
    exact h1.symm.trans hscan
  have hauxv_pts :
      E ⊢ ptsTo (AtomSep.Process.execveAuxvPtr sp0 inputs) .discarded
        (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs) := by
    have h0 := execveStackLayout_encodeAuxvPairs_drop_deps (phdrAddr := phdrAddr) (phnum := phnum)
      (entryAddr := entryAddr) hv hsp pairs.length 0 (Nat.zero_add _)
    simpa [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using h0
  have hrand_pts : E ⊢ ptsTo (AtomSep.Process.execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
    AtomSep.Process.ExecveStackLayout.random_ptsTo
  have he_all :
      E ⊢ E ∗
        ptsTo (AtomSep.Process.execveAuxvPtr sp0 inputs) .discarded
          (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs) ∗
        ptsTo (AtomSep.Process.execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
    Entails.trans (Entails.of_eq (pers_dup E))
      (sepConj_mono_right E
        (Entails.trans (Entails.of_eq (pers_dup E)) (sepConj_mono hauxv_pts hrand_pts)))
  unfold MallocngLibcAuxvCtx
  refine Entails.trans (sepConj_mono_left _ he_all) ?_
  have hpure :
      (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      (∀ p ∈ pairs, p.1 = 25#64 → p.2 = AtomSep.Process.execveRandomAddr inputs) ∧
      (AtomSep.Process.execveAuxvPtr sp0 inputs).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
      inputs.init.auxv.randomBytes.length = 16 ∧
      (AtomSep.Process.execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 :=
    ⟨htag_nz, htag_rand, hbnd.1, hv.2.1.1.random16, hbnd.2⟩
  refine Entails.trans ?_ (sepConj_mono_right E (pure_sepConj_intro_left hpure Entails.rfl))
  sep_perm

/-- External `MuslRust` + memory-model dependency bundle consumed by `VerifiedLibraries.Mallocng`. -/
structure MallocngDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) extends
    MuslAllocVmaDepsIface onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      (∀ rt, inst ≠ .sysReg false 0x5a20#15 rt) →
      (match (generalizing := false) inst with | .msrDitImm _ => true | .sysReg false sysreg _ => sysreg == 0x5a15#15 | _ => false) = false →
      isDetPureInst inst = true →
      isMovprfxInst inst = false →
      isExclLoadInst inst = false →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

/-- Upgrade any `MuslAllocVmaDepsIface onExit pl` directly into a `MallocngDepsIface onExit pl`
    using `ProofLib`'s `AtomSep.Reaches.step_mem_read_uninit_in_ctx`. -/
def MallocngDepsIface.ofMuslAllocVmaDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIface onExit pl) : MallocngDepsIface onExit pl where
  toMuslAllocVmaDepsIface := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngDepsIface.ofMuslAllocVmaDeps_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocVmaDepsIface onExit pl) :
    (MallocngDepsIface.ofMuslAllocVmaDeps d).Ctx = d.Ctx := rfl

abbrev MallocngDepsIface.ofMuslAllocDeps := @MallocngDepsIface.ofMuslAllocVmaDeps

@[simp] theorem MallocngDepsIface.ofMuslAllocDeps_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocVmaDepsIface onExit pl) :
    (MallocngDepsIface.ofMuslAllocDeps d).Ctx = d.Ctx := rfl

abbrev mmapAnonRwZeroSpecAt (vg : VaGranularity) : AbiSpec :=
  VerifiedLibraries.MuslRust.mmapAnonRwZeroSpecAt vg

#derive_abi_frames mmapAnonRwZeroSpecAt

abbrev mmapAnonRwZeroVmaSpecAt (vg : VaGranularity) : AbiSpec :=
  VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg

#derive_abi_frames mmapAnonRwZeroVmaSpecAt

/-- Granularity-parameterized `MallocngDepsIface`. -/
structure MallocngDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends MuslAllocVmaDepsIfaceAt vg onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      (∀ rt, inst ≠ .sysReg false 0x5a20#15 rt) →
      (match (generalizing := false) inst with | .msrDitImm _ => true | .sysReg false sysreg _ => sysreg == 0x5a15#15 | _ => false) = false →
      isDetPureInst inst = true →
      isMovprfxInst inst = false →
      isExclLoadInst inst = false →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

def MallocngDepsIfaceAt.ofMuslAllocVmaDeps {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) : MallocngDepsIfaceAt vg onExit pl where
  toMuslAllocVmaDepsIfaceAt := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngDepsIfaceAt.ofMuslAllocVmaDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) :
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps d).Ctx = d.Ctx := rfl

abbrev MallocngDepsIfaceAt.ofMuslAllocDeps := @MallocngDepsIfaceAt.ofMuslAllocVmaDeps

@[simp] theorem MallocngDepsIfaceAt.ofMuslAllocDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) :
    (MallocngDepsIfaceAt.ofMuslAllocDeps d).Ctx = d.Ctx := rfl

/-- Non-`mremap` core subset of `MallocngDepsIfaceAt`, for binaries that omit `realloc`/`mremap`. -/
structure MallocngCoreDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends MuslAllocCoreVmaDepsIfaceAt vg onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      (∀ rt, inst ≠ .sysReg false 0x5a20#15 rt) →
      (match (generalizing := false) inst with | .msrDitImm _ => true | .sysReg false sysreg _ => sysreg == 0x5a15#15 | _ => false) = false →
      isDetPureInst inst = true →
      isMovprfxInst inst = false →
      isExclLoadInst inst = false →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

/-- Upgrade any `MuslAllocCoreVmaDepsIfaceAt vg onExit pl` into a `MallocngCoreDepsIfaceAt`. -/
def MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocCoreVmaDepsIfaceAt vg onExit pl) : MallocngCoreDepsIfaceAt vg onExit pl where
  toMuslAllocCoreVmaDepsIfaceAt := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocCoreVmaDepsIfaceAt vg onExit pl) :
    (MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps d).Ctx = d.Ctx := rfl

/-- Forget the `mremap` contracts to view any `MallocngDepsIfaceAt` as a `MallocngCoreDepsIfaceAt`. -/
def MallocngDepsIfaceAt.toCore {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MallocngDepsIfaceAt vg onExit pl) : MallocngCoreDepsIfaceAt vg onExit pl where
  toMuslAllocCoreVmaDepsIfaceAt := d.toMuslAllocVmaDepsIfaceAt.toCore
  read_uninit_in_ctx := d.read_uninit_in_ctx

@[simp] theorem MallocngDepsIfaceAt.toCore_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MallocngDepsIfaceAt vg onExit pl) :
    d.toCore.Ctx = d.Ctx := rfl

end VerifiedLibraries.Mallocng
end
