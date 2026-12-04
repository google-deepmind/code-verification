/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import LibsignalBinary.Proofs.Spqr.Spec
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# `spqr::encoding::gf::check_accelerated::use_accelerated` (`LibsignalBinary.Proofs.Spqr.CpuCheck`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for SPQR's runtime PMULL/SHA3 feature detection
(`use_accelerated::STORAGE`, `use_accelerated::init`, `LazyLock::force` `call_once_force` closure,
and `std::sys::sync::once::futex::Once::call`) in `LibsignalBinary`:

1. `once_call_incomplete_state_atom_ok` / `once_call_incomplete_state_sym_ok`:
   extends `VerifiedLibraries.RustStd`'s `Once::call` first-initialization contract to expose
   `ptsToU8 (rb.x1 + 4#64) .full 0#8` (`OnceState.poisoned == false`) to `LazyLock`'s
   `call_once_force` closure, while re-exporting `once_call_complete_sym_ok` for subsequent calls.
2. `use_accelerated_init_atom_ok`: verifies `use_accelerated::init` (`68` B), calling
   `cpufeatures::aarch64::getauxval_hwcap` (`AT_HWCAP`) when `STORAGE[0] = 0xff#8` and storing
   `accelFlagByte hwcapVal` (`0#8` on portable `AT_HWCAP = 0x3`, `0x3 &&& 0x18 == 0`).
3. `call_once_force_atom_ok` and turnkey `use_accelerated_once_call_sym_ok`: transitions
   `SpqrWritableInit pl` directly to `SpqrCpuStorageReadyAt pl (accelFlagByte hwcapVal)`
   (`SpqrCpuStorageReady pl` when `(hwcapVal &&& 0x18#64) == 0#64`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.CpuCheck

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepExists sepExists_elim sepExists_sepConj_left
  sepConj_elim_left sepConj_elim_right sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
  rwDataAtomInit_realizes_bytes roDataAtomLoaded_extract_abs64
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded RWDataAtomInit
  dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.RustStd (
  onceCallCompleteSpec once_call_complete_atom_ok once_call_complete_sym_ok
  aarch64Cas4AcqSpec aarch64Swp4RelSpec
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom
)
open LibsignalBinary.Proofs.Spqr.Spec (SpqrWritableInit)
open LibsignalBinary.Generated.Spqr (
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0Atom
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated4initAtom
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCNvMNtBa_9lazy_lockINtB1a_8LazyLockNtNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated9InitTokenE5force0E0B1PAtom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_0Atom
)

/-! ## 1. Symbols, Atoms, & `STORAGE` State Predicates -/

/-- Mangled symbol name for `cpufeatures::aarch64::getauxval_hwcap`. -/
@[expose] def getauxvalHwcapSym : String :=
  "_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap"

/-- Mangled symbol name for `std::sys::sync::once::futex::Once::call`. -/
@[expose] def onceCallSym : String :=
  "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"

/-- `use_accelerated::STORAGE` (`24` B writable `.data` atom). -/
abbrev storageAtom :=
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE_0Atom

/-- `use_accelerated::init` (`68` B `.text` atom). -/
abbrev initAtom :=
  rNvNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated4initAtom

/-- `Once::call_once_force` closure shim for `use_accelerated::STORAGE` (`64` B `.text` atom). -/
abbrev forceClosureAtom :=
  rNCINvMs0_NtNtCsiKaSbYLw9fL_3std4sync4onceNtB8_4Once15call_once_forceNCNvMNtBa_9lazy_lockINtB1a_8LazyLockNtNtNtNtNtCs9vWyNfiRYgx_4spqr8encoding2gf17check_accelerated15use_accelerated9InitTokenE5force0E0B1PAtom

/-- `40`-byte `.rodata` vtable whose `+0x20` slot points to `forceClosureAtom`. -/
abbrev forceVtableAtom :=
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_0Atom

/-- Byte written to `use_accelerated::STORAGE[0]` after `getauxval_hwcap()` returns `hwcapVal`:
`0#8` (portable path) iff `(hwcapVal &&& 0x18#64) == 0#64` (neither PMULL bit 4? nor SHA3;
specifically `tst x0, #0x18; cset w8, ne` tests bits 3 and 4, which are both `0` on `AT_HWCAP = 0x3`). -/
@[expose] def accelFlagByte (hwcapVal : BitVec 64) : BitVec 8 :=
  if (hwcapVal &&& 0x18#64) == 0#64 then 0#8 else 1#8

theorem accelFlagByte_of_mask_zero {hwcapVal : BitVec 64}
    (h : (hwcapVal &&& 0x18#64) = 0#64) :
    accelFlagByte hwcapVal = 0#8 := by
  simp [accelFlagByte, h]

theorem accelFlagByte_three : accelFlagByte 0x3#64 = 0#8 := rfl

theorem accelFlagByte_hw : accelFlagByte 0x2319fb#64 = 1#8 := rfl

/-- Persistent `.text` + `.rodata` atoms needed by `use_accelerated` initialization. -/
@[expose] def SpqrCpuCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded initAtom pl ∗
  CodeAtomLoaded forceClosureAtom pl ∗
  RODataAtomLoaded forceVtableAtom pl

instance instSepPersistentSpqrCpuCodeCtx (pl : LinkPlacement) :
    SepPersistent (SpqrCpuCodeCtx pl) := by
  unfold SpqrCpuCodeCtx
  infer_instance

/-- Initialized state of `use_accelerated::STORAGE` (`24` B at `pl.atomAddr storageAtom.id`):
- `+0`: `flag` (`0#8` for portable path, `1#8` for accelerated path) followed by 7 zero padding bytes,
- `+8`: function pointer `pl.atomAddr initAtom.id`,
- `+16`: `Once` state word `ONCE_COMPLETE = 0#32` followed by 4 zero padding bytes. -/
@[expose] def SpqrCpuStorageReadyAt (pl : LinkPlacement) (flag : BitVec 8) : SepProp :=
  let base := pl.atomAddr storageAtom.id
  ⌜base.toNat % 8 = 0 ∧ base.toNat + 24 ≤ 2 ^ 48⌝ ∗
  ptsToU8 base .full flag ∗
  ptsTo (base + 1#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (base + 8#64) .full (pl.atomAddr initAtom.id) ∗
  ptsToU32 (base + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
  ptsTo (base + 20#64) .full (List.replicate 4 0#8)

/-- Portable-path (`flag = 0#8`) initialized state of `use_accelerated::STORAGE`. -/
abbrev SpqrCpuStorageReady (pl : LinkPlacement) : SepProp :=
  SpqrCpuStorageReadyAt pl 0#8

/-- Either uninitialized (`false` → `SpqrWritableInit pl`) or portable-ready (`true` → `SpqrCpuStorageReady pl`). -/
@[expose] def SpqrCpuStorageAny (pl : LinkPlacement) : Bool → SepProp
  | false => SpqrWritableInit pl
  | true => SpqrCpuStorageReady pl

private theorem rwDataAtomInit_bounds_24 (pl : LinkPlacement) :
    RWDataAtomInit storageAtom pl ⊢
      ⌜(pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48⌝ ∗ RWDataAtomInit storageAtom pl := by
  unfold RWDataAtomInit
  apply sepExists_elim
  intro slice
  apply pure_sepConj_elim_left
  intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  have hsz : storageAtom.size = 24 := rfl
  rw [hsz] at hb
  refine pure_sepConj_intro_left hb.2.2 ?_
  exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
    (Carbon.sepExists_intro
      (fun sl => ⌜Carbon.ObjLink.dataAtomRealizesSlice storageAtom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr storageAtom.id) .full sl)
      slice)

/-- Unpack `SpqrWritableInit pl` into its constituent fields at `+0`, `+1`, `+8`, `+16`, `+20`. -/
theorem spqrWritableInit_unpack (pl : LinkPlacement)
    (halign : (pl.atomAddr storageAtom.id).toNat % 8 = 0) :
    SpqrWritableInit pl ⊢
      let base := pl.atomAddr storageAtom.id
      ⌜base.toNat % 8 = 0 ∧ base.toNat + 24 ≤ 2 ^ 48⌝ ∗
      ptsToU8 base .full 0xff#8 ∗
      ptsTo (base + 1#64) .full (List.replicate 7 0#8) ∗
      ptsToU64 (base + 8#64) .full (pl.atomAddr initAtom.id) ∗
      ptsToU32 (base + 16#64) .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
      ptsTo (base + 20#64) .full (List.replicate 4 0#8) := by
  unfold SpqrWritableInit
  refine Entails.trans (rwDataAtomInit_bounds_24 pl) ?_
  apply pure_sepConj_elim_left
  intro hbnd48
  refine pure_sepConj_intro_left ⟨halign, hbnd48⟩ ?_
  refine Entails.trans (rwDataAtomInit_realizes_bytes storageAtom pl) ?_
  have hlen_u64 : (Arm64.leBytes64 (pl.atomAddr initAtom.id)).length = 8 := rfl
  have hlen_u32 :
      (Arm64.leBytes32 VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE).length = 4 := rfl
  have hbytes :
      Carbon.realizeRODataBytes storageAtom pl =
        ([0xff#8] ++ List.replicate 7 0#8) ++
          Arm64.leBytes64 (pl.atomAddr initAtom.id) ++
          (Arm64.leBytes32 VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ++
            List.replicate 4 0#8) := by
    have hresolve :
        pl.resolveTarget (.atom initAtom.id 0) 0 = pl.atomAddr initAtom.id := by
      simp
    change ([0xff#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
        (Arm64.leBytes64 (pl.resolveTarget (.atom initAtom.id 0) 0) ++
          [0x03#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8])) = _
    rw [hresolve]
    rfl
  rw [hbytes]
  have h16_8 :
      (([0xff#8] ++ List.replicate 7 0#8) ++ Arm64.leBytes64 (pl.atomAddr initAtom.id)).length +
        (Arm64.leBytes32 VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ++
          List.replicate 4 0#8).length ≤ 2 ^ 64 := by
    simp [hlen_u64, hlen_u32]
  have h8_8 :
      ([0xff#8] ++ List.replicate 7 0#8).length +
        (Arm64.leBytes64 (pl.atomAddr initAtom.id)).length ≤ 2 ^ 64 := by
    simp [hlen_u64]
  have h1_7 : ([0xff#8] : List (BitVec 8)).length + (List.replicate 7 0#8).length ≤ 2 ^ 64 := by
    decide
  have h4_4 :
      (Arm64.leBytes32 VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE).length +
        (List.replicate 4 0#8).length ≤ 2 ^ 64 := by
    simp [hlen_u32]
  rw [Carbon.ptsTo_append h16_8, Carbon.ptsTo_append h8_8, Carbon.ptsTo_append h1_7,
      Carbon.ptsTo_append h4_4]
  simp only [List.length_append, List.length_singleton, List.length_replicate,
    hlen_u64, hlen_u32]
  have hadd20 : pl.atomAddr storageAtom.id + BitVec.ofNat 64 (1 + 7 + 8) + BitVec.ofNat 64 4 =
      pl.atomAddr storageAtom.id + 20#64 := by
    rw [BitVec.add_assoc]; rfl
  have h8 : BitVec.ofNat 64 (1 + 7) = 8#64 := rfl
  have h16 : BitVec.ofNat 64 (1 + 7 + 8) = 16#64 := rfl
  rw [hadd20, h8, h16]
  dsimp only [ptsToU8, ptsToU64, ptsToU32]
  sep_perm

theorem storage_add8_ne_zero {base : BitVec 64} (hbnd : base.toNat + 24 ≤ 2 ^ 48) :
    base + 8#64 ≠ 0#64 := by
  intro heq
  have hlt : base.toNat + 8 < 2 ^ 64 := by omega
  have hto : (base + 8#64).toNat = base.toNat + 8 := by
    rw [BitVec.toNat_add]; change (base.toNat + 8) % 2 ^ 64 = base.toNat + 8
    exact Nat.mod_eq_of_lt hlt
  have h0 : (base + 8#64).toNat = 0 := by rw [heq]; rfl
  omega

theorem storage_add16_align4 {base : BitVec 64}
    (halign : base.toNat % 8 = 0) (hbnd : base.toNat + 24 ≤ 2 ^ 48) :
    (base + 16#64).toNat % 4 = 0 := by
  have hlt : base.toNat + 16 < 2 ^ 64 := by omega
  have hto : (base + 16#64).toNat = base.toNat + 16 := by
    rw [BitVec.toNat_add]; change (base.toNat + 16) % 2 ^ 64 = base.toNat + 16
    exact Nat.mod_eq_of_lt hlt
  rw [hto]; omega

/-! ## 2. `Once::call` with `OnceState` (`[x1 + 4] = 0#8`) Exposed to Closure -/

/-- Closure contract for `&mut dyn FnMut(&OnceState)` invoked by `Once::call` on an unpoisoned
    `ONCE_INCOMPLETE` cell: exposes `x0 = closurePtr` and `[x1 + 4] = 0#8` (`poisoned = false`). -/
@[expose] def onceStateClosureSpec (closurePtr : BitVec 64) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := closureStack
  pre := fun rb =>
    ⌜rb.x0 = closurePtr⌝ ∗
    ptsToU8 (rb.x1 + 4#64) .full 0#8 ∗
    closurePre
  post := fun rb _ =>
    ptsToU8 (rb.x1 + 4#64) .full 0#8 ∗
    closurePost

theorem onceStateClosureSpec_frameX16 (closurePtr : BitVec 64) (closureStack : Nat)
    (closurePre closurePost : SepProp) :
    (onceStateClosureSpec closurePtr closureStack closurePre closurePost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem onceStateClosureSpec_frameX30 (closurePtr : BitVec 64) (closureStack : Nat)
    (closurePre closurePost : SepProp) :
    (onceStateClosureSpec closurePtr closureStack closurePre closurePost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- First-initialization contract for `Once::call` using `onceStateClosureSpec`. -/
@[expose] def onceCallStateIncompleteSpec (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) : AbiSpec where
  stackNeed := 96 + closureStack
  pre := fun rb =>
    ⌜rb.x0 = oncePtr ∧
      oncePtr.toNat % 4 = 0 ∧
      rb.x2 = closurePtr ∧
      rb.x3 = vtablePtr⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePre
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU32 oncePtr .full VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
    ptsToU64 (vtablePtr + 0x20#64) dqVtab fnPtr ∗
    closurePost

theorem onceCallStateIncompleteSpec_frameX16
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) :
    (onceCallStateIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
      dqLse dqVtab lseFlag closureStack closurePre closurePost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem onceCallStateIncompleteSpec_frameX30
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) :
    (onceCallStateIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
      dqLse dqVtab lseFlag closureStack closurePre closurePost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  refine Reaches.mono_pre ?_ (Reaches.pure_left hk)
  sep_perm

private theorem readSlice16_eq (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b :=
  List.take_of_length_le (by simp [leBytes64])

private theorem readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice16_eq, Carbon.word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice16_eq, Carbon.word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ Carbon.word64OfBytesLE_append_leBytes64_zero b []

private theorem sp_sub_aligned {sp : BitVec 64} (n : Nat) (hn16 : n % 16 = 0) (hnlt : n < 2 ^ 64)
    (hsp : sp.toNat % 16 = 0) (hbound : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have hle : BitVec.ofNat 64 n ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]; exact hbound
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt]
  omega

private theorem callee_saved_regs_eq {pre post : MachineRegs} (h : CalleeSavedPreserved pre post) :
    post = { post with
      x19 := pre.x19, x20 := pre.x20, x21 := pre.x21, x22 := pre.x22,
      x23 := pre.x23, x24 := pre.x24, x25 := pre.x25, x26 := pre.x26,
      x27 := pre.x27, x28 := pre.x28, x29 := pre.x29, sp := pre.sp } := by
  cases post; cases h; subst_vars; rfl

private theorem exec_abi_call_norm {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P_rest R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (cap : Nat) (hok : AbiCallOk onExit entry ctx spec)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hpre : P_rest ⊢ (StackBelow rb.sp cap ∗ spec.pre rb) ∗ R)
    (hcont : ∀ rb' : MachineRegs,
      CalleeSavedPreserved rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } →
      Reaches onExit rb.x30
        (ctx ∗
          regsOwn { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
          StackBelow rb.sp cap ∗
          spec.post rb { rb' with
            x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
            x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
            x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R)
        post) :
    Reaches onExit entry (ctx ∗ regsOwn rb ∗ P_rest) post := by
  have hmono :
      (ctx ∗ regsOwn rb ∗ P_rest) ⊢
      ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ∗ (ctx ∗ R)) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hpre)) ?_
    conv => lhs; rw [pers_dup ctx]
    sep_perm
  refine Reaches.mono_pre hmono ?_
  refine ReachesAt.to_reaches (ReachesAt.frame (ctx ∗ R) (hok rb cap hsp hcap)) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb' => ?_
  have hpure_front :
      ((⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb') ∗
          (ctx ∗ R)) ⊢
        (⌜CalleeSavedPreserved rb rb'⌝ ∗
          (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hpure_front ?_
  refine Reaches.pure_left fun hcs => ?_
  have hnorm_eq := callee_saved_regs_eq hcs
  have hcs_norm : CalleeSavedPreserved rb { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } := by
    rw [← hnorm_eq]; exact hcs
  have hgoal_eq :
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) =
      (ctx ∗ regsOwn { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗
        StackBelow rb.sp cap ∗ spec.post rb { rb' with
        x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
        x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } ∗ R) := by
    rw [← hnorm_eq]
  rw [hgoal_eq]
  exact hcont rb' hcs_norm

/-- `std::sys::sync::once::futex::Once::call` code atom from `VerifiedLibraries.RustStd`. -/
abbrev onceCallAtom :=
  rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom

private theorem once_call_state_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag stateByte : BitVec 8) (closureStack : Nat)
    (closurePost : SepProp) (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (hx0 : rb2.x0 = 1#64) (hsp2 : rb2.sp = rb.sp - 96#64)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hcs2 :
      CalleeSavedPreserved
        { rb with
            x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
            x22 := rb2.x22, x23 := rb2.x23, x24 := rb2.x24,
            x29 := rb2.x29, sp := rb.sp - 96#64 }
        rb2) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + BitVec.ofNat 64 296)
      (ctx ∗ regsOwn rb2 ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 8 ∗
        ptsTo (rb.sp - 96#64 + 8#64) .full (leBytes32 0#32) ∗
        ptsTo (rb.sp - 96#64 + 12#64) .full [stateByte] ∗
        ptsToUninit (rb.sp - 96#64 + 12#64 + 1#64) 19 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  have hrb2 : rb2 = { rb2 with x0 := 1#64, sp := rb.sp - 96#64 } := by
    cases rb2; dsimp at hx0 hsp2; subst hx0 hsp2; rfl
  conv => arg 3; rw [hrb2]
  sym_steps
  sym_stack_free
  simp only [readSlice16_word0, readSlice16_word8]
  sym_ret

private theorem once_call_state_join {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (honce_align : rb.x0.toNat % 4 = 0)
    (hx8 : rb1.x8 = 0#64)
    (hx19 : rb1.x19 = rb.x0) (hx20 : rb1.x20 = rb.x2)
    (hx21 : rb1.x21 = rb.x3) (hsp1 : rb1.sp = rb.sp - 96#64)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceStateClosureSpec rb.x2 closureStack closurePre closurePost))
    (hcs1 :
      CalleeSavedPreserved
        { rb with
            x19 := rb.x0, x20 := rb.x2, x21 := rb.x3,
            x22 := rb1.x22, x23 := rb1.x23, x24 := rb1.x24,
            x29 := rb1.x29, sp := rb.sp - 96#64 }
        rb1) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + BitVec.ofNat 64 260)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 32 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 1#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePre)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  have hrb1 : rb1 = { rb1 with x8 := 0#64, x19 := rb.x0, x20 := rb.x2, x21 := rb.x3, sp := rb.sp - 96#64 } := by
    cases rb1; dsimp at hx8 hx19 hx20 hx21 hsp1; subst hx8 hx19 hx20 hx21 hsp1; rfl
  conv => arg 3; rw [hrb1]
  have hsp96 : (rb.sp - 96#64).toNat % 16 = 0 :=
    sp_sub_aligned 96 (by decide) (by decide) hsp hsp_bound
  have hcap_fn : (onceStateClosureSpec rb.x2 closureStack closurePre closurePost).stackNeed ≤
      (96 + closureStack) - 96 := by
    change closureStack ≤ (96 + closureStack) - 96; omega
  have hadd12 : (rb.sp - 96#64 + 8#64) + 4#64 = rb.sp - 96#64 + 12#64 := by
    rw [BitVec.add_assoc]; rfl
  sym_steps
  sym_step
  apply exec_abi_call_norm (96 + closureStack - 96) hfn
  · exact hsp96
  · exact hcap_fn
  · dsimp only [onceStateClosureSpec, ptsToU8]
    rw [hadd12]
    sep_cancel
    exact Entails.rfl
  · intro rb_blr hcs_blr
    dsimp only [onceStateClosureSpec, ptsToU8] at hcs_blr ⊢
    rw [hadd12]
    sym_steps
    sym_call hswp
    refine reaches_pure_4th fun ⟨hx0_swp, _⟩ => ?_
    dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_RUNNING] at hx0_swp
    rw [hx0_swp]
    have hcs_swp := ‹CalleeSavedPreserved _ _›
    refine Reaches.mono_pre ?hpre (once_call_state_epilogue lseAddr fnPtr dqLse dqVtab
      lseFlag 0#8 closureStack closurePost rb ?rb2 hsp hsp_bound ?hx0 ?hsp2 hcode ?hcs2)
    case hpre => sep_cancel; exact sepConj_elim_right _ _
    case hx0 => rfl
    case hsp2 => rfl
    case hcs2 =>
      exact {
        x25_eq := hcs1.x25_eq, x26_eq := hcs1.x26_eq
        x27_eq := hcs1.x27_eq, x28_eq := hcs1.x28_eq
        d8_eq := hcs_swp.d8_eq.trans (hcs_blr.d8_eq.trans hcs1.d8_eq)
        d9_eq := hcs_swp.d9_eq.trans (hcs_blr.d9_eq.trans hcs1.d9_eq)
        d10_eq := hcs_swp.d10_eq.trans (hcs_blr.d10_eq.trans hcs1.d10_eq)
        d11_eq := hcs_swp.d11_eq.trans (hcs_blr.d11_eq.trans hcs1.d11_eq)
        d12_eq := hcs_swp.d12_eq.trans (hcs_blr.d12_eq.trans hcs1.d12_eq)
        d13_eq := hcs_swp.d13_eq.trans (hcs_blr.d13_eq.trans hcs1.d13_eq)
        d14_eq := hcs_swp.d14_eq.trans (hcs_blr.d14_eq.trans hcs1.d14_eq)
        d15_eq := hcs_swp.d15_eq.trans (hcs_blr.d15_eq.trans hcs1.d15_eq) }

private theorem once_call_state_arm2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 96 ≤ rb.sp.toNat)
    (honce_align : rb.x0.toNat % 4 = 0)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_cas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceStateClosureSpec rb.x2 closureStack closurePre closurePost)) :
    Reaches onExit (pl.atomAddr onceCallAtom.id + 52#64)
      (ctx ∗
        regsOwn { rb with
          x8 := rb.sp - 96#64 + 8#64, x19 := rb.x0, x20 := rb.x2, x21 := rb.x3,
          x22 := 3#64, x24 := rb.sp - 96#64 + 16#64, x29 := rb.sp - 96#64 + 32#64,
          sp := rb.sp - 96#64 } ∗
        StackBelow (rb.sp - 96#64) (96 + closureStack - 96) ∗
        ptsToUninit (rb.sp - 96#64) 32 ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 48#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 3#32 ∗
        ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePre)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (96 + closureStack) ∗
            ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU32 rb.x0 .full 0#32 ∗
            ptsToU64 (rb.x3 + 32#64) dqVtab fnPtr ∗ closurePost) := by
  sym_steps
  sym_call hcas
  refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
  dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE] at hx0_cas
  rw [hx0_cas]
  sym_steps 4
  have hcs_cas := ‹CalleeSavedPreserved _ _›
  refine Reaches.mono_pre ?hpre2 (once_call_state_join lseAddr fnPtr dqLse dqVtab
    lseFlag closureStack closurePre closurePost rb ?rb1b hsp hsp_bound honce_align
    ?hx8b ?hx19b ?hx20b ?hx21b ?hsp1b hcode hven_swp hswp hfn ?hcs1b)
  case hpre2 => sep_cancel; exact sepConj_elim_right _ _
  case hx8b => rfl
  case hx19b => rfl
  case hx20b => rfl
  case hx21b => rfl
  case hsp1b => rfl
  case hcs1b =>
    exact {
      d8_eq := hcs_cas.d8_eq, d9_eq := hcs_cas.d9_eq
      d10_eq := hcs_cas.d10_eq, d11_eq := hcs_cas.d11_eq
      d12_eq := hcs_cas.d12_eq, d13_eq := hcs_cas.d13_eq
      d14_eq := hcs_cas.d14_eq, d15_eq := hcs_cas.d15_eq }

theorem once_call_incomplete_state_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_cas1 : pl.veneerAt onceCallAtom.id 0x60 = none)
    (hven_cas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceStateClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit (pl.atomAddr onceCallAtom.id) ctx
      (onceCallStateIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [onceCallStateIncompleteSpec,
    VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE,
    VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE]
  refine reaches_pure_4th fun ⟨hx0, honce_align, hx2, hx3⟩ => ?_
  subst hx0 hx2 hx3
  sym_stack_alloc 96
  sym_steps
  sym_branch hbr_ign
  · sym_steps
    sym_call hcas
    refine reaches_pure_4th fun ⟨hx0_cas, _⟩ => ?_
    dsimp only [VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE] at hx0_cas
    rw [hx0_cas]
    sym_steps 4
    have hcs_cas := ‹CalleeSavedPreserved _ _›
    refine Reaches.mono_pre ?hpre1 (once_call_state_join lseAddr fnPtr dqLse dqVtab
      lseFlag closureStack closurePre closurePost rb ?rb1a hsp hsp_bound honce_align
      ?hx8a ?hx19a ?hx20a ?hx21a ?hsp1a hcode hven_swp hswp hfn ?hcs1a)
    case hpre1 => sep_cancel; exact sepConj_elim_right _ _
    case hx8a => rfl
    case hx19a => rfl
    case hx20a => rfl
    case hx21a => rfl
    case hsp1a => rfl
    case hcs1a =>
      exact {
        d8_eq := hcs_cas.d8_eq, d9_eq := hcs_cas.d9_eq
        d10_eq := hcs_cas.d10_eq, d11_eq := hcs_cas.d11_eq
        d12_eq := hcs_cas.d12_eq, d13_eq := hcs_cas.d13_eq
        d14_eq := hcs_cas.d14_eq, d15_eq := hcs_cas.d15_eq }
  · refine Reaches.mono_pre ?hpre2 (once_call_state_arm2 lseAddr fnPtr dqLse dqVtab
      lseFlag closureStack closurePre closurePost rb hsp hsp_bound honce_align
      hcode hven_cas2 hven_swp hcas hswp hfn)
    sep_cancel

theorem once_call_incomplete_state_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lseAddr oncePtr closurePtr vtablePtr fnPtr : BitVec 64)
    (dqLse dqVtab : Dfrac) (lseFlag : BitVec 8) (closureStack : Nat)
    (closurePre closurePost : SepProp)
    (hsym : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded onceCallAtom pl)
    (hven_cas1 : pl.veneerAt onceCallAtom.id 0x60 = none)
    (hven_cas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none)
    (hven_swp : pl.veneerAt onceCallAtom.id 0x124 = none)
    (hcas :
      AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
        (aarch64Cas4AcqSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE))
    (hswp :
      AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
        (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING))
    (hfn :
      AbiCallOk onExit fnPtr ctx
        (onceStateClosureSpec closurePtr closureStack closurePre closurePost)) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallStateIncompleteSpec lseAddr oncePtr closurePtr vtablePtr fnPtr
        dqLse dqVtab lseFlag closureStack closurePre closurePost) := by
  rw [hsym]
  exact once_call_incomplete_state_atom_ok lseAddr oncePtr closurePtr vtablePtr fnPtr
    dqLse dqVtab lseFlag closureStack closurePre closurePost
    hcode hven_cas1 hven_cas2 hven_swp hcas hswp hfn

/-! ## 3. `use_accelerated::init` (`68` B) & `call_once_force` (`64` B) -/

/-- Abstract AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap`:
    definitionally compatible (`rfl`) with `Crypto.Aes.Base.getauxvalHwcapSpec`. -/
@[expose] def hwcapCallSpec (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := hwcapStackNeed
  pre := fun _ => hwcapPre
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ hwcapPost

theorem hwcapCallSpec_frameX16 (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (hwcapCallSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hwcapCallSpec_frameX30 (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (hwcapCallSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `use_accelerated::init` when `STORAGE[0] = 0xff#8`. -/
@[expose] def useAcceleratedInitSpec (pl : LinkPlacement)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 32 + hwcapStackNeed
  pre := fun _ =>
    ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗ hwcapPre
  post := fun _ _ =>
    ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗ hwcapPost

theorem useAcceleratedInitSpec_frameX16 (pl : LinkPlacement)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (useAcceleratedInitSpec pl hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem useAcceleratedInitSpec_frameX30 (pl : LinkPlacement)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (useAcceleratedInitSpec pl hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem use_accelerated_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded initAtom pl)
    (hven : pl.veneerAt initAtom.id 0x28 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCallSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit (pl.atomAddr initAtom.id) ctx
      (useAcceleratedInitSpec pl hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [useAcceleratedInitSpec]
  sym_stack_alloc 32
  sym_steps
  sym_call hhwcap
  refine reaches_pure_4th fun hx0 => ?_
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret
  by_cases hz : (hwcapVal &&& 0x18#64) == 0#64 <;>
    · simp [accelFlagByte, hz]
      exact Entails.trans (sepConj_elim_right _ _) (Carbon.bupd_intro _)

/-- `call_once_force` closure contract for `use_accelerated::STORAGE`:
    takes `[closurePtr] = optSlotPtr`, `[optSlotPtr] = storageBase + 8` (`≠ 0`),
    zeros `[optSlotPtr]`, reads `[storageBase + 8] = pl.atomAddr initAtom.id`, and tail-calls
    `use_accelerated::init` to update `STORAGE[0]` from `0xff#8` to `accelFlagByte hwcapVal`. -/
theorem call_once_force_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optSlotPtr : BitVec 64)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp)
    (hbnd : (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48)
    (hcode_force : ctx ⊢ CodeAtomLoaded forceClosureAtom pl)
    (hcode_init : ctx ⊢ CodeAtomLoaded initAtom pl)
    (hven_init : pl.veneerAt initAtom.id 0x28 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCallSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit (pl.atomAddr forceClosureAtom.id) ctx
      (onceStateClosureSpec closurePtr (32 + hwcapStackNeed)
        (ptsToU64 closurePtr .full optSlotPtr ∗
          ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
          hwcapPre)
        (ptsToU64 closurePtr .full optSlotPtr ∗
          ptsToU64 optSlotPtr .full 0#64 ∗
          ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
          ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗
          hwcapPost)) := by
  have hinit_ok :=
    use_accelerated_init_atom_ok hwcapVal hwcapStackNeed hwcapPre hwcapPost
      hcode_init hven_init hhwcap
  have hne0 : pl.atomAddr storageAtom.id + 8#64 ≠ 0#64 := storage_add8_ne_zero hbnd
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [onceStateClosureSpec]
  refine reaches_pure_4th fun hx0 => ?_
  subst hx0
  sym_stack_alloc 16
  sym_steps
  sym_branch hbr_null
  · exfalso
    simp only [beq_iff_eq] at hbr_null
    exact hne0 hbr_null
  · sym_steps
    sym_stack_free
    sym_step
    apply exec_abi_call_norm (32 + hwcapStackNeed) hinit_ok
    · exact hsp
    · exact Nat.le_refl _
    · dsimp only [useAcceleratedInitSpec]
      sep_cancel
      exact Entails.rfl
    · intro rb' hcs
      dsimp only [useAcceleratedInitSpec]
      sym_ret

/-! ## 4. Turnkey First-Use & Fast-Path `Once::call` Contracts for SPQR Callers -/

/-- Turnkey `AbiSpec` for `Once::call` at the slow-path initialization site of any SPQR `GF16`/`Poly`
    function (`mul2_u16`, `GF16::div_impl`, `Poly::compute_at`, `Poly::lagrange_interpolate_*`,
    `PolyEncoder::next_chunk`). -/
@[expose] def spqrOnceCallInitSpec (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 128 + hwcapStackNeed
  pre := fun rb =>
    ⌜rb.x0 = pl.atomAddr storageAtom.id + 16#64 ∧
      rb.x2 = closurePtr ∧
      rb.x3 = pl.atomAddr forceVtableAtom.id⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 closurePtr .full optSlotPtr ∗
    ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
    SpqrWritableInit pl ∗
    hwcapPre
  post := fun _ _ =>
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 closurePtr .full optSlotPtr ∗
    ptsToU64 optSlotPtr .full 0#64 ∗
    SpqrCpuStorageReadyAt pl (accelFlagByte hwcapVal) ∗
    hwcapPost

theorem spqrOnceCallInitSpec_frameX16 (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (spqrOnceCallInitSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem spqrOnceCallInitSpec_frameX30 (pl : LinkPlacement)
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (spqrOnceCallInitSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Bundle of symbol/veneer/atomic/`getauxval_hwcap` hypotheses needed on first initialization of
    `use_accelerated::STORAGE`. -/
structure SpqrCpuInitDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : Prop where
  storage_align : (pl.atomAddr storageAtom.id).toNat % 8 = 0
  sym_once : pl.symAddr onceCallSym = pl.atomAddr onceCallAtom.id
  code_once : ctx ⊢ CodeAtomLoaded onceCallAtom pl
  code_cpu : ctx ⊢ SpqrCpuCodeCtx pl
  ven_cas1 : pl.veneerAt onceCallAtom.id 0x60 = none
  ven_cas2 : pl.veneerAt onceCallAtom.id 0x1f4 = none
  ven_swp : pl.veneerAt onceCallAtom.id 0x124 = none
  ven_init : pl.veneerAt initAtom.id 0x28 = none
  cas_ok :
    AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE)
  swp_ok :
    AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec lseAddr dqLse lseFlag VerifiedLibraries.RustStd.Pure.ONCE_RUNNING)
  hwcap_ok :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCallSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)

@[fn_spec "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call"]
theorem use_accelerated_once_call_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (closurePtr optSlotPtr lseAddr : BitVec 64)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hdeps : SpqrCpuInitDeps onExit pl ctx lseAddr dqLse lseFlag
      hwcapVal hwcapStackNeed hwcapPre hwcapPost) :
    AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (spqrOnceCallInitSpec pl closurePtr optSlotPtr lseAddr dqLse lseFlag
        hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  have hcode_init : ctx ⊢ CodeAtomLoaded initAtom pl :=
    Entails.trans hdeps.code_cpu (sepConj_elim_left _ _)
  have hcode_force : ctx ⊢ CodeAtomLoaded forceClosureAtom pl :=
    Entails.trans hdeps.code_cpu
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_vtab : ctx ⊢ RODataAtomLoaded forceVtableAtom pl :=
    Entails.trans hdeps.code_cpu
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hvtab_slot :
      ctx ⊢ ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
        (pl.atomAddr forceClosureAtom.id) := by
    simpa using Entails.trans hro_vtab
      (roDataAtomLoaded_extract_abs64 forceVtableAtom pl 0x20 (.atom forceClosureAtom.id 0) 0)
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [spqrOnceCallInitSpec]
  have hunpack := spqrWritableInit_unpack pl hdeps.storage_align
  dsimp only at hunpack
  have hpre_unpack :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (128 + hwcapStackNeed) ∗
        (⌜rb.x0 = pl.atomAddr storageAtom.id + 16#64 ∧
          rb.x2 = closurePtr ∧
          rb.x3 = pl.atomAddr forceVtableAtom.id⌝ ∗
          ptsToU8 lseAddr dqLse lseFlag ∗
          ptsToU64 closurePtr .full optSlotPtr ∗
          ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
          SpqrWritableInit pl ∗
          hwcapPre)) ⊢
      (⌜rb.x0 = pl.atomAddr storageAtom.id + 16#64 ∧
        rb.x2 = closurePtr ∧
        rb.x3 = pl.atomAddr forceVtableAtom.id⌝ ∗
        (⌜(pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48⌝ ∗
          (ctx ∗ regsOwn rb ∗
            (StackBelow rb.sp (128 + hwcapStackNeed) ∗
              ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
                (pl.atomAddr forceClosureAtom.id) ∗
              ptsToU8 lseAddr dqLse lseFlag ∗
              ptsToU64 closurePtr .full optSlotPtr ∗
              ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
              ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
              ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
              ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
              ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
                VerifiedLibraries.RustStd.Pure.ONCE_INCOMPLETE ∗
              ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8) ∗
              hwcapPre)))) := by
    have hctx_vtab :
        ctx ⊢ ctx ∗ ptsToU64 (pl.atomAddr forceVtableAtom.id + 0x20#64) .discarded
          (pl.atomAddr forceClosureAtom.id) := by
      conv => lhs; rw [pers_dup ctx]
      exact sepConj_mono_right _ hvtab_slot
    sep_rw [hctx_vtab]
    sep_rw [hunpack]
    sep_perm
  refine Reaches.mono_pre hpre_unpack ?_
  refine Reaches.pure_left fun ⟨hx0, hx2, hx3⟩ => ?_
  refine Reaches.pure_left fun ⟨halign, hbnd⟩ => ?_
  have halign4 : (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 :=
    storage_add16_align4 halign hbnd
  have hforce_ok :=
    call_once_force_atom_ok closurePtr optSlotPtr hwcapVal hwcapStackNeed hwcapPre hwcapPost
      hbnd hcode_force hcode_init hdeps.ven_init hdeps.hwcap_ok
  have honce_ok :=
    once_call_incomplete_state_sym_ok
      lseAddr (pl.atomAddr storageAtom.id + 16#64) closurePtr
      (pl.atomAddr forceVtableAtom.id) (pl.atomAddr forceClosureAtom.id)
      dqLse .discarded lseFlag (32 + hwcapStackNeed)
      (ptsToU64 closurePtr .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full (pl.atomAddr storageAtom.id + 8#64) ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full 0xff#8 ∗
        hwcapPre)
      (ptsToU64 closurePtr .full optSlotPtr ∗
        ptsToU64 optSlotPtr .full 0#64 ∗
        ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
        ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗
        hwcapPost)
      hdeps.sym_once hdeps.code_once hdeps.ven_cas1 hdeps.ven_cas2 hdeps.ven_swp
      hdeps.cas_ok hdeps.swp_ok hforce_ok
  apply exec_abi_call_norm (128 + hwcapStackNeed) honce_ok hsp
    (by change 96 + (32 + hwcapStackNeed) ≤ 128 + hwcapStackNeed; omega)
  · dsimp only [onceCallStateIncompleteSpec]
    have hpure_in :
        rb.x0 = pl.atomAddr storageAtom.id + 16#64 ∧
          (pl.atomAddr storageAtom.id + 16#64).toNat % 4 = 0 ∧
          rb.x2 = closurePtr ∧
          rb.x3 = pl.atomAddr forceVtableAtom.id :=
      ⟨hx0, halign4, hx2, hx3⟩
    sep_cancel
    exact pure_sepConj_intro_left hpure_in Entails.rfl
  · intro rb' hcs
    dsimp only [onceCallStateIncompleteSpec, SpqrCpuStorageReadyAt]
    refine Reaches.mono_pre ?_ (Reaches.refl (onExit := onExit) (pc := rb.x30) _)
    let rbNorm : MachineRegs := { rb' with
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
      x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp }
    refine Entails.trans ?_
      (Carbon.sepExists_intro
        (fun r =>
          ⌜CalleeSavedPreserved rb r⌝ ∗ regsOwn r ∗ StackBelow rb.sp (128 + hwcapStackNeed) ∗
            (ptsToU8 lseAddr dqLse lseFlag ∗
              ptsToU64 closurePtr .full optSlotPtr ∗
              ptsToU64 optSlotPtr .full 0#64 ∗
              (⌜(pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
                (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48⌝ ∗
                ptsToU8 (pl.atomAddr storageAtom.id) .full (accelFlagByte hwcapVal) ∗
                ptsTo (pl.atomAddr storageAtom.id + 1#64) .full (List.replicate 7 0#8) ∗
                ptsToU64 (pl.atomAddr storageAtom.id + 8#64) .full (pl.atomAddr initAtom.id) ∗
                ptsToU32 (pl.atomAddr storageAtom.id + 16#64) .full
                  VerifiedLibraries.RustStd.Pure.ONCE_COMPLETE ∗
                ptsTo (pl.atomAddr storageAtom.id + 20#64) .full (List.replicate 4 0#8)) ∗
              hwcapPost))
        rbNorm)
    refine pure_sepConj_intro_left hcs ?_
    have hpure_out :
        (pl.atomAddr storageAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr storageAtom.id).toNat + 24 ≤ 2 ^ 48 :=
      ⟨halign, hbnd⟩
    sep_cancel

end LibsignalBinary.Proofs.Spqr.CpuCheck
