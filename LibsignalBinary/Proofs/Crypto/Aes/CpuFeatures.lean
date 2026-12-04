/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import ProofLib.Process.ElfInit

/-!
# Verification of `cpufeatures::aarch64::getauxval_hwcap` (`Crypto.Aes.CpuFeatures`)

Proves that `_RNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcap` sets `w0 := 16`
(`AT_HWCAP`) and tail-calls `getauxval`, satisfying `getauxvalHwcapSpec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures

open Arm64 Arm64.Process
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  regsOwn StackBelow ptsTo ptsToU8 ptsToU64 emp Entails
  step_atom_tail_jump26_conseq
)
open Carbon.ObjLink (
  LinkPlacement CodeAtomLoaded RWDataAtomInit relocSiteAt
  rwDataAtomInit_realizes_bytes
)
open Carbon.Process (
  ExecveStackLayout execveAuxvEntries
)
open VerifiedLibraries.MuslRust (
  MuslRustLeavesPlacement MuslRustLeavesCtx muslRust_getauxval_ok
  getauxvalSpec encodeAuxvPairs lookupAuxvFirst ErrnoOwn
)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
  rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom
)
open LibsignalBinary.Proofs.Crypto.Aes.Base (
  getauxvalHwcapSym AesPlacement AesLoadedCtx getauxvalHwcapSpec
)

/-- Context-polymorphic `AbiCallOk` for `getauxval_hwcap` at its atom address, given any
    `AbiCallOk` proof for `getauxval`. -/
theorem getauxval_hwcap_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {libcAddr auxvPtr : BitVec 64} {dqLibc dqAuxv : Dfrac}
    {pairs : List (BitVec 64 × BitVec 64)}
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl)
    (hven :
      pl.veneerAt rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id 0x04 = none)
    (hgetauxval :
      AbiCallOk onExit (pl.symAddr "getauxval") ctx
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id)
      ctx
      (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [getauxvalHwcapSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗
        (⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn)) =
      (⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32 ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
          ErrnoOwn)) := by
    sep_perm
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hnz, hbnd⟩ => ?_
  sym_step
  have htarget :
      pl.callTarget
          rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id
          0x04 (.sym "getauxval" false) =
        pl.symAddr "getauxval" := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  have hok_target :
      AbiCallOk onExit
        (pl.callTarget
          rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom.id
          0x04 (.sym "getauxval" false))
        ctx
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs) := by
    rw [htarget]
    exact hgetauxval
  have h16_ne23 : (16#64 : BitVec 64) ≠ 23#64 := by decide
  have h16_ne0 : (16#64 : BitVec 64) ≠ 0#64 := by decide
  have hpre_align :
      (ctx ∗ regsOwn { rb0 with x0 := 16#64 } ∗ StackBelow rb0.sp 32 ∗
        ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ErrnoOwn) ⊢
      (ctx ∗ regsOwn { rb0 with x0 := 16#64 } ∗ StackBelow ({ rb0 with x0 := 16#64 } : MachineRegs).sp 32 ∗
        (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs).pre { rb0 with x0 := 16#64 } ∗ emp) := by
    dsimp only [getauxvalSpec]
    refine Entails.trans (Q := emp ∗
      (ctx ∗ regsOwn { rb0 with x0 := 16#64 } ∗ StackBelow rb0.sp 32 ∗
        ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗
        ErrnoOwn)) (by sep_perm) ?_
    refine Entails.trans
      (Carbon.sepConj_mono_left _
        (Carbon.pure_intro (And.intro h16_ne23 (And.intro h16_ne0 (And.intro hnz hbnd))))) ?_
    sep_perm
  refine Reaches.mono_pre hpre_align ?_
  refine step_atom_tail_jump26_conseq
    (atom := rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom)
    (off := 0x04)
    (r := { offset := 0x04, kind := .jump26, target := .sym "getauxval" false, addend := 0 })
    (rb0 := rb0)
    (rb := { rb0 with x0 := 16#64 })
    (cap := 32)
    (spec := getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv pairs)
    (R := emp)
    hcode (by decide) (by decide) (by decide)
    rfl
    (by decide) (by decide) rfl {} hsp (Nat.le_refl 32) hok_target ?_
  intro rb' _hcs
  dsimp only [getauxvalSpec]
  sep_perm

/-- Symbol-addressed `AbiCallOk` for `getauxval_hwcap` instantiated against `VerifiedLibraries.MuslRust`. -/
theorem getauxval_hwcap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hpl.sym_hwcap]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom pl := by
    refine Entails.trans haes ?_
    unfold AesLoadedCtx
    sep_perm
  exact getauxval_hwcap_atom_ok hcode hpl.ven_hwcap_getauxval
    (muslRust_getauxval_ok hmusl hleaves auxvPtr dqLibc dqAuxv pairs)

/-! ## 2. `features_aes::STORAGE` Invariant & `features_aes::init_get::init_inner` -/

/-- Mangled symbol name for `aes::armv8::features::features_aes::STORAGE` (`1`-byte `.data` atom). -/
@[expose] def featuresAesStorageSym : String :=
  "_RNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGE"

/-- Mangled symbol name for `aes::armv8::features::features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerSym : String :=
  "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner"

/-- Feature-detection byte cached in `features_aes::STORAGE` (`1#8` iff `HWCAP_AES | HWCAP_PMULL` is non-zero). -/
@[expose] def aesHwcapDetectByte (hwcap : BitVec 64) : BitVec 8 :=
  if (hwcap &&& 0x18#64) == 0#64 then 0#8 else 1#8

@[simp] theorem aesHwcapDetectByte_0x1b : aesHwcapDetectByte 0x2319fb#64 = 1#8 := rfl

theorem aesHwcapDetectByte_eq_one_of_ne_zero {hwcap : BitVec 64}
    (h : (hwcap &&& 0x18#64) ≠ 0#64) :
    aesHwcapDetectByte hwcap = 1#8 := by
  unfold aesHwcapDetectByte
  simp [beq_eq_false_iff_ne.mpr h]

/-- Reusable hardware-AES `features_aes::STORAGE` invariant (`0xff#8` uninitialized or `1#8` hardware-enabled). -/
@[expose] def AesHwStorageInv (pl : LinkPlacement) : SepProp :=
  ∃ₛ b : BitVec 8,
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝

theorem AesHwStorageInv_of_ff (pl : LinkPlacement) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 ⊢ AesHwStorageInv pl := by
  unfold AesHwStorageInv
  refine Entails.trans ?_ (Carbon.sepExists_intro
    (fun b => ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) 0xff#8)
  exact Carbon.pure_sepConj_intro_right (Or.inl rfl) Entails.rfl

theorem AesHwStorageInv_of_one (pl : LinkPlacement) :
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ⊢ AesHwStorageInv pl := by
  unfold AesHwStorageInv
  refine Entails.trans ?_ (Carbon.sepExists_intro
    (fun b => ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) 1#8)
  exact Carbon.pure_sepConj_intro_right (Or.inr rfl) Entails.rfl

/-- Initial `RWDataAtomInit` ownership of `features_aes::STORAGE` (`[0xff#8]`) establishes `AesHwStorageInv pl`. -/
theorem AesHwStorageInv_init {pl : LinkPlacement}
    (hsym :
      pl.symAddr featuresAesStorageSym =
        pl.atomAddr rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom.id) :
    RWDataAtomInit rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl ⊢
      AesHwStorageInv pl := by
  refine Entails.trans (rwDataAtomInit_realizes_bytes
    rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl) ?_
  have hbytes :
      Carbon.realizeRODataBytes
        rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl = [0xff#8] := rfl
  rw [hbytes, ← hsym]
  exact AesHwStorageInv_of_ff pl

/-- `lookupAuxvFirst` on `execveAuxvEntries` resolves `AT_HWCAP` (`16#64`) directly to `inputs.init.auxv.hwcap`. -/
@[simp] theorem lookupAuxvFirst_execveAuxvEntries_hwcap (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    lookupAuxvFirst (execveAuxvEntries inputs phdrAddr phent phnum entryAddr) 16#64 =
      inputs.init.auxv.hwcap := rfl

/-- When `inputs.init.auxv.hwcap = 0x2319fb#64`, `lookupAuxvFirst` on `execveAuxvEntries` returns `0x2319fb#64`. -/
theorem lookupAuxvFirst_execveAuxvEntries_0x1b {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hhw : inputs.init.auxv.hwcap = 0x2319fb#64) :
    lookupAuxvFirst (execveAuxvEntries inputs phdrAddr phent phnum entryAddr) 16#64 = 0x2319fb#64 := by
  rw [lookupAuxvFirst_execveAuxvEntries_hwcap, hhw]

/-- Persistent-context `AbiSpec` for `cpufeatures::aarch64::getauxval_hwcap()` when `libc.auxv` and
    the auxiliary vector are already frozen in `ctx` (`MallocngLibcAuxvCtx` / `ExecveStackLayout`). -/
@[expose] def getauxvalHwcapPersSpec (hwcapVal : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun _ => ErrnoOwn
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ ErrnoOwn

theorem getauxvalHwcapPersSpec_frameX16 (hwcapVal : BitVec 64) :
    (getauxvalHwcapPersSpec hwcapVal).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem getauxvalHwcapPersSpec_frameX30 (hwcapVal : BitVec 64) :
    (getauxvalHwcapPersSpec hwcapVal).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Persistent-auxv `AbiCallOk` for `getauxval_hwcap`, absorbing `.discarded` `libc.auxv` and
    `encodeAuxvPairs pairs` from `ctx` so only `ErrnoOwn` is threaded in `pre`/`post`. -/
theorem getauxval_hwcap_pers_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    {auxvPtr hwcapVal : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    (hauxv_ptr : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv_mem : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs))
    (htags : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hbnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hval : lookupAuxvFirst pairs 16#64 = hwcapVal) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapPersSpec hwcapVal) := by
  have hbase := getauxval_hwcap_ok (onExit := onExit) hpl hmusl haes hleaves
    auxvPtr .discarded .discarded pairs
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [getauxvalHwcapPersSpec]
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗ ErrnoOwn) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 32 ∗
          (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr .discarded .discarded pairs).pre rb) := by
    dsimp only [getauxvalHwcapSpec]
    have hc1 : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr :=
      Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) (Carbon.sepConj_mono_right ctx hauxv_ptr)
    have hc2 :
        ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
          ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) := by
      refine Entails.trans (Entails.of_eq (Carbon.pers_dup ctx)) ?_
      refine Entails.trans (Carbon.sepConj_mono hc1 hauxv_mem) ?_
      sep_perm
    refine Entails.trans (Carbon.sepConj_mono_left _ hc2) ?_
    have hp :
        ErrnoOwn ⊢ ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
          auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ ErrnoOwn :=
      Carbon.pure_sepConj_intro_left ⟨htags, hbnd⟩ Entails.rfl
    refine Entails.trans
      (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ hp))) ?_
    sep_perm
  refine Reaches.conseq hpre (fun _ => ?_) (hbase rb 32 hsp (Nat.le_refl 32))
  refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
  refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
  dsimp only [getauxvalHwcapSpec]
  rw [hval]
  sep_cancel

/-- Generic AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap` used as a callee by `init_inner`. -/
@[expose] def hwcapCalleeSpec (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := hwcapStackNeed
  pre := fun _ => hwcapPre
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ hwcapPost

theorem hwcapCalleeSpec_frameX16 (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hwcapCalleeSpec_frameX30 (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) :
    (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `features_aes::init_get::init_inner`: calls `getauxval_hwcap`, computes
    `b := aesHwcapDetectByte hwcapVal`, stores `b` into `features_aes::STORAGE`, and returns `b.zeroExtend 64` in `x0`. -/
@[expose] def featuresAesInitInnerSpec (pl : LinkPlacement) (oldVal : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := 16 + hwcapStackNeed
  pre := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ hwcapPre
  post := fun _ rb' =>
    ⌜rb'.x0 = (aesHwcapDetectByte hwcapVal).zeroExtend 64⌝ ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full (aesHwcapDetectByte hwcapVal) ∗
    hwcapPost

theorem featuresAesInitInnerSpec_frameX16 (pl : LinkPlacement) (oldVal : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem featuresAesInitInnerSpec_frameX30 (pl : LinkPlacement) (oldVal : BitVec 8)
    (hwcapVal : BitVec 64) (hwcapStackNeed : Nat) (hwcapPre hwcapPost : SepProp) :
    (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {φ : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have hp : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by sep_perm
  rw [hp]
  exact Reaches.pure_left h

/-- Atom-addressed `AbiCallOk` for `features_aes::init_get::init_inner` (`0-sorry`). -/
theorem features_aes_init_inner_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 8) (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
      ctx
      (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [featuresAesInitInnerSpec]
  sym_stack_alloc 16
  sym_steps
  sym_call hhwcap
  refine reaches_pure_4th fun hx0 => ?_
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret
  · by_cases hz : (hwcapVal &&& 0x18#64) = 0#64 <;> simp [aesHwcapDetectByte, hz]
  · by_cases hz : (hwcapVal &&& 0x18#64) = 0#64 <;>
      · simp [aesHwcapDetectByte, hz]
        exact Entails.trans (Carbon.sepConj_elim_right _ _) (Carbon.bupd_intro _)

/-- Symbol-addressed `AbiCallOk` for `features_aes::init_get::init_inner` (`0-sorry`). -/
theorem features_aes_init_inner_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 8) (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp)
    (hsym :
      pl.symAddr featuresAesInitInnerSym =
        pl.atomAddr
          rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    (hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec hwcapVal hwcapStackNeed hwcapPre hwcapPost)) :
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  rw [hsym]
  exact features_aes_init_inner_atom_ok oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost
    hcode hven hhwcap

/-- Hardware-enabled (`AT_HWCAP = 0x2319fb#64`, persistent auxv) contract for `features_aes::init_get::init_inner`:
    updates `features_aes::STORAGE` to `1#8` and returns `x0 = 1#64` (`48` B stack). -/
@[expose] def featuresAesInitInnerHwSpec (pl : LinkPlacement) (oldVal : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
    ErrnoOwn

theorem featuresAesInitInnerHwSpec_frameX16 (pl : LinkPlacement) (oldVal : BitVec 8) :
    (featuresAesInitInnerHwSpec pl oldVal).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem featuresAesInitInnerHwSpec_frameX30 (pl : LinkPlacement) (oldVal : BitVec 8) :
    (featuresAesInitInnerHwSpec pl oldVal).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Concrete `AT_HWCAP = 0x2319fb#64` `AbiCallOk` for `features_aes::init_get::init_inner` (`0-sorry`). -/
theorem features_aes_init_inner_hw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (oldVal : BitVec 8)
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (hsym_init :
      pl.symAddr featuresAesInitInnerSym =
        pl.atomAddr
          rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id)
    (hcode_init :
      ctx ⊢ CodeAtomLoaded
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom pl)
    (hven_init :
      pl.veneerAt
        rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom.id 0x08 = none)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    (hauxv_ptr : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr)
    (hauxv_mem : ctx ⊢ ptsTo auxvPtr .discarded (encodeAuxvPairs pairs))
    (htags : ∀ p ∈ pairs, p.1 ≠ 0#64)
    (hbnd : auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhw : lookupAuxvFirst pairs 16#64 = 0x2319fb#64) :
    AbiCallOk onExit (pl.symAddr featuresAesInitInnerSym) ctx
      (featuresAesInitInnerHwSpec pl oldVal) := by
  have hhwcap :
      AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
        (hwcapCalleeSpec 0x2319fb#64 32 ErrnoOwn ErrnoOwn) :=
    getauxval_hwcap_pers_ok hpl hmusl haes hleaves hauxv_ptr hauxv_mem htags hbnd hhw
  exact features_aes_init_inner_sym_ok oldVal 0x2319fb#64 32 ErrnoOwn ErrnoOwn
    hsym_init hcode_init hven_init hhwcap

end LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
