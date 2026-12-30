/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Aes.Base
public import ProofLib.Arm64.Process.ElfInit
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CryptoV5AesCpuFeat1Decomp
import GeneratedLean.VDec.CryptoV5AesCpuFeat2Decomp

/-!
# Verification of `cpufeatures::aarch64::getauxval_hwcap` & `features_aes::init_inner`

Clean-room ProofLib V5 (`MidProg` / `Arm64ProgLinked`) proofs for both atoms.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures

open Arm64 Arm64.Process
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Reaches
  ptsTo ptsToU8 ptsToU64 emp Entails
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RWDataAtomInit rwDataAtomInit_realizes_bytes)
open AtomSep.Process (execveAuxvEntries)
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
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open ProofLib.V4 (CallConv CallConvTable V4Fn SymId)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx aapcs64CallConv arm64CallConvTableOf
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add arm64NoTpidr_to_with
  abiCallOk_of_wpProgCall_gpr wpProgTerm_tailCall_ext_gpr1 wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.CryptoV5AesCpuFeat1Decomp (
  cryptoAesCpuFeat1_ccTable cryptoAesCpuFeat1_hints
  cryptoAesCpuFeat1_l2 cryptoAesCpuFeat1_lowerSoundWith
)
open GeneratedLean.VDec.CryptoV5AesCpuFeat2Decomp (
  cryptoAesCpuFeat2_hints cryptoAesCpuFeat2_l1 cryptoAesCpuFeat2_no_tpidr
)

private abbrev hwcapAtom := rNvNtCs9WMq6Y82iGR_11cpufeatures7aarch6415getauxval_hwcapAtom
private abbrev initInnerAtom :=
  rNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_innerAtom
private abbrev storageAtom := rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom

private theorem hwcapAtom_veneers {pl : LinkPlacement} {ctx : SepProp}
    (hven : pl.veneerAt hwcapAtom.id 0x04 = none) :
    ctx ⊢ AtomVeneersLoaded hwcapAtom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomVeneersLoaded_of_relocs fun r hr _ => by
    have hoff : r.offset = 0x04 := by revert r hr; decide
    rw [hoff]; exact hven

/-- Context-polymorphic `AbiCallOk` for `getauxval_hwcap` at its atom address. -/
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
      ctx (getauxvalHwcapSpec libcAddr auxvPtr dqLibc dqAuxv pairs) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr "getauxval"
    | _ => pl.atomAddr hwcapAtom.id
  let stackOf : SymId → Nat := fun _ => 32
  let auxvRes : SepProp :=
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs pairs) ∗ ErrnoOwn
  let preGetauxval : List (BitVec 64) → SepProp
    | [x0] =>
      ⌜x0 ≠ 23#64 ∧ x0 ≠ 0#64 ∧ (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ auxvRes
    | _ => ⌜False⌝
  let postGetauxval : List (BitVec 64) → List (BitVec 64) → SepProp
    | [x0], [r0] => ⌜r0 = lookupAuxvFirst pairs x0⌝ ∗ auxvRes
    | _, _ => ⌜False⌝
  let ext := (Arm64EnvCtx.empty symAddr cryptoAesCpuFeat1_ccTable).withCall 0 1
    (mkV4GprSpec 1 1 1 preGetauxval postGetauxval)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr cryptoAesCpuFeat1_ccTable stackOf)
      rfl (Nat.le_refl 32) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hgetauxval
  let P : MidProg := MidProg.add MidProg.empty 1 { fn := cryptoAesCpuFeat1_l2, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl
      fun envCtx hSym _ hConvs hCalls => by
        refine arm64NoTpidr_to_with <|
          (cryptoAesCpuFeat1_lowerSoundWith
            (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
            (maxCalleeStack := 32) (calleeStack := fun _ => 32)
            (hCode := hcode) (hVen := hwcapAtom_veneers hven)
            (hStackLe := fun _ _ => Nat.le_refl 32) (hCalls := ?_)).forget
        intro desc calleeCc sig spec hmem hcc hsig hcall
        simp only [cryptoAesCpuFeat1_hints, List.mem_singleton] at hmem; subst hmem
        refine ⟨rfl, ?_⟩
        simpa [ext, symAddr, stackOf, hSym, hConvs,
          Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
          AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase] using
          hCalls 0 1 calleeCc sig spec hcc hsig hcall
  let preHwcap : List (BitVec 64) → SepProp := fun _ =>
    ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ auxvRes
  let postHwcap : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] => ⌜r0 = lookupAuxvFirst pairs 16#64⌝ ∗ auxvRes
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 1) (ccId := 0)
    (nArgs := 0) (nRets := 1) hLinked rfl (Nat.le_refl 32)
    preHwcap postHwcap (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases List.eq_nil_of_length_eq_zero hxs with rfl
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps
  refine wpProgTerm_tailCall_ext_gpr1 (P := P) (ext := ext) (xs := [16#64]) (F := emp)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ ?_
  · dsimp only [preHwcap, preGetauxval]
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hnz, hbnd⟩ => ?_
    have hp : 16#64 ≠ 23#64 ∧ 16#64 ≠ 0#64 ∧ (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := ⟨by decide, by decide, hnz, hbnd⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · intro r0; dsimp only [postGetauxval, postHwcap]
    exact AtomSep.sepConj_elim_left _ _

/-- Symbol-addressed `AbiCallOk` for `getauxval_hwcap` against `VerifiedLibraries.MuslRust`. -/
theorem getauxval_hwcap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesPlacement pl) (hmusl : MuslRustLeavesPlacement pl)
    (haes : ctx ⊢ AesLoadedCtx pl) (hleaves : ctx ⊢ MuslRustLeavesCtx pl)
    (auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (pairs : List (BitVec 64 × BitVec 64)) :
    AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (getauxvalHwcapSpec (pl.symAddr "__libc") auxvPtr dqLibc dqAuxv pairs) := by
  rw [hpl.sym_hwcap]
  exact getauxval_hwcap_atom_ok
    (Entails.trans haes (by unfold AesLoadedCtx; sep_perm))
    hpl.ven_hwcap_getauxval (muslRust_getauxval_ok hmusl hleaves auxvPtr dqLibc dqAuxv pairs)

/-! ## 2. `features_aes::STORAGE` Invariant & `features_aes::init_get::init_inner` -/

/-- Mangled symbol name for `aes::armv8::features::features_aes::STORAGE` (`1`-byte `.data` atom). -/
@[expose] def featuresAesStorageSym : String :=
  "_RNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGE"

/-- Mangled symbol name for `aes::armv8::features::features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerSym : String :=
  "_RNvNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes8init_get10init_inner"

/-- Feature-detection byte cached in `features_aes::STORAGE`. -/
@[expose] def aesHwcapDetectByte (hwcap : BitVec 64) : BitVec 8 :=
  if (hwcap &&& 0x18#64) == 0#64 then 0#8 else 1#8

@[simp] theorem aesHwcapDetectByte_0x1b : aesHwcapDetectByte 0x2319fb#64 = 1#8 := rfl

/-- Reusable hardware-AES `features_aes::STORAGE` invariant (`0xff#8` or `1#8`)
bundled with persistent `AtomSep.cpuAes`. -/
@[expose] def AesHwStorageInv (pl : LinkPlacement) : SepProp :=
  (∃ₛ b : BitVec 8,
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗
    ⌜b = 0xff#8 ∨ b = 1#8⌝) ∗ AtomSep.cpuAes

private theorem AesHwStorageInv_of_val (pl : LinkPlacement) {b : BitVec 8}
    (hb : b = 0xff#8 ∨ b = 1#8) :
    (ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ AtomSep.cpuAes) ⊢ AesHwStorageInv pl :=
  AtomSep.sepConj_mono_left _
    (Entails.trans (AtomSep.pure_sepConj_intro_right hb Entails.rfl)
      (AtomSep.sepExists_intro
        (fun b => ptsToU8 (pl.symAddr featuresAesStorageSym) .full b ∗ ⌜b = 0xff#8 ∨ b = 1#8⌝) b))

theorem AesHwStorageInv_of_ff (pl : LinkPlacement) :
    (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 0xff#8 ∗ AtomSep.cpuAes) ⊢ AesHwStorageInv pl :=
  AesHwStorageInv_of_val pl (Or.inl rfl)

theorem AesHwStorageInv_of_one (pl : LinkPlacement) :
    (ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗ AtomSep.cpuAes) ⊢ AesHwStorageInv pl :=
  AesHwStorageInv_of_val pl (Or.inr rfl)

/-- Initial `RWDataAtomInit` ownership of `features_aes::STORAGE` together with `AtomSep.cpuAes`
establishes `AesHwStorageInv pl`. -/
theorem AesHwStorageInv_init {pl : LinkPlacement}
    (hsym :
      pl.symAddr featuresAesStorageSym =
        pl.atomAddr rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom.id) :
    (RWDataAtomInit rNvNtNtNtCsb7bNH8B6C8Z_3aes5armv88features12features_aes7STORAGEAtom pl ∗
      AtomSep.cpuAes) ⊢ AesHwStorageInv pl := by
  refine Entails.trans (AtomSep.sepConj_mono_left _ (rwDataAtomInit_realizes_bytes storageAtom pl)) ?_
  change (ptsTo (pl.atomAddr storageAtom.id) .full [0xff#8] ∗ AtomSep.cpuAes) ⊢ _
  rw [← hsym]; exact AesHwStorageInv_of_ff pl

/-- `lookupAuxvFirst` on `execveAuxvEntries` resolves `AT_HWCAP` (`16#64`) to `inputs.init.auxv.hwcap`. -/
@[simp] theorem lookupAuxvFirst_execveAuxvEntries_hwcap (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    lookupAuxvFirst (execveAuxvEntries inputs phdrAddr phent phnum entryAddr) 16#64 =
      inputs.init.auxv.hwcap := rfl

/-- Persistent-context `AbiSpec` for `cpufeatures::aarch64::getauxval_hwcap()`. -/
@[expose] def getauxvalHwcapPersSpec (hwcapVal : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre := fun _ => ErrnoOwn
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ ErrnoOwn

/-- Persistent-auxv `AbiCallOk` for `getauxval_hwcap`. -/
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
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [getauxvalHwcapPersSpec]
  refine Reaches.conseq ?_ (fun _ => ?_) (hbase rb 32 hsp (Nat.le_refl 32))
  · dsimp only [getauxvalHwcapSpec]
    have hc1 : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono_right ctx hauxv_ptr)
    have hc2 : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
        ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) :=
      Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx))
        (Entails.trans (AtomSep.sepConj_mono hc1 hauxv_mem) (by sep_perm))
    refine Entails.trans (AtomSep.sepConj_mono_left _ hc2) ?_
    have hp := AtomSep.pure_sepConj_intro_left (P := ErrnoOwn) (And.intro htags hbnd) Entails.rfl
    refine Entails.trans
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ hp))) ?_
    sep_perm
  · refine AtomSep.sepConj_mono_right _ (AtomSep.sepExists_mono fun _ =>
      AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ ?_)))
    dsimp only [getauxvalHwcapSpec]; rw [hval]; sep_cancel

/-- Generic AAPCS64 contract for `cpufeatures::aarch64::getauxval_hwcap` used by `init_inner`. -/
@[expose] def hwcapCalleeSpec (hwcapVal : BitVec 64) (hwcapStackNeed : Nat)
    (hwcapPre hwcapPost : SepProp) : AbiSpec where
  stackNeed := hwcapStackNeed
  pre := fun _ => hwcapPre
  post := fun _ rb' => ⌜rb'.x0 = hwcapVal⌝ ∗ hwcapPost

/-- AAPCS64 contract for `features_aes::init_get::init_inner`. -/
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

private def initInnerCc : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false

private def initInnerCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, initInnerCc), (1, aapcs64CallConv 0 1 0 0 false)]

/-- `CryptoV5AesCpuFeat2Decomp` decompiled `init_inner` with `retLocs := []`; keep its ops
and expose the `x0` return value (SSA index `5`) so `featuresAesInitInnerSpec`'s `rb'.x0`
postcondition is verified directly by the kernel V5 bridge. -/
private def initInnerL1 : V4Fn :=
  { cryptoAesCpuFeat2_l1 with
    blocks := cryptoAesCpuFeat2_l1.blocks.map fun b => { b with term := .ret [5] } }

private theorem initInner_atom_ok :
    ProofLib.Arm64.V4.checkArm64Atom initInnerAtom initInnerCcTable
      cryptoAesCpuFeat2_hints initInnerL1 = true := by
  decide +kernel

private theorem initInnerAtom_veneers {pl : LinkPlacement} {ctx : SepProp}
    (hven : pl.veneerAt initInnerAtom.id 0x08 = none) :
    ctx ⊢ AtomVeneersLoaded initInnerAtom pl :=
  Entails.trans (by sep_cancel : ctx ⊢ emp) <| atomVeneersLoaded_of_relocs fun r hr hkind => by
    have hoff : r.offset = 0x08 := by revert r hr hkind; decide
    rw [hoff]; exact hven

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
      ctx (featuresAesInitInnerSpec pl oldVal hwcapVal hwcapStackNeed hwcapPre hwcapPost) := by
  let symAddr : SymId → BitVec 64
    | 0 => pl.symAddr getauxvalHwcapSym
    | 1 => pl.symAddr featuresAesStorageSym
    | _ => pl.atomAddr initInnerAtom.id
  let stackOf : SymId → Nat
    | 0 => hwcapStackNeed
    | _ => 16 + hwcapStackNeed
  let preHwcap : List (BitVec 64) → SepProp := fun _ => hwcapPre
  let postHwcap : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] => ⌜r0 = hwcapVal⌝ ∗ hwcapPost
    | _, _ => ⌜False⌝
  let ext := (Arm64EnvCtx.empty symAddr initInnerCcTable).withCall 0 1
    (mkV4GprSpec 1 0 1 preHwcap postHwcap)
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_empty symAddr initInnerCcTable stackOf)
      rfl (Nat.le_refl hwcapStackNeed) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hhwcap
  let P : MidProg := MidProg.add MidProg.empty 2 { fn := initInnerL1, cc := 0 }
  have hLinked : Arm64ProgLinked onExit ctx P ext stackOf .sysv :=
    arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl
      fun envCtx hSym _ hConvs hCalls => by
        refine arm64NoTpidr_to_with <|
          (arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit initInnerAtom pl ctx
            initInnerCcTable initInnerCc cryptoAesCpuFeat2_hints initInnerL1 envCtx
            hwcapStackNeed (fun _ => hwcapStackNeed) rfl (fun _ hl => hl)
            hcode (initInnerAtom_veneers hven) initInner_atom_ok cryptoAesCpuFeat2_no_tpidr
            (fun _ _ => Nat.le_refl _) ?_ ?_).forget
        · intro desc calleeCc sig spec hmem hcc hsig hcall
          simp only [cryptoAesCpuFeat2_hints, List.mem_singleton] at hmem; subst hmem
          refine ⟨rfl, ?_⟩
          simpa [ext, symAddr, stackOf, hSym, hConvs, getauxvalHwcapSym,
            Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase] using
            hCalls 0 1 calleeCc sig spec hcc hsig hcall
        · intro dr hdr
          simp only [cryptoAesCpuFeat2_hints, List.mem_singleton] at hdr; subst hdr
          simp [ext, symAddr, hSym, featuresAesStorageSym,
            Arm64EnvCtx.withCall, Arm64EnvCtx.empty,
            AtomSep.ObjLink.LinkPlacement.resolveTarget,
            AtomSep.ObjLink.LinkPlacement.targetBase]
  let preInit : List (BitVec 64) → SepProp := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ hwcapPre
  let postInit : List (BitVec 64) → List (BitVec 64) → SepProp
    | _, [r0] =>
      ⌜r0 = (aesHwcapDetectByte hwcapVal).zeroExtend 64⌝ ∗
      ptsToU8 (pl.symAddr featuresAesStorageSym) .full (aesHwcapDetectByte hwcapVal) ∗ hwcapPost
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (P := P) (ext := ext) (tp := 0#64) (sym := 2) (ccId := 0)
    (nArgs := 0) (nRets := 1) hLinked rfl (Nat.le_refl (16 + hwcapStackNeed))
    preInit postInit (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hxs; rcases List.eq_nil_of_length_eq_zero hxs with rfl
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1 (P := P) (ext := ext) (xs := [])
    (F := ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
    (by dsimp only [preInit, preHwcap]; sep_perm) ?_
  intro r0; dsimp only [postHwcap]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = hwcapVal⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun hr0 => ?_; subst hr0
  prog_steps
  dsimp only [postInit, ProofLib.Arm64.V4.Bridges.matchGprList]
  by_cases hz : (r0 &&& 0x18#64) = 0#64
  · simp only [aesHwcapDetectByte, hz, beq_self_eq_true, ↓reduceIte]
    exact AtomSep.pure_sepConj_intro_left (by decide)
      (by change ptsToU8 _ _ _ ∗ _ ⊢ _; sep_cancel)
  · simp only [aesHwcapDetectByte, hz, beq_iff_eq, ↓reduceIte]
    exact AtomSep.pure_sepConj_intro_left (by decide)
      (by change ptsToU8 _ _ _ ∗ _ ⊢ _; sep_cancel)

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

/-- Hardware-enabled (`AT_HWCAP = 0x2319fb#64`) contract for `features_aes::init_get::init_inner`. -/
@[expose] def featuresAesInitInnerHwSpec (pl : LinkPlacement) (oldVal : BitVec 8) : AbiSpec where
  stackNeed := 48
  pre := fun _ =>
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full oldVal ∗ ErrnoOwn
  post := fun _ rb' =>
    ⌜rb'.x0 = 1#64⌝ ∗
    ptsToU8 (pl.symAddr featuresAesStorageSym) .full 1#8 ∗
    ErrnoOwn

#derive_abi_frames featuresAesInitInnerHwSpec

/-- Concrete `AT_HWCAP = 0x2319fb#64` `AbiCallOk` for `features_aes::init_get::init_inner`. -/
theorem features_aes_init_inner_hw_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (oldVal : BitVec 8)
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
      (featuresAesInitInnerHwSpec pl oldVal) :=
  features_aes_init_inner_sym_ok oldVal 0x2319fb#64 32 ErrnoOwn ErrnoOwn
    hsym_init hcode_init hven_init
    (getauxval_hwcap_pers_ok hpl hmusl haes hleaves hauxv_ptr hauxv_mem htags hbnd hhw)

end LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures
