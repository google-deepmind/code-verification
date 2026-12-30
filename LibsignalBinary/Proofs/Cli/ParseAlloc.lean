/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5ParseAlloc1Decomp
import GeneratedLean.VDec.CliV5ParseAlloc2Decomp
import GeneratedLean.VDec.CliV5ParseAlloc3Decomp
import GeneratedLean.VDec.CliV5ParseAlloc4Decomp
import GeneratedLean.VDec.CliV5ParseAlloc5Decomp

/-!
# `libsignal_cli` `RawVecInner`, `grow_one`, & `ToOwned` Contracts (`Cli.ParseAlloc`)

Proves `0-sorry` unified `CliAllocIface` contracts (covering both standard `MallocngIface` and
amortized `.gib2` `DeserHeap0` pool heaps) plus `MallocngIface` wrappers using ProofLib V5 for:
1. `<RawVecInner>::finish_grow` (`cliFinishGrowAtom`, `45i`) and
   `<RawVecInner>::reserve::do_reserve_and_handle` (`cliDoReserveAtom`, `35i`),
2. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `26i`, `elemSize = 48`),
3. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`, non-OOM fresh),
4. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`),
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.ParseAlloc

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs StackBelow SepProp SepPersistent Entails Reaches
  emp ptsTo ptsToU64 ptsToUninit ptsTo_append ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec
  finishGrowFreshSpec finishGrowReallocSpec doReserveFreshSpec doReserveGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_pos
  rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec unifiedRdlReallocSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx growOneDirEntrySym
)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (
  CliAllocIface cliRdlReallocSpec
  mul_toNat_of_lt_pow63
)
open LibsignalBinary.Generated.Cli (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom
)
open ProofLib.V4 (
  CallConv CallConvId CallConvTable SymId V4Block V4CallSpec V4Fn Val
  evalBinOp
)
open ProofLib.Arm64.V4 (
  Arm64AtomHints Arm64EnvCtx Arm64Loc
  aapcs64CallConv arm64V4Arch
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  atomLiveVeneersLoaded_of_noVeneers
  callConvToCallSig? checkArm64Atom fnUsesTlsBase
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.CliV5ParseAlloc1Decomp (
  cliParseAlloc1_cc cliParseAlloc1_ccTable cliParseAlloc1_hints
  cliParseAlloc1_l2 cliParseAlloc1_lowerSoundWith
)
open GeneratedLean.VDec.CliV5ParseAlloc2Decomp (
  cliParseAlloc2_cc cliParseAlloc2_ccTable cliParseAlloc2_hints
  cliParseAlloc2_l2 cliParseAlloc2_lowerSoundWith
)
open GeneratedLean.VDec.CliV5ParseAlloc3Decomp (
  cliParseAlloc3_ccEntries cliParseAlloc3_hints cliParseAlloc3_l1
)
open GeneratedLean.VDec.CliV5ParseAlloc4Decomp (
  cliParseAlloc4_cc cliParseAlloc4_ccTable cliParseAlloc4_hints
  cliParseAlloc4_l2 cliParseAlloc4_lowerSoundWith
)
open GeneratedLean.VDec.CliV5ParseAlloc5Decomp (
  cliParseAlloc5_cc cliParseAlloc5_ccTable cliParseAlloc5_hints
  cliParseAlloc5_l2 cliParseAlloc5_lowerSoundWith
)

abbrev cliFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs1I412x8Eqqt_13libsignal_cliAtom
abbrev growOneDirEntryAtom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTNtNtB7_6string6StringINtNtB7_3vec3VechEEE8grow_oneCs1I412x8Eqqt_13libsignal_cliAtom
abbrev cliTryAllocateInAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner15try_allocate_inCs1I412x8Eqqt_13libsignal_cliAtom
abbrev strToOwnedAtom :=
  rNvXs2_NtCshlmZ2E5RoO1_5alloc3streNtNtB7_6borrow7ToOwned8to_ownedAtom

/-! ## 1. Shared Framing, BitVec, & V5 Helpers -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by decide

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem ptsToU64_pair_eq (addr v0 v1 : BitVec 64) :
    (ptsToU64 addr .full v0 ∗ ptsToU64 (addr + 8#64) .full v1) =
      ptsTo addr .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : (leBytes64 v0).length = 8 := by simp [leBytes64]
  have h1 : (leBytes64 v1).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 v0) (bs2 := leBytes64 v1) (by rw [h0, h1]; decide)
  rw [h0] at happ; exact happ.symm

private def regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | [x0, x1, x2, x3, x4, x5] => { (default : MachineRegs) with x0, x1, x2, x3, x4, x5 }
  | _ => default

private theorem regsOfGpr_aapcs6 (rb : MachineRegs) :
    regsOfGpr (aapcs64GprVals 6 rb) =
      { (default : MachineRegs) with
        x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } := rfl

private abbrev gprPre (abi : AbiSpec) : List (BitVec 64) → SepProp :=
  fun xs => abi.pre (regsOfGpr xs)

private abbrev gprPost0 (abi : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun xs _ => abi.post (regsOfGpr xs) default

private abbrev gprPost1 (abi : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun xs rs => abi.post (regsOfGpr xs) { (default : MachineRegs) with x0 := rs.headD 0#64 }

private abbrev gprPostEx (abi : AbiSpec) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun xs _ => ∃ₛ newPtr : BitVec 64, abi.post (regsOfGpr xs) { (default : MachineRegs) with x0 := newPtr }

private def fgParamExt (symAddr : SymId → BitVec 64) (ccTable : CallConvTable Arm64Loc)
    (fgAbi : BitVec 64 → AbiSpec) : Arm64EnvCtx :=
  { (Arm64EnvCtx.empty symAddr ccTable) with
    calls := fun s cId sp =>
      s = 0 ∧ cId = 1 ∧ ∃ outPtr : BitVec 64,
        sp = mkV4GprSpec 1 6 0 (gprPre (fgAbi outPtr)) (gprPostEx (fgAbi outPtr)) }

private theorem fgParamExt_sound {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {symAddr : SymId → BitVec 64} {ccTable : CallConvTable Arm64Loc} {stackOf : SymId → Nat}
    {fgAbi : BitVec 64 → AbiSpec}
    (hCc : ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false))
    (hStack : ∀ outPtr, (fgAbi outPtr).stackNeed ≤ stackOf 0)
    (hPre : ∀ outPtr rb, (fgAbi outPtr).pre (regsOfGpr (aapcs64GprVals 6 rb)) ⊢ (fgAbi outPtr).pre rb)
    (hPost : ∀ outPtr rb rb', (fgAbi outPtr).post rb rb' ⊢
      ∃ₛ newPtr : BitVec 64, (fgAbi outPtr).post (regsOfGpr (aapcs64GprVals 6 rb))
        { (default : MachineRegs) with x0 := newPtr })
    (hCall : ∀ outPtr, AbiCallOk onExit (symAddr 0) ctx (fgAbi outPtr)) :
    Arm64ExtSound onExit ctx (fgParamExt symAddr ccTable fgAbi) stackOf .sysv := by
  intro s cId c sig sp hC hLookup hSig
  rcases hC with ⟨rfl, rfl, outPtr, rfl⟩
  dsimp only [fgParamExt, Arm64EnvCtx.empty] at hLookup ⊢
  have hc : c = aapcs64CallConv 6 0 0 0 false := Option.some.inj (hLookup.symm.trans hCc)
  subst hc
  have hsig : sig = CallSig.c 6 0 (stackOf 0) .sysv := Option.some.inj (hSig.symm.trans rfl)
  subst hsig
  exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 6) (nRets := 0)
    (hStack outPtr) (hPre outPtr) (hPost outPtr) (hCall outPtr)

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) :=
    AtomSep.ptsToUninit_add (m := 8) (n := 16) (by decide)
  have h2 : ptsToUninit (p + 8#64) 16 =
      (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit ((p + 8#64) + 8#64) 8) :=
    AtomSep.ptsToUninit_add (m := 8) (n := 8) (by decide)
  rw [h1, h2, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]

private theorem alloca32_split {P Q : SepProp} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (h : (ab 0).toNat + 32 ≤ 2 ^ 64 →
      (P ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) ⊢ Q) :
    (P ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 32, align := 16 }] ab) ⊢ Q := by
  change (P ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp)) ⊢ Q
  rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (P ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24))
    (pure_sepConj_elim_left h)

private theorem entails_ctx_pure {ctx R Q : SepProp} {φ : Prop}
    (h : φ → (ctx ∗ R) ⊢ Q) : (ctx ∗ ⌜φ⌝ ∗ R) ⊢ Q := by
  exact Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem entails_pure_left {R Q : SepProp} {φ : Prop}
    (h : φ → R ⊢ Q) : (⌜φ⌝ ∗ R) ⊢ Q :=
  pure_sepConj_elim_left h

private theorem entails_exists_left {α : Type} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, (F a ∗ R) ⊢ Q) : ((∃ₛ a, F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem umulh_eq_zero_of_lt63 {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 63) :
    evalBinOp .mulhU .w64 a b = 0#64 := by
  simp only [evalBinOp, ProofLib.V4.W.bits]
  rw [Nat.div_eq_of_lt (by omega)]

private theorem isize_hi_cond_false {sz align : BitVec 64}
    (hsz : sz.toNat ≤ MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ((0x8000000000000000#64 - align).ule sz &&
      !(sz - (0x8000000000000000#64 - align) == 0#64)) = false := by
  have hgap : MAX_MALLOC_REQ + 16 < 2 ^ 63 := by decide
  have hsub : (0x8000000000000000#64 - align).toNat = 2 ^ 63 - align.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]; rfl
  have hule : (0x8000000000000000#64 - align).ule sz = false := by
    rw [BitVec.ule, decide_eq_false_iff_not]; omega
  simp [hule]

private theorem ab_out_no_wrap {a : BitVec 64} (h32 : a.toNat + 32 ≤ 2 ^ 64) :
    (a + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private def mkMallocngCliAlloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpl : CliParsePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) : CliAllocIface onExit pl ctx :=
  CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa hpl.runtime hrt hm)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)

/-! ## 2. Unified `CliAllocIface` Specs & V5 Proofs for `RawVecInner::{finish_grow, do_reserve_and_handle}` -/

@[expose] def unifiedFinishGrowFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (outPtr : BitVec 64) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      1 ≤ newReq ∧ newReq ≤ A.maxReq ∧ align ≤ 16 ∧ align ≤ newReq ∧
      A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ A.Heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
    A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedFinishGrowFreshSpec

@[expose] def unifiedFinishGrowReallocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ A.maxReq ∧ align ≤ 16 ∧ align ≤ newReq ∧
      A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    A.Block newPtr newReq ∗
    A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedFinishGrowReallocSpec

/-! ### `cliFinishGrowAtom` V5 certificate upgraded to return `x0 = newPtr` -/

private def mapIdxList {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxList f (i + 1) xs

private def fgCcWithRet : CallConv Arm64Loc := aapcs64CallConv 6 1 0 0 false

private def fgCcTableWithRet : CallConvTable Arm64Loc :=
  ProofLib.Arm64.V4.arm64CallConvTableOf ((0, fgCcWithRet) :: cliParseAlloc3_ccEntries.tail)

private def fgHints : Arm64AtomHints :=
  { cliParseAlloc3_hints with
    blocks := mapIdxList (fun i b =>
      match i with
      | 1 => { b with entryLocs := b.entryLocs ++ [(Arm64Loc.x 0, 9)] }
      | 4 | 7 | 8 => { b with dead := true }
      | 10 => { b with entryLocs := b.entryLocs ++ [(Arm64Loc.x 0, 3)] }
      | 11 => { b with entryLocs := b.entryLocs ++ [(Arm64Loc.x 0, 4)] }
      | _ => b) 0 cliParseAlloc3_hints.blocks }

private def fgPatchBlk (i : Nat) (b : V4Block) : V4Block :=
  match i with
  | 0 => { b with term := .condBr 0 11 [24, 1, 12, 10, 15] 1 [24, 23, 22, 21, 20, 19, 1, 12, 10, 15] }
  | 1 => { b with
      params := .int .w64 :: b.params
      term := .condBr 0 11 [24, 18, 17, 16, 15] 2 [23, 22, 19, 15, 12, 9] }
  | 4 | 7 | 8 => { b with ops := [], term := .unreachable }
  | 9 => { b with term := .br 10 [7, 2, 6, 5] }
  | 10 => { b with params := .int .w64 :: b.params, term := .br 11 [7, 6, 0, 2, 5] }
  | 11 => { b with params := .int .w64 :: b.params, term := .ret [5] }
  | _ => b

private def fgL1 : V4Fn :=
  { cliParseAlloc3_l1 with blocks := mapIdxList fgPatchBlk 0 cliParseAlloc3_l1.blocks }

private theorem fg_atom_ok : checkArm64Atom cliFinishGrowAtom fgCcTableWithRet fgHints fgL1 = true := by
  decide +kernel

private theorem fg_no_tls : fnUsesTlsBase fgL1 = false := by
  decide +kernel

private def fgSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr cliFinishGrowAtom.id

private theorem fg_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (maxCallee : Nat)
    (hSym : ext.symAddr = fgSymAddr pl) (hConv : ext.callConvs = fgCcTableWithRet)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee) (hS2 : stackOf 2 ≤ maxCallee)
    (hS3 : stackOf 3 = 48 + maxCallee)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 3
        { fn := fgL1, cc := 0, abPred := ProofLib.Arm64.V4.FrameChunksAbLayout fgHints.frameSize fgHints.chunks })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hConv]; rfl) ?_
  intro envCtx hEnvSym hEnvInd hEnvConv hEnvCalls
  have hven : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded cliFinishGrowAtom fgHints pl :=
    Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (hno_ven _))
  have hLow := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit cliFinishGrowAtom pl ctx fgCcTableWithRet fgCcWithRet fgHints fgL1 envCtx
    maxCallee (fun d => stackOf d.sym)
    rfl (fun _ hl => hl) fg_no_tls hcode hven fg_atom_ok
    (fun d hd => by
      simp only [fgHints, cliParseAlloc3_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> assumption)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [fgHints, cliParseAlloc3_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact ⟨rfl, by simpa [hSym, fgSymAddr, rustReallocSym] using hEnvCalls 0 1 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall⟩
      · exact ⟨rfl, by simpa [hSym, fgSymAddr, rustNoAllocShimSym] using hEnvCalls 1 2 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall⟩
      · exact ⟨rfl, by simpa [hSym, fgSymAddr, rustAllocSym] using hEnvCalls 2 3 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall⟩)
  simpa [hEnvSym, hSym, fgSymAddr, hS3, fgHints, cliParseAlloc3_hints] using hLow

theorem cli_finish_grow_fresh_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail) := by
  let allocAbi := unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    physAvail slotsAvail A.allocStackNeed
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fgSymAddr pl) fgCcTableWithRet).withCall 1 2
      (mkV4GprSpec 2 0 0 (gprPre rustNoAllocShimSpec) (gprPost0 rustNoAllocShimSpec))).withCall 2 3
      (mkV4GprSpec 3 2 1 (gprPre allocAbi) (gprPost1 allocAbi))
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 0 | 1 => 0 | 2 => A.allocStackNeed | _ => 48 + A.allocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (fgSymAddr pl) fgCcTableWithRet stackOf)
        (by rfl) (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl_rt hrt))
      (by rfl) (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (A.alloc_ok physAvail slotsAvail)
  have hLinked := fg_progLinked ext stackOf A.allocStackNeed rfl rfl
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) rfl hExt hno_ven hcode
  let abi := unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 6) (nRets := 1)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost1 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedFinishGrowFreshSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, hout24, hx1, hn1, hnMax, hal16, halNew, hpa, hsa⟩ => ?_
  subst hx0 hx1
  have hlt63 : x5.toNat * x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnMax A.maxReq_le) max_malloc_req_lt_pow63
  have humulh := umulh_eq_zero_of_lt63 hlt63
  have hmul_tn := mul_toNat_of_lt_pow63 hlt63
  have hmul_bv : x5 * x3 = BitVec.ofNat 64 (x5.toNat * x3.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_inline; intro ab _
  dsimp only [List.map]
  prog_enter; prog_steps
  prog_branch_false by simp [humulh]
  prog_enter; prog_steps
  prog_branch_false by
    simpa [BitVec.zero_add] using isize_hi_cond_false (hmul_tn ▸ Nat.le_trans hnMax A.maxReq_le) hal16
  prog_enter; prog_steps
  have hmul_ne0 : (x5 * x3 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hz; have := congrArg BitVec.toNat hz; rw [hmul_tn] at this; change x5.toNat * x3.toNat = 0 at this; omega
  simp only [hmul_ne0, Bool.false_eq_true, ↓reduceIte]
  prog_enter
  refine wpProgOps_call_ext_gpr0 (xs := []) (F := ctx ∗ ptsToUninit x0 24 ∗ A.Heap physAvail slotsAvail)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    rfl rfl (by dsimp only [gprPre, rustNoAllocShimSpec, regsOfGpr]; sep_frame) ?_
  dsimp only [gprPost0, rustNoAllocShimSpec, regsOfGpr]
  prog_steps
  refine wpProgOps_call_ext_gpr1 (xs := [x5 * x3, x4]) (F := ctx ∗ ptsToUninit x0 24)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
    (by
      dsimp only [gprPre, allocAbi, unifiedRdlAllocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left (by rw [hmul_tn]; exact ⟨hn1, hnMax, hal16, halNew, hpa, hsa⟩) (by sep_frame)) ?_
  intro newPtr
  dsimp only [gprPost1, allocAbi, unifiedRdlAllocSpec, regsOfGpr, List.headD]
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hmul_tn] at hnew_va hnew_bnd ⊢
  prog_steps
  prog_branch_true by simpa using hnew_ne
  rw [ptsToUninit_split24 x0]
  prog_enter; prog_steps
  rw [hmul_bv]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost1, abi, unifiedFinishGrowFreshSpec,
    regsOfGpr, List.headD]
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

theorem cli_finish_grow_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail) :=
  cli_finish_grow_fresh_code_gen_ok A outPtr physAvail slotsAvail hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt

theorem cli_finish_grow_realloc_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail) := by
  let rAbi (oldReq : Nat) := cliRdlReallocSpec A.Heap A.Block A.maxReq A.reallocPhys A.reallocSlots
    A.freeRefund oldPtr bs oldReq physAvail slotsAvail A.reallocStackNeed
  let ext : Arm64EnvCtx :=
    { (Arm64EnvCtx.empty (fgSymAddr pl) fgCcTableWithRet) with
      calls := fun s cId sp =>
        s = 0 ∧ cId = 1 ∧ ∃ oldReq : Nat, sp = mkV4GprSpec 1 4 1 (gprPre (rAbi oldReq)) (gprPost1 (rAbi oldReq)) }
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => A.reallocStackNeed | 1 => 0 | 2 => 0 | _ => 48 + A.reallocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, oldReq, rfl⟩
    dsimp only [ext, Arm64EnvCtx.empty] at hCc
    have hc : c = aapcs64CallConv 4 1 0 0 false := Option.some.inj (hCc.symm.trans rfl)
    subst hc
    have hsig : sig = CallSig.c 4 1 A.reallocStackNeed .sysv := Option.some.inj (hSig.symm.trans rfl)
    subst hsig
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 4) (nRets := 1)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (A.realloc_ok oldPtr bs oldReq physAvail slotsAvail)
  have hLinked := fg_progLinked ext stackOf A.reallocStackNeed rfl rfl
    (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) rfl hExt hno_ven hcode
  let abi := unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 6) (nRets := 1)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost1 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedFinishGrowReallocSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, hout24, hx1_ne, hx2, hold_nz, hbsOld, holdNew, hn1, hnMax,
      hal16, halNew, hpa, hsa⟩ => ?_
  subst hx0 hx2
  have hlt63 : x5.toNat * x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hnMax A.maxReq_le) max_malloc_req_lt_pow63
  have humulh := umulh_eq_zero_of_lt63 hlt63
  have hmul_tn := mul_toNat_of_lt_pow63 hlt63
  have hold_tn := mul_toNat_of_lt_pow63 (by omega : x5.toNat * x1.toNat < 2 ^ 63)
  have hmul_bv : x5 * x3 = BitVec.ofNat 64 (x5.toNat * x3.toNat) := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_inline; intro ab _
  dsimp only [List.map]
  prog_enter; prog_steps
  prog_branch_false by simp [humulh]
  prog_enter; prog_steps
  prog_branch_false by
    simpa [BitVec.zero_add] using isize_hi_cond_false (hmul_tn ▸ Nat.le_trans hnMax A.maxReq_le) hal16
  prog_enter; prog_steps
  prog_branch_false by simp [hx1_ne]
  prog_enter; prog_steps
  refine wpProgOps_call_ext_gpr1 (xs := [x2, x5 * x1, x4, x5 * x3]) (F := ctx ∗ ptsToUninit x0 24)
    rfl ⟨rfl, rfl, x5.toNat * x1.toNat, rfl⟩
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (by
      dsimp only [gprPre, rAbi, cliRdlReallocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hmul_tn, hold_tn]; exact ⟨rfl, rfl, hold_nz, hal16, halNew, hbsOld, holdNew, hn1, hnMax, hpa, hsa⟩)
        (by sep_frame)) ?_
  intro newPtr
  dsimp only [gprPost1, rAbi, cliRdlReallocSpec, unifiedRdlReallocSpec, regsOfGpr, List.headD]
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hmul_tn] at hnew_va hnew_bnd ⊢
  prog_steps
  prog_branch_true by simpa using hnew_ne
  rw [ptsToUninit_split24 x0]
  prog_enter; prog_steps
  rw [hmul_bv]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost1, abi, unifiedFinishGrowReallocSpec,
    regsOfGpr, List.headD]
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

theorem cli_finish_grow_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail) :=
  cli_finish_grow_realloc_code_gen_ok A outPtr oldPtr bs physAvail slotsAvail hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))

@[expose] def unifiedDoReserveFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ A.maxReq ∧ A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ A.Heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
      A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedDoReserveFreshSpec

@[expose] def unifiedDoReserveGrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ A.maxReq ∧ A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun rb _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      A.Block newPtr newReq ∗
      A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedDoReserveGrowSpec

private def drSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cliFinishGrowAtom.id
  | 1 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | _ => pl.atomAddr cliDoReserveAtom.id

private theorem dr_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (fgStack : Nat)
    (hSym : ext.symAddr = drSymAddr pl) (hConv : ext.callConvs = cliParseAlloc1_ccTable)
    (hS0 : stackOf 0 ≤ fgStack) (hS1 : stackOf 1 ≤ fgStack) (hS2 : stackOf 2 = 64 + fgStack)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := cliParseAlloc1_l2, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliParseAlloc1_hints.frameSize cliParseAlloc1_hints.chunks })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hConv]; rfl) ?_
  intro envCtx hEnvSym hEnvInd hEnvConv hEnvCalls
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliDoReserveAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  have hLow := cliParseAlloc1_lowerSoundWith onExit pl ctx envCtx fgStack (fun d => stackOf d.sym)
    hcode hven
    (fun d hd => by
      simp only [cliParseAlloc1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> assumption)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cliParseAlloc1_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨rfl, by
          convert hEnvCalls 0 1 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall using 2
          rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, drSymAddr, cliFinishGrowAtom]; rfl⟩
      · exact ⟨rfl, by
          convert hEnvCalls 1 2 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall using 2
          rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, drSymAddr]⟩)
  simpa [hEnvSym, hSym, drSymAddr, hS2, cliParseAlloc1_hints, cliParseAlloc1_cc, cliDoReserveAtom] using hLow

private theorem grow_cap_v5 {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := BitVec.ofNat 64 oldCap <<< 1
    let m1 := if dbl.ult sum then sum else dbl
    let minCap := if (BitVec.ofNat 64 elemSize == 1#64) then 8#64 else 4#64
    (if minCap.ult m1 then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  have hlt63 := max_malloc_req_lt_pow63
  have hcap_le : rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) hsz
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap (x1.toNat + x2.toNat))
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by
    have := rawVecGrowCapGen_ge_req elemSize oldCap (x1.toNat + x2.toNat); omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have := rawVecGrowCapGen_ge_double elemSize oldCap (x1.toNat + x2.toNat); omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hmin_eq : (if (BitVec.ofNat 64 elemSize == 1#64) then 8#64 else 4#64) =
      BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize) := by
    by_cases h1 : elemSize = 1
    · subst h1; rfl
    · have hne : BitVec.ofNat 64 elemSize ≠ 1#64 := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact h1 ht
      simp [rawVecMinNonZeroCap, h1, beq_eq_false_iff_ne.mpr hne]
  dsimp only
  rw [hsum_eq, hdbl_eq, hmin_eq]
  simp only [BitVec.ult_iff_lt]
  rw [bv_max_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by unfold Nat.max; omega
  have hmin_lt : rawVecMinNonZeroCap elemSize < 2 ^ 64 := by
    unfold rawVecMinNonZeroCap; split <;> decide
  rw [bv_max_if hm1_lt hmin_lt]; rfl

theorem cli_do_reserve_fresh_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl_rt : RuntimePlacement pl) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveFreshSpec A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail) := by
  let fgAbi (outPtr : BitVec 64) := unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail
  let ext := fgParamExt (drSymAddr pl) cliParseAlloc1_ccTable fgAbi
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 48 + A.allocStackNeed | 1 => 0 | _ => 112 + A.allocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    fgParamExt_sound rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _)
      (fun _ _ rb' => by
        rw [regsOfGpr_aapcs6]; dsimp only [fgAbi, unifiedFinishGrowFreshSpec]
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.refl _)
      (fun outPtr => cli_finish_grow_fresh_code_gen_ok A outPtr physAvail slotsAvail hpl_rt hno_ven hfg_code hrt)
  have hLinked := dr_progLinked ext stackOf (48 + A.allocStackNeed) rfl rfl
    (Nat.le_refl _) (Nat.zero_le _) (show 112 + A.allocStackNeed = 64 + (48 + A.allocStackNeed) by omega)
    hExt hno_ven hcode
  let abi := unifiedDoReserveFreshSpec A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 5) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedDoReserveFreshSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, _hself16, hx3, hx4, hsz1, hal16, halLeSz, hreqMax, hpa, hsa⟩ => ?_
  subst hx0 hx3 hx4
  have hlt63 := max_malloc_req_lt_pow63
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax A.maxReq_le
  have hcap_le : rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) hsz1
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize 0 (x1.toNat + x2.toNat))
  have hsum_le := rawVecGrowCapGen_ge_req elemSize 0 (x1.toNat + x2.toNat)
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat))).toNat =
      rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_eq := grow_cap_v5 (oldCap := 0) (x1 := x1) (x2 := x2) hsz1 hreqMaxM
  prog_inline; intro ab _
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  wp_erased_enter_l2; prog_steps
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, 0#64, oldPtr,
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)),
      BitVec.ofNat 64 elemAlign, BitVec.ofNat 64 elemSize])
    (F := ctx ∗ ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [Val.int .w64 (ab 0 + 8#64), Val.int .w64 0#64,
        Val.int .w64 oldPtr, Val.int .w64 v, Val.int .w64 (BitVec.ofNat 64 elemAlign),
        Val.int .w64 (BitVec.ofNat 64 elemSize)]) hcap_eq)
    rfl
    (by
      dsimp only [gprPre, fgAbi, unifiedFinishGrowFreshSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hsz_tn, hcap_tn, hal_tn]; exact ⟨rfl, ab_out_no_wrap hab32, rfl,
          Nat.le_trans hsz1 helem_le, hreqMax, hal16, Nat.le_trans halLeSz helem_le, hpa, hsa⟩)
        (by sep_frame)) ?_
  dsimp only [gprPostEx, fgAbi, unifiedFinishGrowFreshSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hsz_tn, hcap_tn] at hnew_va hnew_bnd ⊢
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, unifiedDoReserveFreshSpec, regsOfGpr]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by
    rw [show (if (if (BitVec.ofNat 64 elemSize == 1#64) = true then 8#64 else 4#64).ult
        (if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1) = true then
        if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1
      else if (BitVec.ofNat 64 elemSize == 1#64) = true then 8#64 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)) from hcap_eq]
    sep_frame)

theorem cli_do_reserve_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveFreshSpec A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail) :=
  cli_do_reserve_fresh_code_gen_ok A selfPtr oldPtr elemAlign elemSize physAvail slotsAvail
    hpl.runtime hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)) hrt

theorem cli_do_reserve_grow_code_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl)
    (hfg_code : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveGrowSpec A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail) := by
  let fgAbi (outPtr : BitVec 64) := unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail
  let ext := fgParamExt (drSymAddr pl) cliParseAlloc1_ccTable fgAbi
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 48 + A.reallocStackNeed | 1 => 0 | _ => 112 + A.reallocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    fgParamExt_sound rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _)
      (fun _ _ rb' => by
        rw [regsOfGpr_aapcs6]; dsimp only [fgAbi, unifiedFinishGrowReallocSpec]
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.refl _)
      (fun outPtr => cli_finish_grow_realloc_code_gen_ok A outPtr oldPtr bs physAvail slotsAvail hno_ven hfg_code)
  have hLinked := dr_progLinked ext stackOf (48 + A.reallocStackNeed) rfl rfl
    (Nat.le_refl _) (Nat.zero_le _) (show 112 + A.reallocStackNeed = 64 + (48 + A.reallocStackNeed) by omega)
    hExt hno_ven hcode
  let abi := unifiedDoReserveGrowSpec A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 5) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedDoReserveGrowSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, _hself16, hx3, hx4, hsz1, hal16, halLeSz, hold1, holdNe,
      hbsOld, hreqMax, hpa, hsa⟩ => ?_
  subst hx0 hx3 hx4
  have hlt63 := max_malloc_req_lt_pow63
  have hreqMaxM : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ :=
    Nat.le_trans hreqMax A.maxReq_le
  have hcap_le : rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤
      elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) hsz1
  have helem_le : elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap (x1.toNat + x2.toNat))
  have hsum_le := rawVecGrowCapGen_ge_req elemSize oldCap (x1.toNat + x2.toNat)
  have hdbl_le := rawVecGrowCapGen_ge_double elemSize oldCap (x1.toNat + x2.toNat)
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))).toNat =
      rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hold_tn] at ht; change oldCap = 0 at ht; omega
  have hmo : (BitVec.ofNat 64 elemSize).toNat * (BitVec.ofNat 64 oldCap).toNat = elemSize * oldCap := by
    rw [hsz_tn, hold_tn]
  have hmn : (BitVec.ofNat 64 elemSize).toNat *
      (BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat))).toNat =
      elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by rw [hsz_tn, hcap_tn]
  have hcap_eq := grow_cap_v5 (oldCap := oldCap) (x1 := x1) (x2 := x2) hsz1 hreqMaxM
  prog_inline; intro ab _
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  wp_erased_enter_l2; prog_steps
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr,
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)),
      BitVec.ofNat 64 elemAlign, BitVec.ofNat 64 elemSize])
    (F := ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [Val.int .w64 (ab 0 + 8#64), Val.int .w64 (BitVec.ofNat 64 oldCap),
        Val.int .w64 oldPtr, Val.int .w64 v, Val.int .w64 (BitVec.ofNat 64 elemAlign),
        Val.int .w64 (BitVec.ofNat 64 elemSize)]) hcap_eq)
    rfl
    (by
      dsimp only [gprPre, fgAbi, unifiedFinishGrowReallocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hmo, hmn, hal_tn]; exact ⟨rfl, ab_out_no_wrap hab32, holdBvNe, rfl, holdNe, hbsOld,
          Nat.mul_le_mul_left elemSize (by omega), Nat.le_trans hsz1 helem_le, hreqMax,
          hal16, Nat.le_trans halLeSz helem_le, hpa, hsa⟩)
        (by rw [hmo]; sep_frame)) ?_
  dsimp only [gprPostEx, fgAbi, unifiedFinishGrowReallocSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hmn] at hnew_va hnew_bnd
  rw [hmo, hmn]
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, unifiedDoReserveGrowSpec, regsOfGpr]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by
    rw [show (if (if (BitVec.ofNat 64 elemSize == 1#64) = true then 8#64 else 4#64).ult
        (if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
          else BitVec.ofNat 64 oldCap <<< 1) = true then
        if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
          else BitVec.ofNat 64 oldCap <<< 1
      else if (BitVec.ofNat 64 elemSize == 1#64) = true then 8#64 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) from hcap_eq]
    sep_frame)

theorem cli_do_reserve_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (unifiedDoReserveGrowSpec A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail) :=
  cli_do_reserve_grow_code_gen_ok A selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail
    hpl.no_veneers
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))
    (Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel))

theorem cli_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) :=
  cli_finish_grow_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) outPtr physAvail slotsAvail hpl hctx hrt

theorem cli_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  cli_finish_grow_realloc_gen_ok (mkMallocngCliAlloc m hpl hrt hm) outPtr oldPtr bs physAvail slotsAvail hpl hctx

theorem cli_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) :=
  cli_do_reserve_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail hpl hctx hrt

theorem cli_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  cli_do_reserve_grow_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr elemAlign elemSize
    oldCap bs physAvail slotsAvail hpl hctx

/-! ## 3. `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`, `48` B, `align = 8`) -/

@[expose] def rawVecGrowOneCap (oldCap : Nat) : Nat := Nat.max (2 * oldCap) 4

@[expose] def unifiedRawVecGrowOneFreshSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ A.maxReq ∧
      A.allocPhys newReq ≤ physAvail ∧ A.allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ A.Block newPtr newReq ∗
      A.Heap (physAvail - A.allocPhys newReq) (slotsAvail - A.allocSlots newReq)

#derive_abi_frames unifiedRawVecGrowOneFreshSpec

@[expose] def unifiedRawVecGrowOneGrowSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 112 + A.reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ A.maxReq ∧
      A.reallocPhys newReq ≤ physAvail ∧ A.reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    A.Block oldPtr oldReq ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      A.Block newPtr newReq ∗
      A.Heap (physAvail - A.reallocPhys newReq + A.freeRefund oldReq) (slotsAvail - A.reallocSlots newReq)

#derive_abi_frames unifiedRawVecGrowOneGrowSpec

@[expose] def rawVecGrowOneFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ newReq ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newReq ≤ physAvail ∧ mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - mallocPhysCost newReq) (slotsAvail - mallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneFreshSpec

@[expose] def rawVecGrowOneGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ newReq ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newReq ≤ physAvail ∧ reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq) (slotsAvail - reallocSlotsCost newReq)

#derive_abi_frames rawVecGrowOneGrowSpec

private def goSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cliFinishGrowAtom.id
  | _ => pl.atomAddr growOneDirEntryAtom.id

private theorem go_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (fgStack : Nat)
    (hSym : ext.symAddr = goSymAddr pl) (hConv : ext.callConvs = cliParseAlloc2_ccTable)
    (hS0 : stackOf 0 ≤ fgStack) (hS1 : stackOf 1 = 64 + fgStack)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 1
        { fn := cliParseAlloc2_l2, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliParseAlloc2_hints.frameSize cliParseAlloc2_hints.chunks })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hConv]; rfl) ?_
  intro envCtx hEnvSym hEnvInd hEnvConv hEnvCalls
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded growOneDirEntryAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  have hLow := cliParseAlloc2_lowerSoundWith onExit pl ctx envCtx fgStack (fun d => stackOf d.sym)
    hcode hven
    (fun d hd => by
      simp only [cliParseAlloc2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl; exact hS0)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [cliParseAlloc2_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl
      exact ⟨rfl, by
        convert hEnvCalls 0 1 calleeCc sig spec (by rw [hConv]; exact hcc) hsig hcall using 2
        rw [hSym]; simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, goSymAddr, cliFinishGrowAtom]; rfl⟩)
  simpa [hEnvSym, hSym, goSymAddr, hS1, cliParseAlloc2_hints, cliParseAlloc2_cc, growOneDirEntryAtom] using hLow

private theorem grow_one_cap_v5 {oldCap : Nat}
    (hmax : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ) :
    (if (4#64 : BitVec 64).ult (BitVec.ofNat 64 oldCap <<< 1) then BitVec.ofNat 64 oldCap <<< 1 else 4#64) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hlt := max_malloc_req_lt_pow63
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [hdbl_eq]; simp only [BitVec.ult_iff_lt]; exact bv_max_if hdbl_lt (by decide)

theorem grow_one_dir_entry_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  let fgAbi (outPtr : BitVec 64) := unifiedFinishGrowFreshSpec A outPtr physAvail slotsAvail
  let ext := fgParamExt (goSymAddr pl) cliParseAlloc2_ccTable fgAbi
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 48 + A.allocStackNeed | _ => 112 + A.allocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    fgParamExt_sound rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _)
      (fun _ _ rb' => by
        rw [regsOfGpr_aapcs6]; dsimp only [fgAbi, unifiedFinishGrowFreshSpec]
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.refl _)
      (fun outPtr => cli_finish_grow_fresh_gen_ok A outPtr physAvail slotsAvail hpl hctx hrt)
  have hLinked := go_progLinked ext stackOf (48 + A.allocStackNeed) rfl rfl
    (Nat.le_refl _) (show 112 + A.allocStackNeed = 64 + (48 + A.allocStackNeed) by omega)
    hExt hpl.no_veneers hcode
  let abi := unifiedRawVecGrowOneFreshSpec A selfPtr oldPtr 48 physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedRawVecGrowOneFreshSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, _hself16, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  prog_inline; intro ab _
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, 0#64, oldPtr, 4#64, 8#64, 48#64])
    (F := ctx ∗ ptsToU64 x0 .full 0#64 ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet]) rfl
    (by
      dsimp only [gprPre, fgAbi, unifiedFinishGrowFreshSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        ⟨rfl, ab_out_no_wrap hab32, rfl, by decide, hreqMax, by decide, by decide, hphys, hslots⟩
        (by sep_frame)) ?_
  dsimp only [gprPostEx, fgAbi, unifiedFinishGrowFreshSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, unifiedRawVecGrowOneFreshSpec, regsOfGpr]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

theorem grow_one_dir_entry_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  let fgAbi (outPtr : BitVec 64) := unifiedFinishGrowReallocSpec A outPtr oldPtr bs physAvail slotsAvail
  let ext := fgParamExt (goSymAddr pl) cliParseAlloc2_ccTable fgAbi
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 48 + A.reallocStackNeed | _ => 112 + A.reallocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    fgParamExt_sound rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _)
      (fun _ _ rb' => by
        rw [regsOfGpr_aapcs6]; dsimp only [fgAbi, unifiedFinishGrowReallocSpec]
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.refl _)
      (fun outPtr => cli_finish_grow_realloc_gen_ok A outPtr oldPtr bs physAvail slotsAvail hpl hctx)
  have hLinked := go_progLinked ext stackOf (48 + A.reallocStackNeed) rfl rfl
    (Nat.le_refl _) (show 112 + A.reallocStackNeed = 64 + (48 + A.reallocStackNeed) by omega)
    hExt hpl.no_veneers hcode
  let abi := unifiedRawVecGrowOneGrowSpec A selfPtr oldPtr 48 oldCap bs physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 1) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedRawVecGrowOneGrowSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreqMax, hphys, hslots⟩ => ?_
  subst hx0
  have hreqMaxM : 48 * rawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ := Nat.le_trans hreqMax A.maxReq_le
  have hlt := max_malloc_req_lt_pow63
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
  have hmo : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 48 * oldCap := by
    change 48 * _ = _; rw [ho]
  have hmn : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat =
      48 * rawVecGrowOneCap oldCap := by change 48 * _ = _; rw [hc]
  have hcap_eq := grow_one_cap_v5 hreqMaxM
  prog_inline; intro ab _
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr,
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap), 8#64, 48#64])
    (F := ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [Val.int .w64 (ab 0 + 8#64), Val.int .w64 (BitVec.ofNat 64 oldCap),
        Val.int .w64 oldPtr, Val.int .w64 v, Val.int .w64 8#64, Val.int .w64 48#64]) hcap_eq)
    rfl
    (by
      dsimp only [gprPre, fgAbi, unifiedFinishGrowReallocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hmo, hmn]; exact ⟨rfl, ab_out_no_wrap hab32, holdBvNe, rfl, holdNe, hbsOld,
          Nat.mul_le_mul_left 48 (by omega), by omega, hreqMax, by decide,
          show 8 ≤ 48 * rawVecGrowOneCap oldCap by omega, hphys, hslots⟩)
        (by rw [hmo]; sep_frame)) ?_
  dsimp only [gprPostEx, fgAbi, unifiedFinishGrowReallocSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hmn] at hnew_va hnew_bnd
  rw [hmo, hmn]
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, unifiedRawVecGrowOneGrowSpec, regsOfGpr]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by
    rw [show (if (4#64 : BitVec 64).ult (BitVec.ofNat 64 oldCap <<< 1) = true then
        BitVec.ofNat 64 oldCap <<< 1 else 4#64) = BitVec.ofNat 64 (rawVecGrowOneCap oldCap) from hcap_eq]
    sep_frame)

theorem grow_one_dir_entry_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) :=
  grow_one_dir_entry_fresh_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr physAvail slotsAvail
    hpl hctx hrt

theorem grow_one_dir_entry_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 48 physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hrt hm

theorem grow_one_dir_entry_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) :=
  grow_one_dir_entry_grow_gen_ok (mkMallocngCliAlloc m hpl hrt hm) selfPtr oldPtr oldCap bs
    physAvail slotsAvail hpl hctx

theorem grow_one_dir_entry_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 48 oldCap bs
        physAvail slotsAvail (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_dir_entry]
  exact grow_one_dir_entry_grow_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hrt hm

/-! ## 4. `<RawVecInner>::try_allocate_in` (`cliTryAllocateInAtom`, `47i`) -/

@[expose] def cliTryAllocateInFreshSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let req := elemSize * cap
    ⌜rb.x0 = sretPtr ∧
      rb.x1 = BitVec.ofNat 64 cap ∧
      rb.x2 = BitVec.ofNat 64 elemAlign ∧
      rb.x3 = BitVec.ofNat 64 elemSize ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      cap < 2 ^ 63 ∧ elemSize < 2 ^ 63 ∧
      (elemAlign = 1 ∨ elemAlign = 2 ∨ elemAlign = 4 ∨ elemAlign = 8 ∨ elemAlign = 16) ∧
      elemAlign ≤ req ∧
      1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let req := elemSize * cap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧
        newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + req ≤ USER_VA_LIMIT ∧
        newPtr.toNat + req ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full 0#64 ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 16#64) .full newPtr ∗
      ptsToUninit newPtr req ∗
      block newPtr req ∗
      heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req)

#derive_abi_frames cliTryAllocateInFreshSpec

private def taSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr cliTryAllocateInAtom.id

theorem cli_try_allocate_in_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr : BitVec 64)
    (cap elemAlign elemSize physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr cliTryAllocateInAtom.id) ctx
      (cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize
        physAvail slotsAvail m.mallocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliTryAllocateInAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  let allocAbi := rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (taSymAddr pl) cliParseAlloc4_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (gprPre rustNoAllocShimSpec) (gprPost0 rustNoAllocShimSpec))).withCall 1 2
      (mkV4GprSpec 2 2 1 (gprPre allocAbi) (gprPost1 allocAbi))
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 0 | 1 => m.mallocStackNeed | _ => 48 + m.mallocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_empty (taSymAddr pl) cliParseAlloc4_ccTable stackOf)
        (by rfl) (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt))
      (by rfl) (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl.runtime hrt hm)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := cliParseAlloc4_l2, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliParseAlloc4_hints.frameSize cliParseAlloc4_hints.chunks })
      ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx hEnvSym hEnvInd hEnvConv hEnvCalls
    have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded cliTryAllocateInAtom pl :=
      Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
    have hLow := cliParseAlloc4_lowerSoundWith onExit pl ctx envCtx m.mallocStackNeed
      (fun d => stackOf d.sym) hcode hven
      (fun d hd => by
        simp only [cliParseAlloc4_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact Nat.zero_le _
        · exact Nat.le_refl _)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [cliParseAlloc4_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨rfl, by
            convert hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall using 2
            simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, taSymAddr, rustNoAllocShimSym]⟩
        · exact ⟨rfl, by
            convert hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall using 2
            simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, taSymAddr, rustAllocSym]⟩)
    simpa [hEnvSym, ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, taSymAddr, stackOf,
      cliParseAlloc4_hints, cliParseAlloc4_cc, cliTryAllocateInAtom] using hLow
  let abi := cliTryAllocateInFreshSpec m.Heap m.Block sretPtr cap elemAlign elemSize
    physAvail slotsAvail m.mallocStackNeed
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 2) (ccId := 0) (nArgs := 4) (nRets := 0)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, cliTryAllocateInFreshSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, hx1, hx2, hx3, _hsret24, hcap63, hsz63, halignOk,
      halignLe, hreq1, hreqMax, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2 hx3
  have hlt63 : elemSize * cap < 2 ^ 63 := Nat.lt_of_le_of_lt hreqMax max_malloc_req_lt_pow63
  have hsz_tn : (BitVec.ofNat 64 elemSize).toNat = elemSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm_eq : BitVec.ofNat 64 elemSize * BitVec.ofNat 64 cap = BitVec.ofNat 64 (elemSize * cap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, hsz_tn, hcap_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hreq_tn : (BitVec.ofNat 64 (elemSize * cap)).toNat = elemSize * cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal_le16 : elemAlign ≤ 16 := by omega
  have hal_tn : (BitVec.ofNat 64 elemAlign).toNat = elemAlign := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have humulh := umulh_eq_zero_of_lt63 (a := BitVec.ofNat 64 elemSize) (b := BitVec.ofNat 64 cap)
    (by rw [hsz_tn, hcap_tn]; exact hlt63)
  prog_inline; intro ab _
  dsimp only [List.map]
  wp_erased_enter_l2; prog_steps
  prog_branch_false by simp [humulh]
  wp_erased_enter_l2; prog_steps
  prog_branch_false by
    rw [hm_eq, BitVec.ult, decide_eq_false_iff_not]
    have hgap : MAX_MALLOC_REQ + 16 < 2 ^ 63 := by decide
    have hsub : (0x8000000000000000#64 - BitVec.ofNat 64 elemAlign).toNat = 2 ^ 63 - elemAlign := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal_tn]; change elemAlign ≤ 2 ^ 63; omega), hal_tn]; rfl
    rw [hsub, hreq_tn]; omega
  wp_erased_enter_l2; prog_steps
  prog_branch_false by
    rw [hm_eq, beq_eq_false_iff_ne]
    intro hz; have := congrArg BitVec.toNat hz; rw [hreq_tn] at this; change elemSize * cap = 0 at this; omega
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0 (xs := []) (F := ctx ∗ ptsToUninit x0 24 ∗ m.Heap physAvail slotsAvail)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    rfl rfl (by dsimp only [gprPre, rustNoAllocShimSpec, regsOfGpr]; sep_frame) ?_
  dsimp only [gprPost0, rustNoAllocShimSpec, regsOfGpr]
  prog_steps
  refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 (elemSize * cap), BitVec.ofNat 64 elemAlign])
    (F := ctx ∗ ptsToUninit x0 24)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)
    (by simp [ProofLib.V4.envGetList, ProofLib.V4.envGet, hm_eq]) rfl
    (by
      dsimp only [gprPre, allocAbi, rdlAllocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hreq_tn, hal_tn]; exact ⟨hreq1, hreqMax, hal_le16, halignLe, hphys, hslots⟩)
        (by sep_frame)) ?_
  intro newPtr
  dsimp only [gprPost1, allocAbi, rdlAllocSpec, regsOfGpr, List.headD]
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ => ?_
  rw [hreq_tn] at hnew_va hnew_bnd ⊢
  prog_steps
  prog_branch_false by simpa [beq_eq_false_iff_ne] using hnew_ne
  rw [ptsToUninit_split24 x0, show x0 + 16#64 = (x0 + 8#64) + 8#64 by bv_omega]
  wp_erased_enter_l2; prog_steps
  rw [show (x0 + 8#64) + 8#64 = x0 + 16#64 by bv_omega]
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, cliTryAllocateInFreshSpec, regsOfGpr]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  exact pure_sepConj_intro_left ⟨hnew_ne, hnew_al, hnew_va, hnew_bnd⟩ (by sep_frame)

/-! ## 5. `<str as ToOwned>::to_owned` (`strToOwnedAtom`, `25i`) -/

@[expose] def unifiedStrToOwnedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (A : CliAllocIface onExit pl ctx)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + A.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧ bs.length ≤ A.maxReq ∧
      A.allocPhys bs.length ≤ physAvail ∧ A.allocSlots bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ A.Heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own A.Block sretPtr .full bs ∗ ptsTo srcPtr dqSrc bs ∗
    A.Heap (physAvail - A.allocPhys bs.length) (slotsAvail - A.allocSlots bs.length)

#derive_abi_frames unifiedStrToOwnedSpec

@[expose] def strToOwnedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = srcPtr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      1 ≤ bs.length ∧ bs.length ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost bs.length ≤ physAvail ∧ mallocSlotsCost bs.length ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    RustVecU8Own block sretPtr .full bs ∗ ptsTo srcPtr dqSrc bs ∗
    heap (physAvail - mallocPhysCost bs.length) (slotsAvail - mallocSlotsCost bs.length)

#derive_abi_frames strToOwnedSpec

private def soSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym
  | 1 => pl.symAddr rustAllocSym
  | 2 => pl.symAddr "memcpy"
  | _ => pl.atomAddr strToOwnedAtom.id

theorem str_to_owned_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (A : CliAllocIface onExit pl ctx) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (unifiedStrToOwnedSpec A sretPtr srcPtr dqSrc bs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctx (by unfold CliParseLoadedCtx; sep_cancel)
  let allocAbi := unifiedRdlAllocSpec A.Heap A.Block A.maxReq A.allocPhys A.allocSlots
    physAvail slotsAvail A.allocStackNeed
  let mcAbi := memcpyUninitSpec dqSrc bs
  let ext : Arm64EnvCtx :=
    (((Arm64EnvCtx.empty (soSymAddr pl) cliParseAlloc5_ccTable).withCall 0 1
      (mkV4GprSpec 1 0 0 (gprPre rustNoAllocShimSpec) (gprPost0 rustNoAllocShimSpec))).withCall 1 2
      (mkV4GprSpec 2 2 1 (gprPre allocAbi) (gprPost1 allocAbi))).withCall 2 3
      (mkV4GprSpec 3 3 1 (gprPre mcAbi) (gprPost1 mcAbi))
  let stackOf : SymId → Nat := fun s =>
    match s with | 0 => 0 | 1 => A.allocStackNeed | 2 => 0 | _ => 48 + A.allocStackNeed
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (arm64ExtSound_withCall_abiCallOk_gpr
        (arm64ExtSound_withCall_abiCallOk_gpr
          (arm64ExtSound_empty (soSymAddr pl) cliParseAlloc5_ccTable stackOf)
          (by rfl) (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
          (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hpl.runtime hrt))
        (by rfl) (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        (A.alloc_ok physAvail slotsAvail))
      (by rfl) (Nat.le_refl 0) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
      (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSrc bs hpl.sym_memcpy))
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 3
        { fn := cliParseAlloc5_l2, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliParseAlloc5_hints.frameSize cliParseAlloc5_hints.chunks })
      ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl ?_
    intro envCtx hEnvSym hEnvInd hEnvConv hEnvCalls
    have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded strToOwnedAtom pl :=
      Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _))
    have hLow := cliParseAlloc5_lowerSoundWith onExit pl ctx envCtx A.allocStackNeed
      (fun d => stackOf d.sym) hcode hven
      (fun d hd => by
        simp only [cliParseAlloc5_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · exact Nat.zero_le _
        · exact Nat.le_refl _
        · exact Nat.zero_le _)
      (fun desc calleeCc sig spec hmem hcc hsig hcall => by
        simp only [cliParseAlloc5_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact ⟨rfl, by
            convert hEnvCalls 0 1 calleeCc sig spec hcc hsig hcall using 2
            simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, soSymAddr, rustNoAllocShimSym]⟩
        · exact ⟨rfl, by
            convert hEnvCalls 1 2 calleeCc sig spec hcc hsig hcall using 2
            simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, soSymAddr, rustAllocSym]⟩
        · exact ⟨rfl, by
            convert hEnvCalls 2 3 calleeCc sig spec hcc hsig hcall using 2
            simp [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, soSymAddr]⟩)
    simpa [hEnvSym, ext, Arm64EnvCtx.withCall, Arm64EnvCtx.empty, soSymAddr, stackOf,
      cliParseAlloc5_hints, cliParseAlloc5_cc, strToOwnedAtom] using hLow
  let abi := unifiedStrToOwnedSpec A sretPtr srcPtr dqSrc bs physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 3) (ccId := 0) (nArgs := 3) (nRets := 1)
    hLinked rfl (Nat.le_refl _) (gprPre abi) (gprPost0 abi)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, abi, unifiedStrToOwnedSpec, regsOfGpr]
  refine entails_ctx_pure fun ⟨hx0, hx1, hx2, hsret24, hsrcBnd, hbs1, hbsMax, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx2
  have hbs63 : bs.length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hbsMax A.maxReq_le) max_malloc_req_lt_pow63
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  prog_inline; intro ab _
  dsimp only [List.map]
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr0 (xs := [])
    (F := ctx ∗ ptsToUninit x0 24 ∗ ptsTo x1 dqSrc bs ∗ A.Heap physAvail slotsAvail)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
      (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev
        (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _)))
    rfl rfl (by dsimp only [gprPre, rustNoAllocShimSpec, regsOfGpr]; sep_frame) ?_
  dsimp only [gprPost0, rustNoAllocShimSpec, regsOfGpr]
  prog_steps
  refine wpProgOps_call_ext_gpr1 (xs := [BitVec.ofNat 64 bs.length, 1#64])
    (F := ctx ∗ ptsToUninit x0 24 ∗ ptsTo x1 dqSrc bs)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_prev (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _))
    rfl rfl
    (by
      dsimp only [gprPre, allocAbi, unifiedRdlAllocSpec, regsOfGpr]
      conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left
        (by rw [hbs_tn]; exact ⟨hbs1, hbsMax, by decide, hbs1, hphys, hslots⟩) (by sep_frame)) ?_
  intro bufPtr
  dsimp only [gprPost1, allocAbi, unifiedRdlAllocSpec, regsOfGpr, List.headD]
  rw [sepConj_assoc]
  refine entails_pure_left fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
  rw [hbs_tn] at hnew_bnd ⊢
  prog_steps
  prog_branch_false by simpa [beq_eq_false_iff_ne] using hnew_ne
  wp_erased_enter_l2; prog_steps
  refine wpProgOps_call_ext_gpr1 (xs := [bufPtr, x1, BitVec.ofNat 64 bs.length])
    (F := ctx ∗ ptsToUninit x0 24 ∗ A.Block bufPtr bs.length ∗
      A.Heap (physAvail - A.allocPhys bs.length) (slotsAvail - A.allocSlots bs.length))
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl
    (by
      dsimp only [gprPre, mcAbi, memcpyUninitSpec, regsOfGpr]
      rw [hbs_tn]; conv_rhs => rw [sepConj_assoc]
      exact pure_sepConj_intro_left ⟨rfl, hnew_bnd, hsrcBnd⟩ (by sep_frame)) ?_
  intro _mcRet
  dsimp only [gprPost1, mcAbi, memcpyUninitSpec, regsOfGpr, List.headD]
  rw [ptsToUninit_split24 x0]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, gprPost0, abi, unifiedStrToOwnedSpec, regsOfGpr]
  have hnz : bs.length ≠ 0 := by omega
  have hvec : (ptsTo x0 .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length))) ∗
      ptsTo (x0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 bufPtr)) ∗
      ptsTo (x0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 bs.length))) ∗
      ptsTo bufPtr .full bs ∗ A.Block bufPtr bs.length) ⊢
      RustVecU8Own A.Block x0 .full bs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ bs.length)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    exact pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hbs63, hnew_ne, hnew_bnd⟩ (by sep_cancel)
  sep_rw [hvec]; sep_frame

theorem str_to_owned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliParsePlacement pl) (hctx : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedSpec m.Heap m.Block sretPtr srcPtr dqSrc bs physAvail slotsAvail m.mallocStackNeed) :=
  str_to_owned_gen_ok (mkMallocngCliAlloc m hpl hrt hm) sretPtr srcPtr dqSrc bs physAvail slotsAvail
    hpl hctx hrt

end LibsignalBinary.Proofs.Cli.ParseAlloc
