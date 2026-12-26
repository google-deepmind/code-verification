/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5IoReadHelperDecomp
import GeneratedLean.VDec.CliV5RatchetDoReserveDecomp
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer

/-!
# `StringBufAt`, `Cli` `finish_grow`, & Specialized `do_reserve_and_handle` (`Cli.LinkExtProtocol2a1`)

Verifies `StringBufAt` ownership bridges, `Cli`'s two `RawVecInner::finish_grow` atoms, and the
three specialized 3-argument `RawVecInner::do_reserve_and_handle` atoms (`Runtime`, `Ratchet`,
`Handshake`) on ProofLib V5 for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  StackBelow ptsTo ptsToUninit ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  sepExists_elim sepConj_assoc
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded CallSig atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustReallocSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
)
open VerifiedLibraries.RustStd.Pure (
  rawVecGrowCap rawVecGrowCap_ge_eight rawVecGrowCap_ge_double rawVecGrowCap_ge_req
)
open LibsignalBinary.Proofs.Runtime.Defs (finishGrowU8FreshSpec finishGrowU8ReallocSpec)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  ratchetFinishGrowAtom ratchetDoReserveAtom ratchetStringWriteStrAtom
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open ProofLib.V4 (CallConvTable SymId V4CallSpec)
open ProofLib.Arm64.V4 (Arm64EnvCtx Arm64Loc aapcs64CallConv)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_gpr arm64NoTpidr_to_with
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_add arm64ProgLinked_empty fnSpecAt_of_abiCallOk_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1
)
open GeneratedLean.VDec.CliV5IoReadHelperDecomp (
  cliIoReadHelper_ccTable cliIoReadHelper_hints cliIoReadHelper_l2 cliIoReadHelper_lowerSoundWith
)
open GeneratedLean.VDec.CliV5RatchetDoReserveDecomp (
  cliRatchetDoReserve_cc cliRatchetDoReserve_ccEntries cliRatchetDoReserve_ccTable
  cliRatchetDoReserve_hints cliRatchetDoReserve_l2 cliRatchetDoReserve_lowerSoundWith
)

abbrev handshakeFinishGrowAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeDoReserveAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsluRIhIFoUaA_23libsignal_cli_handshakeAtom

abbrev handshakeStringWriteStrAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

abbrev runtimeStringWriteStrAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvXsZ_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core3fmt5Write9write_strAtom

abbrev runtimeDoReserveAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom

abbrev runtimeFinishGrowAtom : CodeAtom :=
  LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

private abbrev ioFinishGrowAtom : CodeAtom :=
  LibsignalBinary.Generated.Cli.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs4gLz47EVBAN_16libsignal_cli_ioAtom

/-! ## 1. Concrete `String` Buffer Invariant & Growth Cost Functions -/

/-- Concrete `String` / `Vec<u8>` ownership at `hdrPtr` with known capacity `cap` and `bufPtr`. -/
@[expose] def StringBufAt (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (cap : Nat) (bufPtr : BitVec 64) (curBs : List (BitVec 8)) : SepProp :=
  ⌜hdrPtr.toNat % 8 = 0 ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
    curBs.length ≤ cap ∧ cap ≤ MAX_MALLOC_REQ ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
  ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full curBs ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) ∗
     block bufPtr cap)

theorem stringBufAt_empty_intro (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full 1#64 ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢
    StringBufAt block hdrPtr 0 1#64 [] := by
  unfold StringBufAt
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]
  refine pure_sepConj_intro_left ⟨halign, hbnd, Nat.zero_le _, by decide, by decide, by decide⟩ ?_
  sep_perm

theorem stringBufAt_alloc_intro (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (cap : Nat) (halign : hdrPtr.toNat % 8 = 0) (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hpos : 1 ≤ cap) (hmax : cap ≤ MAX_MALLOC_REQ)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap ∗ block bufPtr cap) ⊢
    StringBufAt block hdrPtr cap bufPtr [] := by
  unfold StringBufAt
  have hne : cap ≠ 0 := by omega
  simp only [List.length_nil, hne, ↓reduceIte, Nat.sub_zero, BitVec.add_zero, ptsTo_nil]
  refine pure_sepConj_intro_left ⟨halign, hbnd, Nat.zero_le _, hmax, hbuf_nz, hbuf_bnd⟩ ?_
  sep_perm

theorem stringBufAt_to_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (curBs : List (BitVec 8)) :
    StringBufAt block hdrPtr cap bufPtr curBs ⊢ RustVecU8Own block hdrPtr .full curBs := by
  unfold StringBufAt RustVecU8Own
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_elim_left fun ⟨_, hbnd, hlen, hmax, hnz, hbuf_bnd⟩ => ?_
  have hlt63 : cap < 2 ^ 63 := by dsimp [MAX_MALLOC_REQ] at hmax; omega
  simp only [↓reduceIte]
  exact pure_sepConj_intro_left ⟨hbnd, hlen, hlt63, hnz, hbuf_bnd⟩ Entails.rfl

@[expose] def stringWriteNewCap (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then oldCap
  else rawVecGrowCap oldCap (curLen + addLen)

@[expose] def stringWritePhysNeed (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then 0
  else if oldCap = 0 then mallocPhysCost (rawVecGrowCap 0 (curLen + addLen))
  else reallocPhysCost (rawVecGrowCap oldCap (curLen + addLen))

@[expose] def stringWriteSlotsNeed (oldCap curLen addLen : Nat) : Nat :=
  if addLen ≤ oldCap - curLen then 0
  else if oldCap = 0 then mallocSlotsCost (rawVecGrowCap 0 (curLen + addLen))
  else reallocSlotsCost (rawVecGrowCap oldCap (curLen + addLen))

/-- Specialized 3-argument `RawVecInner::do_reserve_and_handle(selfPtr, len, additional)` (`oldCap = 0`). -/
@[expose] def specDoReserveFreshU8Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      mallocPhysCost newCap ≤ physAvail ∧ mallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap (physAvail - mallocPhysCost newCap) (slotsAvail - mallocSlotsCost newCap)

#derive_abi_frames specDoReserveFreshU8Spec

/-- Specialized 3-argument `RawVecInner::do_reserve_and_handle(selfPtr, len, additional)` (`1 ≤ oldCap`). -/
@[expose] def specDoReserveGrowU8Spec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      newCap ≤ MAX_MALLOC_REQ ∧
      reallocPhysCost newCap ≤ physAvail ∧ reallocSlotsCost newCap ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heap physAvail slotsAvail
  post := fun rb _ =>
    let newCap := rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heap (physAvail - reallocPhysCost newCap + freePhysRefund oldCap)
        (slotsAvail - reallocSlotsCost newCap)

#derive_abi_frames specDoReserveGrowU8Spec

/-! ## 2. Arithmetic, Spatial Framing, & Shared ProofLib V5 Helpers -/

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post := by
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (Reaches.pure_left False.elim)
  rw [AtomSep.sepConj_emp]; exact hf

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ; exact happ.symm

private abbrev regsOfGpr : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev gprPre (spec : AbiSpec) (xs : List (BitVec 64)) : SepProp :=
  spec.pre (regsOfGpr xs)

private abbrev gprPost (spec : AbiSpec) (xs rs : List (BitVec 64)) : SepProp :=
  spec.post (regsOfGpr xs) (regsOfGpr rs)

private theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 ⊢
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 := by
  rw [show (24 : Nat) = 8 + 16 from rfl, AtomSep.ptsToUninit_add (by decide)]
  rw [show (16 : Nat) = 8 + 8 from rfl, AtomSep.ptsToUninit_add (by decide)]
  have h16 : p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 := by bv_omega
  rw [h16]
  sep_cancel

private theorem bit63_zero_of_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x &&& 0x8000000000000000#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases hi63 : i = 63
  · subst hi63
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hx, Bool.false_and]
  · have hm : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 63) i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm hi63]
    rw [hm, Bool.and_false]

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem entails_pure_left_pair {φ : Prop} {A B Q : SepProp}
    (h : φ → (A ∗ B) ⊢ Q) :
    ((⌜φ⌝ ∗ A) ∗ B) ⊢ Q := by
  refine Entails.trans (by sep_cancel : ((⌜φ⌝ ∗ A) ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) ?_
  exact pure_sepConj_elim_left h

/-! ## 3. `Cli` `finish_grow` Proofs (`Ratchet` & `Handshake`) via V5 `CliV5IoReadHelperDecomp` + `AutoCliTransfer` -/

private abbrev fgSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr ioFinishGrowAtom.id

private theorem fg_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (maxCallee : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hCode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (hSymEq : ext.symAddr = fgSymAddr pl) (hCcEq : ext.callConvs = cliIoReadHelper_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ maxCallee) (hS1 : stackOf 1 ≤ maxCallee) (hS2 : stackOf 2 ≤ maxCallee)
    (hS3 : stackOf 3 = 32 + maxCallee) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 3 { fn := cliIoReadHelper_l2, cc := 0, abPred := fun _ => True })
      ext stackOf .sysv := by
  have hVen : ctx ⊢ AtomVeneersLoaded ioFinishGrowAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS3]
  refine arm64NoTpidr_to_with ?_
  refine (cliIoReadHelper_lowerSoundWith onExit pl ctx envCtx maxCallee
    (fun d => stackOf d.sym) hCode hVen ?_ ?_).forget
  · intro d hd
    simp only [cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> dsimp only <;> assumption
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliIoReadHelper_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [← hCcEq] at hLook
    rcases hmem with rfl | rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 0 1 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 1 2 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 2 3 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩

private theorem io_fg_fresh_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  let stackOf : SymId → Nat
    | 0 => 0 | 1 => 0 | 2 => allocStackNeed | _ => 32 + allocStackNeed
  let allocSpec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed
  let targetSpec := finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed
  let shimV4 : V4CallSpec SepProp := mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)
  let allocV4 : V4CallSpec SepProp := mkV4GprSpec 3 2 1 (gprPre allocSpec) (gprPost allocSpec)
  let ext : Arm64EnvCtx :=
    ((Arm64EnvCtx.empty (fgSymAddr pl) cliIoReadHelper_ccTable).withCall 1 2 shimV4).withCall 2 3 allocV4
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr
      (hPrev := arm64ExtSound_withCall_abiCallOk_gpr
        (hPrev := arm64ExtSound_empty (fgSymAddr pl) cliIoReadHelper_ccTable stackOf)
        (hCc := rfl) (hStack := Nat.le_refl 0)
        (hPre := fun _ => Entails.refl _) (hPost := fun _ _ => Entails.refl _) (hOk := hshim))
      (hCc := rfl) (hStack := Nat.le_refl allocStackNeed)
      (hPre := fun _ => Entails.refl _) (hPost := fun _ _ => Entails.refl _) (hOk := halloc)
  have hLinked := fg_prog_linked allocStackNeed hno_ven hcode rfl rfl hExtSound
    (Nat.zero_le _) (Nat.zero_le _) (Nat.le_refl _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8FreshSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1, hreq_pos, hreq_max, hphys, hslots⟩ => ?_
  subst x0 x1
  have hreq_lt63 : x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hreq_max (by dsimp [MAX_MALLOC_REQ]; decide)
  have hbit63 : x3 &&& 0x8000000000000000#64 = 0#64 := bit63_zero_of_lt hreq_lt63
  have hx3_ne0 : x3 ≠ 0#64 := by intro h; rw [h] at hreq_pos; simp at hreq_pos
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block; prog_branch_false
  prog_steps_block; prog_enter; prog_steps_block; prog_branch_false
  prog_steps_block
  refine wpProgOps_call_ext_gpr0 (xs := []) (F := ptsToUninit outPtr 24 ∗ m.Heap physAvail slotsAvail)
    rfl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl (by sep_cancel) ?_
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [x3, 1#64]) (F := ptsToUninit outPtr 24)
    rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
    (by
      dsimp only [gprPre, allocSpec, rdlAllocSpec, regsOfGpr]
      sep_cancel
      exact ⟨hreq_pos, hreq_max, by decide, hreq_pos, hphys, hslots⟩)
    ?_
  intro newPtr
  dsimp only [gprPost, allocSpec, rdlAllocSpec, regsOfGpr]
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  prog_steps_block; prog_branch_true
  refine Entails.trans (AtomSep.sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

private theorem io_fg_realloc_code_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (physAvail slotsAvail reallocStackNeed : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ioFinishGrowAtom pl)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr ioFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  let stackOf : SymId → Nat
    | 0 => reallocStackNeed | 1 => 0 | 2 => 0 | _ => 32 + reallocStackNeed
  let mkReallocSpec (oldReq : Nat) :=
    rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed
  let targetSpec :=
    finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
  let mkReallocV4 (oldReq : Nat) : V4CallSpec SepProp :=
    mkV4GprSpec 1 4 1 (gprPre (mkReallocSpec oldReq)) (gprPost (mkReallocSpec oldReq))
  let ext : Arm64EnvCtx :=
    { symAddr := fgSymAddr pl
      callConvs := cliIoReadHelper_ccTable
      calls := fun s cId sp => s = 0 ∧ cId = 1 ∧ ∃ oldReq, sp = mkReallocV4 oldReq
      callsInd := fun _ _ _ => False }
  have hExtSound : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, oldReq, rfl⟩
    have hcc : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLook.symm
    subst hcc
    have hsig : sig = CallSig.c 4 1 reallocStackNeed .sysv := Option.some.inj hSig.symm
    subst hsig
    exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl reallocStackNeed)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hrealloc oldReq)
  have hLinked := fg_prog_linked reallocStackNeed hno_ven hcode rfl rfl hExtSound
    (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) rfl
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, finishGrowU8ReallocSpec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, hout_ne, hout_al, hout_bnd, hx1_ne, hx2, hold_ne,
      hbs_le, hold_le, hreq_pos, hreq_max, hphys, hslots⟩ => ?_
  subst x0 x2
  have hreq_lt63 : x3.toNat < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hreq_max (by dsimp [MAX_MALLOC_REQ]; decide)
  have hbit63 : x3 &&& 0x8000000000000000#64 = 0#64 := bit63_zero_of_lt hreq_lt63
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block; prog_branch_false
  prog_steps_block; prog_branch_false
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (xs := [oldPtr, x1, 1#64, x3]) (F := ptsToUninit outPtr 24)
    rfl ⟨rfl, rfl, x1.toNat, rfl⟩ rfl rfl
    (by
      dsimp only [gprPre, mkReallocSpec, rdlReallocGrowSpec, regsOfGpr]
      sep_cancel
      exact ⟨rfl, hold_ne, by decide, hreq_pos, hbs_le, hold_le, hreq_pos, hreq_max, hphys, hslots⟩)
    ?_
  intro newPtr
  dsimp only [gprPost, mkReallocSpec, rdlReallocGrowSpec, regsOfGpr]
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  prog_steps_block; prog_branch_true
  refine Entails.trans (AtomSep.sepConj_mono_right _ (ptsToUninit_split24 outPtr)) ?_
  prog_steps_block
  dsimp only [matchGprList]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ProofLib.V4.Val.encodeLE, ptsToU64]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  sep_cancel

private def ratchetFgRemap : PlRemap :=
  { atoms := [(ioFinishGrowAtom.id, .atom ratchetFinishGrowAtom.id 0)] }

private def handshakeFgRemap : PlRemap :=
  { atoms := [(ioFinishGrowAtom.id, .atom handshakeFinishGrowAtom.id 0)] }

theorem ratchet_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) :=
  abiCallOk_of_twin_entry (m := ratchetFgRemap) (aSrc := ratchetFinishGrowAtom)
    (aDst := ioFinishGrowAtom) (by rfl_kernel)
    (io_fg_fresh_code_ok (pl := ratchetFgRemap.apply pl) (ratchetFgRemap.liftMallocng m)
      outPtr pa sa asn (ratchetFgRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel)) hshim halloc)

theorem ratchet_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) :=
  abiCallOk_of_twin_entry (m := ratchetFgRemap) (aSrc := ratchetFinishGrowAtom)
    (aDst := ioFinishGrowAtom) (by rfl_kernel)
    (io_fg_realloc_code_ok (pl := ratchetFgRemap.apply pl) (ratchetFgRemap.liftMallocng m)
      outPtr oldPtr bs pa sa rsn (ratchetFgRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel)) hrealloc)

theorem handshake_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) :=
  abiCallOk_of_twin_entry (m := handshakeFgRemap) (aSrc := handshakeFinishGrowAtom)
    (aDst := ioFinishGrowAtom) (by rfl_kernel)
    (io_fg_fresh_code_ok (pl := handshakeFgRemap.apply pl) (handshakeFgRemap.liftMallocng m)
      outPtr pa sa asn (handshakeFgRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel)) hshim halloc)

theorem handshake_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) :=
  abiCallOk_of_twin_entry (m := handshakeFgRemap) (aSrc := handshakeFinishGrowAtom)
    (aDst := ioFinishGrowAtom) (by rfl_kernel)
    (io_fg_realloc_code_ok (pl := handshakeFgRemap.apply pl) (handshakeFgRemap.liftMallocng m)
      outPtr oldPtr bs pa sa rsn (handshakeFgRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel)) hrealloc)

/-! ## 4. Specialized `do_reserve_and_handle` Proofs (`Ratchet`, `Runtime`, `Handshake`) -/

private theorem ab_out_props {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hLay : ProofLib.Arm64.V4.FrameChunksAbLayout cliRatchetDoReserve_hints.frameSize
      cliRatchetDoReserve_hints.chunks ab)
    (h32 : (ab 0).toNat + 32 ≤ 2 ^ 64) :
    (ab 0 + 8#64) ≠ 0#64 ∧ (ab 0 + 8#64).toNat % 8 = 0 ∧ (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  obtain ⟨sp0, hspAl, rfl⟩ := hLay
  have habEq : ProofLib.Arm64.V4.frameChunksAb sp0 cliRatchetDoReserve_hints.frameSize
      cliRatchetDoReserve_hints.chunks 0 = sp0 + (-64#64) := rfl
  rw [habEq] at h32 ⊢
  have hMod16 : (sp0 + (-64#64)).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]
    have hm : ((-64#64 : BitVec 64)).toNat = 2 ^ 64 - 64 := by decide
    rw [hm]
    omega
  have hAdd8 : ((sp0 + (-64#64)) + 8#64).toNat = (sp0 + (-64#64)).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun h => ?_, by omega, by omega⟩
  have hz := congrArg BitVec.toNat h
  rw [hAdd8] at hz
  change (sp0 + (-64#64)).toNat + 8 = 0 at hz
  omega

private theorem alloca32_split {P Q : SepProp} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (h : (ab 0).toNat + 32 ≤ 2 ^ 64 →
      (P ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24) ⊢ Q) :
    (P ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep [{ size := 32, align := 16 }] ab) ⊢ Q := by
  change (P ∗ (⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 32 ∗ emp)) ⊢ Q
  rw [AtomSep.ptsToUninit_add (addr := ab 0) (m := 8) (n := 24) (by decide)]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
      (P ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 24))
    (pure_sepConj_elim_left h)

private theorem entails_exists_left {α : Type} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, (F a ∗ R) ⊢ Q) : ((∃ₛ a, F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem bv_max_ult_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hiff : (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = true ↔ y < x := by
    simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, decide_eq_true_eq]
  by_cases h : y < x
  · rw [hiff.mpr h]; simp [Nat.max_eq_left (Nat.le_of_lt h)]
  · have hf : (BitVec.ofNat 64 y).ult (BitVec.ofNat 64 x) = false :=
      Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
    rw [hf]; simp [Nat.max_eq_right (Nat.le_of_not_lt h)]

private theorem grow_cap_3arg_v5 {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := BitVec.ofNat 64 oldCap <<< 1
    let m1 := if dbl.ult sum then sum else dbl
    (if (8#64 : BitVec 64).ult m1 then m1 else 8#64) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq : x1.toNat + x2.toNat ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl : 2 * oldCap ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  dsimp only
  rw [hsum_eq, hdbl_eq, bv_max_ult_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by unfold Nat.max; omega
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv_max_ult_if hm1_lt (by decide)]
  rfl

private abbrev drSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr ratchetFinishGrowAtom.id
  | 1 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | _ => pl.atomAddr ratchetDoReserveAtom.id

private def drFgExt (pl : LinkPlacement) (fgAbi : BitVec 64 → AbiSpec) : Arm64EnvCtx :=
  { (Arm64EnvCtx.empty (drSymAddr pl) cliRatchetDoReserve_ccTable) with
    calls := fun s cId sp =>
      s = 0 ∧ cId = 1 ∧ ∃ outPtr : BitVec 64,
        sp = mkV4GprSpec 1 4 1 (gprPre (fgAbi outPtr)) (gprPost (fgAbi outPtr)) }

private theorem drFgExt_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {stackOf : SymId → Nat} {fgAbi : BitVec 64 → AbiSpec}
    (hStack : ∀ outPtr, (fgAbi outPtr).stackNeed ≤ stackOf 0)
    (hPre : ∀ outPtr rb, (fgAbi outPtr).pre (regsOfGpr (aapcs64GprVals 4 rb)) ⊢ (fgAbi outPtr).pre rb)
    (hPost : ∀ outPtr rb rb', (fgAbi outPtr).post rb rb' ⊢
      (fgAbi outPtr).post (regsOfGpr (aapcs64GprVals 4 rb)) (regsOfGpr (aapcs64GprVals 1 rb')))
    (hCall : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx (fgAbi outPtr)) :
    Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv := by
  intro s cId cc sig sp hC hLook hSig
  rcases hC with ⟨rfl, rfl, outPtr, rfl⟩
  dsimp only [drFgExt, Arm64EnvCtx.empty] at hLook ⊢
  have hcc : cc = aapcs64CallConv 4 1 0 0 false := Option.some.inj hLook.symm
  subst hcc
  have hsig : sig = CallSig.c 4 1 (stackOf 0) .sysv := Option.some.inj hSig.symm
  subst hsig
  exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 4) (nRets := 1)
    (hStack outPtr) (hPre outPtr) (hPost outPtr) (hCall outPtr)

private theorem dr_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (fgStack : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hCode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hSymEq : ext.symAddr = drSymAddr pl) (hCcEq : ext.callConvs = cliRatchetDoReserve_ccTable)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hS0 : stackOf 0 ≤ fgStack) (hS1 : stackOf 1 ≤ fgStack)
    (hS2 : stackOf 2 = 64 + fgStack) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 2
        { fn := cliRatchetDoReserve_l2, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout cliRatchetDoReserve_hints.frameSize
            cliRatchetDoReserve_hints.chunks })
      ext stackOf .sysv := by
  have hVen : ctx ⊢ AtomVeneersLoaded ratchetDoReserveAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hno_ven _))
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCcEq]; rfl) ?_
  intro envCtx _ _ _ hCalls
  rw [hSymEq, hS2]
  refine cliRatchetDoReserve_lowerSoundWith onExit pl ctx envCtx fgStack
    (fun d => stackOf d.sym) hCode hVen ?_ ?_
  · intro d hd
    simp only [cliRatchetDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> dsimp only <;> assumption
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliRatchetDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [← hCcEq] at hLook
    rcases hmem with rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      have hFn := hCalls 0 1 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn
      exact ⟨rfl, by
        convert hFn using 2
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, drSymAddr, ratchetFinishGrowAtom]; rfl⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      have hFn := hCalls 1 2 calleeCc sig spec hLook hSig hCall
      rw [hSymEq] at hFn; exact ⟨rfl, hFn⟩

theorem ratchet_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) := by
  let fgAbi (outPtr : BitVec 64) := finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn
  let targetSpec := specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn
  let stackOf : SymId → Nat
    | 0 => 32 + asn | 1 => 0 | _ => 96 + asn
  have hExt : Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv :=
    drFgExt_sound (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) hfg
  have hLinked := dr_prog_linked (32 + asn) hno_ven hcode rfl rfl hExt
    (Nat.le_refl _) (Nat.zero_le _) (show 96 + asn = 64 + (32 + asn) by omega)
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, specDoReserveFreshU8Spec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, _hself16, hcapMax, hphys, hslots⟩ => ?_
  subst x0
  let newCap := rawVecGrowCap 0 (x1.toNat + x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : x1.toNat + x2.toNat ≤ newCap := rawVecGrowCap_ge_req 0 (x1.toNat + x2.toNat)
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (x1.toNat + x2.toNat)
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hgrow := grow_cap_3arg_v5 (oldCap := 0) (x1 := x1) (x2 := x2) hcapMax
  prog_inline; intro ab hab
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  obtain ⟨hout_nz, hout_al, hout_bnd⟩ := ab_out_props hab hab32
  prog_enter; prog_steps_block
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 8#64, 0#64, oldPtr, BitVec.ofNat 64 newCap])
    (F := ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [ProofLib.V4.Val.int .w64 (ab 0 + 8#64),
        ProofLib.V4.Val.int .w64 0#64, ProofLib.V4.Val.int .w64 oldPtr,
        ProofLib.V4.Val.int .w64 v]) hgrow)
    rfl
    (by
      dsimp only [gprPre, fgAbi, finishGrowU8FreshSpec, regsOfGpr]
      sep_cancel
      rw [hcap_tn]
      exact ⟨rfl, hout_nz, hout_al, hout_bnd, rfl, by omega, hcapMax, hphys, hslots⟩)
    ?_
  intro _fgRet
  dsimp only [gprPost, fgAbi, finishGrowU8FreshSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  rw [hcap_tn] at hnp_va hnp_bnd ⊢
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps_block
  rw [show (if (8#64 : BitVec 64).ult (if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1) = true then
      if (0#64 <<< 1).ult (x2 + x1) = true then x2 + x1 else 0#64 <<< 1 else 8#64) =
    BitVec.ofNat 64 newCap from hgrow]
  prog_enter; prog_steps_block
  dsimp only [matchGprList]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ ?_
  simp only [ProofLib.V4.Val.encodeLE, ptsToU64]
  sep_frame

theorem ratchet_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) := by
  let fgAbi (outPtr : BitVec 64) := finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn
  let targetSpec := specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn
  let stackOf : SymId → Nat
    | 0 => 32 + rsn | 1 => 0 | _ => 96 + rsn
  have hExt : Arm64ExtSound onExit ctx (drFgExt pl fgAbi) stackOf .sysv :=
    drFgExt_sound (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _) hfg
  have hLinked := dr_prog_linked (32 + rsn) hno_ven hcode rfl rfl hExt
    (Nat.le_refl _) (Nat.zero_le _) (show 96 + rsn = 64 + (32 + rsn) by omega)
  refine abiCallOk_of_wpProgCall_gpr (sym := 2) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) (gprPre targetSpec) (gprPost targetSpec)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hlen
  dsimp only [gprPre, gprPost, targetSpec, specDoReserveGrowU8Spec, regsOfGpr]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, _hself16, hold1, hold_ne, hbsOld, hcapMax, hphys, hslots⟩ => ?_
  subst x0
  let newCap := rawVecGrowCap oldCap (x1.toNat + x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : x1.toNat + x2.toNat ≤ newCap := rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl_le : 2 * oldCap ≤ newCap := rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight oldCap (x1.toNat + x2.toNat)
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hold_bv_ne : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h; rw [hold_tn] at ht; change oldCap = 0 at ht; omega
  have hgrow := grow_cap_3arg_v5 (oldCap := oldCap) (x1 := x1) (x2 := x2) hcapMax
  prog_inline; intro ab hab
  dsimp only [List.map]
  refine alloca32_split fun hab32 => ?_
  obtain ⟨hout_nz, hout_al, hout_bnd⟩ := ab_out_props hab hab32
  prog_enter; prog_steps_block
  prog_branch_false by
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not]; omega
  prog_enter; prog_steps_block
  refine wpProgOps_call_ext_gpr1
    (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap])
    (F := ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 8)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by
      simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      simpa using congrArg (fun v => [ProofLib.V4.Val.int .w64 (ab 0 + 8#64),
        ProofLib.V4.Val.int .w64 (BitVec.ofNat 64 oldCap), ProofLib.V4.Val.int .w64 oldPtr,
        ProofLib.V4.Val.int .w64 v]) hgrow)
    rfl
    (by
      dsimp only [gprPre, fgAbi, finishGrowU8ReallocSpec, regsOfGpr]
      rw [hold_tn, hcap_tn]
      sep_cancel
      exact ⟨rfl, hout_nz, hout_al, hout_bnd, hold_bv_ne, rfl, hold_ne, hbsOld,
        by omega, by omega, hcapMax, hphys, hslots⟩)
    ?_
  intro _fgRet
  dsimp only [gprPost, fgAbi, finishGrowU8ReallocSpec, regsOfGpr]
  refine entails_exists_left fun newPtr => ?_
  refine entails_pure_left_pair fun ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ => ?_
  rw [hcap_tn] at hnp_va hnp_bnd ⊢
  rw [hold_tn]
  rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 by bv_omega,
      show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 by bv_omega]
  prog_steps_block
  rw [show (if (8#64 : BitVec 64).ult (if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
        else BitVec.ofNat 64 oldCap <<< 1) = true then
      if (BitVec.ofNat 64 oldCap <<< 1).ult (x2 + x1) = true then x2 + x1
        else BitVec.ofNat 64 oldCap <<< 1 else 8#64) =
    BitVec.ofNat 64 newCap from hgrow]
  prog_enter; prog_steps_block
  dsimp only [matchGprList]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hnp_ne, hnp_al, hnp_va, hnp_bnd⟩ ?_
  simp only [ProofLib.V4.Val.encodeLE, ptsToU64]
  sep_frame

private def runtimeDrRemap : PlRemap where
  atoms := [
    (ratchetDoReserveAtom.id, .atom runtimeDoReserveAtom.id 0),
    (ratchetFinishGrowAtom.id, .atom runtimeFinishGrowAtom.id 0)
  ]

private def handshakeDrRemap : PlRemap where
  atoms := [
    (ratchetDoReserveAtom.id, .atom handshakeDoReserveAtom.id 0),
    (ratchetFinishGrowAtom.id, .atom handshakeFinishGrowAtom.id 0)
  ]

theorem runtime_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) :=
  abiCallOk_of_twin_entry (m := runtimeDrRemap) (aSrc := runtimeDoReserveAtom)
    (aDst := ratchetDoReserveAtom) (by rfl_kernel)
    (ratchet_dr_fresh_ok (pl := runtimeDrRemap.apply pl) (runtimeDrRemap.liftMallocng m)
      selfPtr oldPtr pa sa asn (runtimeDrRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (fun outPtr => by
        rw [runtimeDrRemap.apply_atomAddr_of_lookup pl _ (t := .atom runtimeFinishGrowAtom.id 0) (by rfl_kernel)]
        simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        exact hfg outPtr))

theorem runtime_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) :=
  abiCallOk_of_twin_entry (m := runtimeDrRemap) (aSrc := runtimeDoReserveAtom)
    (aDst := ratchetDoReserveAtom) (by rfl_kernel)
    (ratchet_dr_grow_ok (pl := runtimeDrRemap.apply pl) (runtimeDrRemap.liftMallocng m)
      selfPtr oldPtr oldCap bs pa sa rsn (runtimeDrRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (fun outPtr => by
        rw [runtimeDrRemap.apply_atomAddr_of_lookup pl _ (t := .atom runtimeFinishGrowAtom.id 0) (by rfl_kernel)]
        simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        exact hfg outPtr))

theorem handshake_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) :=
  abiCallOk_of_twin_entry (m := handshakeDrRemap) (aSrc := handshakeDoReserveAtom)
    (aDst := ratchetDoReserveAtom) (by rfl_kernel)
    (ratchet_dr_fresh_ok (pl := handshakeDrRemap.apply pl) (handshakeDrRemap.liftMallocng m)
      selfPtr oldPtr pa sa asn (handshakeDrRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (fun outPtr => by
        rw [handshakeDrRemap.apply_atomAddr_of_lookup pl _ (t := .atom handshakeFinishGrowAtom.id 0) (by rfl_kernel)]
        simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        exact hfg outPtr))

theorem handshake_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) :=
  abiCallOk_of_twin_entry (m := handshakeDrRemap) (aSrc := handshakeDoReserveAtom)
    (aDst := ratchetDoReserveAtom) (by rfl_kernel)
    (ratchet_dr_grow_ok (pl := handshakeDrRemap.apply pl) (handshakeDrRemap.liftMallocng m)
      selfPtr oldPtr oldCap bs pa sa rsn (handshakeDrRemap.apply_no_veneers hno_ven)
      (ctx_codeAtomLoaded_of_checkTwin hcode (by rfl_kernel))
      (fun outPtr => by
        rw [handshakeDrRemap.apply_atomAddr_of_lookup pl _ (t := .atom handshakeFinishGrowAtom.id 0) (by rfl_kernel)]
        simp only [AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]
        exact hfg outPtr))

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
