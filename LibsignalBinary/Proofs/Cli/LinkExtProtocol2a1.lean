/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
public import GeneratedLean.RuntimeAtoms -- proof-setup: allow-public-import

/-!
# `StringBufAt`, `Cli` `finish_grow`, & Specialized `do_reserve_and_handle` (`Cli.LinkExtProtocol2a1`)

Verifies `StringBufAt` ownership bridges, `Cli`'s two `RawVecInner::finish_grow` atoms, and the
three specialized 3-argument `RawVecInner::do_reserve_and_handle` atoms (`Runtime`, `Ratchet`,
`Handshake`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches Entails
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 emp sepConj_emp
  ptsTo_nil ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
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

@[simp] theorem specDoReserveFreshU8Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (specDoReserveFreshU8Spec heap block selfPtr oldPtr pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem specDoReserveFreshU8Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64) (pa sa sn : Nat) :
    (specDoReserveFreshU8Spec heap block selfPtr oldPtr pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

@[simp] theorem specDoReserveGrowU8Spec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (specDoReserveGrowU8Spec heap block selfPtr oldPtr oldCap bs pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem specDoReserveGrowU8Spec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa sn : Nat) :
    (specDoReserveGrowU8Spec heap block selfPtr oldPtr oldCap bs pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Arithmetic & Spatial Framing Lemmas -/

private theorem max_malloc_req_lt_pow63 : MAX_MALLOC_REQ < 2 ^ 63 := by
  dsimp [MAX_MALLOC_REQ]; decide

private theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]
  simp [Nat.testBit_lt_two_pow hn]

private theorem getLsbD_63_false_of_toNat_lt {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    x.getLsbD 63 = false := by
  have heq : x = BitVec.ofNat 64 x.toNat := by simp
  rw [heq]
  exact getLsbD_63_false_of_lt hx

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post := by
  refine Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) ?_ (Reaches.pure_left False.elim)
  rw [Carbon.sepConj_emp]; exact hf

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ; exact happ.symm

@[local simp]
private theorem readSlice_zero_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp]
private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

private theorem sp64_sret_props {sp : BitVec 64} (hsp_al : sp.toNat % 16 = 0)
    (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64) ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hle : (64#64 : BitVec 64) ≤ sp := by rw [BitVec.le_def]; exact h64
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := BitVec.toNat_sub_of_le hle
  have hadd : ((sp - 64#64) + 8#64).toNat = sp.toNat - 64 + 8 := by
    rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun heq => ?_, by omega, by omega⟩
  have hz := congrArg BitVec.toNat heq; rw [hadd] at hz; change sp.toNat - 64 + 8 = 0 at hz; omega

private theorem bv_max_lt_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if decide (BitVec.ofNat 64 y < BitVec.ofNat 64 x) = true then BitVec.ofNat 64 x
     else BitVec.ofNat 64 y) = BitVec.ofNat 64 (Nat.max x y) := by
  by_cases h : y < x
  · have hbv : BitVec.ofNat 64 y < BitVec.ofNat 64 x := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; exact h
    have hm : Nat.max x y = x := by simp only [Nat.max_def]; split <;> omega
    simp [hbv, hm]
  · have hbv : ¬(BitVec.ofNat 64 y < BitVec.ofNat 64 x) := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]; exact h
    have hm : Nat.max x y = y := by simp only [Nat.max_def]; split <;> omega
    simp [hbv, hm]

private theorem grow_cap_eval_3arg {oldCap : Nat} {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        (BitVec.ofNat 64 oldCap) <<< 1
      else ((BitVec.ofNat 64 oldCap) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let minCap := BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
    (if decide (8#64 < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have hmax_lt : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq : x1.toNat + x2.toNat ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_req oldCap (x1.toNat + x2.toNat)
  have hdbl : 2 * oldCap ≤ rawVecGrowCap oldCap (x1.toNat + x2.toNat) :=
    rawVecGrowCap_ge_double oldCap (x1.toNat + x2.toNat)
  have hsum_lt : x1.toNat + x2.toNat < 2 ^ 64 := by omega
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by omega
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat,
      Nat.mod_eq_of_lt hsum_lt]
  have hshl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), Nat.shiftLeft_eq]
    have : oldCap * 2 ^ 1 = 2 * oldCap := by omega
    rw [this, Nat.mod_eq_of_lt hdbl_lt]
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hmin : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  dsimp only []
  rw [hubfm]
  simp only [↓reduceIte]
  rw [hsum_eq, hshl_eq, hmin, bv_max_lt_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by
    simp only [Nat.max_def]; split <;> omega
  rw [bv_max_lt_if hm1_lt (by decide : 8 < 2 ^ 64)]
  congr 1

private theorem grow_cap_eval_3arg_zero {x1 x2 : BitVec 64}
    (hmax : rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let sum := x2 + x1
    let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        (0#64 : BitVec 64)
      else ((0#64 : BitVec 64) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    let m1 := if decide (dbl < sum) = true then sum else dbl
    let minCap := BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
    (if decide (8#64 < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCap 0 (x1.toNat + x2.toNat)) :=
  grow_cap_eval_3arg (oldCap := 0) hmax

/-! ## 3. `Cli` `finish_grow` Proofs (`Ratchet` & `Handshake`) -/

local macro "prove_cli_fg_fresh" pa:ident sa:ident rb_ret_id:ident
    hno_ven:ident hshim:ident halloc:ident atom:ident : tactic => `(tactic| (
  have _hven_shim := $hno_ven ($atom).id 0x54
  have _hven_alloc := $hno_ven ($atom).id 0x60
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8FreshSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso; simp only [beq_iff_eq] at hbr_new0
        have hz : rb.x3.toNat = 0 := by rw [hbr_new0]; rfl
        omega
      · sym_call $hshim
        sym_steps
        have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
        have _hpure_alloc :
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ MAX_MALLOC_REQ ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
              mallocPhysCost rb.x3.toNat ≤ $pa ∧ mallocSlotsCost rb.x3.toNat ≤ $sa := by
          rw [halign1]; exact ⟨hnew1, hnewMax, by omega, hnew1, hphys, hslots⟩
        sym_call $halloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [($rb_ret_id).x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
    · exfalso; simp [hx1] at hbr_old0))

local macro "prove_cli_fg_realloc" bs:ident pa:ident sa:ident rb_ret_id:ident
    hno_ven:ident hrealloc:ident atom:ident : tactic => `(tactic| (
  have _hven_realloc := $hno_ven ($atom).id 0x28
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [finishGrowU8ReallocSpec]
  refine reaches_pure_4th
    fun ⟨hx0, hout_nz, hout_al, hout_bnd, hx1_ne, hx2, hold_nz, hbsOld, holdNew,
      hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hlt63 : rb.x3.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hnewMax max_malloc_req_lt_pow63
  have hx3_ofNat : BitVec.ofNat 64 rb.x3.toNat = rb.x3 := by simp
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [getLsbD_63_false_of_toNat_lt hlt63] at hbr_bit63; exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
    · sym_steps
      have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
      have _hpure_realloc :
          rb.x2 ≠ 0#64 ∧ (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ rb.x3.toNat ∧
            ($bs).length ≤ rb.x1.toNat ∧ rb.x1.toNat ≤ rb.x3.toNat ∧
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ MAX_MALLOC_REQ ∧
            reallocPhysCost rb.x3.toNat ≤ $pa ∧ reallocSlotsCost rb.x3.toNat ≤ $sa := by
        rw [halign1]
        exact ⟨hold_nz, by omega, hnew1, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      have hcall_realloc := $hrealloc rb.x1.toNat
      sym_call hcall_realloc
      sym_branch hbr_nz
      · sym_steps; sym_stack_free; rw [hx3_ofNat]; sym_ret; sym_pack_post [($rb_ret_id).x0]
      · simp only [bne_eq_false_iff_eq] at hbr_nz
        simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false (by sep_cancel)))

theorem ratchet_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) := by
  prove_cli_fg_fresh pa sa rb_ret hno_ven hshim halloc ratchetFinishGrowAtom

theorem ratchet_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) := by
  prove_cli_fg_realloc bs pa sa rb_ret hno_ven hrealloc ratchetFinishGrowAtom

theorem handshake_fg_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec m.Heap m.Block pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn) := by
  prove_cli_fg_fresh pa sa rb_ret hno_ven hshim halloc handshakeFinishGrowAtom

theorem handshake_fg_realloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (pa sa rsn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeFinishGrowAtom pl)
    (hrealloc : ∀ oldReq, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn) := by
  prove_cli_fg_realloc bs pa sa rb_ret hno_ven hrealloc handshakeFinishGrowAtom

/-! ## 4. Specialized `do_reserve_and_handle` Proofs (`Runtime`, `Ratchet`, `Handshake`) -/

private theorem out_slots_shift (sp : BitVec 64) :
    ((sp - 64#64) + 8#64) + 8#64 = (sp - 64#64) + 16#64 ∧
    ((sp - 64#64) + 8#64) + 16#64 = (sp - 64#64) + 24#64 :=
  ⟨by rw [BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl⟩

local macro "prove_spec_dr_fresh" oldPtr:ident pa:ident sa:ident
    hsp_bnd_id:ident hno_ven:ident hfg:ident drAtom:ident : tactic => `(tactic| (
  have _hven_fg := $hno_ven ($drAtom).id 0x40
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [specDoReserveFreshU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : rb.x1.toNat + rb.x2.toNat ≤ newCap := rawVecGrowCap_ge_req 0 (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight 0 (rb.x1.toNat + rb.x2.toNat)
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 $oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    have hgrow_eq := grow_cap_eval_3arg_zero (x1 := rb.x1) (x2 := rb.x2) hcapMax
    dsimp only [] at hgrow_eq
    rw [hgrow_eq]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := sp64_sret_props hsp $hsp_bnd_id
    dsimp only [newCap] at hcap_toNat hcap_ge8
    have _h1 : 1 ≤ (BitVec.ofNat 64 (rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat))).toNat := by omega
    have _hm : (BitVec.ofNat 64 (rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat))).toNat ≤ MAX_MALLOC_REQ := by
      rw [hcap_toNat]; exact hcapMax
    have _hp : mallocPhysCost (BitVec.ofNat 64 (rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat))).toNat ≤ $pa := by
      rw [hcap_toNat]; exact hphys
    have _hs : mallocSlotsCost (BitVec.ofNat 64 (rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat))).toNat ≤ $sa := by
      rw [hcap_toNat]; exact hslots
    have hcall_fg := $hfg ((rb.sp - 64#64) + 8#64)
    sym_call hcall_fg
    sym_open_inv as ⟨newPtr⟩
    simp only [hcap_toNat] at *
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    sym_pack_post [newPtr]))

local macro "prove_spec_dr_grow" m:ident oldPtr:ident oldCap:ident bs:ident pa:ident sa:ident
    hsp_bnd_id:ident hno_ven:ident hfg:ident drAtom:ident : tactic => `(tactic| (
  have _hven_fg := $hno_ven ($drAtom).id 0x40
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [specDoReserveGrowU8Spec]
  refine reaches_pure_4th
    fun ⟨hx0, hself16, hold1, hold_ne, hbsOld, hcapMax, hphys, hslots⟩ => ?_
  subst hx0
  let newCap := rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat)
  have hmax64 : MAX_MALLOC_REQ < 2 ^ 64 := by dsimp [MAX_MALLOC_REQ]; decide
  have hreq_le : rb.x1.toNat + rb.x2.toNat ≤ newCap := rawVecGrowCap_ge_req $oldCap (rb.x1.toNat + rb.x2.toNat)
  have hdbl_le : 2 * $oldCap ≤ newCap := rawVecGrowCap_ge_double $oldCap (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := by omega
  have hold_lt64 : $oldCap < 2 ^ 64 := by omega
  have hcap_lt64 : newCap < 2 ^ 64 := by omega
  have hcap_ge8 : 8 ≤ newCap := rawVecGrowCap_ge_eight $oldCap (rb.x1.toNat + rb.x2.toNat)
  have hold_toNat : (BitVec.ofNat 64 $oldCap).toNat = $oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hcap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt64]
  have hold_bv_ne : BitVec.ofNat 64 $oldCap ≠ 0#64 := by
    intro heq; have ht := congrArg BitVec.toNat heq; rw [hold_toNat] at ht
    change $oldCap = 0 at ht; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 $oldCap) $oldPtr)]
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    have hgrow_eq := grow_cap_eval_3arg (oldCap := $oldCap) (x1 := rb.x1) (x2 := rb.x2) hcapMax
    dsimp only [] at hgrow_eq
    rw [hgrow_eq]
    obtain ⟨hout_nz, hout_al, hout_bnd⟩ := sp64_sret_props hsp $hsp_bnd_id
    dsimp only [newCap] at hcap_toNat hcap_ge8 hdbl_le
    have _hbs : ($bs).length ≤ (BitVec.ofNat 64 $oldCap).toNat := by rw [hold_toNat]; exact hbsOld
    have _hle : (BitVec.ofNat 64 $oldCap).toNat ≤
        (BitVec.ofNat 64 (rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by omega
    have _h1 : 1 ≤ (BitVec.ofNat 64 (rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat))).toNat := by omega
    have _hm : (BitVec.ofNat 64 (rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ≤ MAX_MALLOC_REQ := by
      rw [hcap_toNat]; exact hcapMax
    have _hp : reallocPhysCost (BitVec.ofNat 64 (rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ≤ $pa := by
      rw [hcap_toNat]; exact hphys
    have _hs : reallocSlotsCost (BitVec.ofNat 64 (rawVecGrowCap $oldCap (rb.x1.toNat + rb.x2.toNat))).toNat ≤ $sa := by
      rw [hcap_toNat]; exact hslots
    have hblk_eq : ($m).Block $oldPtr $oldCap = ($m).Block $oldPtr (BitVec.ofNat 64 $oldCap).toNat := by
      rw [hold_toNat]
    have huninit_eq : ptsToUninit ($oldPtr + BitVec.ofNat 64 ($bs).length) ($oldCap - ($bs).length) =
        ptsToUninit ($oldPtr + BitVec.ofNat 64 ($bs).length) ((BitVec.ofNat 64 $oldCap).toNat - ($bs).length) := by
      rw [hold_toNat]
    sep_rw [Entails.of_eq hblk_eq]
    sep_rw [Entails.of_eq huninit_eq]
    have hcall_fg := $hfg ((rb.sp - 64#64) + 8#64)
    sym_call hcall_fg
    sym_open_inv as ⟨newPtr⟩
    simp only [hold_toNat, hcap_toNat] at *
    sym_steps
    sym_stack_free
    rw [← ptsToU64_pair_eq]
    sym_ret
    sym_pack_post [newPtr]))

theorem runtime_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) := by
  prove_spec_dr_fresh oldPtr pa sa hsp_bound hno_ven hfg runtimeDoReserveAtom

theorem runtime_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded runtimeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr runtimeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr runtimeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) := by
  prove_spec_dr_grow m oldPtr oldCap bs pa sa hsp_bound hno_ven hfg runtimeDoReserveAtom

theorem ratchet_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) := by
  prove_spec_dr_fresh oldPtr pa sa hsp_bound hno_ven hfg ratchetDoReserveAtom

theorem ratchet_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr ratchetFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr ratchetDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) := by
  prove_spec_dr_grow m oldPtr oldCap bs pa sa hsp_bound hno_ven hfg ratchetDoReserveAtom

theorem handshake_dr_fresh_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (pa sa asn : Nat) (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8FreshSpec m.Heap m.Block outPtr pa sa asn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveFreshU8Spec m.Heap m.Block selfPtr oldPtr pa sa asn) := by
  prove_spec_dr_fresh oldPtr pa sa hsp_bound hno_ven hfg handshakeDoReserveAtom

theorem handshake_dr_grow_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (pa sa rsn : Nat)
    (hno_ven : ∀ id off, pl.veneerAt id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded handshakeDoReserveAtom pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr handshakeFinishGrowAtom.id) ctx
      (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs pa sa rsn)) :
    AbiCallOk onExit (pl.atomAddr handshakeDoReserveAtom.id) ctx
      (specDoReserveGrowU8Spec m.Heap m.Block selfPtr oldPtr oldCap bs pa sa rsn) := by
  prove_spec_dr_grow m oldPtr oldCap bs pa sa hsp_bound hno_ven hfg handshakeDoReserveAtom

end LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
