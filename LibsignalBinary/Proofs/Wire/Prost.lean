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
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.WireV5ProstDecodeErrorFromDecomp
import GeneratedLean.VDec.WireV5ProstRawVecFinishGrowDecomp
import GeneratedLean.VDec.WireV5ProstRawVecGrowAmortizedDecomp
import GeneratedLean.VDec.WireV5ProstRawVecGrowOneDecomp
import GeneratedLean.VDec.WireV5ProstDecodeErrorPushDecomp

/-! # `prost` Error & `RawVec` Verification (`LibsignalBinary.Proofs.Wire.Prost`) -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Prost

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs ptsTo ptsToU64 ptsToUninit pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec)
open ProofLib.V4 (CallConv CallConvId CallConvTable SymId V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (Arm64AbiLowerSoundTermNoTpidrWith Arm64AtomCalleeDesc Arm64AtomHints Arm64EnvCtx Arm64Loc
  AtomLiveVeneersLoaded FrameChunksAbLayout aapcs64CallConv arm64CallConvTableOf arm64V4Arch
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers atomLiveVeneersLoaded_of_relocs fnUsesTlsBase)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidFn MidProg remapV4Fn wpProgCall wpProgCall_enter wpProgCall_enter_noAllocas)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals abiCallOk_of_wpProgCall_gpr
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64NoTpidrWith_mono_stackNeed
  arm64NoTpidrWith_remapSyms arm64ProgLinked_add arm64ProgLinked_empty pullbackEnvCtx)
open GeneratedLean.VDec.WireV5ProstDecodeErrorFromDecomp (prostDecodeErrorFrom_atom_ok prostDecodeErrorFrom_cc prostDecodeErrorFrom_ccTable prostDecodeErrorFrom_hints prostDecodeErrorFrom_l1 prostDecodeErrorFrom_l2)
open GeneratedLean.VDec.WireV5ProstRawVecFinishGrowDecomp (prostRawVecFinishGrow_atom_ok prostRawVecFinishGrow_cc prostRawVecFinishGrow_ccTable prostRawVecFinishGrow_hints prostRawVecFinishGrow_l1 prostRawVecFinishGrow_l2)
open GeneratedLean.VDec.WireV5ProstRawVecGrowAmortizedDecomp (prostRawVecGrowAmortized_atom_ok prostRawVecGrowAmortized_cc prostRawVecGrowAmortized_ccTable prostRawVecGrowAmortized_hints prostRawVecGrowAmortized_l1 prostRawVecGrowAmortized_l2)
open GeneratedLean.VDec.WireV5ProstRawVecGrowOneDecomp (prostRawVecGrowOne_atom_ok prostRawVecGrowOne_cc prostRawVecGrowOne_ccTable prostRawVecGrowOne_hints prostRawVecGrowOne_l1 prostRawVecGrowOne_l2)
open GeneratedLean.VDec.WireV5ProstDecodeErrorPushDecomp (prostDecodeErrorPush_atom_ok prostDecodeErrorPush_cc prostDecodeErrorPush_ccTable prostDecodeErrorPush_hints prostDecodeErrorPush_l1 prostDecodeErrorPush_l2)
open LibsignalBinary.Generated.Wire (
  rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
  rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom)

/-! ## 1. Public Symbols, Heap Ownership, & Pure Layout -/

@[expose] def prostDecodeErrorFromSym : String := "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"
@[expose] def prostDecodeErrorPushSym : String := "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"
@[expose] def prostRawVecGrowOneSym : String := "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prost"
@[expose] def rustNoAllocShimSym : String := "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
@[expose] def rustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
@[expose] def rustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"

@[expose] def ProstCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom pl

instance instSepPersistentProstCodeCtx (pl : LinkPlacement) : SepPersistent (ProstCodeCtx pl) := by unfold ProstCodeCtx; infer_instance

structure ProstStackEntry where
  msgPtr : BitVec 64
  msgLen : BitVec 64
  fieldPtr : BitVec 64
  fieldLen : BitVec 64
  deriving DecidableEq, Repr

@[expose] def prostStackEntryBytes (e : ProstStackEntry) : List (BitVec 8) :=
  leBytes64 e.msgPtr ++ leBytes64 e.msgLen ++ leBytes64 e.fieldPtr ++ leBytes64 e.fieldLen
theorem prostStackEntryBytes_length (e : ProstStackEntry) : (prostStackEntryBytes e).length = 32 := by simp [prostStackEntryBytes]
@[expose] def prostStackBytes : List ProstStackEntry → List (BitVec 8)
  | [] => [] | e :: es => prostStackEntryBytes e ++ prostStackBytes es
theorem prostStackBytes_length : ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl | e :: es => by simp only [prostStackBytes, List.length_append, prostStackEntryBytes_length, prostStackBytes_length es, List.length_cons]; omega
theorem prostStackBytes_append_singleton (es : List ProstStackEntry) (e : ProstStackEntry) :
    prostStackBytes (es ++ [e]) = prostStackBytes es ++ prostStackEntryBytes e := by
  induction es with | nil => simp [prostStackBytes] | cons _ _ ih => simp [prostStackBytes, ih, List.append_assoc]
@[expose] def prostRawVecGrowOneCap (oldCap : Nat) : Nat := Nat.max 4 (2 * oldCap)

@[expose] def ProstStackBufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (es : List ProstStackEntry) : SepProp :=
  if 0 < cap then
    ⌜es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + 32 * cap ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (prostStackBytes es) ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length) ∗ block ptr (32 * cap)
  else ⌜es = [] ∧ ptr ≠ 0#64⌝

@[expose] def ProstDecodeErrorInnerOwn (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) : SepProp :=
  ∃ₛ stackPtr : BitVec 64,
    ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧ boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗ block boxPtr 72 ∗ ProstStackBufOwn block cap stackPtr es

@[expose] def prostGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if 0 < oldCap then physAvail - reallocPhysCost (32 * newCap) + freePhysRefund (32 * oldCap) else physAvail - mallocPhysCost (32 * newCap)
@[expose] def prostGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if 0 < oldCap then slotsAvail - reallocSlotsCost (32 * newCap) else slotsAvail - mallocSlotsCost (32 * newCap)
@[expose] def ProstGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  if 0 < oldCap then reallocPhysCost (32 * newCap) ≤ physAvail ∧ reallocSlotsCost (32 * newCap) ≤ slotsAvail
  else mallocPhysCost (32 * newCap) ≤ physAvail ∧ mallocSlotsCost (32 * newCap) ≤ slotsAvail
@[expose] def ProstRawVecOwn (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (cap : Nat) (es : List ProstStackEntry) : SepProp :=
  ∃ₛ stackPtr : BitVec 64, ⌜selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full stackPtr ∗ ProstStackBufOwn block cap stackPtr es
@[expose] def prostPushCapAfter (cap len : Nat) : Nat := if len < cap then cap else prostRawVecGrowOneCap cap
@[expose] def prostPushPhysAfter (cap len physAvail : Nat) : Nat :=
  if len < cap then physAvail else prostGrowPhysAfter cap (prostRawVecGrowOneCap cap) physAvail
@[expose] def prostPushSlotsAfter (cap len slotsAvail : Nat) : Nat :=
  if len < cap then slotsAvail else prostGrowSlotsAfter cap (prostRawVecGrowOneCap cap) slotsAvail
@[expose] def ProstPushBudgetOk (cap len physAvail slotsAvail : Nat) : Prop :=
  if len < cap then True else 32 * prostRawVecGrowOneCap cap ≤ MAX_MALLOC_REQ ∧ ProstGrowBudgetOk cap (prostRawVecGrowOneCap cap) physAvail slotsAvail

/-! ## 2. Public AAPCS64 Specifications -/

@[expose] def prostDecodeErrorFromSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + allocStackNeed
  pre := fun rb => ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
    mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗ ptsTo kindPtr dq kindBytes ∗ heap physAvail slotsAvail
  post := fun _ rb' => ptsTo kindPtr dq kindBytes ∗ ProstDecodeErrorInnerOwn block rb'.x0 kindBytes 0 [] ∗
    heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

@[expose] def prostRawVecGrowOneSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (oldCap : Nat) (es : List ProstStackEntry) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb => let newCap := prostRawVecGrowOneCap oldCap
    ⌜rb.x0 = selfPtr ∧ 32 * newCap ≤ MAX_MALLOC_REQ ∧ ProstGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    ProstRawVecOwn block selfPtr oldCap es ∗ heap physAvail slotsAvail
  post := fun _ _ => let newCap := prostRawVecGrowOneCap oldCap
    ProstRawVecOwn block selfPtr newCap es ∗ heap (prostGrowPhysAfter oldCap newCap physAvail) (prostGrowSlotsAfter oldCap newCap slotsAvail)

@[expose] def prostDecodeErrorPushSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat)
    (es : List ProstStackEntry) (entry : ProstStackEntry) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧ rb.x3 = entry.fieldPtr ∧
    rb.x4 = entry.fieldLen ∧ ProstPushBudgetOk cap es.length physAvail slotsAvail⌝ ∗
    ptsToU64 selfPtr dq boxPtr ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToU64 selfPtr dq boxPtr ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes (prostPushCapAfter cap es.length) (es ++ [entry]) ∗
    heap (prostPushPhysAfter cap es.length physAvail) (prostPushSlotsAfter cap es.length slotsAvail)

/-! ## 3. Shared ProofLib V5 Tier-0 `MidProg` Plumbing & Pure Helpers -/

private abbrev fromAtom := rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom
private abbrev fgAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
private abbrev gaAtom := rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
private abbrev growOneAtom := rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom
private abbrev pushAtom := rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom

private def prostConvs : CallConvTable Arm64Loc :=
  arm64CallConvTableOf [(0, aapcs64CallConv 0 0 0 0 false), (1, aapcs64CallConv 1 0 0 0 false),
    (2, aapcs64CallConv 1 1 0 0 false), (3, aapcs64CallConv 2 1 0 0 false),
    (4, aapcs64CallConv 4 1 0 0 false), (5, aapcs64CallConv 5 0 0 0 false)]
private def prostSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr rustNoAllocShimSym | 1 => pl.symAddr rustAllocSym | 2 => pl.symAddr rustReallocSym
  | 3 => pl.atomAddr fromAtom.id | 4 => pl.atomAddr fgAtom.id | 5 => pl.atomAddr gaAtom.id
  | 6 => pl.atomAddr growOneAtom.id | 7 => pl.atomAddr pushAtom.id | 8 => pl.symAddr prostRawVecGrowOneSym | _ => 0#64
private def prostStackOf (a r : Nat) : SymId → Nat
  | 0 => 0 | 1 => a | 2 => r | 3 => 32 + a | 4 => 32 + Nat.max a r
  | 5 => 96 + Nat.max a r | 6 => 112 + Nat.max a r | 7 => 176 + Nat.max a r | 8 => 112 + Nat.max a r | _ => 0

private def map1 (a : Nat) : Nat → Nat | 0 => a | x => x
private def map2 (a b : Nat) : Nat → Nat | 0 => a | 1 => b | x => x
private def map3 (a b c : Nat) : Nat → Nat | 0 => a | 1 => b | 2 => c | x => x
private def map4 (a b c d : Nat) : Nat → Nat | 0 => a | 1 => b | 2 => c | 3 => d | x => x

private def mkMidFn (sm : SymId → SymId) (cm : CallConvId → CallConvId) (l2 : V4Fn) (cc : CallConvId) (h : Arm64AtomHints) : MidFn :=
  { fn := remapV4Fn sm cm l2, cc, abPred := FrameChunksAbLayout h.frameSize h.chunks }
private def mfFrom : MidFn := mkMidFn id (map3 2 0 3) prostDecodeErrorFrom_l2 2 prostDecodeErrorFrom_hints
private def mfFG : MidFn := mkMidFn (map3 2 0 1) (map4 4 4 0 3) prostRawVecFinishGrow_l2 4 prostRawVecFinishGrow_hints
private def mfGA : MidFn := mkMidFn (map1 4) (map2 3 4) prostRawVecGrowAmortized_l2 3 prostRawVecGrowAmortized_hints
private def mfGrowOne : MidFn := mkMidFn (map1 5) (map2 1 3) prostRawVecGrowOne_l2 1 prostRawVecGrowOne_hints
private def mfPush : MidFn := mkMidFn (map1 8) (map2 5 1) prostDecodeErrorPush_l2 5 prostDecodeErrorPush_hints
private def progGrow : MidProg := ((MidProg.empty.add 4 mfFG).add 5 mfGA).add 6 mfGrowOne

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (s : String) : pl.resolveTarget (.sym s false) 0 = pl.symAddr s := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
private theorem resolveTarget_atom_zero (pl : LinkPlacement) (id : AtomSep.ObjLink.AtomId) : pl.resolveTarget (.atom id 0) 0 = pl.atomAddr id := by
  simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]

private theorem addLinkedAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [hPers : SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat} (hPrev : Arm64ProgLinked onExit ctx P ext stackOf .sysv)
    (sym : SymId) (mf : MidFn) (atom : AtomSep.ObjLink.CodeAtom) (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (l1 : V4Fn) (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId) (allowed : List Nat) (maxCalleeStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded atom pl) (hVenNone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none)
    (hChk : ProofLib.Arm64.V4.checkArm64Atom atom ccTable hints l1 = true)
    (hStackLe : ∀ d ∈ hints.callees, stackOf (symMap d.sym) ≤ maxCalleeStack) (hSt : hints.frameSize + maxCalleeStack ≤ stackOf sym)
    (hCalleeMap : ∀ desc ∈ hints.callees, ∀ calleeCc, ccTable.lookup desc.ccId = some calleeCc →
      ext.callConvs.lookup (ccMap desc.ccId) = some calleeCc ∧ desc.flavor = .sysv ∧
      pl.isUndefWeakTarget desc.target = false ∧ pl.resolveTarget desc.target desc.addend = ext.symAddr (symMap desc.sym))
    (hNoJump : ProofLib.Arm64.V4.frameChunksNoLocalAllocas hints.chunks = true ∨ atom.relocs.all (fun r => r.kind != .jump26) = true := by exact Or.inl (by decide))
    (hVenChk : atom.relocs.all (fun r => if r.kind == .call26 || r.kind == .jump26 then
      if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then allowed.contains r.offset else true else true) = true := by decide)
    (hAddr : ext.symAddr sym = pl.atomAddr atom.id := by rfl) (hCc : ext.callConvs.lookup mf.cc = some cc := by rfl)
    (hFn : mf.fn = remapV4Fn symMap ccMap (ProofLib.V4.L2.raiseFn .erased l1 ProofLib.V4.L2.L2Hints.default) := by rfl)
    (hAb : mf.abPred = FrameChunksAbLayout hints.frameSize hints.chunks := by rfl) (hccL1 : ccTable.lookup l1.cc = some cc := by rfl)
    (hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc.preservedLocs := by exact fun _ h => h) (hNoTls : fnUsesTlsBase l1 = false := by rfl)
    (hSimple : hints.dataRefs = [] ∧ hints.indCallees = [] ∧ hints.gotPairs = [] ∧ hints.tlsDescRefs = [] ∧ hints.indCalls = [] ∧
      hints.gotRefs = [] ∧ hints.syms = [] ∧ hints.tailAllocCallees = [] ∧ hints.indCalleesExt = [] ∧ hints.tailAllocIndCallees = [] ∧ hints.jumpTablesExt = [] := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl l1 = true := by decide +kernel) :
    Arm64ProgLinked onExit ctx (P.add sym mf) ext stackOf .sysv := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded atom hints pl := Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp) <|
    atomLiveVeneersLoaded_of_relocs fun r hMem hKind ⟨b, hbMem, hbDead, hLo, hHi⟩ => by
      have hAll := List.all_eq_true.mp hVenChk r hMem
      have hK : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hKind with h | h <;> simp [h]
      have hAny : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
        List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hLo, hHi]⟩
      simp only [hK, hAny, ↓reduceIte, List.contains_eq_mem, decide_eq_true_eq] at hAll; exact hVenNone r.offset hAll
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hSimple
  refine arm64ProgLinked_add hPrev hCc fun envHi _ _ _ hEnv => ?_
  rw [hAddr, hFn, hAb]
  refine arm64NoTpidrWith_mono_stackNeed hSt <| arm64NoTpidrWith_remapSyms symMap ccMap <|
    Arm64AbiLowerSoundTermNoTpidrWith.of_refines (hPers := hPers)
      (ProofLib.V4.L2.raiseFn_meta .erased l1 ProofLib.V4.L2.L2Hints.default).2.2 (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx hPers l1 ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx) (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch))
      (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit atom pl ctx ccTable cc hints l1
        (pullbackEnvCtx envHi symMap ccMap ccTable) maxCalleeStack (fun d => stackOf (symMap d.sym))
        hccL1 hPres hNoTls hCode hVen hChk hStackLe
        (fun desc calleeCc sig spec hd hLk hSig hCall => by
          obtain ⟨hLkExt, hFl, hWeak, hRes⟩ := hCalleeMap desc hd calleeCc hLk
          refine ⟨hWeak, ?_⟩; rw [hRes]; rw [hFl] at hSig; exact hEnv (symMap desc.sym) (ccMap desc.ccId) calleeCc sig spec hLkExt hSig hCall)
        (hDataRefs := fun _ h => by rw [h1] at h; cases h) (hIndStackLe := fun _ h => by rw [h2] at h; cases h)
        (hCallsInd := fun _ _ _ _ _ h => by rw [h2] at h; cases h) (hGotPairs := fun _ h => by rw [h3] at h; cases h)
        (hTlsDescRefs := fun _ h => by rw [h4] at h; cases h) (hTailTop := hNoJump.elim Or.inl (fun h => Or.inr (Or.inl h)))
        (hIndCalls := fun _ _ _ _ h => by rw [h5] at h; cases h) (hGotRefs := fun _ h => by rw [h6] at h; cases h)
        (hSyms := fun _ h => by rw [h7] at h; cases h) (hNoTailAlloc := fun _ h => by rw [h8] at h; cases h)
        (hNoIndExt := fun _ h => by rw [h9] at h; cases h) (hNoTailInd := h10) (hJumpTablesExt := fun _ h => by rw [h11] at h; cases h) (hNoStxr := hNoStxr))

private theorem pure_intro_right {P : SepProp} {φ : Prop} (h : φ) : P ⊢ P ∗ ⌜φ⌝ :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_emp P).symm) (AtomSep.sepConj_mono_right P (AtomSep.pure_intro h))
private theorem pure_mid_elim {P Q R S : SepProp} {φ : Prop} (h : φ → (P ∗ Q ∗ R ⊢ S)) : P ∗ (⌜φ⌝ ∗ Q) ∗ R ⊢ S :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ⌝ ∗ P ∗ Q ∗ R) (AtomSep.pure_sepConj_elim_left h)
private theorem bv64_shl_ofNat {n k : Nat} (hn : n * 2 ^ k < 2 ^ 64) : (BitVec.ofNat 64 n) <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  have hLe : n ≤ n * 2 ^ k := Nat.le_mul_of_pos_right n (Nat.two_pow_pos k)
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn]
private theorem bv64_lshr59_ofNat {n : Nat} (hn : 32 * n ≤ MAX_MALLOC_REQ) : (BitVec.ofNat 64 n) >>> (59 : Nat) = 0#64 := by
  have hM : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftRight_eq_div_pow]; omega
private theorem bv64_add1_ofNat {n : Nat} (hn : n + 1 < 2 ^ 64) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hn]
private theorem prostStackBufOwn_pure {block : BitVec 64 → Nat → SepProp} {cap : Nat} {ptr : BitVec 64} {es : List ProstStackEntry} :
    ProstStackBufOwn block cap ptr es ⊢ ⌜es.length ≤ cap ∧ (cap = 0 → es = []) ∧ 32 * cap ≤ MAX_MALLOC_REQ⌝ ∗ ProstStackBufOwn block cap ptr es := by
  dsimp only [ProstStackBufOwn]; by_cases h : 0 < cap
  · simp only [h, ↓reduceIte]; exact AtomSep.pure_sepConj_elim_left fun ⟨hLe, hMax, hR⟩ =>
      pure_sepConj_intro_left ⟨hLe, fun _ => by omega, hMax⟩ (pure_sepConj_intro_left ⟨hLe, hMax, hR⟩ (Entails.refl _))
  · simp only [h, ↓reduceIte]; have h0 : cap = 0 := by omega
    subst h0; refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) <| AtomSep.pure_sepConj_elim_left fun ⟨hEs, hNe⟩ => by
      subst hEs; exact pure_sepConj_intro_left ⟨Nat.le_refl 0, fun _ => rfl, Nat.zero_le _⟩ (AtomSep.pure_intro ⟨rfl, hNe⟩)
private theorem prostStackBufOwn_intro (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (es : List ProstStackEntry) (hPos : 0 < cap)
    (h : es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + 32 * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + 32 * cap ≤ 2 ^ 64) :
    (ptsTo ptr .full (prostStackBytes es) ∗ ptsToUninit (ptr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length) ∗ block ptr (32 * cap)) ⊢
      ProstStackBufOwn block cap ptr es := by
  dsimp only [ProstStackBufOwn]; simp only [hPos, ↓reduceIte]; exact pure_sepConj_intro_left h (Entails.refl _)

/-! ## 4. External V4 Specs (`shim`, `alloc`, `realloc`, `grow_one`) -/

private def extFrom (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (prostSymAddr pl) prostConvs).withCall 0 0 (mkV4GprSpec 0 0 0 (fun _ => AtomSep.emp) (fun _ _ => AtomSep.emp))).withCall 1 3 <|
    mkV4GprSpec 3 2 1
      (fun | [sz, al] => ⌜1 ≤ sz.toNat ∧ sz.toNat ≤ MAX_MALLOC_REQ ∧ al.toNat ≤ 16 ∧ al.toNat ≤ sz.toNat ∧ mallocPhysCost sz.toNat ≤ pa ∧ mallocSlotsCost sz.toNat ≤ sa⌝ ∗ heap pa sa | _ => ⌜False⌝)
      (fun | [sz, _], [ptr] => ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit ptr sz.toNat ∗ block ptr sz.toNat ∗ heap (pa - mallocPhysCost sz.toNat) (sa - mallocSlotsCost sz.toNat) | _, _ => ⌜False⌝)
private def extGrow (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldCap : Nat) (es : List ProstStackEntry) (pa sa : Nat) : Arm64EnvCtx :=
  let bs := prostStackBytes es; let oldReq := 32 * oldCap
  (extFrom pl heap block pa sa).withCall 2 4 <| mkV4GprSpec 4 4 1
    (fun | [p, _, al, nsz] => ⌜p ≠ 0#64 ∧ al.toNat ≤ 16 ∧ al.toNat ≤ nsz.toNat ∧ bs.length ≤ oldReq ∧ oldReq ≤ nsz.toNat ∧ 1 ≤ nsz.toNat ∧ nsz.toNat ≤ MAX_MALLOC_REQ ∧ reallocPhysCost nsz.toNat ≤ pa ∧ reallocSlotsCost nsz.toNat ≤ sa⌝ ∗ ptsTo p .full bs ∗ ptsToUninit (p + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ block p oldReq ∗ heap pa sa | _ => ⌜False⌝)
    (fun | [_, _, _, nsz], [np] => ⌜np ≠ 0#64 ∧ np.toNat % 16 = 0 ∧ np.toNat + nsz.toNat ≤ USER_VA_LIMIT ∧ np.toNat + nsz.toNat ≤ 2 ^ 64⌝ ∗ ptsTo np .full bs ∗ ptsToUninit (np + BitVec.ofNat 64 bs.length) (nsz.toNat - bs.length) ∗ block np nsz.toNat ∗ heap (pa - reallocPhysCost nsz.toNat + freePhysRefund oldReq) (sa - reallocSlotsCost nsz.toNat) | _, _ => ⌜False⌝)
private def extPush (pl : LinkPlacement) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64) (cap : Nat) (es : List ProstStackEntry) (pa sa : Nat) : Arm64EnvCtx :=
  let newCap := prostRawVecGrowOneCap cap
  (Arm64EnvCtx.empty (prostSymAddr pl) prostConvs).withCall 8 1 (mkV4GprSpec 1 1 0
    (fun | [p] => ⌜p = boxPtr ∧ 32 * newCap ≤ MAX_MALLOC_REQ ∧ ProstGrowBudgetOk cap newCap pa sa⌝ ∗ ProstRawVecOwn block boxPtr cap es ∗ heap pa sa | _ => ⌜False⌝)
    (fun _ _ => ProstRawVecOwn block boxPtr newCap es ∗ heap (prostGrowPhysAfter cap newCap pa) (prostGrowSlotsAfter cap newCap sa)))

private theorem extFrom_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (pa sa a r : Nat)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block pa sa a)) :
    Arm64ExtSound onExit ctx (extFrom pl heap block pa sa) (prostStackOf a r) .sysv :=
  arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 1)
    (arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0)
      (arm64ExtSound_empty (prostSymAddr pl) prostConvs (prostStackOf a r)) rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hshim)
    rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) halloc

private theorem extGrow_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (oldCap : Nat) (es : List ProstStackEntry) (pa sa a r : Nat)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block pa sa a))
    (hrealloc : ∀ p : BitVec 64, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx (rdlReallocGrowSpec heap block p (prostStackBytes es) (32 * oldCap) pa sa r)) :
    Arm64ExtSound onExit ctx (extGrow pl heap block oldCap es pa sa) (prostStackOf a r) .sysv := by
  have hReallocAny : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      { stackNeed := r, pre := fun rb => (rdlReallocGrowSpec heap block rb.x0 (prostStackBytes es) (32 * oldCap) pa sa r).pre rb
        post := fun rb rb' => (rdlReallocGrowSpec heap block rb.x0 (prostStackBytes es) (32 * oldCap) pa sa r).post rb rb' } .sysv := by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; exact (AbiCallOk.def_iff.mp (hrealloc rb.x0)) rb cap hsp hcap
  exact arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 4) (nRets := 1) (extFrom_sound heap block pa sa a r hshim halloc) rfl (Nat.le_refl _)
    (fun rb => by dsimp only [aapcs64GprVals, rdlReallocGrowSpec]; exact AtomSep.pure_sepConj_elim_left fun h => pure_sepConj_intro_left ⟨rfl, h⟩ (Entails.refl _))
    (fun _ _ => Entails.refl _) hReallocAny

/-! ## 5. `prost::error::DecodeError::from(DecodeErrorKind)` -/

theorem prost_decode_error_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr prostDecodeErrorFromSym = pl.atomAddr rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom pl)
    (hven_shim : pl.veneerAt rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id 0x10 = none)
    (hven_alloc : pl.veneerAt rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id 0x1c = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
      (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.empty.add 3 mfFrom) (extFrom pl heap block physAvail slotsAvail) (prostStackOf allocStackNeed 0) .sysv :=
    addLinkedAtom (arm64ProgLinked_empty (extFrom_sound heap block physAvail slotsAvail allocStackNeed 0 hshim halloc))
      3 mfFrom fromAtom prostDecodeErrorFrom_ccTable prostDecodeErrorFrom_cc prostDecodeErrorFrom_hints prostDecodeErrorFrom_l1
      id (map3 2 0 3) [0x10, 0x1c] allocStackNeed hcode (fun _ h => by simp at h; rcases h with rfl | rfl <;> assumption) prostDecodeErrorFrom_atom_ok
      (fun d hd => by simp only [prostDecodeErrorFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> simp [prostStackOf]) (Nat.le_refl _)
      (fun d hd _ hLk => by simp only [prostDecodeErrorFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl <;> (cases Option.some.inj hLk; exact ⟨rfl, rfl, rfl, resolveTarget_sym_zero _ _⟩))
  refine abiCallOk_of_wpProgCall_gpr (P := MidProg.empty.add 3 mfFrom) (sym := 3) (ccId := 2) (tp := 0#64) (nArgs := 1) (nRets := 1) hLinked rfl (Nat.le_refl _)
    (fun | [kp] => (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes physAvail slotsAvail allocStackNeed).pre { ({} : MachineRegs) with x0 := kp } | _ => ⌜False⌝)
    (fun | _, [boxPtr] => (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes physAvail slotsAvail allocStackNeed).post {} { ({} : MachineRegs) with x0 := boxPtr } | _, _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨kp, _ | _⟩ <;> try (simp at hLen; done)
  dsimp only [prostDecodeErrorFromSpec]
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) <| AtomSep.pure_sepConj_elim_left fun ⟨hkp, _, hkLen, hpa, hsa⟩ => ?_
  rw [hkp]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := MidProg.empty.add 3 mfFrom) (sym := 3) (mf := mfFrom) rfl rfl rfl fun ab _ => ?_
  prog_enter; prog_steps; prog_ext_call! => _; prog_steps; prog_ext_call! => boxPtr
  rw [show (72#64).toNat = 72 from rfl, AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, h64⟩ => ?_
  prog_steps; prog_branch
  rw [show ptsToUninit boxPtr 72 = (ptsToUninit boxPtr 16 ∗ ptsToUninit (boxPtr + 16#64) 8 ∗ ptsToUninit (boxPtr + 24#64) 16 ∗
      ptsToUninit (boxPtr + 40#64) 16 ∗ ptsToUninit (boxPtr + 56#64) 16) by
    rw [AtomSep.ptsToUninit_split boxPtr 16 56 (by decide), AtomSep.ptsToUninit_split_at boxPtr 16 8 48 (by decide),
      AtomSep.ptsToUninit_split_at boxPtr 24 16 32 (by decide), AtomSep.ptsToUninit_split_at boxPtr 40 16 16 (by decide)]]
  prog_steps
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProstDecodeErrorInnerOwn, ProstStackBufOwn,
    Val.encodeLE, Val.decodeLE, Val.as64, Val.as128, ProofLib.V4.MemW.bytes]
  have hChunk : ∀ off, off ≤ 32 → leBytes128 (word128OfBytesLE ((kindBytes.drop off).take 16) 0) = (kindBytes.drop off).take 16 := fun off ho => by
    have hl : ((kindBytes.drop off).take 16).length = 16 := by simp [hkLen]; omega
    rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero]; exact List.take_of_length_le (by omega)
  have hJoinBox : (ptsTo (boxPtr + 24#64) .full ((kindBytes.drop 0).take 16) ∗ ptsTo (boxPtr + 40#64) .full ((kindBytes.drop 16).take 16) ∗
      ptsTo (boxPtr + 56#64) .full ((kindBytes.drop 32).take 16)) = ptsTo (boxPtr + 24#64) .full kindBytes := by
    have hSp := AtomSep.ptsTo_split3 (addr := boxPtr + 24#64) (dq := .full)
      (b1 := (kindBytes.drop 0).take 16) (b2 := (kindBytes.drop 16).take 16) (b3 := (kindBytes.drop 32).take 16) (by simp [hkLen])
    have hk0 : kindBytes = (kindBytes.drop 0).take 16 ++ (kindBytes.drop 16).take 16 ++ (kindBytes.drop 32).take 16 := by
      have h2 := (List.take_append_drop 16 (kindBytes.drop 16)).symm; rw [List.drop_drop] at h2
      have h3 : (kindBytes.drop 32).take 16 = kindBytes.drop 32 := List.take_of_length_le (by simp [hkLen])
      rw [List.drop_zero, h3, List.append_assoc, ← h2, List.take_append_drop]
    simp only [List.length_take, List.length_drop, hkLen] at hSp; conv => rhs; rw [hk0]
    simpa [BitVec.add_assoc, List.append_assoc] using hSp.symm
  have hSplitHdr : ptsTo boxPtr .full (leBytes128 147573952589676412928#128) = (ptsToU64 boxPtr .full 0#64 ∗ ptsToU64 (boxPtr + 8#64) .full 8#64) := by
    rw [show (147573952589676412928#128 : BitVec 128) = (8#64 ++ 0#64) by decide, ProofLib.Core.V5.leBytes128_append64]
    simpa [AtomSep.ptsToU64] using AtomSep.ptsTo_append (addr := boxPtr) (dq := .full) (bs1 := leBytes64 0#64) (bs2 := leBytes64 8#64) (by decide)
  rw [hChunk 0 (by omega), hChunk 16 (by omega), hChunk 32 (by omega), hSplitHdr]
  simp only [Nat.not_lt_zero, ↓reduceIte, List.length_nil]
  sep_rw [hJoinBox]
  refine Entails.trans (pure_intro_right (⟨hNe, hAl, hVa, h64, hkLen⟩ :
      boxPtr ≠ 0#64 ∧ boxPtr.toNat % 16 = 0 ∧ boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧ boxPtr.toNat + 72 ≤ 2 ^ 64 ∧ kindBytes.length = 48)) <|
    Entails.trans (pure_intro_right (⟨trivial, by decide⟩ : True ∧ (8#64 : BitVec 64) ≠ 0#64)) <|
    Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (AtomSep.sepExists_intro _ 8#64)))
  dsimp only [AtomSep.ptsToU64]; sep_perm

/-! ## 6. `RawVec` Growth Cluster (`finish_grow`, `grow_amortized`, `grow_one` in One `MidProg`) -/

section GrowCluster
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (heap : Nat → Nat → SepProp)
  (block : BitVec 64 → Nat → SepProp) (oldCap : Nat) (es : List ProstStackEntry) (physAvail slotsAvail : Nat)

private theorem prost_fg_wp (outPtr oldPtr : BitVec 64) (newCap : Nat)
    (hNew1 : 1 ≤ newCap) (hOldLe : oldCap ≤ newCap) (hMax : 32 * newCap ≤ MAX_MALLOC_REQ)
    (hBud : ProstGrowBudgetOk oldCap newCap physAvail slotsAvail) :
    (ptsToUninit outPtr 24 ∗ ProstStackBufOwn block oldCap oldPtr es ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased progGrow (extGrow pl heap block oldCap es physAvail slotsAvail)
        { tlsBase := 0#64 } (fun o _ => onExit o) 4 4
        [.int .w64 outPtr, .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr, .int .w64 (BitVec.ofNat 64 newCap)]
        (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun
          | [newPtr] => ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
              ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (32 * newCap)) ∗ ProstStackBufOwn block newCap newPtr es ∗
              heap (prostGrowPhysAfter oldCap newCap physAvail) (prostGrowSlotsAfter oldCap newCap slotsAvail)
          | _ => ⌜False⌝) := by
  have hM : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hNewBytesLt : (BitVec.ofNat 64 (32 * newCap)).toNat = 32 * newCap := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * newCap < 2 ^ 64)]
  have hSplitOut : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [AtomSep.ptsToUninit_split outPtr 8 16 (by decide), AtomSep.ptsToUninit_split_at outPtr 8 8 8 (by decide)]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progGrow) (sym := 4) (mf := mfFG) rfl rfl rfl fun _ _ => ?_
  prog_enter; prog_steps; rw [bv64_lshr59_ofNat hMax]; prog_branch; prog_steps
  rw [bv64_shl_ofNat (k := 5) (by omega), show newCap * 2 ^ 5 = 32 * newCap by omega]; prog_branch; prog_steps; prog_branch
  · rename_i hOldZeroBv
    have hOldZero : oldCap = 0 := by
      have hT := congrArg BitVec.toNat (beq_iff_eq.mp hOldZeroBv)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64)] at hT; exact hT
    subst hOldZero; dsimp only [ProstGrowBudgetOk, prostGrowPhysAfter, prostGrowSlotsAfter] at hBud ⊢
    conv => lhs; dsimp only [ProstStackBufOwn]
    simp only [Nat.not_lt_zero, ↓reduceIte] at hBud ⊢
    refine Entails.trans (by sep_perm : _ ⊢ (⌜es = [] ∧ oldPtr ≠ 0#64⌝ ∗ ptsToUninit outPtr 24 ∗ heap physAvail slotsAvail)) <|
      AtomSep.pure_sepConj_elim_left fun ⟨hEs, _⟩ => ?_
    subst hEs; prog_steps; prog_branch; prog_steps; prog_ext_call! => _; prog_steps; prog_ext_call! => newPtr
    · rw [hNewBytesLt, show (8#64).toNat = 8 from rfl]
      exact ⟨by omega, hMax, by omega, by omega, hBud.1, hBud.2⟩
    · rw [hNewBytesLt, AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, h64⟩ => ?_
      prog_steps; prog_branch; rw [hSplitOut]; prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64, AtomSep.ptsToU64]
      refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm) <|
        Entails.trans (AtomSep.sepConj_mono_right _ (by rw [prostStackBytes, AtomSep.ptsTo_nil]; exact Entails.refl _ : AtomSep.emp ⊢ ptsTo newPtr .full (prostStackBytes []))) ?_
      rw [show ptsToUninit newPtr (32 * newCap) = ptsToUninit (newPtr + BitVec.ofNat 64 (32 * ([] : List ProstStackEntry).length)) (32 * newCap - 32 * ([] : List ProstStackEntry).length) by simp]
      sep_apply prostStackBufOwn_intro block newCap newPtr [] (by omega) ⟨by omega, hMax, hNe, hAl, hVa, h64⟩; sep_perm
  · rename_i hOldNeZeroBv
    have hOldPos : 0 < oldCap := by cases oldCap with | zero => simp at hOldNeZeroBv | succ _ => exact Nat.succ_pos _
    dsimp only [ProstGrowBudgetOk, prostGrowPhysAfter, prostGrowSlotsAfter] at hBud ⊢
    conv => lhs; dsimp only [ProstStackBufOwn]
    simp only [hOldPos, ↓reduceIte] at hBud ⊢
    refine pure_mid_elim fun ⟨hEsLe, _, hOldNe, _, _, _⟩ => ?_
    prog_steps; rw [bv64_shl_ofNat (k := 5) (by omega), show oldCap * 2 ^ 5 = 32 * oldCap by omega]
    conv => lhs; rw [← prostStackBytes_length es]
    prog_ext_call! => newPtr
    · rw [hNewBytesLt, show (8#64).toNat = 8 from rfl, prostStackBytes_length]
      exact ⟨hOldNe, by omega, by omega, by omega, by omega, by omega, hMax, hBud.1, hBud.2⟩
    · rw [hNewBytesLt, AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, h64⟩ => ?_
      prog_steps; prog_branch; rw [hSplitOut]; prog_steps
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, Val.as64, AtomSep.ptsToU64]
      simp only [prostStackBytes_length]
      sep_apply prostStackBufOwn_intro block newCap newPtr es (by omega) ⟨by omega, hMax, hNe, hAl, hVa, h64⟩; sep_perm

private theorem prost_ga_wp (selfPtr stackPtr : BitVec 64)
    (hSelfBnd : selfPtr.toNat + 16 ≤ 2 ^ 64) (hMax : 32 * prostRawVecGrowOneCap oldCap ≤ MAX_MALLOC_REQ)
    (hBud : ProstGrowBudgetOk oldCap (prostRawVecGrowOneCap oldCap) physAvail slotsAvail) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full stackPtr ∗
      ProstStackBufOwn block oldCap stackPtr es ∗ heap physAvail slotsAvail) ⊢
      wpProgCall arm64V4Arch .erased progGrow (extGrow pl heap block oldCap es physAvail slotsAvail)
        { tlsBase := 0#64 } (fun o _ => onExit o) 5 3 [.int .w64 selfPtr, .int .w64 (BitVec.ofNat 64 oldCap)]
        (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun
          | [r0] => ⌜r0 = 0xffffffffffffffff#64⌝ ∗ ProstRawVecOwn block selfPtr (prostRawVecGrowOneCap oldCap) es ∗
              heap (prostGrowPhysAfter oldCap (prostRawVecGrowOneCap oldCap) physAvail)
                (prostGrowSlotsAfter oldCap (prostRawVecGrowOneCap oldCap) slotsAvail)
          | _ => ⌜False⌝) := by
  let newCap := prostRawVecGrowOneCap oldCap
  have hM : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have h4Le : 4 ≤ newCap := Nat.le_max_left _ _; have hDblLe : 2 * oldCap ≤ newCap := Nat.le_max_right _ _
  refine wpProgCall_enter (A := arm64V4Arch) (P := progGrow) (sym := 5) (mf := mfGA) rfl rfl fun ab _ => ?_
  prog_enter; prog_alloca_split (ab 0) into [8, 24]; prog_steps
  rw [bv64_shl_ofNat (k := 1) (by omega), show oldCap * 2 ^ 1 = 2 * oldCap by omega, bv64_add1_ofNat (by omega)]
  have hLe : (BitVec.ofNat 64 (oldCap + 1)).ule (BitVec.ofNat 64 (2 * oldCap)) = decide (oldCap + 1 ≤ 2 * oldCap) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : oldCap + 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * oldCap < 2 ^ 64)]
  simp only [hLe]
  rw [show (if (4#64 : BitVec 64).ult (if decide (oldCap + 1 ≤ 2 * oldCap) = true then BitVec.ofNat 64 (2 * oldCap) else BitVec.ofNat 64 (oldCap + 1)) = true
      then (if decide (oldCap + 1 ≤ 2 * oldCap) = true then BitVec.ofNat 64 (2 * oldCap) else BitVec.ofNat 64 (oldCap + 1)) else 4#64) = BitVec.ofNat 64 newCap by
    by_cases h0 : oldCap = 0
    · subst h0; decide
    · have h1 : oldCap + 1 ≤ 2 * oldCap := by omega
      simp only [h1, decide_true, ↓reduceIte, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * oldCap < 2 ^ 64), newCap, prostRawVecGrowOneCap]
      by_cases h2 : 4 < 2 * oldCap <;> simp [h2, Nat.max_eq_right, Nat.max_eq_left, Nat.le_of_lt, Nat.le_of_not_lt]]
  have hFgCall := prost_fg_wp (onExit := onExit) (pl := pl) heap block oldCap es physAvail slotsAvail
    (ab 0 + 8#64) stackPtr newCap (by omega) (by omega) hMax hBud
  prog_call! hFgCall => newPtr
  rw [show ab 0 + 8#64 + 8#64 = ab 0 + 16#64 by bv_omega, show ab 0 + 8#64 + 16#64 = ab 0 + 24#64 by bv_omega]
  conv => lhs; arg 1; arg 1; dsimp only [AtomSep.ptsToU64]
  prog_steps; prog_branch; prog_steps; prog_reclaim
  refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (AtomSep.sepExists_intro _ newPtr)))
  refine pure_sepConj_intro_left rfl <| Entails.trans (pure_intro_right hSelfBnd) ?_
  dsimp only [AtomSep.ptsToU64, Val.encodeLE, Val.as64]; sep_perm

end GrowCluster

theorem prost_raw_vec_grow_one_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (oldCap : Nat)
    (es : List ProstStackEntry) (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr prostRawVecGrowOneSym = pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom pl)
    (hcode_ga : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl)
    (hven_ga : pl.veneerAt rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id 0x0c = none)
    (hven_fg : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id 0x40 = none)
    (hven_realloc : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id 0x48 = none)
    (hven_shim : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id 0x58 = none)
    (hven_alloc : pl.veneerAt rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id 0x64 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ oldPtr : BitVec 64, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap) physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
      (prostRawVecGrowOneSpec heap block selfPtr oldCap es physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  have hLinkFG := addLinkedAtom
    (arm64ProgLinked_empty (extGrow_sound heap block oldCap es physAvail slotsAvail allocStackNeed reallocStackNeed hshim halloc hrealloc))
    4 mfFG fgAtom prostRawVecFinishGrow_ccTable prostRawVecFinishGrow_cc prostRawVecFinishGrow_hints prostRawVecFinishGrow_l1
    (map3 2 0 1) (map4 4 4 0 3) [0x48, 0x58, 0x64] (Nat.max allocStackNeed reallocStackNeed) hcode_fg
    (fun _ h => by simp at h; rcases h with rfl | rfl | rfl <;> assumption) prostRawVecFinishGrow_atom_ok
    (fun d hd => by simp only [prostRawVecFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> simp [prostStackOf, map3, Nat.le_max_left, Nat.le_max_right]) (Nat.le_refl _)
    (fun d hd _ hLk => by simp only [prostRawVecFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl <;> (cases Option.some.inj hLk; exact ⟨rfl, rfl, rfl, resolveTarget_sym_zero _ _⟩))
  have hLinkGA := addLinkedAtom hLinkFG 5 mfGA gaAtom prostRawVecGrowAmortized_ccTable prostRawVecGrowAmortized_cc
    prostRawVecGrowAmortized_hints prostRawVecGrowAmortized_l1 (map1 4) (map2 3 4) [0x40] (32 + Nat.max allocStackNeed reallocStackNeed) hcode_ga
    (fun _ h => by simp at h; rw [h]; exact hven_fg) prostRawVecGrowAmortized_atom_ok
    (fun d hd => by simp only [prostRawVecGrowAmortized_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; exact Nat.le_refl _)
    (by change 64 + (32 + Nat.max allocStackNeed reallocStackNeed) ≤ 96 + Nat.max allocStackNeed reallocStackNeed; omega)
    (fun d hd _ hLk => by simp only [prostRawVecGrowAmortized_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; cases Option.some.inj hLk; exact ⟨rfl, rfl, rfl, resolveTarget_atom_zero _ _⟩)
    (hNoJump := Or.inr (by decide))
  have hLinked : Arm64ProgLinked onExit ctx progGrow (extGrow pl heap block oldCap es physAvail slotsAvail) (prostStackOf allocStackNeed reallocStackNeed) .sysv :=
    addLinkedAtom hLinkGA 6 mfGrowOne growOneAtom prostRawVecGrowOne_ccTable prostRawVecGrowOne_cc prostRawVecGrowOne_hints prostRawVecGrowOne_l1
      (map1 5) (map2 1 3) [0x0c] (96 + Nat.max allocStackNeed reallocStackNeed) hcode
      (fun _ h => by simp at h; rw [h]; exact hven_ga) prostRawVecGrowOne_atom_ok
      (fun d hd => by simp only [prostRawVecGrowOne_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; exact Nat.le_refl _)
      (by change 16 + (96 + Nat.max allocStackNeed reallocStackNeed) ≤ 112 + Nat.max allocStackNeed reallocStackNeed; omega)
      (fun d hd _ hLk => by simp only [prostRawVecGrowOne_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; cases Option.some.inj hLk; exact ⟨rfl, rfl, rfl, resolveTarget_atom_zero _ _⟩)
  refine abiCallOk_of_wpProgCall_gpr (P := progGrow) (sym := 6) (ccId := 1) (tp := 0#64) (nArgs := 1) (nRets := 0) hLinked rfl (Nat.le_refl _)
    (fun | [x0] => (prostRawVecGrowOneSpec heap block selfPtr oldCap es physAvail slotsAvail allocStackNeed reallocStackNeed).pre { ({} : MachineRegs) with x0 := x0 } | _ => ⌜False⌝)
    (fun _ _ => (prostRawVecGrowOneSpec heap block selfPtr oldCap es physAvail slotsAvail allocStackNeed reallocStackNeed).post {} {})
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | _⟩ <;> try (simp at hLen; done)
  dsimp only [prostRawVecGrowOneSpec]
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) <| AtomSep.pure_sepConj_elim_left fun ⟨hx0, hMax, hBud⟩ => ?_
  rw [hx0]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := progGrow) (sym := 6) (mf := mfGrowOne) rfl rfl rfl fun ab _ => ?_
  dsimp only [ProstRawVecOwn]; rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun stackPtr => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hSelfBnd => ?_
  prog_enter; prog_steps
  have hGaCall := prost_ga_wp (onExit := onExit) (pl := pl) heap block oldCap es physAvail slotsAvail selfPtr stackPtr hSelfBnd hMax hBud
  prog_call! hGaCall => r0
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hr0 => ?_
  rw [hr0]; prog_steps; prog_branch; prog_steps; dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, ProstRawVecOwn]; sep_perm

/-! ## 7. `prost::error::DecodeError::push` -/

theorem prost_decode_error_push_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr prostDecodeErrorPushSym = pl.atomAddr rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom pl)
    (hven_grow : pl.veneerAt rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id 0x68 = none)
    (hgrow : AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
      (prostRawVecGrowOneSpec heap block boxPtr cap es physAvail slotsAvail allocStackNeed reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostDecodeErrorPushSym) ctx
      (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  have hExt : Arm64ExtSound onExit ctx (extPush pl heap block boxPtr cap es physAvail slotsAvail) (prostStackOf allocStackNeed reallocStackNeed) .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 1) (nRets := 0)
      (arm64ExtSound_empty (prostSymAddr pl) prostConvs (prostStackOf allocStackNeed reallocStackNeed)) rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hgrow
  have hLinked : Arm64ProgLinked onExit ctx (MidProg.empty.add 7 mfPush) (extPush pl heap block boxPtr cap es physAvail slotsAvail) (prostStackOf allocStackNeed reallocStackNeed) .sysv :=
    addLinkedAtom (arm64ProgLinked_empty hExt) 7 mfPush pushAtom prostDecodeErrorPush_ccTable prostDecodeErrorPush_cc prostDecodeErrorPush_hints prostDecodeErrorPush_l1
      (map1 8) (map2 5 1) [0x68] (112 + Nat.max allocStackNeed reallocStackNeed) hcode (fun _ h => by simp at h; rw [h]; exact hven_grow) prostDecodeErrorPush_atom_ok
      (fun d hd => by simp only [prostDecodeErrorPush_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; exact Nat.le_refl _)
      (by change 64 + (112 + Nat.max allocStackNeed reallocStackNeed) ≤ 176 + Nat.max allocStackNeed reallocStackNeed; omega)
      (fun d hd _ hLk => by simp only [prostDecodeErrorPush_hints, List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl; cases Option.some.inj hLk; exact ⟨rfl, rfl, rfl, resolveTarget_sym_zero _ _⟩)
  refine abiCallOk_of_wpProgCall_gpr (P := MidProg.empty.add 7 mfPush) (sym := 7) (ccId := 5) (tp := 0#64) (nArgs := 5) (nRets := 0) hLinked rfl (Nat.le_refl _)
    (fun | [x0, x1, x2, x3, x4] => (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry physAvail slotsAvail allocStackNeed reallocStackNeed).pre
            { ({} : MachineRegs) with x0, x1, x2, x3, x4 } | _ => ⌜False⌝)
    (fun _ _ => (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry physAvail slotsAvail allocStackNeed reallocStackNeed).post {} {})
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hLen; done)
  dsimp only [prostDecodeErrorPushSpec]
  refine Entails.trans (AtomSep.sepConj_elim_right ctx _) <| AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, hBud⟩ => ?_
  rw [hx0, hx1, hx2, hx3, hx4]
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (P := MidProg.empty.add 7 mfPush) (sym := 7) (mf := mfPush) rfl rfl rfl fun ab _ => ?_
  prog_enter
  refine Entails.trans (by sep_perm : _ ⊢ (ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗ ptsToU64 selfPtr dq boxPtr ∗ heap physAvail slotsAvail)) ?_
  dsimp only [ProstDecodeErrorInnerOwn]; rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun stackPtr => ?_
  rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun hBox => ?_
  sep_apply prostStackBufOwn_pure; refine AtomSep.pure_sepConj_elim_left fun ⟨hEsLe, hCap0Es, hCapMax⟩ => ?_
  have hM : MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  let extP := extPush pl heap block boxPtr cap es physAvail slotsAvail
  have hBlk1 : ∀ (cap' : Nat) (sp' : BitVec 64) (heapOut : SepProp), es.length < cap' →
      let Q := fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
        ptsToU64 selfPtr dq boxPtr ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes cap' (es ++ [entry]) ∗ heapOut
      (ProstStackBufOwn block cap' sp' es ∗ ptsToU64 selfPtr dq boxPtr ∗ ptsToU64 boxPtr .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (boxPtr + 8#64) .full sp' ∗ ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
        ptsTo (boxPtr + 24#64) .full kindBytes ∗ block boxPtr 72 ∗ heapOut) ⊢
        ProofLib.V4.wpBlockTerm (ProofLib.Core.V5.progArch arm64V4Arch .erased (MidProg.empty.add 7 mfPush) extP { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased extP { tlsBase := 0#64 } mfPush.fn ab Q Q (fun o _ => onExit o) 1
          [.int .w64 entry.msgPtr, .int .w64 entry.msgLen, .int .w64 entry.fieldPtr, .int .w64 entry.fieldLen, .int .w64 boxPtr, .int .w64 (BitVec.ofNat 64 es.length)] := by
    intro cap' sp' heapOut hLt Q; have hCapPos : 0 < cap' := by omega
    conv => lhs; arg 1; dsimp only [ProstStackBufOwn]; simp only [hCapPos, ↓reduceIte]
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun ⟨_, hMax, hStNe, hStAl, hStVa, hSt64⟩ => ?_
    have hShlLen : (BitVec.ofNat 64 es.length) <<< (5 : Nat) = BitVec.ofNat 64 (32 * es.length) := by
      rw [bv64_shl_ofNat (k := 5) (by omega), show es.length * 2 ^ 5 = 32 * es.length by omega]
    let base := sp' + BitVec.ofNat 64 (32 * es.length)
    have hSplitTail : ptsToUninit base (32 * cap' - 32 * es.length) =
        (ptsToUninit (sp' + (BitVec.ofNat 64 es.length <<< (5 : Nat))) 8 ∗ ptsToUninit (sp' + (BitVec.ofNat 64 es.length <<< (5 : Nat)) + 8#64) 8 ∗
         ptsToUninit (sp' + (BitVec.ofNat 64 es.length <<< (5 : Nat)) + 16#64) 8 ∗ ptsToUninit (sp' + (BitVec.ofNat 64 es.length <<< (5 : Nat)) + 16#64 + 8#64) 8 ∗
         ptsToUninit (sp' + BitVec.ofNat 64 (32 * (es.length + 1))) (32 * cap' - 32 * (es.length + 1))) := by
      have hA32 : base + 32#64 = sp' + BitVec.ofNat 64 (32 * (es.length + 1)) := by
        dsimp only [base]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * es.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 32 * (es.length + 1) < 2 ^ 64)]; omega
      rw [show 32 * cap' - 32 * es.length = 32 + (32 * cap' - 32 * (es.length + 1)) by omega,
        AtomSep.ptsToUninit_split base 32 _ (by omega), AtomSep.ptsToUninit_split base 8 24 (by decide),
        AtomSep.ptsToUninit_split_at base 8 8 16 (by decide), AtomSep.ptsToUninit_split_at base 16 8 8 (by decide),
        hA32, hShlLen, show base + 16#64 + 8#64 = base + 24#64 by bv_omega]; sep_perm
    dsimp only [base] at hSplitTail; rw [hSplitTail]; prog_enter; prog_steps 8; rw [hShlLen, bv64_add1_ofNat (by omega)]; prog_steps
    dsimp only [Q, ProofLib.Arm64.V4.Bridges.matchGprList, ProstDecodeErrorInnerOwn, Val.encodeLE, Val.as64]
    simp only [List.length_append, List.length_singleton]
    have hJoinEntry : (ptsTo sp' .full (prostStackBytes es) ∗ ptsTo base .full (leBytes64 entry.msgPtr) ∗
        ptsTo (base + 8#64) .full (leBytes64 entry.msgLen) ∗ ptsTo (base + 16#64) .full (leBytes64 entry.fieldPtr) ∗
        ptsTo (base + 24#64) .full (leBytes64 entry.fieldLen)) = ptsTo sp' .full (prostStackBytes (es ++ [entry])) := by
      have hL8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => rfl
      rw [prostStackBytes_append_singleton, prostStackEntryBytes]
      have hA := AtomSep.ptsTo_append (addr := sp') (dq := .full) (bs1 := prostStackBytes es)
        (bs2 := leBytes64 entry.msgPtr ++ leBytes64 entry.msgLen ++ leBytes64 entry.fieldPtr ++ leBytes64 entry.fieldLen) (by rw [prostStackBytes_length]; simp [hL8]; omega)
      have hE1 := AtomSep.ptsTo_split3 (addr := base) (dq := .full) (b1 := leBytes64 entry.msgPtr) (b2 := leBytes64 entry.msgLen) (b3 := leBytes64 entry.fieldPtr ++ leBytes64 entry.fieldLen) (by simp [hL8])
      have hE2 := AtomSep.ptsTo_append (addr := base + 16#64) (dq := .full) (bs1 := leBytes64 entry.fieldPtr) (bs2 := leBytes64 entry.fieldLen) (by simp [hL8])
      simp only [prostStackBytes_length, hL8, BitVec.add_assoc] at hA hE1 hE2
      rw [show base + (16#64 + 8#64) = base + 24#64 by bv_omega] at hE2
      rw [hA, List.append_assoc, show (sp' + BitVec.ofNat 64 (32 * es.length)) = base from rfl, hE1, hE2]
    dsimp only [base] at hJoinEntry
    rw [show sp' + BitVec.ofNat 64 (32 * es.length) + 16#64 + 8#64 = sp' + BitVec.ofNat 64 (32 * es.length) + 24#64 by bv_omega]; sep_rw [hJoinEntry]
    have hBuf := prostStackBufOwn_intro block cap' sp' (es ++ [entry]) hCapPos (by simp only [List.length_append, List.length_singleton]; exact ⟨by omega, hMax, hStNe, hStAl, hStVa, hSt64⟩)
    simp only [List.length_append, List.length_singleton] at hBuf; sep_apply hBuf
    refine Entails.trans (pure_intro_right hBox) <| Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ (AtomSep.sepExists_intro _ sp')))
    dsimp only [AtomSep.ptsToU64]; sep_perm
  prog_steps; prog_branch
  · rename_i hEqBv
    have hEqCap : es.length = cap := by
      have hT := congrArg BitVec.toNat (beq_iff_eq.mp hEqBv)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at hT; exact hT
    have hNotLt : ¬ (es.length < cap) := by omega
    dsimp only [ProstPushBudgetOk, prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter] at hBud ⊢; simp only [hNotLt, ↓reduceIte] at hBud ⊢
    have hPackRaw : (ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
        ProstStackBufOwn block cap stackPtr es) ⊢ ProstRawVecOwn block boxPtr cap es := by
      dsimp only [ProstRawVecOwn]; refine Entails.trans ?_ (AtomSep.sepExists_intro _ stackPtr); exact pure_sepConj_intro_left (by omega) (Entails.refl _)
    sep_apply hPackRaw; prog_steps; prog_ext_call! => _; prog_pure_n 8; dsimp only [ProofLib.V4.wpTerm]
    refine Entails.trans (by sep_perm : _ ⊢ (ProstRawVecOwn block boxPtr (prostRawVecGrowOneCap cap) es ∗ ptsToU64 selfPtr dq boxPtr ∗
      ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗ ptsTo (boxPtr + 24#64) .full kindBytes ∗ block boxPtr 72 ∗
      heap (prostGrowPhysAfter cap (prostRawVecGrowOneCap cap) physAvail) (prostGrowSlotsAfter cap (prostRawVecGrowOneCap cap) slotsAvail))) ?_
    dsimp only [ProstRawVecOwn]; rw [AtomSep.sepExists_sepConj_left]; refine AtomSep.sepExists_elim fun stackPtr' => ?_
    rw [AtomSep.sepConj_assoc]; refine AtomSep.pure_sepConj_elim_left fun _ => ?_
    have hLt' : es.length < prostRawVecGrowOneCap cap := by
      have : 4 ≤ prostRawVecGrowOneCap cap := Nat.le_max_left _ _; have : 2 * cap ≤ prostRawVecGrowOneCap cap := Nat.le_max_right _ _; omega
    exact Entails.trans (by sep_perm) (hBlk1 (prostRawVecGrowOneCap cap) stackPtr' _ hLt')
  · rename_i hNeBv
    have hLt : es.length < cap := by
      have : es.length ≠ cap := fun h => by rw [h] at hNeBv; exact hNeBv (beq_self_eq_true _)
      omega
    dsimp only [prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter]; simp only [hLt, ↓reduceIte]
    exact Entails.trans (by sep_perm) (hBlk1 cap stackPtr _ hLt)

end LibsignalBinary.Proofs.Wire.Prost
