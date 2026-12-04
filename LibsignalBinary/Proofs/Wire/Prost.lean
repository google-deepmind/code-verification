/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import GeneratedLean.WireAtoms -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProstDecodeErrorFromDecomp
import GeneratedLean.VDec.ProstDecodeErrorPushDecomp
import GeneratedLean.VDec.ProstRawVecFinishGrowDecomp
import GeneratedLean.VDec.ProstRawVecGrowAmortizedDecomp

/-!
# `prost` Error & `RawVec` Verification (`LibsignalBinary.Proofs.Wire.Prost`)

Proves `0-sorry` `AbiCallOk` (`Reaches`) contracts for the `prost` wire-error subsystem in
`GeneratedLean.WireAtoms` (`LibsignalBinary`):
1. `prost::error::DecodeError::from(DecodeErrorKind)`
2. `alloc::raw_vec::RawVecInner::finish_grow` (`prost` 32-byte element specialization)
3. `alloc::raw_vec::RawVecInner::grow_amortized` (`prost` 32-byte element specialization)
4. `alloc::raw_vec::RawVec<(&str, &str)>::grow_one` (`prost`)
5. `prost::error::DecodeError::push`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.Prost

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit Reaches pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon.Pure (leBytes128_word128OfBytesLE)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec)
open VDec.IR (
  CalleeEnv IRReaches wpOps wpOps_call0 wpOps_call1 wpOps_store64_uninit
  wpOps_nil_ret_intro allocasUninit envGet envGetList sepPure_intro
)
open VDec.Lift (
  CalleeAbiEnv calleeEnvOfList calleeAbiEnv_1 calleeAbiEnv_2 calleeAbiEnv_3
  calleeEntryOk_abi calleeEntryOk_abi_sret calleeEntryOk_abi_atom
  abiCallSpec abiCallSpecSret abiCallPost regsOfArgs_1 regsOfArgs_2 regsOfArgs_4 regsOfArgs_5
  irFnOk_abi1 irFnOk_abi2 irFnOk_abi4 irFnOk_abi5
  irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack sepPure_frame_intro
)
open GeneratedLean.VDec.ProstDecodeErrorFromDecomp (
  prostDecodeErrorFromMachCFG prostDecodeErrorFromHints prostDecodeErrorFromIR
  prostDecodeErrorFrom_decompiled prostDecodeErrorFrom_all64
)
open GeneratedLean.VDec.ProstDecodeErrorPushDecomp (
  prostDecodeErrorPushMachCFG prostDecodeErrorPushHints prostDecodeErrorPushIR
  prostDecodeErrorPush_decompiled prostDecodeErrorPush_all64
)
open GeneratedLean.VDec.ProstRawVecFinishGrowDecomp (
  prostRawVecFinishGrowMachCFG prostRawVecFinishGrowHints prostRawVecFinishGrowIR
  prostRawVecFinishGrow_decompiled prostRawVecFinishGrow_all64
)
open GeneratedLean.VDec.ProstRawVecGrowAmortizedDecomp (
  prostRawVecGrowAmortizedMachCFG prostRawVecGrowAmortizedHints prostRawVecGrowAmortizedIR
  prostRawVecGrowAmortized_decompiled prostRawVecGrowAmortized_all64
)
open LibsignalBinary.Generated.Wire (
  rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
  rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom
)

/-! ## 1. Symbol Constants & Pure `DecodeError` Stack Layout -/

@[expose] def prostDecodeErrorFromSym : String :=
  "_RNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4from"

@[expose] def prostDecodeErrorPushSym : String :=
  "_RNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4push"

@[expose] def prostRawVecGrowOneSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prost"

@[expose] def rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"

@[expose] def rustAllocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"

@[expose] def rustReallocSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"

/-- Persistent code-atom bundle for the five `prost` code atoms in `GeneratedLean.WireAtoms`. -/
@[expose] def ProstCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom pl ∗
  CodeAtomLoaded
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded
    rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom pl ∗
  CodeAtomLoaded
    rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom pl

instance instSepPersistentProstCodeCtx (pl : LinkPlacement) :
    SepPersistent (ProstCodeCtx pl) := by
  unfold ProstCodeCtx
  infer_instance

/-- One 32-byte `(&'static str, &'static str)` stack entry `(msgPtr, msgLen, fieldPtr, fieldLen)`
inside `prost::error::DecodeError`. -/
structure ProstStackEntry where
  msgPtr   : BitVec 64
  msgLen   : BitVec 64
  fieldPtr : BitVec 64
  fieldLen : BitVec 64
  deriving DecidableEq, Repr

/-- 32-byte little-endian memory layout of a `ProstStackEntry`. -/
@[expose] def prostStackEntryBytes (e : ProstStackEntry) : List (BitVec 8) :=
  leBytes64 e.msgPtr ++ leBytes64 e.msgLen ++ leBytes64 e.fieldPtr ++ leBytes64 e.fieldLen

theorem prostStackEntryBytes_length (e : ProstStackEntry) :
    (prostStackEntryBytes e).length = 32 := by
  simp [prostStackEntryBytes]

/-- Contiguous byte representation of `es` (`32 * es.length` bytes). -/
@[expose] def prostStackBytes : List ProstStackEntry → List (BitVec 8)
  | [] => []
  | e :: es => prostStackEntryBytes e ++ prostStackBytes es

theorem prostStackBytes_length :
    ∀ es : List ProstStackEntry, (prostStackBytes es).length = 32 * es.length
  | [] => rfl
  | e :: es => by
    simp only [prostStackBytes, List.length_append, prostStackEntryBytes_length,
      prostStackBytes_length es, List.length_cons]
    omega

theorem prostStackBytes_append_singleton (es : List ProstStackEntry) (e : ProstStackEntry) :
    prostStackBytes (es ++ [e]) = prostStackBytes es ++ prostStackEntryBytes e := by
  induction es with
  | nil => simp [prostStackBytes]
  | cons hd tl ih => simp [prostStackBytes, ih, List.append_assoc]

/-- Amortized capacity growth formula for 32-byte `RawVec<(&str, &str)>` (`MIN_NON_ZERO_CAP = 4`). -/
@[expose] def prostRawVecGrowCap (oldCap len : Nat) : Nat :=
  Nat.max 4 (Nat.max (2 * oldCap) (len + 1))

/-- Single-element `grow_one` capacity formula (`len = oldCap`). -/
@[expose] def prostRawVecGrowOneCap (oldCap : Nat) : Nat :=
  Nat.max 4 (2 * oldCap)

theorem prostRawVecGrowCap_self (oldCap : Nat) :
    prostRawVecGrowCap oldCap oldCap = prostRawVecGrowOneCap oldCap := by
  dsimp only [prostRawVecGrowCap, prostRawVecGrowOneCap, Nat.max]
  omega

/-- Backing heap buffer ownership for `Vec<(&str, &str)>` inside `DecodeError`. -/
@[expose] def ProstStackBufOwn (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (es : List ProstStackEntry) : SepProp :=
  if 0 < cap then
    ⌜es.length ≤ cap ∧
      32 * cap ≤ MAX_MALLOC_REQ ∧
      ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + 32 * cap ≤ 2 ^ 64⌝ ∗
    ptsTo ptr .full (prostStackBytes es) ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (32 * es.length)) (32 * cap - 32 * es.length) ∗
    block ptr (32 * cap)
  else
    ⌜es = [] ∧ ptr ≠ 0#64⌝

/-- Ownership of the 72-byte `Box<prost::error::Inner>` pointed to by `DecodeError`. -/
@[expose] def ProstDecodeErrorInnerOwn (block : BitVec 64 → Nat → SepProp)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) : SepProp :=
  ∃ₛ stackPtr : BitVec 64,
    ⌜boxPtr ≠ 0#64 ∧
      boxPtr.toNat % 16 = 0 ∧
      boxPtr.toNat + 72 ≤ USER_VA_LIMIT ∧
      boxPtr.toNat + 72 ≤ 2 ^ 64 ∧
      kindBytes.length = 48⌝ ∗
    ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
    ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
    ptsTo (boxPtr + 24#64) .full kindBytes ∗
    block boxPtr 72 ∗
    ProstStackBufOwn block cap stackPtr es

/-- Post-growth `physAvail` after growing `RawVec<(&str, &str)>` from `oldCap` to `newCap`. -/
@[expose] def prostGrowPhysAfter (oldCap newCap physAvail : Nat) : Nat :=
  if 0 < oldCap then
    physAvail - reallocPhysCost (32 * newCap) + freePhysRefund (32 * oldCap)
  else
    physAvail - mallocPhysCost (32 * newCap)

/-- Post-growth `slotsAvail` after growing `RawVec<(&str, &str)>` from `oldCap` to `newCap`. -/
@[expose] def prostGrowSlotsAfter (oldCap newCap slotsAvail : Nat) : Nat :=
  if 0 < oldCap then
    slotsAvail - reallocSlotsCost (32 * newCap)
  else
    slotsAvail - mallocSlotsCost (32 * newCap)

/-- Budget sufficiency predicate for growing `RawVec<(&str, &str)>` from `oldCap` to `newCap`. -/
@[expose] def ProstGrowBudgetOk (oldCap newCap physAvail slotsAvail : Nat) : Prop :=
  if 0 < oldCap then
    reallocPhysCost (32 * newCap) ≤ physAvail ∧
    reallocSlotsCost (32 * newCap) ≤ slotsAvail
  else
    mallocPhysCost (32 * newCap) ≤ physAvail ∧
    mallocSlotsCost (32 * newCap) ≤ slotsAvail

/-- Ownership of a 16-byte `RawVec<(&str, &str)>` header `(cap, ptr)` at `selfPtr` together with
its backing heap buffer `ProstStackBufOwn`. -/
@[expose] def ProstRawVecOwn (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (cap : Nat) (es : List ProstStackEntry) : SepProp :=
  ∃ₛ stackPtr : BitVec 64,
    ⌜selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full stackPtr ∗
    ProstStackBufOwn block cap stackPtr es

/-- Post-`push` capacity of `DecodeError`'s `Vec<(&str, &str)>`. -/
@[expose] def prostPushCapAfter (cap len : Nat) : Nat :=
  if len < cap then cap else prostRawVecGrowOneCap cap

/-- Post-`push` `physAvail` after `DecodeError::push`. -/
@[expose] def prostPushPhysAfter (cap len physAvail : Nat) : Nat :=
  if len < cap then physAvail
  else prostGrowPhysAfter cap (prostRawVecGrowOneCap cap) physAvail

/-- Post-`push` `slotsAvail` after `DecodeError::push`. -/
@[expose] def prostPushSlotsAfter (cap len slotsAvail : Nat) : Nat :=
  if len < cap then slotsAvail
  else prostGrowSlotsAfter cap (prostRawVecGrowOneCap cap) slotsAvail

/-- Budget sufficiency predicate for `DecodeError::push`. -/
@[expose] def ProstPushBudgetOk (cap len physAvail slotsAvail : Nat) : Prop :=
  if len < cap then True
  else
    32 * prostRawVecGrowOneCap cap ≤ MAX_MALLOC_REQ ∧
    ProstGrowBudgetOk cap (prostRawVecGrowOneCap cap) physAvail slotsAvail

/-! ## 2. Private Framing & BitVector Helpers -/

private theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post :=
  Reaches.mono_pre
    (Entails.trans (by sep_perm) (Entails.of_eq (Carbon.sepExists_sepConj_left Φ (A ∗ B ∗ C ∗ rest))))
    (Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (hk x))

private theorem max_malloc_req_eq : MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl

private theorem lsr59_zero_of_mul32_le_max {n : Nat} (_h : 32 * n ≤ MAX_MALLOC_REQ) :
    (BitVec.ofNat 64 n) >>> 59 = 0#64 := by
  have hm := max_malloc_req_eq; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

private theorem shl5_eq_mul32_of_le_max {n : Nat} (_h : 32 * n ≤ MAX_MALLOC_REQ) :
    (BitVec.ofNat 64 n) <<< 5 = BitVec.ofNat 64 (32 * n) := by
  have hm := max_malloc_req_eq; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

private theorem split_bytes48_as_q3 {bs : List (BitVec 8)} (hlen : bs.length = 48) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++
         (leBytes128 (word128OfBytesLE bs 16) ++ leBytes128 (word128OfBytesLE bs 32)) := by
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  have h1 := (List.take_append_drop 16 bs).symm
  have h2 := (List.take_append_drop 16 (bs.drop 16)).symm
  rw [List.drop_drop, show (bs.drop 32) = (bs.drop 32).take 16 from
    (List.take_of_length_le (by simp [hlen])).symm] at h2
  rw [← h2]; exact h1

private theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  simpa [ptsToU64] using Carbon.ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

private theorem ptsTo_q3_split (addr : BitVec 64) (dq : Dfrac) (q0 q1 q2 : BitVec 128) :
    ptsTo addr dq (leBytes128 q0 ++ (leBytes128 q1 ++ leBytes128 q2)) =
      (ptsTo addr dq (leBytes128 q0) ∗ ptsTo (addr + 16#64) dq (leBytes128 q1) ∗
       ptsTo (addr + 32#64) dq (leBytes128 q2)) := by
  have h01 := Carbon.ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes128 q0)
    (bs2 := leBytes128 q1 ++ leBytes128 q2) (by simp)
  have h12 := Carbon.ptsTo_append (addr := addr + 16#64) (dq := dq)
    (bs1 := leBytes128 q1) (bs2 := leBytes128 q2) (by simp)
  simp only [Carbon.length_leBytes128] at h01 h12
  rw [show (addr + 16#64) + 16#64 = addr + 32#64 by rw [BitVec.add_assoc]; rfl] at h12
  rw [h01, h12]

private theorem wpOps_loadPairQ_step {callees : CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {dq : Dfrac} {q0 q1 : BitVec 128}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (hent : P ⊢ ptsTo (envGet env addrIdx).as64 dq (leBytes128 q0) ∗
        ptsTo ((envGet env addrIdx).as64 + 16#64) dq (leBytes128 q1) ∗ R)
    (hnext : wpOps callees allocaBase rest (.v128 q1 :: .v128 q0 :: env)
        (ptsTo (envGet env addrIdx).as64 dq (leBytes128 q0) ∗
          ptsTo ((envGet env addrIdx).as64 + 16#64) dq (leBytes128 q1) ∗ R) k) :
    wpOps callees allocaBase (.loadPairQ addrIdx :: rest) env P k :=
  wpOps.step (K := fun e' P' => e' = _ ∧ P' = _)
    ⟨dq, leBytes128 q0, leBytes128 q1, R, Carbon.length_leBytes128 q0, Carbon.length_leBytes128 q1, hent,
      by rw [Carbon.word128OfBytesLE_leBytes128, Carbon.word128OfBytesLE_leBytes128]; exact ⟨rfl, rfl⟩⟩
    (by rintro _ _ ⟨rfl, rfl⟩; exact hnext)

private theorem wpOps_loadQ_step {callees : CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {dq : Dfrac} {q : BitVec 128}
    {P R : SepProp} {k : List VDec.IR.Val → SepProp → Prop}
    (hent : P ⊢ ptsTo (envGet env addrIdx).as64 dq (leBytes128 q) ∗ R)
    (hnext : wpOps callees allocaBase rest (.v128 q :: env)
        (ptsTo (envGet env addrIdx).as64 dq (leBytes128 q) ∗ R) k) :
    wpOps callees allocaBase (.loadQ addrIdx :: rest) env P k :=
  wpOps.step (K := fun e' P' => e' = _ ∧ P' = _)
    ⟨dq, leBytes128 q, R, Carbon.length_leBytes128 q, hent,
      by rw [Carbon.word128OfBytesLE_leBytes128]; exact ⟨rfl, rfl⟩⟩
    (by rintro _ _ ⟨rfl, rfl⟩; exact hnext)

private theorem wpOps_storeQ_uninit_step {callees : CalleeEnv} {allocaBase : VDec.IR.AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {P R : SepProp}
    {k : List VDec.IR.Val → SepProp → Prop} (hent : P ⊢ ptsToUninit (envGet env addrIdx).as64 16 ∗ R)
    (hnext : wpOps callees allocaBase rest env
        (ptsTo (envGet env addrIdx).as64 .full (leBytes128 (envGet env valIdx).as128) ∗ R) k) :
    wpOps callees allocaBase (.storeQ addrIdx valIdx :: rest) env P k :=
  wpOps.step (K := fun e' P' => e' = _ ∧ P' = _) ⟨R, Or.inl hent, ⟨rfl, rfl⟩⟩
    (by rintro _ _ ⟨rfl, rfl⟩; exact hnext)

private theorem prostDecodeErrorInnerOwn_intro (block : BitVec 64 → Nat → SepProp)
    (boxPtr stackPtr : BitVec 64) (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (h1 : boxPtr ≠ 0#64) (h2 : boxPtr.toNat % 16 = 0)
    (h3 : boxPtr.toNat + 72 ≤ USER_VA_LIMIT) (h4 : boxPtr.toNat + 72 ≤ 2 ^ 64) (h5 : kindBytes.length = 48) :
    (ptsToU64 boxPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (boxPtr + 8#64) .full stackPtr ∗
     ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗ ptsTo (boxPtr + 24#64) .full kindBytes ∗
     block boxPtr 72 ∗ ProstStackBufOwn block cap stackPtr es) ⊢
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es := by
  unfold ProstDecodeErrorInnerOwn
  refine Entails.trans ?_ (Carbon.sepExists_intro _ stackPtr)
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ (by sep_frame)

/-! ## 3. `prost::error::DecodeError::from(DecodeErrorKind)` -/

/-- AAPCS64 contract for `prost::error::DecodeError::from(DecodeErrorKind)`:
allocates a 72-byte `Inner` box on the heap, initializes an empty `Vec<(&str, &str)>`
(`cap = 0`, `ptr = 8`, `len = 0`), copies the 48-byte `DecodeErrorKind` payload from `kindPtr`,
and returns the `Box<Inner>` pointer in `x0`. -/
@[expose] def prostDecodeErrorFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧
      kindPtr.toNat + 48 ≤ 2 ^ 64 ∧
      kindBytes.length = 48 ∧
      mallocPhysCost 72 ≤ physAvail ∧
      mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
    ptsTo kindPtr dq kindBytes ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsTo kindPtr dq kindBytes ∗
    ProstDecodeErrorInnerOwn block rb'.x0 kindBytes 0 [] ∗
    heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)

theorem prostDecodeErrorFromSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) :
    (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes
      physAvail slotsAvail allocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostDecodeErrorFromSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (kindPtr : BitVec 64) (dq : Dfrac)
    (kindBytes : List (BitVec 8)) (physAvail slotsAvail allocStackNeed : Nat) :
    (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes
      physAvail slotsAvail allocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `DecodeError::from(DecodeErrorKind)` atom contract (`0-sorry`). -/
theorem prost_decode_error_from_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom pl)
    (hven_shim : pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x10 = none)
    (hven_alloc : pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x1c = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id)
      ctx
      (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes
        physAvail slotsAvail allocStackNeed) := by
  let fromSpec := prostDecodeErrorFromSpec heap block kindPtr dq kindBytes physAvail slotsAvail allocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl prostDecodeErrorFromMachCFG.symSigs
    [fun s => s = abiCallSpec 2 1 allocSpec, fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec]
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom
    prostDecodeErrorFromMachCFG prostDecodeErrorFromHints prostDecodeErrorFromIR callees fromSpec 1 1 allocStackNeed
    hcode prostDecodeErrorFrom_decompiled prostDecodeErrorFrom_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_2
      (calleeEntryOk_abi rfl (fun r hr _ ht => by
          simp only [rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> first | exact hven_alloc | simp at ht)
        fun _ hs => ⟨allocSpec, hs, {}, Nat.le_refl _, halloc⟩)
      (calleeEntryOk_abi rfl (fun r hr _ ht => by
          simp only [rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> first | exact hven_shim | simp at ht)
        fun _ hs => ⟨rustNoAllocShimSpec, hs, {}, Nat.zero_le _, hshim⟩)) ?_
  apply irFnOk_abi1; intro ab a0; apply irReaches_noAllocas rfl
  dsimp only [fromSpec, prostDecodeErrorFromSpec, abiCallPost, regsOfArgs_1]
  refine IRReaches.pure_left fun ⟨hx0, _, hlen48, hphys, hslots⟩ => ?_; subst hx0
  let q0 := word128OfBytesLE kindBytes 0; let q1 := word128OfBytesLE kindBytes 16; let q2 := word128OfBytesLE kindBytes 32
  have hkind_eq : kindBytes = leBytes128 q0 ++ (leBytes128 q1 ++ leBytes128 q2) := split_bytes48_as_q3 hlen48
  ir_enter; ir_pure
  refine wpOps_call0 (R := ptsTo a0 dq kindBytes ∗ heap physAvail slotsAvail)
    (spec := abiCallSpec 0 0 rustNoAllocShimSpec) rfl (by ir_abi_simp; dsimp only [rustNoAllocShimSpec]; sep_frame) ?_
  ir_abi_simp; dsimp only [rustNoAllocShimSpec]; ir_pure
  refine wpOps_call1 (R := ptsTo a0 dq kindBytes) (spec := abiCallSpec 2 1 allocSpec) rfl
    (by ir_abi_simp; dsimp only [allocSpec, rdlAllocSpec]; have hm := max_malloc_req_eq
        exact sepPure_frame_intro ⟨by decide, by change 72 ≤ MAX_MALLOC_REQ; omega, by decide, by decide, hphys, hslots⟩ (by sep_frame)) ?_
  intro newPtr; ir_abi_simp; dsimp only [allocSpec, rdlAllocSpec]
  refine wpOps.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (wpOps.pure_left fun ⟨hnz, hal, hva, h64⟩ => wpOps.nil ?_)
  ir_branch_bv hbr_null
  · exfalso; exact hnz (beq_iff_eq.mp hbr_null)
  · ir_enter
    have h72_split : ptsToUninit newPtr (BitVec.zeroExtend 64 0x48#32).toNat =
        (ptsToUninit newPtr 16 ∗ ptsToUninit (newPtr + 16#64) 8 ∗ ptsToUninit (newPtr + 24#64) 16 ∗
         ptsToUninit (newPtr + 40#64) 16 ∗ ptsToUninit (newPtr + 56#64) 16) := by
      change ptsToUninit newPtr 72 = _
      rw [show (72 : Nat) = 16 + (8 + (16 + (16 + 16))) from rfl, Carbon.ptsToUninit_add (by omega),
        Carbon.ptsToUninit_add (by omega), Carbon.ptsToUninit_add (by omega), Carbon.ptsToUninit_add (by omega)]
      simp only [BitVec.add_assoc]; rfl
    rw [h72_split, hkind_eq, ptsTo_q3_split a0 dq q0 q1 q2]
    refine wpOps_loadPairQ_step (by sep_frame; exact Entails.rfl) ?_; ir_steps
    dsimp only [abiCallPost, prostDecodeErrorFromSpec, VDec.IR.Val.as64, VDec.IR.Val.as128]
    rw [Carbon.Pure.word128OfBytesLE_leBytes128,
      show (BitVec.zeroExtend 64 0x48#32).toNat = 72 from rfl, show BitVec.zeroExtend 64 8#32 = 8#64 from rfl,
      show newPtr + 40#64 = (newPtr + 24#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      show newPtr + 56#64 = (newPtr + 24#64) + 32#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq (ptsTo_q3_split (newPtr + 24#64) .full q0 q1 q2).symm]
    rw [← hkind_eq]
    refine Entails.trans ?_ (Carbon.sepConj_mono Entails.rfl (Carbon.sepConj_mono
      (prostDecodeErrorInnerOwn_intro block newPtr 8#64 kindBytes 0 [] hnz hal hva h64 hlen48) Entails.rfl))
    unfold ProstStackBufOwn; simp only [Nat.lt_irrefl, ↓reduceIte, List.length_nil]
    have hp8 : (8#64 : BitVec 64) ≠ 0#64 := by decide
    sep_frame

/-- Symbol-addressed `AbiCallOk` contract for `prost::error::DecodeError::from` (`0-sorry`). -/
theorem prost_decode_error_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8))
    (physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr prostDecodeErrorFromSym =
      pl.atomAddr
        rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom pl)
    (hven_shim : pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x10 = none)
    (hven_alloc : pl.veneerAt
      rNvXs1_NtCslxaXlBbp2xk_5prost5errorNtB5_11DecodeErrorINtNtCs2kXltWtc1W_4core7convert4FromNtB5_15DecodeErrorKindE4fromAtom.id
      0x1c = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostDecodeErrorFromSym) ctx
      (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes
        physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact prost_decode_error_from_atom_ok heap block kindPtr dq kindBytes
    physAvail slotsAvail allocStackNeed hcode hven_shim hven_alloc hshim halloc

/-! ## 4. `RawVecInner::finish_grow` (`prost` 32-Byte Element Specialization) -/

/-- AAPCS64 contract for `RawVecInner::finish_grow` in `prost` (`elem_size = 32`, `align = 8`). -/
@[expose] def prostFinishGrowSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = BitVec.ofNat 64 oldCap ∧
      rb.x2 = oldPtr ∧
      rb.x3 = BitVec.ofNat 64 newCap ∧
      1 ≤ newCap ∧
      oldCap ≤ newCap ∧
      32 * newCap ≤ MAX_MALLOC_REQ ∧
      ProstGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ProstStackBufOwn block oldCap oldPtr es ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full rb'.x0 ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (32 * newCap)) ∗
    ProstStackBufOwn block newCap rb'.x0 es ∗
    heap (prostGrowPhysAfter oldCap newCap physAvail)
      (prostGrowSlotsAfter oldCap newCap slotsAvail)

theorem prostFinishGrowSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostFinishGrowSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private theorem prostStackBufOwn_pos_intro (block : BitVec 64 → Nat → SepProp)
    {newCap : Nat} (hpos : 0 < newCap) (newPtr : BitVec 64) (es : List ProstStackEntry)
    (hlen_le : es.length ≤ newCap) (hmax : 32 * newCap ≤ MAX_MALLOC_REQ)
    (hnz : newPtr ≠ 0#64) (hal : newPtr.toNat % 16 = 0)
    (hva : newPtr.toNat + 32 * newCap ≤ USER_VA_LIMIT)
    (h64 : newPtr.toNat + 32 * newCap ≤ 2 ^ 64) :
    (ptsTo newPtr .full (prostStackBytes es) ∗
     ptsToUninit (newPtr + BitVec.ofNat 64 (32 * es.length)) (32 * newCap - 32 * es.length) ∗
     block newPtr (32 * newCap)) ⊢
    ProstStackBufOwn block newCap newPtr es := by
  unfold ProstStackBufOwn
  simp only [hpos, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hlen_le, hmax, hnz, hal, hva, h64⟩ ?_
  sep_frame

/-- `RawVecInner::finish_grow` (`prost`) atom contract (`0-sorry`). -/
theorem prost_finish_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x48 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x58 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x64 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap)
        physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id)
      ctx
      (prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  let fgSpec := prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es physAvail slotsAvail allocStackNeed reallocStackNeed
  let allocSpec := rdlAllocSpec heap block physAvail slotsAvail allocStackNeed
  let reallocSpec := rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap) physAvail slotsAvail reallocStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl prostRawVecFinishGrowMachCFG.symSigs
    [fun s => s = abiCallSpec 2 1 allocSpec, fun s => s = abiCallSpec 4 1 reallocSpec, fun s => s = abiCallSpec 0 0 rustNoAllocShimSpec]
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom
    prostRawVecFinishGrowMachCFG prostRawVecFinishGrowHints prostRawVecFinishGrowIR callees fgSpec 4 1
    (Nat.max allocStackNeed reallocStackNeed) hcode prostRawVecFinishGrow_decompiled prostRawVecFinishGrow_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_3
      (calleeEntryOk_abi rfl (fun r hr _ ht => by
          simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact hven_alloc | simp at ht)
        fun _ hs => ⟨allocSpec, hs, {}, Nat.le_max_left _ _, halloc⟩)
      (calleeEntryOk_abi rfl (fun r hr _ ht => by
          simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact hven_realloc | simp at ht)
        fun _ hs => ⟨reallocSpec, hs, {}, Nat.le_max_right _ _, hrealloc⟩)
      (calleeEntryOk_abi rfl (fun r hr _ ht => by
          simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom,
            List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact hven_shim | simp at ht)
        fun _ hs => ⟨rustNoAllocShimSpec, hs, {}, Nat.zero_le _, hshim⟩)) ?_
  apply irFnOk_abi4; intro ab a0 a1 a2 a3; apply irReaches_noAllocas rfl
  dsimp only [fgSpec, prostFinishGrowSpec, abiCallPost, regsOfArgs_4]
  refine IRReaches.pure_left fun ⟨hx0, _, hx1, hx2, hx3, hnew1, hold_le, hnew_max, hbud⟩ => ?_
  subst hx0 hx1 hx2 hx3
  have hm := max_malloc_req_eq; have hnew_pos : 0 < newCap := by omega
  have hlsr := lsr59_zero_of_mul32_le_max hnew_max; have hshl_new := shl5_eq_mul32_of_le_max hnew_max
  have hnew_toNat : (BitVec.ofNat 64 (32 * newCap)).toNat = 32 * newCap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h8 : (BitVec.zeroExtend 64 8#32).toNat = 8 := rfl
  have hblk9 : ∀ newPtr : BitVec 64, IRReaches prostRawVecFinishGrowIR callees ab
      (abiCallPost fgSpec [.i64 a0, .i64 (BitVec.ofNat 64 oldCap), .i64 a2, .i64 (BitVec.ofNat 64 newCap)] 1)
      9 [.i64 a0, .i64 newPtr, .i64 (BitVec.ofNat 64 (32 * newCap))]
      (ptsToUninit a0 24 ∗ ProstStackBufOwn block newCap newPtr es ∗
        heap (prostGrowPhysAfter oldCap newCap physAvail) (prostGrowSlotsAfter oldCap newCap slotsAvail)) := by
    intro newPtr
    rw [show ptsToUninit a0 24 = (ptsToUninit a0 8 ∗ ptsToUninit (a0 + 8#64) 8 ∗ ptsToUninit (a0 + 16#64) 8) by
      rw [show (24 : Nat) = 8 + (8 + 8) from rfl, Carbon.ptsToUninit_add (by omega), Carbon.ptsToUninit_add (by omega), BitVec.add_assoc]; rfl]
    ir_enter
    ir_pure; refine wpOps_store64_uninit (by sep_frame; exact Entails.rfl) ?_
    apply wpOps.nil; dsimp only [VDec.IR.wpTerm, envGetList, envGet]; ir_enter; ir_pure
    ir_enter; ir_pure
    refine wpOps_store64_uninit (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_store64_uninit (by sep_frame; exact Entails.rfl) ?_
    apply wpOps_nil_ret_intro; dsimp only [envGetList, envGet, VDec.IR.Val.as64]
    change _ ⊢ ptsToU64 a0 .full 0#64 ∗ ptsToU64 (a0 + 8#64) .full newPtr ∗
      ptsToU64 (a0 + 16#64) .full (BitVec.ofNat 64 (32 * newCap)) ∗ ProstStackBufOwn block newCap newPtr es ∗
      heap (prostGrowPhysAfter oldCap newCap physAvail) (prostGrowSlotsAfter oldCap newCap slotsAvail)
    sep_frame
  ir_enter; ir_pure; ir_branch_bv hbr_lsr
  · exfalso; simp [hlsr] at hbr_lsr
  · ir_enter; ir_pure; ir_branch_bv hbr_hi
    · exfalso; rw [hshl_new, hnew_toNat] at hbr_hi
      simp only [decide_eq_true_eq] at hbr_hi; change 9223372036854775800 < 32 * newCap at hbr_hi; omega
    · ir_enter; ir_branch_bv hbr_old0
      · have hold0 : oldCap = 0 := by
          have hz := congrArg BitVec.toNat (beq_iff_eq.mp hbr_old0); rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz; exact hz
        subst hold0; unfold ProstGrowBudgetOk at hbud; simp only [Nat.lt_irrefl, ↓reduceIte] at hbud
        conv => arg 7; simp only [ProstStackBufOwn, Nat.lt_irrefl, ↓reduceIte]
        refine IRReaches.conseq (Carbon.assert_pure_left (φ := es = [] ∧ a2 ≠ 0#64) (by sep_frame))
          (IRReaches.pure_left fun ⟨hes_nil, _⟩ => ?_); subst hes_nil
        ir_enter; ir_branch_bv hbr_new0
        · exfalso; rw [hshl_new] at hbr_new0; have hz := congrArg BitVec.toNat (beq_iff_eq.mp hbr_new0)
          rw [hnew_toNat] at hz; change 32 * newCap = 0 at hz; omega
        · ir_enter
          refine wpOps_call0 (R := ptsToUninit a0 24 ∗ heap physAvail slotsAvail)
            (spec := abiCallSpec 0 0 rustNoAllocShimSpec) rfl (by ir_abi_simp; dsimp only [rustNoAllocShimSpec]; sep_frame) ?_
          ir_abi_simp; dsimp only [rustNoAllocShimSpec]; ir_pure
          refine wpOps_call1 (R := ptsToUninit a0 24) (spec := abiCallSpec 2 1 allocSpec) rfl
            (by ir_abi_simp; dsimp only [allocSpec, rdlAllocSpec]; rw [hshl_new, hnew_toNat, h8]
                exact sepPure_frame_intro ⟨by omega, hnew_max, by omega, by omega, hbud.1, hbud.2⟩ (by sep_frame)) ?_
          intro newPtr; ir_abi_simp; dsimp only [allocSpec, rdlAllocSpec]; rw [hshl_new, hnew_toNat]
          refine wpOps.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (wpOps.pure_left fun ⟨hnz, hal, hva, h64⟩ => wpOps.nil ?_)
          ir_branch_bv hbr_nz
          · dsimp only [envGetList, envGet]; refine IRReaches.conseq ?_ (hblk9 newPtr)
            simp only [prostGrowPhysAfter, prostGrowSlotsAfter, Nat.lt_irrefl, ↓reduceIte]
            rw [show ptsToUninit newPtr (32 * newCap) = (ptsTo newPtr .full (prostStackBytes []) ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 (32 * ([] : List ProstStackEntry).length))
                  (32 * newCap - 32 * ([] : List ProstStackEntry).length)) by simp [prostStackBytes]]
            sep_rw [prostStackBufOwn_pos_intro block hnew_pos newPtr [] (by simp) hnew_max hnz hal hva h64]; sep_frame
          · exfalso; exact hnz (by simpa using hbr_nz)
      · have hold_pos : 0 < oldCap := Nat.pos_of_ne_zero fun hz => by simp [hz] at hbr_old0
        unfold ProstGrowBudgetOk at hbud; simp only [hold_pos, ↓reduceIte] at hbud
        conv => arg 7; simp only [ProstStackBufOwn, hold_pos, ↓reduceIte]
        refine IRReaches.conseq (Carbon.assert_pure_left (φ := es.length ≤ oldCap ∧ 32 * oldCap ≤ MAX_MALLOC_REQ ∧
            a2 ≠ 0#64 ∧ a2.toNat % 16 = 0 ∧ a2.toNat + 32 * oldCap ≤ USER_VA_LIMIT ∧ a2.toNat + 32 * oldCap ≤ 2 ^ 64) (by sep_frame))
          (IRReaches.pure_left fun ⟨hes_le_old, hold_max, hold_nz, _, _, _⟩ => ?_)
        ir_enter; ir_pure; have hlen_bs := prostStackBytes_length es
        refine wpOps_call1 (R := ptsToUninit a0 24) (spec := abiCallSpec 4 1 reallocSpec) rfl
          (by ir_abi_simp; dsimp only [reallocSpec, rdlReallocGrowSpec]; rw [hshl_new, hnew_toNat, h8, hlen_bs]
              refine sepPure_frame_intro ⟨rfl, hold_nz, by omega, by omega, by omega, by omega, by omega, hnew_max, hbud.1, hbud.2⟩ ?_
              rw [← hlen_bs]; sep_frame) ?_
        intro newPtr; ir_abi_simp; dsimp only [reallocSpec, rdlReallocGrowSpec]; rw [hshl_new, hnew_toNat, hlen_bs]
        refine wpOps.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (wpOps.pure_left fun ⟨hnz, hal, hva, h64⟩ => wpOps.nil ?_)
        ir_branch_bv hbr_nz
        · dsimp only [envGetList, envGet]; refine IRReaches.conseq ?_ (hblk9 newPtr)
          simp only [prostGrowPhysAfter, prostGrowSlotsAfter, hold_pos, ↓reduceIte]
          sep_rw [prostStackBufOwn_pos_intro block hnew_pos newPtr es (by omega) hnew_max hnz hal hva h64]; sep_frame
        · exfalso; exact hnz (by simpa using hbr_nz)

/-! ## 5. `RawVecInner::grow_amortized` (`prost` 32-Byte Element Specialization) -/

private theorem ptsToU64_zero_split32 (addr : BitVec 64) :
    ptsToU64 addr .full 0#64 =
      (Carbon.ptsToU32 addr .full 0#32 ∗ Carbon.ptsToU32 (addr + 4#64) .full 0#32) := by
  have h := Carbon.ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  simpa [ptsToU64, Carbon.ptsToU32, leBytes64, leBytes32] using h

private theorem ptsTo_24_to_uninit (addr a b c : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗ ptsToU64 (addr + 16#64) .full c) ⊢
      |==> ptsToUninit addr 24 := by
  have h8 : ∀ p v, ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := fun p v => by
    have hl : (leBytes64 v).length = 8 := by simp
    unfold ptsToU64; rw [← hl]; exact Carbon.ptsTo_uninit_of_full p (leBytes64 v)
  refine Entails.trans (Carbon.sepConj_mono (h8 addr a) (Carbon.sepConj_mono (h8 _ b) (h8 _ c))) ?_
  refine Entails.trans (Carbon.sepConj_mono Entails.rfl (Carbon.bupd_sepConj _ _)) ?_
  refine Entails.trans (Carbon.bupd_sepConj _ _) (Carbon.bupd_mono ?_)
  have h16 : (addr + 8#64) + 8#64 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [show (ptsToUninit (addr + 8#64) 8 ∗ ptsToUninit (addr + 16#64) 8) = ptsToUninit (addr + 8#64) 16 by
      rw [← h16]; exact (Carbon.ptsToUninit_add (addr := addr + 8#64) (m := 8) (n := 8) (by omega)).symm,
    show (ptsToUninit addr 8 ∗ ptsToUninit (addr + 8#64) 16) = ptsToUninit addr 24 from
      (Carbon.ptsToUninit_add (addr := addr) (m := 8) (n := 16) (by omega)).symm]
  exact Entails.rfl

private def prostFinishGrowVDecSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (oldCap newCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + Nat.max allocStackNeed reallocStackNeed
  pre := (prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es
    physAvail slotsAvail allocStackNeed reallocStackNeed).pre
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (32 * newCap)) ∗
      ProstStackBufOwn block newCap newPtr es ∗
      heap (prostGrowPhysAfter oldCap newCap physAvail)
        (prostGrowSlotsAfter oldCap newCap slotsAvail)

private theorem prostRawVecGrowCap_bounds (oldCap len : Nat) :
    4 ≤ prostRawVecGrowCap oldCap len ∧
    2 * oldCap ≤ prostRawVecGrowCap oldCap len ∧
    len + 1 ≤ prostRawVecGrowCap oldCap len := by
  unfold prostRawVecGrowCap
  exact ⟨Nat.le_max_left _ _,
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

private theorem prostRawVecOwn_intro (block : BitVec 64 → Nat → SepProp)
    (selfPtr stackPtr : BitVec 64) (cap : Nat) (es : List ProstStackEntry)
    (hbnd : selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (selfPtr + 8#64) .full stackPtr ∗
     ProstStackBufOwn block cap stackPtr es) ⊢
    ProstRawVecOwn block selfPtr cap es := by
  unfold ProstRawVecOwn
  refine Entails.trans ?_ (Carbon.sepExists_intro _ stackPtr)
  refine pure_sepConj_intro_left hbnd ?_
  sep_frame

/-- AAPCS64 contract for `RawVecInner::grow_amortized` (`prost` 32-byte specialization). -/
@[expose] def prostGrowAmortizedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap len : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    let newCap := prostRawVecGrowCap oldCap len
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = BitVec.ofNat 64 len ∧
      32 * newCap ≤ MAX_MALLOC_REQ ∧
      ProstGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    ProstRawVecOwn block selfPtr oldCap es ∗
    heap physAvail slotsAvail
  post := fun _ rb' =>
    let newCap := prostRawVecGrowCap oldCap len
    ⌜rb'.x0 = 0xffffffffffffffff#64⌝ ∗
    ProstRawVecOwn block selfPtr newCap es ∗
    heap (prostGrowPhysAfter oldCap newCap physAvail)
      (prostGrowSlotsAfter oldCap newCap slotsAvail)

theorem prostGrowAmortizedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap len : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostGrowAmortizedSpec heap block selfPtr oldCap len es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostGrowAmortizedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap len : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostGrowAmortizedSpec heap block selfPtr oldCap len es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `RawVecInner::grow_amortized` (`prost`) atom contract (`0-sorry`). -/
theorem prost_grow_amortized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (oldCap len : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl)
    (hven_fg : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id
      0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x48 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x58 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x64 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ oldPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap)
          physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id)
      ctx
      (prostGrowAmortizedSpec heap block selfPtr oldCap len es
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  let newCap := prostRawVecGrowCap oldCap len
  let gaSpec := prostGrowAmortizedSpec heap block selfPtr oldCap len es
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let callees : CalleeEnv := calleeEnvOfList pl prostRawVecGrowAmortizedMachCFG.symSigs [
    fun s => ∃ outPtr oldPtr, s = abiCallSpec 4 1
      (prostFinishGrowVDecSpec heap block outPtr oldPtr oldCap newCap es
        physAvail slotsAvail allocStackNeed reallocStackNeed)]
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom
    prostRawVecGrowAmortizedMachCFG prostRawVecGrowAmortizedHints prostRawVecGrowAmortizedIR callees
    gaSpec 2 1 (32 + Nat.max allocStackNeed reallocStackNeed)
    hcode prostRawVecGrowAmortized_decompiled prostRawVecGrowAmortized_all64 rfl rfl rfl
    (by dsimp [gaSpec, prostGrowAmortizedSpec, prostRawVecGrowAmortizedHints]; omega) {}
    (calleeAbiEnv_1 (calleeEntryOk_abi_atom rfl
      (fun r hr _ _ => by
        simp only [rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom,
          List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl; exact hven_fg)
      fun _ ⟨outPtr, oldPtr, hs⟩ => ⟨_, hs, {}, Nat.le_refl _,
        AbiCallOk.conseq (spec := prostFinishGrowSpec heap block outPtr oldPtr oldCap newCap es
            physAvail slotsAvail allocStackNeed reallocStackNeed)
          (Nat.le_refl _) (fun _ => Entails.rfl)
          (fun _ rb' => by
            dsimp only [prostFinishGrowSpec, prostFinishGrowVDecSpec]
            exact Carbon.sepExists_intro (fun p => ptsToU64 outPtr .full 0#64 ∗
              ptsToU64 (outPtr + 8#64) .full p ∗
              ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (32 * newCap)) ∗
              ProstStackBufOwn block newCap p es ∗
              heap (prostGrowPhysAfter oldCap newCap physAvail)
                (prostGrowSlotsAfter oldCap newCap slotsAvail)) rb'.x0)
          (prost_finish_grow_atom_ok heap block outPtr oldPtr oldCap newCap es
            physAvail slotsAvail allocStackNeed reallocStackNeed
            hcode_fg hven_realloc hven_shim hven_alloc hshim halloc (hrealloc oldPtr))⟩)) ?_
  apply irFnOk_abi2; intro ab a0 a1
  dsimp only [gaSpec, prostGrowAmortizedSpec, abiCallPost, regsOfArgs_2, prostRawVecGrowAmortizedIR, allocasUninit]
  rw [Carbon.sepConj_assoc]
  refine IRReaches.pure_left fun ⟨hx0, hx1, hnew_max, hbud⟩ => ?_
  subst hx0 hx1; unfold ProstRawVecOwn
  refine IRReaches.conseq
    (Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)))
    (IRReaches.exists_left fun oldPtr =>
      IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _))
        (IRReaches.pure_left fun hself16 => ?_))
  refine IRReaches.conseq (P' := ptsToUninit (ab 0) 24 ∗
      (ptsToU64 a0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (a0 + 8#64) .full oldPtr ∗
        ProstStackBufOwn block oldCap oldPtr es ∗ heap physAvail slotsAvail)) (by sep_perm) ?_
  refine IRReaches.ptsToUninit_va_bound (by omega) fun hout_va => ?_
  have hout24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by have : USER_VA_LIMIT ≤ 2 ^ 64 := (by decide); omega
  have hm := max_malloc_req_eq
  obtain ⟨hge4, hdbl, hsucc⟩ := prostRawVecGrowCap_bounds oldCap len
  have hnew_eq :
      (let dbl := BitVec.ofNat 64 oldCap <<< 1
       let m1 := if ConditionHolds .LS (Carbon.subPState (BitVec.ofNat 64 len + 1#64) dbl) = true
                 then dbl else BitVec.ofNat 64 len + 1#64
       if ConditionHolds .HI (Carbon.subPState m1 4#64) = true then m1
       else BitVec.zeroExtend 64 4#32) = BitVec.ofNat 64 newCap := by
    have hdbl_bv : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : oldCap * 2 ^ 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 2 * oldCap < 2 ^ 64)]; omega
    have hsucc_bv : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    dsimp only; rw [show BitVec.zeroExtend 64 4#32 = BitVec.ofNat 64 4 from rfl, hdbl_bv, hsucc_bv]; ir_bv
    split <;> split <;> (
      rename_i h1 h2
      simp only [BitVec.toNat_ofNat, decide_eq_true_eq,
        Nat.mod_eq_of_lt (by omega : len + 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 * oldCap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : (4 : Nat) < 2 ^ 64)] at h1 h2
      exact congrArg (BitVec.ofNat 64) (by
        by_cases hA : 2 * oldCap ≤ len + 1 <;>
          simp only [newCap, prostRawVecGrowCap, Nat.max_def, hA, ↓reduceIte] <;> split <;> omega))
  ir_enter; ir_steps
  refine wpOps_call1
    (R := ptsToU64 a0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (a0 + 8#64) .full oldPtr)
    (spec := abiCallSpec 4 1 (prostFinishGrowVDecSpec heap block (ab 0) oldPtr
      oldCap newCap es physAvail slotsAvail allocStackNeed reallocStackNeed))
    ⟨ab 0, oldPtr, rfl⟩
    (by ir_abi_simp; dsimp only [prostFinishGrowVDecSpec, prostFinishGrowSpec]
        exact sepPure_frame_intro ⟨rfl, hout24, rfl, rfl, hnew_eq, by omega, by omega, hnew_max, hbud⟩ (by sep_frame)) ?_
  intro _; ir_abi_simp; dsimp only [prostFinishGrowVDecSpec]; ir_exists newPtr
  rw [ptsToU64_zero_split32 (ab 0)]; ir_steps; ir_branch_bv hbr
  · ir_enter
    repeat ir_step_mem
    refine wpOps.conseq (Q := (|==> ptsToUninit (ab 0) 24) ∗
        (ptsToU64 a0 .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (a0 + 8#64) .full newPtr ∗
         ProstStackBufOwn block newCap newPtr es ∗
         heap (prostGrowPhysAfter oldCap newCap physAvail) (prostGrowSlotsAfter oldCap newCap slotsAvail)))
      (by rw [hnew_eq]; sep_rw [Entails.of_eq (ptsToU64_zero_split32 (ab 0)).symm]
          exact Entails.trans (by sep_perm)
            (Carbon.sepConj_mono (ptsTo_24_to_uninit (ab 0) 0#64 newPtr (BitVec.ofNat 64 (32 * newCap))) Entails.rfl)) ?_
    ir_bupd; apply wpOps_nil_ret_intro
    dsimp only [envGetList, envGet, prostRawVecGrowAmortizedIR, allocasUninit]
    refine sepPure_frame_intro rfl ?_
    sep_rw [prostRawVecOwn_intro block a0 newPtr newCap es hself16]; unfold ProstRawVecOwn; sep_frame
  · exfalso; simp at hbr

/-! ## 6. `RawVec<(&str, &str)>::grow_one` (`prost`) -/

/-- AAPCS64 contract for `alloc::raw_vec::RawVec<(&str, &str)>::grow_one` (`prost`). -/
@[expose] def prostRawVecGrowOneSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    let newCap := prostRawVecGrowOneCap oldCap
    ⌜rb.x0 = selfPtr ∧
      32 * newCap ≤ MAX_MALLOC_REQ ∧
      ProstGrowBudgetOk oldCap newCap physAvail slotsAvail⌝ ∗
    ProstRawVecOwn block selfPtr oldCap es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let newCap := prostRawVecGrowOneCap oldCap
    ProstRawVecOwn block selfPtr newCap es ∗
    heap (prostGrowPhysAfter oldCap newCap physAvail)
      (prostGrowSlotsAfter oldCap newCap slotsAvail)

theorem prostRawVecGrowOneSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostRawVecGrowOneSpec heap block selfPtr oldCap es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostRawVecGrowOneSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (oldCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostRawVecGrowOneSpec heap block selfPtr oldCap es
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `RawVec<(&str, &str)>::grow_one` (`prost`) atom contract (`0-sorry`). -/
theorem prost_raw_vec_grow_one_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (oldCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom pl)
    (hcode_ga : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl)
    (hven_ga : pl.veneerAt
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id
      0x0c = none)
    (hven_fg : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id
      0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x48 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x58 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x64 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ oldPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap)
          physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id)
      ctx
      (prostRawVecGrowOneSpec heap block selfPtr oldCap es
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [prostRawVecGrowOneSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hnew_max, hbud⟩ => ?_
  subst hx0
  have hex_raw : ProstRawVecOwn block rb.x0 oldCap es =
      (∃ₛ stackPtr : BitVec 64,
        ⌜rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (rb.x0 + 8#64) .full stackPtr ∗
        ProstStackBufOwn block oldCap stackPtr es) := rfl
  rw [hex_raw]
  refine reaches_pull_exists_4 fun oldPtr => ?_
  apply Reaches.assert_pure (φ := rb.x0.toNat + 16 ≤ 2 ^ 64) (by sep_frame)
  intro hself16
  sym_stack_alloc 16
  sym_steps
  sep_rw [prostRawVecOwn_intro block rb.x0 oldPtr oldCap es hself16]
  have hcap_self := prostRawVecGrowCap_self oldCap
  have hmax_ga : 32 * prostRawVecGrowCap oldCap oldCap ≤ MAX_MALLOC_REQ := by
    rw [hcap_self]; exact hnew_max
  have hbud_ga : ProstGrowBudgetOk oldCap (prostRawVecGrowCap oldCap oldCap) physAvail slotsAvail := by
    rw [hcap_self]; exact hbud
  have hga := prost_grow_amortized_atom_ok heap block rb.x0 oldCap oldCap es
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hcode_ga hcode_fg hven_fg hven_realloc hven_shim hven_alloc hshim halloc hrealloc
  sym_call hga
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0xffffffffffffffff#64) (by sep_frame)
  intro hx0_ret
  rw [hx0_ret]
  sym_steps
  sym_stack_free
  rw [hcap_self]
  sym_ret

/-- Symbol-addressed `AbiCallOk` contract for `RawVec<(&str, &str)>::grow_one` (`0-sorry`). -/
theorem prost_raw_vec_grow_one_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (oldCap : Nat) (es : List ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr prostRawVecGrowOneSym =
      pl.atomAddr
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom pl)
    (hcode_ga : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom pl)
    (hven_ga : pl.veneerAt
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecTReBN_EE8grow_oneCslxaXlBbp2xk_5prostAtom.id
      0x0c = none)
    (hven_fg : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCslxaXlBbp2xk_5prostAtom.id
      0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x48 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x58 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCslxaXlBbp2xk_5prostAtom.id
      0x64 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block physAvail slotsAvail allocStackNeed))
    (hrealloc : ∀ oldPtr : BitVec 64,
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec heap block oldPtr (prostStackBytes es) (32 * oldCap)
          physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
      (prostRawVecGrowOneSpec heap block selfPtr oldCap es
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact prost_raw_vec_grow_one_atom_ok heap block selfPtr oldCap es
    physAvail slotsAvail allocStackNeed reallocStackNeed
    hcode hcode_ga hcode_fg hven_ga hven_fg hven_realloc hven_shim hven_alloc hshim halloc hrealloc

/-! ## 7. `prost::error::DecodeError::push` -/

private theorem prostStackBufOwn_len_le {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {es : List ProstStackEntry} :
    ProstStackBufOwn block cap ptr es ⊢ ⌜es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ⌝ := by
  unfold ProstStackBufOwn
  by_cases hpos : 0 < cap
  · simp only [hpos, ↓reduceIte]
    refine Carbon.pure_sepConj_elim_left fun h => ?_
    have hle : es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ := ⟨h.1, h.2.1⟩
    sep_frame
  · simp only [hpos, ↓reduceIte]
    rw [← Carbon.sepConj_emp (⌜es = [] ∧ ptr ≠ 0#64⌝)]
    refine Carbon.pure_sepConj_elim_left fun ⟨heq, _⟩ => ?_
    subst heq
    have hle : ([] : List ProstStackEntry).length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ := by
      have hm := max_malloc_req_eq; simp; omega
    sep_frame

private theorem split_uninit_entry32 (addr : BitVec 64) {cap len : Nat}
    (hlt : len < cap) (h64 : 32 * cap ≤ 2 ^ 64) :
    ptsToUninit addr (32 * cap - 32 * len) =
      (ptsToUninit addr 16 ∗
       ptsToUninit (addr + 16#64) 16 ∗
       ptsToUninit (addr + 32#64) (32 * cap - 32 * (len + 1))) := by
  have h1 : 32 * cap - 32 * len = 16 + (16 + (32 * cap - 32 * (len + 1))) := by omega
  rw [h1, Carbon.ptsToUninit_add (by omega), Carbon.ptsToUninit_add (by omega)]
  have ha : (addr + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = addr + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  have hb : BitVec.ofNat 64 16 = 16#64 := rfl
  rw [ha, hb]

private theorem merge_pushed_entry (stackPtr : BitVec 64) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (hno_wrap : stackPtr.toNat + 32 * (es.length + 1) ≤ 2 ^ 64) :
    (ptsTo stackPtr .full (prostStackBytes es) ∗
     (ptsTo (stackPtr + BitVec.ofNat 64 (32 * es.length)) .full (leBytes64 entry.msgPtr ++ leBytes64 entry.msgLen) ∗
      ptsTo ((stackPtr + BitVec.ofNat 64 (32 * es.length)) + 16#64) .full (leBytes64 entry.fieldPtr ++ leBytes64 entry.fieldLen))) =
    ptsTo stackPtr .full (prostStackBytes (es ++ [entry])) := by
  have h12 := (Carbon.ptsTo_append (addr := stackPtr + BitVec.ofNat 64 (32 * es.length)) (dq := .full)
    (bs1 := leBytes64 entry.msgPtr ++ leBytes64 entry.msgLen) (bs2 := leBytes64 entry.fieldPtr ++ leBytes64 entry.fieldLen) (by simp)).symm
  rw [show (leBytes64 entry.msgPtr ++ leBytes64 entry.msgLen).length = 16 by simp] at h12
  change _ = ptsTo (stackPtr + BitVec.ofNat 64 (32 * es.length)) .full _ at h12; rw [h12]
  rw [show (leBytes64 entry.msgPtr ++ leBytes64 entry.msgLen) ++ (leBytes64 entry.fieldPtr ++ leBytes64 entry.fieldLen) =
        prostStackEntryBytes entry by simp [prostStackEntryBytes, List.append_assoc]]
  have h012 := (Carbon.ptsTo_append (addr := stackPtr) (dq := .full) (bs1 := prostStackBytes es)
    (bs2 := prostStackEntryBytes entry) (by rw [prostStackBytes_length, prostStackEntryBytes_length]; omega)).symm
  rw [prostStackBytes_length] at h012; rw [h012, ← prostStackBytes_append_singleton]

/-- AAPCS64 contract for `prost::error::DecodeError::push(&mut self, description, field)`:
appends `(msgPtr, msgLen, fieldPtr, fieldLen)` to `self.inner.stack`, growing `self.inner.stack`
via `RawVec::grow_one` iff `es.length = cap`. -/
@[expose] def prostDecodeErrorPushSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max allocStackNeed reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧
      rb.x1 = entry.msgPtr ∧
      rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧
      rb.x4 = entry.fieldLen ∧
      ProstPushBudgetOk cap es.length physAvail slotsAvail⌝ ∗
    ptsToU64 selfPtr dq boxPtr ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes cap es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToU64 selfPtr dq boxPtr ∗
    ProstDecodeErrorInnerOwn block boxPtr kindBytes
      (prostPushCapAfter cap es.length) (es ++ [entry]) ∗
    heap (prostPushPhysAfter cap es.length physAvail)
      (prostPushSlotsAfter cap es.length slotsAvail)

theorem prostDecodeErrorPushSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostDecodeErrorPushSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64) (dq : Dfrac)
    (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat) :
    (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
      physAvail slotsAvail allocStackNeed reallocStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `prost::error::DecodeError::push` atom contract (`0-sorry`). -/
theorem prost_decode_error_push_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom pl)
    (hven_grow : pl.veneerAt
      rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id 0x68 = none)
    (hgrow : AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
      (prostRawVecGrowOneSpec heap block boxPtr cap es
        physAvail slotsAvail allocStackNeed reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id)
      ctx
      (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  let growSpec := prostRawVecGrowOneSpec heap block boxPtr cap es
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let pushSpec := prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
    physAvail slotsAvail allocStackNeed reallocStackNeed
  let callees : CalleeEnv :=
    calleeEnvOfList pl prostDecodeErrorPushMachCFG.symSigs [fun s => s = abiCallSpec 1 0 growSpec]
  refine liftFnAtom_abi_sound_withMaxCalleeStack
    rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom
    prostDecodeErrorPushMachCFG prostDecodeErrorPushHints prostDecodeErrorPushIR callees
    pushSpec 5 0 (112 + Nat.max allocStackNeed reallocStackNeed)
    hcode prostDecodeErrorPush_decompiled prostDecodeErrorPush_all64 rfl rfl rfl
    (by dsimp [pushSpec, prostDecodeErrorPushSpec, prostDecodeErrorPushHints]; omega) {}
    (calleeAbiEnv_1 (calleeEntryOk_abi rfl
      (fun r hr _ _ => by
        simp only [rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom, List.mem_cons,
          List.not_mem_nil, or_false] at hr; rcases hr with rfl; exact hven_grow)
      fun _ hs => ⟨growSpec, hs, {}, Nat.le_refl _, hgrow⟩)) ?_
  apply irFnOk_abi5; intro ab a0 a1 a2 a3 a4
  apply irReaches_noAllocas rfl
  dsimp only [pushSpec, prostDecodeErrorPushSpec, abiCallPost, regsOfArgs_5]
  refine IRReaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩ => ?_
  subst hx0 hx1 hx2 hx3 hx4
  have hm := max_malloc_req_eq
  conv => arg 7; unfold ProstDecodeErrorInnerOwn; rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right]
  refine IRReaches.exists_left fun stackPtr =>
    IRReaches.conseq (Entails.trans (Entails.of_eq (Carbon.sepConj_comm _ _))
      (Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (Entails.of_eq (Carbon.sepConj_assoc _ _ _))))
      (IRReaches.pure_left fun ⟨hbox_nz, hbox_al, hbox_va, hbox_64, hkind48⟩ =>
        IRReaches.conseq (Carbon.assert_pure_left (φ := es.length ≤ cap ∧ 32 * cap ≤ MAX_MALLOC_REQ)
          (by sep_rw [prostStackBufOwn_len_le]; sep_frame))
          (IRReaches.pure_left fun ⟨hes_le_cap, hcap_max0⟩ => ?_))
  have hblk1 : ∀ (curCap : Nat) (sPtr : BitVec 64) (phys' slots' : Nat),
      curCap = prostPushCapAfter cap es.length → phys' = prostPushPhysAfter cap es.length physAvail →
      slots' = prostPushSlotsAfter cap es.length slotsAvail → es.length < curCap →
      IRReaches prostDecodeErrorPushIR callees ab
        (abiCallPost pushSpec [.i64 a0, .i64 entry.msgPtr, .i64 entry.msgLen,
          .i64 entry.fieldPtr, .i64 entry.fieldLen] 0)
        1 [.i64 boxPtr, .i64 (BitVec.ofNat 64 es.length),
           .i64 entry.msgPtr, .i64 entry.msgLen, .i64 entry.fieldPtr, .i64 entry.fieldLen]
        (ptsToU64 a0 dq boxPtr ∗ ptsToU64 boxPtr .full (BitVec.ofNat 64 curCap) ∗
          ptsToU64 (boxPtr + 8#64) .full sPtr ∗ ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
          ptsTo (boxPtr + 24#64) .full kindBytes ∗ block boxPtr 72 ∗
          ProstStackBufOwn block curCap sPtr es ∗ heap phys' slots') := by
    intro curCap sPtr phys' slots' hcap_eq hphys_eq hslots_eq hlt_cur
    have hcur_pos : 0 < curCap := by omega
    conv => arg 7; simp only [ProstStackBufOwn, hcur_pos, ↓reduceIte]
    refine IRReaches.conseq (Carbon.assert_pure_left
        (φ := es.length ≤ curCap ∧ 32 * curCap ≤ MAX_MALLOC_REQ ∧ sPtr ≠ 0#64 ∧
          sPtr.toNat % 16 = 0 ∧ sPtr.toNat + 32 * curCap ≤ USER_VA_LIMIT ∧ sPtr.toNat + 32 * curCap ≤ 2 ^ 64)
        (by sep_frame))
      (IRReaches.pure_left fun ⟨_, hcur_max, hstk_nz, hstk_al, hstk_va, hstk_64⟩ => ?_)
    have hshl_es := shl5_eq_mul32_of_le_max (n := es.length) (by omega)
    rw [split_uninit_entry32 (sPtr + BitVec.ofNat 64 (32 * es.length)) hlt_cur (by omega), ← hshl_es]
    ir_enter; ir_steps; ir_ret
    dsimp only [abiCallPost, pushSpec, prostDecodeErrorPushSpec, regsOfArgs_5]
    rw [hshl_es,
      show BitVec.ofNat 64 es.length + 1#64 = BitVec.ofNat 64 (es ++ [entry]).length by
        simp only [List.length_append, List.length_singleton]; apply BitVec.eq_of_toNat_eq; simp,
      show (sPtr + BitVec.ofNat 64 (32 * es.length)) + 32#64 = sPtr + BitVec.ofNat 64 (32 * (es ++ [entry]).length) by
        simp only [List.length_append, List.length_singleton, BitVec.add_assoc]
        apply congrArg (sPtr + ·); apply BitVec.eq_of_toNat_eq; simp; omega,
      show 32 * curCap - 32 * (es.length + 1) = 32 * curCap - 32 * (es ++ [entry]).length by simp,
      ← hcap_eq, ← hphys_eq, ← hslots_eq]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (sPtr + BitVec.ofNat 64 (32 * es.length)) entry.msgPtr entry.msgLen).symm,
      Entails.of_eq (ptsToU64_pair_eq (sPtr + BitVec.ofNat 64 (32 * es.length) + 16#64) entry.fieldPtr entry.fieldLen).symm,
      Entails.of_eq (merge_pushed_entry sPtr es entry (by omega)),
      prostStackBufOwn_pos_intro block hcur_pos sPtr (es ++ [entry]) (by simp; omega) hcur_max hstk_nz hstk_al hstk_va hstk_64,
      prostDecodeErrorInnerOwn_intro block boxPtr sPtr kindBytes curCap (es ++ [entry]) hbox_nz hbox_al hbox_va hbox_64 hkind48]
    change _ ⊢ ptsToU64 a0 dq boxPtr ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes curCap (es ++ [entry]) ∗ heap phys' slots'
    sep_frame
  ir_enter; ir_steps
  ir_branch_bv hbr_eq
  · have hlt_false : ¬ (es.length < cap) := fun hlt => by
      have h := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : es.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at h; omega
    have hes_eq : es.length = cap := by omega
    unfold ProstPushBudgetOk at hbud; simp only [hlt_false, ↓reduceIte] at hbud
    ir_enter; ir_pure
    refine wpOps_call0
      (R := ptsToU64 a0 dq boxPtr ∗ ptsToU64 (boxPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
        ptsTo (boxPtr + 24#64) .full kindBytes ∗ block boxPtr 72)
      (spec := abiCallSpec 1 0 growSpec) rfl
      (by ir_abi_simp; dsimp only [growSpec, prostRawVecGrowOneSpec]
          refine sepPure_frame_intro ⟨rfl, hbud.1, hbud.2⟩ ?_
          sep_rw [prostRawVecOwn_intro block boxPtr stackPtr cap es (by omega)]; sep_frame) ?_
    ir_abi_simp; dsimp only [growSpec, prostRawVecGrowOneSpec, ProstRawVecOwn]
    refine wpOps.conseq
      (Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (Entails.of_eq (Carbon.sepExists_sepConj_left _ _)))
      (wpOps.exists_left fun newPtr => wpOps.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _))
        (wpOps.pure_left fun _ => ?_))
    ir_steps
    have hge4 : 4 ≤ prostRawVecGrowOneCap cap := Nat.le_max_left _ _
    have hge2 : 2 * cap ≤ prostRawVecGrowOneCap cap := Nat.le_max_right _ _
    exact IRReaches.conseq (by sep_perm)
      (hblk1 (prostRawVecGrowOneCap cap) newPtr
        (prostGrowPhysAfter cap (prostRawVecGrowOneCap cap) physAvail)
        (prostGrowSlotsAfter cap (prostRawVecGrowOneCap cap) slotsAvail)
        (by simp [prostPushCapAfter, hlt_false]) (by simp [prostPushPhysAfter, hlt_false])
        (by simp [prostPushSlotsAfter, hlt_false]) (by omega))
  · have hlt : es.length < cap := Nat.lt_of_le_of_ne hes_le_cap fun heq => by simp [heq] at hbr_eq
    exact IRReaches.conseq (by sep_perm)
      (hblk1 cap stackPtr physAvail slotsAvail (by simp [prostPushCapAfter, hlt])
        (by simp [prostPushPhysAfter, hlt]) (by simp [prostPushSlotsAfter, hlt]) hlt)

/-- Symbol-addressed `AbiCallOk` contract for `prost::error::DecodeError::push` (`0-sorry`). -/
theorem prost_decode_error_push_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry)
    (physAvail slotsAvail allocStackNeed reallocStackNeed : Nat)
    (hsym : pl.symAddr prostDecodeErrorPushSym =
      pl.atomAddr rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom pl)
    (hven_grow : pl.veneerAt
      rNvMNtCslxaXlBbp2xk_5prost5errorNtB2_11DecodeError4pushAtom.id 0x68 = none)
    (hgrow : AbiCallOk onExit (pl.symAddr prostRawVecGrowOneSym) ctx
      (prostRawVecGrowOneSpec heap block boxPtr cap es
        physAvail slotsAvail allocStackNeed reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr prostDecodeErrorPushSym) ctx
      (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
        physAvail slotsAvail allocStackNeed reallocStackNeed) := by
  rw [hsym]
  exact prost_decode_error_push_atom_ok heap block selfPtr dq boxPtr kindBytes cap es entry
    physAvail slotsAvail allocStackNeed reallocStackNeed hcode hven_grow hgrow

end LibsignalBinary.Proofs.Wire.Prost
