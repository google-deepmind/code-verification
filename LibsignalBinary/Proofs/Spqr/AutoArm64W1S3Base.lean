/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# Unified Allocator & Canonical-Budget Foundation for SPQR Protobuf Merge (`AutoArm64W1S3Base`)

Provides:
1. Two-mode budget accounting (`BudgetMode := linear | canon`), generic exact canonical trace &
   cost evaluators (`mergeLoopCanon`, `mergeMsgCanon`), and unified `LoopBudgetU` combinators that
   degenerate by `rfl` to linear `LoopBudget` at `.linear` and discharge all unreachable error,
   unknown-tag, and overwrite branches at `.canon`.
2. Capacity/freshness ownership predicates (`ZeroCapByteVecOwn`, `MaybeZeroCapByteVecOwn`,
   `ExactNestedByteVecOwn`, `MaybeExactNestedByteVecOwn`, and flex struct wrappers) that are
   `rfl`-identical to standard `Spqr*Own` predicates at `false`.
3. Parametric `bytes::merge` (`SpqrBytesFromVecDepsU`, `spqrVecU8ReserveUnifiedSpec`,
   `prostBytesMergeUnifiedSpec`), `RawVec<Vec<u8>>::grow_one` (`nestedByteVecGrowOneSpecU`), and
   `SpqrProtoCodecDepsU` + sub-cursor wrappers instantiated by both `MallocngIface` (`.linear`) and
   pooled `DeserHeap0` (`.canon`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_emp emp_sepConj sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left ptsTo_append ptsTo_uninit_of_full
  bupd_frame_l bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator EpochDirectionPB
  PolynomialDecoder PolynomialEncoder pbToProtoPolyDecoder pbToProtoPolyEncoder V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeVarint_length_lt
  decodeKey_length_lt mergeLoopBin mergeMessageBin mergeLoopBin_fuel
  mergeMessageBin_eq_proto_mergeMessage)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry ProstDecodeErrorInnerOwn
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  prostDecodeErrorFromSpec prostDecodeErrorPushSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extGrowOneVecU8Sym extBytesFromVecSym
  extProstDecodeErrorFromSym extProstDecodeErrorPushSym
  SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn EpochDirectionPBOwn ProtoPolyDecoderOwn ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  PolynomialDecoderPBOwn PolynomialEncoderPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn UnchunkedCt1SentPBOwn
  UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn
  UnchunkedHeaderReceivedPBOwn UnchunkedCt1SentEkReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstKindNonOwning
  ProstDecodeErrOwn prostDecodeVarintSpec prostSkipFieldSpec prostBytesMergeSpec
  prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (SpqrBytesFromVecDeps
  spqrBytesFromVecEmptySpec spqrBytesFromVecEvenSpec spqrBytesDropEmptySpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  ProstSubCursorOwn prostSubCursorOwn_split prostSubCursorOwn_advance prostSubCursorOwn_rejoin_ptsTo
  prostErrStepPhys prostErrStepSlots malloc_72_le_step prostDecodeErrOwn_of_from
  prostPushBudget_of_step prostDecodeErrOwn_of_push mergePhysNeed mergeSlotsNeed
  spqrByteVecSliceOwn_append_singleton)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (SpqrProtoCodecDeps LoopBudget loopBudget_init
  loopBudget_exit_ok loopBudget_err_direct mergeLoopBin_limit_le_of_some loopBudget_step_ok
  loopBudget_step_err mergeMessage_of_bin_none mergeMessage_of_bin_some
  freeBlockNoRefundSpec prostErrFromUninitSpec prostErrPushWrapSpec
  subDecodeVarintSpec subSkipFieldSpec subBytesMergeSpec subMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (loopBudget_has_step mergeMessageBin_of_loop
  loop_err_of_eof loop_exit_ok loop_err_of_dk loop_err_of_field loop_ok_of_field)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (bytesFreshPoolPhys bytesFreshPoolSlots6400
  polyCapAt polyGrowStepPhys polyGrowStepSlots6400)

/-! ## 1. Two-Mode Budget Accounting & Generic Canonical Loop Evaluator -/

/-- Accounting mode shared by unified `ProtoMerge*` and `ProtoDecodeState*` proofs:
- `.linear`: worst-case `O(bs.length)` accounting on `MallocngIface` covering all error/skip paths;
- `.canon`: exact per-field pooled accounting on `DeserHeap0` over canonical wire inputs. -/
inductive BudgetMode where
  | linear
  | canon
  deriving DecidableEq

/-- Canonical step-by-step evaluator mirroring `mergeLoopBin` while validating every field transition
with `stepCanon : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)` and
accumulating exact `(phys, slots)` pool costs. -/
@[expose] def mergeLoopCanon {M F : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (stepCanon : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)) :
    Nat → F → M → List (BitVec 8) → Nat → Nat → Option (F × Nat × Nat)
  | fuel, curF, curM, cur, limit, depth' =>
    if cur.length ≤ limit then
      if cur.length == limit then some (curF, 0, 0) else none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match (decodeKey cur).toOption with
        | none => none
        | some ((tag, wt), rest) =>
          match stepCanon curF curM tag wt rest with
          | none => none
          | some (nextF, cp, cs) =>
            match (mf curM tag wt rest depth').toOption with
            | none => none
            | some (nextM, rest') =>
              match mergeLoopCanon mf stepCanon fuel' nextF nextM rest' limit depth' with
              | none => none
              | some (finF, rp, rs) => some (finF, cp + rp, cs + rs)

/-- Canonical length-delimited message evaluator returning `some (finalF, totalPhys, totalSlots)`
iff `wt = .lengthDelimited`, `depth ≥ 1`, length varint decodes cleanly with `len ≤ rest0.length`,
and `mergeLoopCanon` succeeds over the delimited payload. -/
@[expose] def mergeMsgCanon {M F : Type}
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (stepCanon : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat))
    (wt : WireType) (f0 : F) (m0 : M) (bs : List (BitVec 8)) (depth : Nat) :
    Option (F × Nat × Nat) :=
  if wt != .lengthDelimited then none
  else if depth = 0 then none
  else
    match (decodeVarint bs).toOption with
    | none => none
    | some (len, rest0) =>
      if rest0.length < len.toNat then none
      else mergeLoopCanon mf stepCanon len.toNat f0 m0 rest0 (rest0.length - len.toNat) (depth - 1)

theorem mergeLoopCanon_limit_le_of_some {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {fuel : Nat} {f finF : F} {m : M} {cur : List (BitVec 8)} {limit depth' cp cs : Nat}
    (h : mergeLoopCanon mf sc fuel f m cur limit depth' = some (finF, cp, cs)) :
    limit ≤ cur.length := by
  rw [mergeLoopCanon.eq_def] at h
  by_cases hle : cur.length ≤ limit
  · simp only [hle, ↓reduceIte] at h
    rcases heq : (cur.length == limit) with _ | _
    · simp [heq] at h
    · have := beq_iff_eq.mp heq; omega
  · omega

theorem mergeLoopCanon_fuel {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d)) :
    ∀ (n : Nat) (cur : List (BitVec 8)) (limit f1 f2 : Nat) (curF : F) (curM : M) (depth' : Nat),
      cur.length - limit ≤ n → cur.length - limit ≤ f1 → cur.length - limit ≤ f2 →
      mergeLoopCanon mf sc f1 curF curM cur limit depth' =
        mergeLoopCanon mf sc f2 curF curM cur limit depth'
  | 0, cur, limit, f1, f2, curF, curM, depth', hn, _, _ => by
    rw [mergeLoopCanon.eq_def, mergeLoopCanon.eq_def]
    simp [show cur.length ≤ limit by omega]
  | n + 1, cur, limit, f1, f2, curF, curM, depth', hn, hf1, hf2 => by
    by_cases hle : cur.length ≤ limit
    · rw [mergeLoopCanon.eq_def, mergeLoopCanon.eq_def]; simp [hle]
    · obtain ⟨f1', rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
      obtain ⟨f2', rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
      rw [mergeLoopCanon.eq_def, mergeLoopCanon.eq_def]
      simp only [hle, ↓reduceIte]
      rcases hdk : decodeKey cur with _ | ⟨⟨tag, wt⟩, rest⟩
      · simp [Except.toOption]
      · simp only [Except.toOption]
        rcases hsc : sc curF curM tag wt rest with _ | ⟨nextF, cp, cs⟩
        · rfl
        · dsimp only
          rcases hstep : mf curM tag wt rest depth' with _ | ⟨nextM, rest'⟩
          · simp
          · simp only
            have hlt1 := decodeKey_length_lt hdk
            have hle2 := (hmf curM tag wt depth').length_le hstep
            rw [mergeLoopCanon_fuel hmf n rest' limit f1' f2' nextF nextM depth'
              (by omega) (by omega) (by omega)]

theorem mergeLoopCanon_step_some {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {curF nextF finF : F} {curM nextM : M} {cur rest rest' : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {limit depth' cp cs rp rs : Nat}
    (hgt : limit < cur.length)
    (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hsc : sc curF curM tag wt_f rest = some (nextF, cp, cs))
    (hstep : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hnext : mergeLoopCanon mf sc (rest'.length - limit) nextF nextM rest' limit depth' =
      some (finF, rp, rs)) :
    mergeLoopCanon mf sc (cur.length - limit) curF curM cur limit depth' =
      some (finF, cp + rp, cs + rs) := by
  have hlt1 := decodeKey_length_lt hdk
  have hle2 := (hmf curM tag wt_f depth').length_le hstep
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def]
  simp only [show ¬ (cur.length ≤ limit) by omega, ↓reduceIte, hdk, hsc, hstep, Except.toOption]
  rw [mergeLoopCanon_fuel hmf (rest'.length - limit) rest' limit f' (rest'.length - limit)
    nextF nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _), hnext]

theorem mergeLoopCanon_to_bin {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)} :
    ∀ (fuel : Nat) (curF finF : F) (curM : M) (cur : List (BitVec 8)) (limit depth' cp cs : Nat),
      mergeLoopCanon mf sc fuel curF curM cur limit depth' = some (finF, cp, cs) →
      ∃ mFinal, mergeLoopBin mf fuel curM cur limit depth' = some mFinal
  | fuel, curF, finF, curM, cur, limit, depth', cp, cs, h => by
    rw [mergeLoopCanon.eq_def] at h
    rw [mergeLoopBin.eq_def]
    by_cases hle : cur.length ≤ limit
    · simp only [hle, ↓reduceIte] at h ⊢
      by_cases heq : cur.length = limit
      · exact ⟨curM, by simp [heq]⟩
      · simp [heq] at h
    · simp only [hle, ↓reduceIte] at h ⊢
      cases fuel with
      | zero => nomatch h
      | succ fuel' =>
        rcases hdk : (decodeKey cur).toOption with _ | ⟨⟨tag, wt⟩, rest⟩
        · simp [hdk] at h
        · simp only [hdk] at h ⊢
          rcases hsc : sc curF curM tag wt rest with _ | ⟨nextF, c1, s1⟩
          · simp [hsc] at h
          · simp only [hsc] at h
            rcases hstep : (mf curM tag wt rest depth').toOption with _ | ⟨nextM, rest'⟩
            · simp [hstep] at h
            · simp only [hstep] at h ⊢
              rcases hrec : mergeLoopCanon mf sc fuel' nextF nextM rest' limit depth' with
                _ | ⟨f', rp, rs⟩
              · simp [hrec] at h
              · exact mergeLoopCanon_to_bin fuel' nextF f' nextM rest' limit depth' rp rs hrec

/-- Unified message physical-byte need: `mergePhysNeed` at `.linear` (by `rfl`), exact canonical
cost at `.canon`. -/
@[expose] def msgPhysNeedU {M F : Type} (mode : BudgetMode)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat))
    (C E k : Nat) (wt : WireType) (f0 : F) (m0 : M) (bs : List (BitVec 8)) (depth : Nat) : Nat :=
  match mode with
  | .linear => mergePhysNeed mf C E k wt m0 bs depth
  | .canon =>
    match mergeMsgCanon mf sc wt f0 m0 bs depth with
    | some (_, p, _) => p
    | none => 0

/-- Unified message slot need: `mergeSlotsNeed` at `.linear` (by `rfl`), exact canonical cost at
`.canon`. -/
@[expose] def msgSlotsNeedU {M F : Type} (mode : BudgetMode)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat))
    (C E k : Nat) (wt : WireType) (f0 : F) (m0 : M) (bs : List (BitVec 8)) (depth : Nat) : Nat :=
  match mode with
  | .linear => mergeSlotsNeed mf C E k wt m0 bs depth
  | .canon =>
    match mergeMsgCanon mf sc wt f0 m0 bs depth with
    | some (_, _, s) => s
    | none => 0

/-- Unified loop budget invariant (`LoopBudget ∧ LoopBudget` at `.linear`, exact canonical remaining
cost invariant at `.canon`). -/
@[expose] def LoopBudgetU {M F : Type} (mode : BudgetMode)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat))
    (Cp Ep Cs Es k physAvail slotsAvail : Nat)
    (f0 : F) (m0 : M) (bs0 : List (BitVec 8)) (depth : Nat)
    (curF : F) (curM : M) (cur : List (BitVec 8)) (limit depth' curPhys curSlots : Nat) : Prop :=
  match mode with
  | .linear =>
    LoopBudget mf Cp Ep k physAvail m0 bs0 depth curM cur limit depth' curPhys ∧
    LoopBudget mf Cs Es k slotsAvail m0 bs0 depth curM cur limit depth' curSlots
  | .canon =>
    ∃ finF totP totS remP remS,
      mergeMsgCanon mf sc .lengthDelimited f0 m0 bs0 depth = some (finF, totP, totS) ∧
      mergeLoopCanon mf sc (cur.length - limit) curF curM cur limit depth' =
        some (finF, remP, remS) ∧
      physAvail - totP + remP ≤ curPhys ∧
      slotsAvail - totS + remS ≤ curSlots

theorem msgCanon_entry_props {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {wt : WireType} {f0 : F} {m0 : M} {bs : List (BitVec 8)} {depth' : Nat}
    (hcan : (mergeMsgCanon mf sc wt f0 m0 bs (depth' + 1)).isSome = true) :
    wt = .lengthDelimited ∧
    ∃ len rest0 finF totP totS,
      decodeVarint bs = .ok (len, rest0) ∧
      len.toNat ≤ rest0.length ∧
      mergeMsgCanon mf sc wt f0 m0 bs (depth' + 1) = some (finF, totP, totS) ∧
      mergeLoopCanon mf sc (rest0.length - (rest0.length - len.toNat)) f0 m0 rest0
        (rest0.length - len.toNat) depth' = some (finF, totP, totS) := by
  rcases hmc : mergeMsgCanon mf sc wt f0 m0 bs (depth' + 1) with _ | ⟨finF, totP, totS⟩
  · simp [hmc] at hcan
  · unfold mergeMsgCanon at hmc
    have hwt : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (simp at hmc)
    subst hwt
    have hmc0 := hmc
    unfold mergeMsgCanon at hmc0
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      show ¬ (depth' + 1 = 0) by omega, Nat.add_sub_cancel] at hmc0
    rcases hdv : decodeVarint bs with _ | ⟨len, rest0⟩
    · simp [hdv, Except.toOption] at hmc0
    · simp only [hdv, Except.toOption] at hmc0
      by_cases hlt : rest0.length < len.toNat
      · simp [hlt] at hmc0
      · simp only [hlt, ↓reduceIte] at hmc0
        have hlen_eq : rest0.length - (rest0.length - len.toNat) = len.toNat := by omega
        exact ⟨rfl, len, rest0, finF, totP, totS, rfl, by omega, rfl, by rwa [hlen_eq]⟩

theorem loopBudgetU_init {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k physAvail slotsAvail : Nat} {f0 : F} {m0 : M} {bs0 rest0 : List (BitVec 8)}
    {len : BitVec 64} {depth' : Nat}
    (hdv : decodeVarint bs0 = .ok (len, rest0)) (hle : len.toNat ≤ rest0.length)
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited f0 m0 bs0 (depth' + 1)).isSome = true)
    (hneedP : msgPhysNeedU mode mf sc Cp Ep k .lengthDelimited f0 m0 bs0 (depth' + 1) ≤ physAvail)
    (hneedS : msgSlotsNeedU mode mf sc Cs Es k .lengthDelimited f0 m0 bs0 (depth' + 1) ≤ slotsAvail) :
    LoopBudgetU mode mf sc Cp Ep Cs Es k physAvail slotsAvail f0 m0 bs0 (depth' + 1)
      f0 m0 rest0 (rest0.length - len.toNat) depth' physAvail slotsAvail := by
  cases mode with
  | linear =>
    exact ⟨loopBudget_init hmf hdv hle hneedP, loopBudget_init hmf hdv hle hneedS⟩
  | canon =>
    obtain ⟨_, len', rest0', finF, totP, totS, hdv', _, hmc, hml⟩ := msgCanon_entry_props (hcan rfl)
    rw [hdv] at hdv'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'
    rcases hdv' with ⟨rfl, rfl⟩
    unfold msgPhysNeedU at hneedP; rw [hmc] at hneedP; dsimp only at hneedP
    unfold msgSlotsNeedU at hneedS; rw [hmc] at hneedS; dsimp only at hneedS
    exact ⟨finF, totP, totS, totP, totS, hmc, hml, by omega, by omega⟩

theorem loopBudgetU_has_step_lin {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k pa sa limit depth depth' curPhys curSlots : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 cur : List (BitVec 8)}
    (hgt : limit < cur.length) (hlin : mode = .linear)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur limit depth' curPhys curSlots) :
    Cp ≤ curPhys ∧ Cs ≤ curSlots := by
  subst hlin; exact ⟨loopBudget_has_step hgt hb.1, loopBudget_has_step hgt hb.2⟩

theorem loopBudgetU_decode_varint_ok_or_lin {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k pa sa limit depth depth' curPhys curSlots : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 cur : List (BitVec 8)}
    (hgt : limit < cur.length)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur limit depth' curPhys curSlots) :
    mode = .linear ∨ ∃ kv rest, decodeVarint cur = .ok (kv, rest) := by
  cases mode with
  | linear => exact Or.inl rfl
  | canon =>
    right
    rcases hb with ⟨finF, totP, totS, remP, remS, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp only [show ¬ (cur.length ≤ limit) by omega, ↓reduceIte] at hml
    rcases hdv : decodeVarint cur with _ | ⟨kv, rest⟩
    · simp [decodeKey, hdv, Bind.bind, Except.bind, Except.toOption] at hml
    · exact ⟨kv, rest, rfl⟩

theorem loopU_exit_ok {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (heq_lim : cur.length = rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curPhys curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeMessage mf .lengthDelimited m0 bs0 depth = .ok (curM, rest0.drop len.toNat) ∧
      pa - msgPhysNeedU mode mf sc Cp Ep k .lengthDelimited f0 m0 bs0 depth ≤ curPhys ∧
      sa - msgSlotsNeedU mode mf sc Cs Es k .lengthDelimited f0 m0 bs0 depth ≤ curSlots := by
  cases mode with
  | linear =>
    exact loop_exit_ok hmf hdv0 hlen_le heq_lim hloop_eq hb.1 hb.2 hd
  | canon =>
    subst hd
    rcases hb with ⟨finF, totP, totS, remP, remS, hmc, hml, hp, hs⟩
    have hsome_cur : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = some curM := by
      rw [mergeLoopBin.eq_def]; simp [heq_lim]
    have hsome_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = some (curM, rest0.drop len.toNat) := by
      rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hsome_cur]; rfl
    rw [mergeLoopCanon.eq_def] at hml
    simp only [heq_lim, Nat.le_refl, ↓reduceIte, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hml
    rcases hml with ⟨_, rfl, rfl⟩
    unfold msgPhysNeedU msgSlotsNeedU; rw [hmc]
    exact ⟨mergeMessage_of_bin_some hmf hsome_bin, by omega, by omega⟩

theorem loopU_err_of_eof {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hle_lim : cur.length ≤ rest0.length - len.toNat) (hne_lim : cur.length ≠ rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curPhys curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mode = .linear ∧ ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - msgPhysNeedU mode mf sc Cp Ep k .lengthDelimited f0 m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - msgSlotsNeedU mode mf sc Cs Es k .lengthDelimited f0 m0 bs0 depth ≤ curSlots - Es := by
  cases mode with
  | linear => exact ⟨rfl, loop_err_of_eof hmf hdv0 hlen_le hle_lim hne_lim hloop_eq hb.1 hb.2 hd⟩
  | canon =>
    rcases hb with ⟨_, _, _, _, _, _, hml, _, _⟩
    rw [mergeLoopCanon.eq_def] at hml
    simp [hle_lim, hne_lim] at hml

theorem loopU_err_of_dk {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk_err : (decodeKey cur).toOption = none)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curPhys curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mode = .linear ∧ ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - msgPhysNeedU mode mf sc Cp Ep k .lengthDelimited f0 m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - msgSlotsNeedU mode mf sc Cs Es k .lengthDelimited f0 m0 bs0 depth ≤ curSlots - Es := by
  cases mode with
  | linear => exact ⟨rfl, loop_err_of_dk hmf hdv0 hlen_le hgt hdk_err hloop_eq hb.1 hb.2 hd⟩
  | canon =>
    rcases hb with ⟨_, _, _, _, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
      ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk_err] at hml

theorem loopU_err_of_field {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 rest0 cur rest : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {ef : DecodeErr}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_f : mf curM tag wt_f rest depth' = .error ef)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curPhys curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mode = .linear ∧ ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      pa - msgPhysNeedU mode mf sc Cp Ep k .lengthDelimited f0 m0 bs0 depth + Cp * rest.length + Cp + (k + 1) * Ep ≤ curPhys ∧
      sa - msgSlotsNeedU mode mf sc Cs Es k .lengthDelimited f0 m0 bs0 depth + Cs * rest.length + Cs + (k + 1) * Es ≤ curSlots := by
  cases mode with
  | linear => exact ⟨rfl, loop_err_of_field hmf hdv0 hlen_le hgt hdk herr_f hloop_eq hb.1 hb.2 hd⟩
  | canon =>
    rcases hb with ⟨_, _, _, _, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
      ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte,
      hdk, Except.toOption] at hml
    cases hsc : sc curF curM tag wt_f rest with
    | none => simp [hsc] at hml
    | some _ => simp [hsc, herr_f] at hml

theorem loopU_step_not_canon {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k pa sa limit depth depth' curPhys curSlots : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hnone : sc curF curM tag wt_f rest = none)
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur limit depth' curPhys curSlots) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    rcases hb with ⟨_, _, _, _, _, _, hml, _, _⟩
    obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp [show ¬ (cur.length ≤ limit) by omega, hdk, hnone, Except.toOption] at hml

theorem loopU_step_canon_info {M F : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {Cp Ep Cs Es k pa sa limit depth depth' curPhys curSlots : Nat}
    {f0 curF : F} {m0 curM : M} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType}
    (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hb : LoopBudgetU .canon mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur limit depth' curPhys curSlots) :
    ∃ nextF cp cs nextM rest',
      sc curF curM tag wt_f rest = some (nextF, cp, cs) ∧
      mf curM tag wt_f rest depth' = .ok (nextM, rest') ∧
      cp ≤ curPhys ∧ cs ≤ curSlots := by
  rcases hb with ⟨finF, totP, totS, remP, remS, _, hml, hp, hs⟩
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
  rw [hf', mergeLoopCanon.eq_def] at hml
  simp only [show ¬ (cur.length ≤ limit) by omega, ↓reduceIte, hdk, Except.toOption] at hml
  rcases hsc : sc curF curM tag wt_f rest with _ | ⟨nextF, cp, cs⟩
  · simp [hsc] at hml
  · simp only [hsc] at hml
    rcases hstep : mf curM tag wt_f rest depth' with _ | ⟨nextM, rest'⟩
    · simp [hstep] at hml
    · simp only [hstep] at hml
      rcases hrec : mergeLoopCanon mf sc f' nextF nextM rest' limit depth' with _ | ⟨f'', rp, rs⟩
      · simp [hrec] at hml
      · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hml
        rcases hml with ⟨_, rfl, rfl⟩
        exact ⟨nextF, cp, cs, nextM, rest', rfl, rfl, by omega, by omega⟩

theorem loopU_ok_of_field {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots nextPhys nextSlots costP costS depth depth' : Nat}
    {f0 curF nextF : F} {m0 curM nextM : M} {bs0 rest0 cur rest rest' : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hok_f : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcost_lin : mode = .linear →
      costP ≤ Cp * (cur.length - rest'.length) ∧ costS ≤ Cs * (cur.length - rest'.length))
    (hcost_can : mode = .canon → sc curF curM tag wt_f rest = some (nextF, costP, costS))
    (hafterP : curPhys - costP ≤ nextPhys) (hafterS : curSlots - costS ≤ nextSlots)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hb : LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth curF curM cur (rest0.length - len.toNat) depth' curPhys curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' ∧
      LoopBudgetU mode mf sc Cp Ep Cs Es k pa sa f0 m0 bs0 depth nextF nextM rest' (rest0.length - len.toNat) depth' nextPhys nextSlots := by
  cases mode with
  | linear =>
    have ⟨hcP, hcS⟩ := hcost_lin rfl
    have ⟨hbin, hbp', hbs'⟩ := loop_ok_of_field hmf hgt hdk hok_f hcP hafterP hcS hafterS hloop_eq hb.1 hb.2 hd
    exact ⟨hbin, hbp', hbs'⟩
  | canon =>
    subst hd
    have hlt1 := decodeKey_length_lt hdk
    have hle2 := (hmf curM tag wt_f depth').length_le hok_f
    obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
      ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
    have hstep_bin : mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' =
        mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
      rw [hf', mergeLoopBin.eq_def]
      simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk, hok_f, Except.toOption]
      exact mergeLoopBin_fuel hmf _ rest' _ f' _ nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)
    rcases hb with ⟨finF, totP, totS, remP, remS, hmc, hml, hp, hs⟩
    rw [hf', mergeLoopCanon.eq_def] at hml
    simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte,
      hdk, hcost_can rfl, hok_f, Except.toOption] at hml
    rcases hrec : mergeLoopCanon mf sc f' nextF nextM rest' (rest0.length - len.toNat) depth' with
      _ | ⟨f'', rp, rs⟩
    · simp [hrec] at hml
    · simp only [hrec, Option.some.injEq, Prod.mk.injEq] at hml
      rcases hml with ⟨hf_eq, rfl, rfl⟩
      subst hf_eq
      have hrec' : mergeLoopCanon mf sc (rest'.length - (rest0.length - len.toNat)) nextF nextM rest'
          (rest0.length - len.toNat) depth' = some (f'', rp, rs) := by
        rw [← mergeLoopCanon_fuel hmf (rest'.length - (rest0.length - len.toNat)) rest'
          (rest0.length - len.toNat) f' (rest'.length - (rest0.length - len.toNat))
          nextF nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)]
        exact hrec
      exact ⟨hloop_eq.trans hstep_bin, f'', totP, totS, rp, rs, hmc, hrec', by omega, by omega⟩

/-! ## 2. Fresh-Capacity Ownership Predicates (`rfl`-Transparent at `false`) -/

/-- Freshly zero-initialized `Vec<u8>` header (`cap = 0, ptr = oldPtr ≠ 0, len = 0`).
Definitionally (`rfl`) equal to `PoolAlloc4a1.SpqrZeroCapByteVecOwn`. -/
@[expose] def ZeroCapByteVecOwn (vecPtr : BitVec 64) : SepProp :=
  ∃ₛ oldPtr : BitVec 64,
    ⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ oldPtr ≠ 0#64⌝ ∗
    ptsToU64 vecPtr .full 0#64 ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    ptsToU64 (vecPtr + 16#64) .full 0#64

/-- Conditional `cap = 0` `Vec<u8>` ownership: `rfl`-equal to `SpqrByteVecOwn block vecPtr .full bs`
when `fresh = false`. -/
@[expose] def MaybeZeroCapByteVecOwn (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if fresh then ⌜bs = []⌝ ∗ ZeroCapByteVecOwn vecPtr
  else SpqrByteVecOwn block vecPtr .full bs

theorem zeroCapByteVec_of_words (vecPtr oldPtr : BitVec 64)
    (hb : vecPtr.toNat + 24 ≤ 2 ^ 64) (hne : oldPtr ≠ 0#64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢ ZeroCapByteVecOwn vecPtr := by
  unfold ZeroCapByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  exact pure_sepConj_intro_left ⟨hb, hne⟩ Entails.rfl

theorem zeroCapByteVec_to_spqrByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) :
    ZeroCapByteVecOwn vecPtr ⊢ SpqrByteVecOwn block vecPtr .full [] := by
  unfold ZeroCapByteVecOwn SpqrByteVecOwn
  refine sepExists_elim fun oldPtr => pure_sepConj_elim_left fun ⟨hb, hne⟩ => ?_
  have hob : oldPtr.toNat + 0 ≤ 2 ^ 64 := by have := oldPtr.isLt; omega
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ oldPtr)
  refine pure_sepConj_intro_left ⟨hb, by simp, by decide, hne, hob⟩ ?_
  simp only [List.length_nil, ↓reduceIte, sepConj_emp]; exact Entails.rfl

theorem maybeZeroCapByteVec_to_spqrByteVecOwn (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (bs : List (BitVec 8)) :
    MaybeZeroCapByteVecOwn fresh block vecPtr bs ⊢ SpqrByteVecOwn block vecPtr .full bs := by
  cases fresh with
  | false => exact Entails.rfl
  | true =>
    unfold MaybeZeroCapByteVecOwn
    exact pure_sepConj_elim_left fun h => h ▸ zeroCapByteVec_to_spqrByteVecOwn block vecPtr

theorem maybeZeroCapByteVec_open (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (vecPtr : BitVec 64) (oldBs : List (BitVec 8)) :
    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ⊢
      ∃ₛ oldCap : Nat, ∃ₛ oldPtr : BitVec 64,
        ⌜(fresh = true → oldCap = 0) ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
          oldBs.length ≤ oldCap ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat + oldCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
        (if oldCap = 0 then emp
         else ptsTo oldPtr .full oldBs ∗
           (if (Dfrac.full : Dfrac) = .full then
             ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
             block oldPtr oldCap
            else emp)) := by
  cases fresh with
  | false =>
    unfold MaybeZeroCapByteVecOwn SpqrByteVecOwn
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine sepExists_elim fun oldCap => sepExists_elim fun oldPtr =>
      pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ oldCap)
    refine Entails.trans ?_ (sepExists_intro _ oldPtr)
    exact pure_sepConj_intro_left ⟨(fun h => nomatch h), h1, h2, h3, h4, h5⟩ Entails.rfl
  | true =>
    unfold MaybeZeroCapByteVecOwn ZeroCapByteVecOwn
    simp only [↓reduceIte]
    refine pure_sepConj_elim_left fun hbs => ?_
    subst hbs
    refine sepExists_elim fun oldPtr => pure_sepConj_elim_left fun ⟨hb, hne⟩ => ?_
    have hob : oldPtr.toNat + 0 ≤ 2 ^ 64 := by have := oldPtr.isLt; omega
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ oldPtr)
    refine pure_sepConj_intro_left ⟨fun _ => rfl, hb, by simp, by decide, hne, hob⟩ ?_
    simp only [List.length_nil, ↓reduceIte, sepConj_emp]; exact Entails.rfl

theorem maybeZeroCapByteVec_of_words (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (hb : vecPtr.toNat + 24 ≤ 2 ^ 64) (hne : oldPtr ≠ 0#64) :
    (ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64) ⊢ MaybeZeroCapByteVecOwn fresh block vecPtr [] := by
  cases fresh with
  | false =>
    exact Entails.trans (zeroCapByteVec_of_words vecPtr oldPtr hb hne)
      (zeroCapByteVec_to_spqrByteVecOwn block vecPtr)
  | true =>
    exact pure_sepConj_intro_left rfl (zeroCapByteVec_of_words vecPtr oldPtr hb hne)

/-- Exact-capacity `Vec<Vec<u8>>` ownership with `cap = polyCapAt vecs.length` and `vecs.length ≤ 16`. -/
@[expose] def ExactNestedByteVecOwn (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) : SepProp :=
  let cap := polyCapAt vecs.length
  ∃ₛ bufPtr : BitVec 64,
    ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ 16 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp
     else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
       block bufPtr (cap * 24))

/-- Conditional exact-capacity `Vec<Vec<u8>>` ownership: `rfl`-equal to `SpqrNestedByteVecOwn`
at `exact = false`. -/
@[expose] def MaybeExactNestedByteVecOwn (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) : SepProp :=
  if exact then ExactNestedByteVecOwn block hdrPtr vecs
  else SpqrNestedByteVecOwn block hdrPtr .full vecs

theorem polyCapAt_bounds {n : Nat} (hn : n ≤ 16) :
    n ≤ polyCapAt n ∧ polyCapAt n * 24 < 2 ^ 63 := by
  unfold polyCapAt; repeat (first | split | omega)

theorem polyCapAt_eq_self_iff {n : Nat} (hn : n < 16) :
    n = polyCapAt n ↔ n = 0 ∨ n = 4 ∨ n = 8 := by
  unfold polyCapAt; repeat (first | split | omega)

theorem polyCapAt_succ_of_eq {n : Nat} (hn : n = 0 ∨ n = 4 ∨ n = 8) :
    rawVecGrowOneCap n = polyCapAt (n + 1) := by
  rcases hn with rfl | rfl | rfl <;> decide

theorem polyCapAt_succ_of_lt {n : Nat} (hn : n < 16) (hlt : n < polyCapAt n) :
    polyCapAt (n + 1) = polyCapAt n := by
  unfold polyCapAt at hlt ⊢
  by_cases h0 : n = 0
  · subst h0; simp at hlt
  · by_cases h4 : n ≤ 4 <;> by_cases h8 : n ≤ 8 <;>
      by_cases h4' : n + 1 ≤ 4 <;> by_cases h8' : n + 1 ≤ 8 <;>
      simp [h0, h4, h8, h4', h8'] at hlt ⊢ <;> omega

theorem exactNestedByteVec_to_spqr (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) :
    ExactNestedByteVecOwn block hdrPtr vecs ⊢ SpqrNestedByteVecOwn block hdrPtr .full vecs := by
  unfold ExactNestedByteVecOwn SpqrNestedByteVecOwn
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hb, h16, hnz, hal8, hbd⟩ => ?_
  have ⟨hle, h63⟩ := polyCapAt_bounds h16
  refine Entails.trans ?_ (sepExists_intro _ (polyCapAt vecs.length))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hb, hle, h63, hnz, hal8, hbd⟩ ?_
  simp only [↓reduceIte]; exact Entails.rfl

theorem maybeExactNestedByteVec_to_spqr (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) :
    MaybeExactNestedByteVecOwn exact block hdrPtr vecs ⊢
      SpqrNestedByteVecOwn block hdrPtr .full vecs := by
  cases exact with
  | false => exact Entails.rfl
  | true => exact exactNestedByteVec_to_spqr block hdrPtr vecs

theorem exactNestedByteVec_of_empty_hdr (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (hb : hdrPtr.toNat + 24 ≤ 2 ^ 64)
    (hnz : bufPtr ≠ 0#64) (hal8 : bufPtr.toNat % 8 = 0) :
    (ptsToU64 hdrPtr .full 0#64 ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64) ⊢ ExactNestedByteVecOwn block hdrPtr [] := by
  unfold ExactNestedByteVecOwn
  have hbd : bufPtr.toNat + 0 ≤ 2 ^ 64 := by have := bufPtr.isLt; omega
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hb, by decide, hnz, hal8, by simpa [polyCapAt] using hbd⟩ ?_
  simp only [List.length_nil, polyCapAt, ↓reduceIte, sepConj_emp]; exact Entails.rfl

theorem exactNestedByteVec_push (block : BitVec 64 → Nat → SepProp)
    (hdrPtr newPtr : BitVec 64) (vecs : List (List (BitVec 8))) (newBs : List (BitVec 8))
    (hhdr24 : hdrPtr.toNat + 24 ≤ 2 ^ 64) (h16 : vecs.length < 16)
    (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0)
    (hbnd : newPtr.toNat + polyCapAt (vecs.length + 1) * 24 ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 (polyCapAt (vecs.length + 1))) ∗
      ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (vecs.length + 1)) ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      SpqrByteVecOwn block (newPtr + BitVec.ofNat 64 (vecs.length * 24)) .full newBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 ((vecs.length + 1) * 24))
        ((polyCapAt (vecs.length + 1) - (vecs.length + 1)) * 24) ∗
      block newPtr (polyCapAt (vecs.length + 1) * 24)) ⊢
    ExactNestedByteVecOwn block hdrPtr (vecs ++ [newBs]) := by
  have hlen : (vecs ++ [newBs]).length = vecs.length + 1 := by simp
  have hcap_pos : polyCapAt (vecs.length + 1) ≠ 0 := by unfold polyCapAt; repeat (first | split | omega)
  unfold ExactNestedByteVecOwn
  rw [hlen]
  refine Entails.trans ?_ (sepExists_intro _ newPtr)
  refine pure_sepConj_intro_left ⟨hhdr24, Nat.succ_le_of_lt h16, hnz, hal8, hbnd⟩ ?_
  simp only [hcap_pos, ↓reduceIte]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 (polyCapAt (vecs.length + 1))) ∗
    ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
    ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (vecs.length + 1)) ∗
    (SpqrByteVecSliceOwn block newPtr .full vecs ∗
      SpqrByteVecOwn block (newPtr + BitVec.ofNat 64 (vecs.length * 24)) .full newBs) ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 ((vecs.length + 1) * 24))
      ((polyCapAt (vecs.length + 1) - (vecs.length + 1)) * 24) ∗
    block newPtr (polyCapAt (vecs.length + 1) * 24)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (spqrByteVecSliceOwn_append_singleton block .full vecs newBs newPtr))))

/-! ### 2.1 Flex Struct Ownership Wrappers (`rfl`-Equal to Standard `*Own` at `false`) -/

@[expose] def AuthFlexOwn (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (a : ProtoAuthenticator) : SepProp :=
  ⌜ptr.toNat + 48 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr.1 block ptr a.rootKey ∗
  MaybeZeroCapByteVecOwn fr.2 block (ptr + 24#64) a.macKey

theorem authFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) :
    AuthFlexOwn (false, false) block ptr a = ProtoAuthenticatorOwn block ptr .full a := rfl

theorem authFlexOwn_to_own (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (a : ProtoAuthenticator) :
    AuthFlexOwn fr block ptr a ⊢ ProtoAuthenticatorOwn block ptr .full a :=
  sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr a.rootKey)
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2 block (ptr + 24#64) a.macKey))

@[expose] def EpochDirFlexOwn (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (d : EpochDirectionPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    MaybeZeroCapByteVecOwn fr.1 block ptr d.next ∗
    MaybeZeroCapByteVecOwn fr.2 block (ptr + 0x18#64) d.prev ∗
    ptsToU32 (ptr + 0x30#64) .full d.ctr ∗
    ptsTo (ptr + 0x34#64) .full pad

theorem epochDirFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (d : EpochDirectionPB) :
    EpochDirFlexOwn (false, false) block ptr d = EpochDirectionPBOwn block ptr .full d := rfl

theorem epochDirFlexOwn_to_own (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (d : EpochDirectionPB) :
    EpochDirFlexOwn fr block ptr d ⊢ EpochDirectionPBOwn block ptr .full d := by
  unfold EpochDirFlexOwn EpochDirectionPBOwn
  refine sepExists_elim fun pad => Entails.trans ?_ (sepExists_intro _ pad)
  exact sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr d.next)
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2 block (ptr + 0x18#64) d.prev)))

@[expose] def PolyDecFlexOwn (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (d : PolynomialDecoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
    MaybeExactNestedByteVecOwn exact block ptr (pbToProtoPolyDecoder d).pts ∗
    ptsToU32 (ptr + 0x18#64) .full (pbToProtoPolyDecoder d).ptsNeeded ∗
    ptsToU32 (ptr + 0x1c#64) .full (pbToProtoPolyDecoder d).polys ∗
    ptsToU8 (ptr + 0x20#64) .full (if (pbToProtoPolyDecoder d).isComplete then 1#8 else 0#8) ∗
    ptsTo (ptr + 0x21#64) .full pad

theorem polyDecFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (d : PolynomialDecoder) :
    PolyDecFlexOwn false block ptr d = PolynomialDecoderPBOwn block ptr .full d := rfl

theorem polyDecFlexOwn_to_own (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (d : PolynomialDecoder) :
    PolyDecFlexOwn exact block ptr d ⊢ PolynomialDecoderPBOwn block ptr .full d := by
  unfold PolyDecFlexOwn PolynomialDecoderPBOwn ProtoPolyDecoderOwn
  refine sepExists_elim fun pad => Entails.trans ?_ (sepExists_intro _ pad)
  exact sepConj_mono_right _ (sepConj_mono_left _
    (maybeExactNestedByteVec_to_spqr exact block ptr (pbToProtoPolyDecoder d).pts))

@[expose] def PolyEncFlexOwn (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (e : PolynomialEncoder) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜ptr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    MaybeExactNestedByteVecOwn exact block ptr (pbToProtoPolyEncoder e).pts ∗
    MaybeExactNestedByteVecOwn exact block (ptr + 0x18#64) (pbToProtoPolyEncoder e).polys ∗
    ptsToU32 (ptr + 0x30#64) .full (pbToProtoPolyEncoder e).idx ∗
    ptsTo (ptr + 0x34#64) .full pad

theorem polyEncFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (e : PolynomialEncoder) :
    PolyEncFlexOwn false block ptr e = PolynomialEncoderPBOwn block ptr .full e := rfl

theorem polyEncFlexOwn_to_own (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (e : PolynomialEncoder) :
    PolyEncFlexOwn exact block ptr e ⊢ PolynomialEncoderPBOwn block ptr .full e := by
  unfold PolyEncFlexOwn PolynomialEncoderPBOwn ProtoPolyEncoderOwn
  refine sepExists_elim fun pad => Entails.trans ?_ (sepExists_intro _ pad)
  exact sepConj_mono_right _ (sepConj_mono
    (maybeExactNestedByteVec_to_spqr exact block ptr (pbToProtoPolyEncoder e).pts)
    (sepConj_mono_left _
      (maybeExactNestedByteVec_to_spqr exact block (ptr + 0x18#64) (pbToProtoPolyEncoder e).polys)))

@[expose] def UcEkSentCt1RecvFlexOwn (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.EkSentCt1Received) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr.1 block ptr u.dk ∗
  MaybeZeroCapByteVecOwn fr.2 block (ptr + 0x18#64) u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full u.auth ∗
  ptsToU64 (ptr + 0x60#64) .full u.epoch

theorem ucEkSentCt1RecvFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn (false, false) block ptr u =
      UnchunkedEkSentCt1ReceivedPBOwn block ptr .full u := rfl

theorem ucEkSentCt1RecvFlexOwn_to_own (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.EkSentCt1Received) :
    UcEkSentCt1RecvFlexOwn fr block ptr u ⊢ UnchunkedEkSentCt1ReceivedPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr u.dk)
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2 block (ptr + 0x18#64) u.ct1)))

@[expose] def UcCt1SentFlexOwn (fr : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1Sent) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr.1 block ptr u.hdr ∗
  MaybeZeroCapByteVecOwn fr.2.1 block (ptr + 0x18#64) u.es ∗
  MaybeZeroCapByteVecOwn fr.2.2 block (ptr + 0x30#64) u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
  ptsToU64 (ptr + 0x78#64) .full u.epoch

theorem ucCt1SentFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn (false, false, false) block ptr u =
      UnchunkedCt1SentPBOwn block ptr .full u := rfl

theorem ucCt1SentFlexOwn_to_own (fr : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1Sent) :
    UcCt1SentFlexOwn fr block ptr u ⊢ UnchunkedCt1SentPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr u.hdr)
    (sepConj_mono
      (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2.1 block (ptr + 0x18#64) u.es)
      (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2.2 block (ptr + 0x30#64) u.ct1))))

/-! ## 3. Unified `bytes::merge` & `RawVec<Vec<u8>>::grow_one` Contracts -/

/-- Parametric `PROMOTABLE_EVEN_VTABLE.drop` contract with abstract `freeRefund : Nat → Nat`
(`rfl`-equal to `spqrBytesDropEvenSpec` at `freeRefund = freePhysRefund`). -/
@[expose] def spqrBytesDropEvenUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeRefund : Nat → Nat) (bufPtr : BitVec 64)
    (cap physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = (bufPtr ||| 1#64) ∧ rb.x1 = bufPtr + BitVec.ofNat 64 cap ∧ rb.x2 = 0#64 ∧
      bufPtr.getLsbD 0 = false ∧ bufPtr ≠ 0#64 ∧
      1 ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit bufPtr cap ∗ block bufPtr cap ∗ heap physAvail slotsAvail
  post := fun _ _ => heap (physAvail + freeRefund cap) slotsAvail

@[simp] theorem spqrBytesDropEvenUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (fr : Nat → Nat) (bufPtr : BitVec 64)
    (cap pa sa sn : Nat) :
    (spqrBytesDropEvenUnifiedSpec heap block fr bufPtr cap pa sa sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrBytesDropEvenUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (fr : Nat → Nat) (bufPtr : BitVec 64)
    (cap pa sa sn : Nat) :
    (spqrBytesDropEvenUnifiedSpec heap block fr bufPtr cap pa sa sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Parametric `Bytes::from<Vec<u8>>` + vtable-drop bundle (`freeRefund = freePhysRefund` recovers
`SpqrBytesFromVecDeps`). -/
structure SpqrBytesFromVecDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat) (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed : Nat) : Prop where
  vt_empty_slot : ctx ⊢ ⌜(vtEmpty + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty
  vt_even_slot : ctx ⊢ ⌜(vtEven + 32#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (vtEven + 32#64) .discarded fnDropEven
  from_empty_ok : ∀ vecHdrPtr bufPtr sretPtr : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (spqrBytesFromVecEmptySpec vtEmpty vecHdrPtr bufPtr sretPtr fromStackNeed)
  from_even_ok : ∀ vecHdrPtr bufPtr sretPtr len : BitVec 64,
    AbiCallOk onExit (pl.symAddr extBytesFromVecSym) ctx
      (spqrBytesFromVecEvenSpec vtEven vecHdrPtr bufPtr sretPtr len fromStackNeed)
  drop_empty_ok : AbiCallOk onExit fnDropEmpty ctx (spqrBytesDropEmptySpec dropStackNeed)
  drop_even_ok : ∀ (bufPtr : BitVec 64) (cap pa sa : Nat),
    AbiCallOk onExit fnDropEven ctx
      (spqrBytesDropEvenUnifiedSpec heap block freeRefund bufPtr cap pa sa dropStackNeed)

theorem SpqrBytesFromVecDeps.toU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64} {fromSN dropSN : Nat}
    (d : SpqrBytesFromVecDeps onExit pl ctx heap block vtEmpty fnDropEmpty vtEven fnDropEven fromSN dropSN) :
    SpqrBytesFromVecDepsU onExit pl ctx heap block freePhysRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromSN dropSN :=
  { vt_empty_slot := d.vt_empty_slot
    vt_even_slot := d.vt_even_slot
    from_empty_ok := d.from_empty_ok
    from_even_ok := d.from_even_ok
    drop_empty_ok := d.drop_empty_ok
    drop_even_ok := d.drop_even_ok }

/-- Parametric `spqrDoReserveAtom` contract for `Vec<u8>` (`len = 0, elemAlign = 1, elemSize = 1`). -/
@[expose] def spqrVecU8ReserveUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (vecPtr oldPtr : BitVec 64) (oldCap addLen pa sa resPhys resSlots resStack : Nat) : AbiSpec where
  stackNeed := resStack
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧ rb.x2 = BitVec.ofNat 64 addLen ∧
      rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ oldCap < addLen ∧
      resPhys ≤ pa ∧ resSlots ≤ sa⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
    heap pa sa
  post := fun _ _ =>
    ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜addLen ≤ newCap ∧ newCap < 2 ^ 63 ∧
        newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64 ∧
        pa - resPhys ≤ pa' ∧ sa - resSlots ≤ sa'⌝ ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heap pa' sa'

@[simp] theorem spqrVecU8ReserveUnifiedSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (vecPtr oldPtr : BitVec 64)
    (oldCap addLen pa sa rp rs sn : Nat) :
    (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap addLen pa sa rp rs sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem spqrVecU8ReserveUnifiedSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (vecPtr oldPtr : BitVec 64)
    (oldCap addLen pa sa rp rs sn : Nat) :
    (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap addLen pa sa rp rs sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Canonical `bytes::merge` physical-byte cost (`bytesFreshPoolPhys newBs.length` on `.ok`). -/
@[expose] def bytesMergeCanonPhys (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match mergeBytes wt bs with
  | .ok (newBs, _) => bytesFreshPoolPhys newBs.length
  | .error _ => 0

/-- Canonical `bytes::merge` `1/6400`-slot cost (`bytesFreshPoolSlots6400 newBs.length` on `.ok`). -/
@[expose] def bytesMergeCanonSlots (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match mergeBytes wt bs with
  | .ok (newBs, _) => bytesFreshPoolSlots6400 newBs.length
  | .error _ => 0

/-- Unified `prost::encoding::bytes::merge` contract (`rfl`-equal to `prostBytesMergeSpec` at
`fresh = false`). -/
@[expose] def prostBytesMergeUnifiedSpec (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeBytes wt bs with
    | .ok (newBs, bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full newBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rb'.x0 0 ∗ heap physAfter slotsAfter

@[simp] theorem prostBytesMergeUnifiedSpec_frameX16 (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (pa sa pn sn stk : Nat) :
    (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      pa sa pn sn stk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostBytesMergeUnifiedSpec_frameX30 (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (pa sa pn sn stk : Nat) :
    (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      pa sa pn sn stk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostBytesMergeUnifiedSpec_false (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    prostBytesMergeUnifiedSpec false heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      pa sa pn sn stk =
    prostBytesMergeSpec heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
      pa sa pn sn stk := rfl

/-- Exact-`newCap` `AbiSpec` for `RawVec<Vec<u8>>::grow_one(hdrPtr @ x0)` when `len == cap`. -/
@[expose] def nestedByteVecGrowOneSpecU (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (pa sa growPhys growSlots stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + vecs.length * 24 ≤ 2 ^ 64 ∧ growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
    ptsToU64 hdrPtr .full (BitVec.ofNat 64 vecs.length) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
    (if vecs.length = 0 then emp
     else SpqrByteVecSliceOwn block bufPtr .full vecs ∗ block bufPtr (vecs.length * 24)) ∗ heap pa sa
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap vecs.length
    ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
      ⌜vecs.length < newCap ∧ newCap * 24 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
        newPtr.toNat + newCap * 24 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
      ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 (vecs.length * 24)) ((newCap - vecs.length) * 24) ∗
      block newPtr (newCap * 24) ∗ heap pa' sa'

@[simp] theorem nestedByteVecGrowOneSpecU_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (pa sa gp gs sn : Nat) :
    (nestedByteVecGrowOneSpecU heap block hdrPtr bufPtr vecs pa sa gp gs sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem nestedByteVecGrowOneSpecU_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (hdrPtr bufPtr : BitVec 64)
    (vecs : List (List (BitVec 8))) (pa sa gp gs sn : Nat) :
    (nestedByteVecGrowOneSpecU heap block hdrPtr bufPtr vecs pa sa gp gs sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Unified `prost::encoding::message::merge` contract supporting distinct input ownership
(`msgOwnIn`) and standard output ownership (`msgOwnOut`). Definitionally (`rfl`) equal to
`prostMessageMergeSpec` when `msgOwnIn = msgOwnOut`. -/
@[expose] def prostMessageMergeUnifiedSpec {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = msgPtr ∧ rb.x2 = bufPtrPtr ∧
      depth ≤ RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    msgOwnIn block msgPtr .full msg ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    match mergeMessage mergeField wt msg bs depth with
    | .ok (msg', bs') =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜rb'.x0 = 0#64 ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full msg' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
    | .error _ =>
      ∃ₛ mErr : M, ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        msgOwnOut block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block rb'.x0 maxStack ∗ heap physAfter slotsAfter

@[simp] theorem prostMessageMergeUnifiedSpec_frameX16 {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr dataPtr dq msg bs pa sa pn sn stk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem prostMessageMergeUnifiedSpec_frameX30 {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr dataPtr dq msg bs pa sa pn sn stk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem prostMessageMergeUnifiedSpec_same {M : Type}
    (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (msg : M) (bs : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    prostMessageMergeUnifiedSpec msgOwn msgOwn mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr dataPtr dq msg bs pa sa pn sn stk =
    prostMessageMergeSpec msgOwn mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr dataPtr dq msg bs pa sa pn sn stk := rfl

/-! ## 4. Unified `SpqrProtoCodecDepsU` & Sub-Cursor Wrappers -/

@[expose] def bytesCostP (mode : BudgetMode) (linPhys : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match mode with
  | .linear => linPhys
  | .canon => bytesMergeCanonPhys wt bs

@[expose] def bytesCostS (mode : BudgetMode) (linSlots : Nat) (wt : WireType) (bs : List (BitVec 8)) : Nat :=
  match mode with
  | .linear => linSlots
  | .canon => bytesMergeCanonSlots wt bs

@[expose] def growVecCostP (mode : BudgetMode) (linPhys idx : Nat) : Nat :=
  match mode with
  | .linear => linPhys
  | .canon => polyGrowStepPhys idx

@[expose] def growVecCostS (mode : BudgetMode) (linSlots idx : Nat) : Nat :=
  match mode with
  | .linear => linSlots
  | .canon => polyGrowStepSlots6400 idx

/-- Unified `prost` codec dependency bundle shared across `MallocngIface` (`.linear`) and pooled
`DeserHeap0` (`.canon`). All error/skip/dealloc hooks carry `(mode = .linear)` so `.canon`
instances need zero error/skip/drop budgets or stack allowances. -/
structure SpqrProtoCodecDepsU (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mode : BudgetMode)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) where
  heap_mono : ∀ {pa pa' sa sa' : Nat}, pa' ≤ pa → sa' ≤ sa → heap pa sa ⊢ heap pa' sa'
  maxWireLen : Nat
  maxVecCap : Nat
  h_maxWireLen_lt : maxWireLen < 2 ^ 62
  h_maxVecCap_req : mode = .linear → 24 * rawVecGrowOneCap maxVecCap ≤ MAX_MALLOC_REQ
  varintPhys : Nat
  varintSlots : Nat
  varintStack : Nat
  skipPhys : Nat
  skipSlots : Nat
  skipStack : Nat
  bytesPhys : Nat
  bytesSlots : Nat
  bytesStack : Nat
  growVecPhys : Nat
  growVecSlots : Nat
  growVecStack : Nat
  allocStack : Nat
  reallocStack : Nat
  freeStack : Nat
  h_canon_varint : mode = .canon → varintPhys = 0 ∧ varintSlots = 0
  h_canon_stacks : mode = .canon → varintStack ≤ 5040 ∧ bytesStack ≤ 5264 ∧ growVecStack ≤ 5072
  h_lin_growVecStack : mode = .linear → growVecStack ≤ 112 + Nat.max allocStack reallocStack
  decode_varint_ok : ∀ (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    (mode = .linear ∨ ∃ v r, decodeVarint bs = .ok (v, r)) →
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        pa sa varintPhys varintSlots varintStack)
  skip_field_ok : mode = .linear →
    ∀ (wt : WireType) (tag : BitVec 32) (depth : Nat)
      (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
      bs.length ≤ maxWireLen →
      AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
        (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
          pa sa skipPhys skipSlots skipStack)
  bytes_merge_ok : ∀ (fresh : Bool) (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    (mode = .canon → fresh = true ∧ ∃ newBs bs', mergeBytes wt bs = .ok (newBs, bs')) →
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        pa sa (bytesCostP mode bytesPhys wt bs) (bytesCostS mode bytesSlots wt bs) bytesStack)
  err_from_ok : mode = .linear →
    ∀ (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8)) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr dq kindBytes pa sa allocStack)
  err_push_ok : mode = .linear →
    ∀ (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64)
      (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
      (entry : ProstStackEntry) (pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorPushSym) ctx
        (prostDecodeErrorPushSpec heap block selfPtr dq boxPtr kindBytes cap es entry
          pa sa allocStack reallocStack)
  grow_vec_ok : ∀ (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa : Nat),
    vecs.length ≤ maxVecCap →
    (mode = .linear → 1081344 ≤ growVecPhys ∧ 36 ≤ growVecSlots) →
    (mode = .canon → vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) →
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (nestedByteVecGrowOneSpecU heap block hdrPtr bufPtr vecs pa sa
        (growVecCostP mode growVecPhys vecs.length)
        (growVecCostS mode growVecSlots vecs.length)
        growVecStack)
  dealloc_ok : mode = .linear →
    ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
        (freeBlockNoRefundSpec heap block ptr req pa sa freeStack)

namespace SpqrProtoCodecDepsU

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}

@[expose] def errPhys (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  Nat.max prostErrStepPhys (Nat.max d.varintPhys d.skipPhys)
@[expose] def errSlots (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  Nat.max prostErrStepSlots (Nat.max d.varintSlots d.skipSlots)
@[expose] def stepPhys (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  d.bytesPhys + d.growVecPhys + d.errPhys
@[expose] def stepSlots (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  d.bytesSlots + d.growVecSlots + d.errSlots

@[expose] def baseCalleeStack (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat :=
  Nat.max d.varintStack (Nat.max d.skipStack (Nat.max d.bytesStack (Nat.max d.freeStack
    (176 + Nat.max d.allocStack d.reallocStack))))

@[expose] def levelStackNeed (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) : Nat → Nat
  | 0 => 160 + d.baseCalleeStack
  | k + 1 => 256 + d.levelStackNeed k

/-- Unified stack need selecting tight pooled stack constant `canonStk` at `.canon` and exact
legacy `d.levelStackNeed lvl` at `.linear` (by `rfl`). -/
@[expose] def stackNeedU (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (lvl canonStk : Nat) : Nat :=
  match mode with
  | .linear => d.levelStackNeed lvl
  | .canon => canonStk

theorem errPhys_bounds (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    prostErrStepPhys ≤ d.errPhys ∧ d.varintPhys ≤ d.errPhys ∧ d.skipPhys ≤ d.errPhys := by
  unfold errPhys; simp only [Nat.max_def]; split_ifs <;> omega

theorem errSlots_bounds (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    prostErrStepSlots ≤ d.errSlots ∧ d.varintSlots ≤ d.errSlots ∧ d.skipSlots ≤ d.errSlots := by
  unfold errSlots; simp only [Nat.max_def]; split_ifs <;> omega

theorem stepPhys_bounds (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    d.errPhys ≤ d.stepPhys ∧ d.bytesPhys ≤ d.stepPhys ∧ d.bytesPhys + d.growVecPhys ≤ d.stepPhys := by
  unfold stepPhys; omega

theorem stepSlots_bounds (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    d.errSlots ≤ d.stepSlots ∧ d.bytesSlots ≤ d.stepSlots ∧ d.bytesSlots + d.growVecSlots ≤ d.stepSlots := by
  unfold stepSlots; omega

theorem baseCalleeStack_bounds (d : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    d.varintStack ≤ d.baseCalleeStack ∧ d.skipStack ≤ d.baseCalleeStack ∧ d.bytesStack ≤ d.baseCalleeStack ∧
      d.freeStack ≤ d.baseCalleeStack ∧ 32 + d.allocStack ≤ d.baseCalleeStack ∧
      112 + d.allocStack ≤ d.baseCalleeStack ∧ 112 + d.reallocStack ≤ d.baseCalleeStack ∧
      176 + Nat.max d.allocStack d.reallocStack ≤ d.baseCalleeStack := by
  unfold baseCalleeStack; simp only [Nat.max_def]; split_ifs <;> omega

end SpqrProtoCodecDepsU

private theorem sub_cursor_lift_pre {P R : SepProp}
    {bufPtrPtr slicePtr basePtr : BitVec 64} {dq : Dfrac} {baseBs cur : List (BitVec 8)} :
    (P ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ R) ⊢
      ((P ∗ ProstBufCursorOwn bufPtrPtr slicePtr
          (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) cur ∗
        ptsTo (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) dq cur ∗ R) ∗
        (ptsTo basePtr dq (baseBs.take (baseBs.length - cur.length)) ∗
          ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
            cur = baseBs.drop (baseBs.length - cur.length)⌝)) := by
  refine Entails.trans (by sep_perm : _ ⊢
    (ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs) ∗ (P ∗ R)) ?_
  refine Entails.trans (sepConj_mono_left _ (prostSubCursorOwn_split bufPtrPtr slicePtr basePtr
    dq baseBs cur)) ?_
  dsimp only
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
      cur = baseBs.drop (baseBs.length - cur.length)⌝ ∗
    ((P ∗ ProstBufCursorOwn bufPtrPtr slicePtr
        (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) cur ∗
      ptsTo (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) dq cur ∗ R) ∗
     ptsTo basePtr dq (baseBs.take (baseBs.length - cur.length)))) ?_
  apply pure_sepConj_elim_left; intro hsub
  have hp_emp : emp ⊢ ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧
      cur = baseBs.drop (baseBs.length - cur.length)⌝ := by
    rw [← sepConj_emp ⌜_⌝]; exact pure_sepConj_intro_left hsub Entails.rfl
  exact sepConj_mono_right _ (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
    (sepConj_mono_right _ hp_emp))

theorem err_from_uninit_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (hlin : mode = .linear)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostErrFromUninitSpec heap block kindPtr initBytes maxStack pa sa deps.allocStack) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostErrFromUninitSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    (ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
        ptsTo kindPtr .full initBytes ∗ heap pa sa)))
    (Reaches.pure_left fun ⟨hx0, hbnd, hle48, hge8, ⟨k, hk11, htake8⟩, hp, hs⟩ => ?_)
  refine Reaches.materialize_uninit _ _ fun pad hpad => ?_
  have hfull_len : (initBytes ++ pad).length = 48 := by rw [List.length_append, hpad]; omega
  have hpts_join := (ptsTo_append (addr := kindPtr) (dq := .full) (bs1 := initBytes) (bs2 := pad) (by omega)).symm
  have hnonown : ProstKindNonOwning (initBytes ++ pad) :=
    ⟨k, hk11, by rw [List.take_append_of_le_length hge8, htake8]⟩
  have ⟨hm72p, hm72s⟩ := malloc_72_le_step
  have hcall := deps.err_from_ok hlin kindPtr .full (initBytes ++ pad) pa sa rb (32 + deps.allocStack) hsp (Nat.le_refl _)
  dsimp only [prostDecodeErrorFromSpec] at hcall
  refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
  · refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
      ((ptsTo kindPtr .full initBytes ∗ ptsTo (kindPtr + BitVec.ofNat 64 initBytes.length) .full pad) ∗ heap pa sa)) ?_
    rw [hpts_join]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hbnd, hfull_len, by omega, by omega⟩ Entails.rfl)))
  · refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜CalleeSavedPreserved rb rb'⌝ ∗
      (ptsTo kindPtr .full (initBytes ++ pad) ∗
        (regsOwn rb' ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
          ProstDecodeErrorInnerOwn block rb'.x0 (initBytes ++ pad) 0 [] ∗
          heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
      (Reaches.pure_left fun hcs => ?_)
    refine Reaches.bupd_left
      (Q := ptsToUninit kindPtr 48 ∗ (regsOwn rb' ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
        ProstDecodeErrOwn block rb'.x0 maxStack ∗
        heap (pa - prostErrStepPhys) (sa - prostErrStepSlots))) ?_ ?_
    · have herr := prostDecodeErrOwn_of_from block rb'.x0 (initBytes ++ pad) maxStack hnonown
      have hheap := deps.heap_mono (by omega : pa - prostErrStepPhys ≤ pa - mallocPhysCost 72)
        (by omega : sa - prostErrStepSlots ≤ sa - mallocSlotsCost 72)
      have huninit : ptsTo kindPtr .full (initBytes ++ pad) ⊢ |==> ptsToUninit kindPtr 48 := by
        simpa [hfull_len] using ptsTo_uninit_of_full kindPtr (initBytes ++ pad)
      exact Entails.trans (sepConj_mono huninit (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono herr hheap))))
        (bupd_frame_r _ _)
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_; sep_perm

theorem err_push_wrap_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (hlin : mode = .linear)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorPushSym) ctx
      (prostErrPushWrapSpec heap block selfPtr boxPtr entry k pa sa deps.allocStack deps.reallocStack) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostErrPushWrapSpec, ProstDecodeErrOwn]
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun kindBytes => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun stackCap => ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  refine Reaches.exists_left fun es => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ k ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    (⌜boxPtr ≠ 0#64 ∧ ProstKindNonOwning kindBytes ∧ es.length ≤ k ∧ stackCap ≤ 4 * es.length⌝ ∗
     (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max deps.allocStack deps.reallocStack) ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn block boxPtr kindBytes stackCap es ∗ heap pa sa)))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hk5, hp, hs⟩ =>
      Reaches.pure_left fun ⟨hne, hkind, hes, hcap⟩ => ?_)
  have ⟨hbud, hpa', hsa', hcap'⟩ := prostPushBudget_of_step (Nat.le_trans hes hk5) hcap hp hs
  have hcall := deps.err_push_ok hlin selfPtr .full boxPtr kindBytes stackCap es entry pa sa
    rb (176 + Nat.max deps.allocStack deps.reallocStack) hsp (Nat.le_refl _)
  dsimp only [prostDecodeErrorPushSpec] at hcall
  refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
  · exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩ Entails.rfl)))
  · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
    apply pure_sepConj_elim_left; intro hcs
    refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
    refine pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ (prostPushPhysAfter stackCap es.length pa))
    refine Entails.trans ?_ (sepExists_intro _ (prostPushSlotsAfter stackCap es.length sa))
    exact pure_sepConj_intro_left ⟨hpa', hsa'⟩ (sepConj_mono_right _ (sepConj_mono_left _
      (prostDecodeErrOwn_of_push block boxPtr kindBytes stackCap k es entry hne hkind hes hcap')))

theorem sub_decode_varint_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen)
    (hok : mode = .linear ∨ ∃ v r, decodeVarint cur = .ok (v, r)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintSpec heap block bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa deps.varintPhys deps.varintSlots deps.varintStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostDecodeVarintSpec heap block bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k)
      dq cur pa sa deps.varintPhys deps.varintSlots deps.varintStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.decode_varint_ok bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq cur pa sa hcur_max hok))
  · dsimp only [subDecodeVarintSpec, AbiSpec.frame, prostDecodeVarintSpec, frameProp, k]; exact sub_cursor_lift_pre
  · dsimp only [subDecodeVarintSpec, AbiSpec.frame, prostDecodeVarintSpec, frameProp]
    rcases hdv : decodeVarint cur with _ | ⟨val, cur'⟩
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 1#64 ∧ pa - deps.varintPhys ≤ pa' ∧ sa - deps.varintSlots ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗
          ProstDecodeErrOwn block rb'.x1 0 ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hp (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (prostSubCursorOwn_rejoin_ptsTo basePtr dq baseBs cur hle hbnd hcur))))
    · dsimp only; have ⟨hlt2, hd2⟩ := decodeVarint_suffix hdv
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         ((ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ heap pa sa))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine pure_sepConj_intro_left hp (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_)
      sep_perm

theorem sub_skip_field_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) (hlin : mode = .linear)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (subSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa deps.skipPhys deps.skipSlots deps.skipStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr
      (basePtr + BitVec.ofNat 64 k) dq cur pa sa deps.skipPhys deps.skipSlots deps.skipStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.skip_field_ok hlin wt tag depth bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq cur pa sa hcur_max))
  · dsimp only [subSkipFieldSpec, AbiSpec.frame, prostSkipFieldSpec, frameProp, k]; exact sub_cursor_lift_pre
  · dsimp only [subSkipFieldSpec, AbiSpec.frame, prostSkipFieldSpec, frameProp]
    rcases hsk : skipField wt tag cur depth with _ | cur'
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pa - deps.skipPhys ≤ pa' ∧ sa - deps.skipSlots ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗
          ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hp (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (prostSubCursorOwn_rejoin_ptsTo basePtr dq baseBs cur hle hbnd hcur))))
    · dsimp only; have ⟨hle2, hd2⟩ := skipField_suffix hsk
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         ((ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ heap pa sa))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine pure_sepConj_intro_left hp (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur hle2 hd2)) ?_)
      sep_perm

/-- Unified sub-cursor `bytes::merge` `AbiSpec` (`rfl`-equal to `subBytesMergeSpec` at `fresh = false`). -/
@[expose] def subBytesMergeUnifiedSpec (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rb' =>
    match mergeBytes wt cur with
    | .ok (newBs, cur') =>
      ∃ₛ pa' sa' : Nat, ⌜rb'.x0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn block vecPtr .full newBs ∗
        ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        SpqrByteVecOwn block vecPtr .full oldBs ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa'

@[simp] theorem subBytesMergeUnifiedSpec_frameX16 (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (oldBs baseBs cur : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur
      pa sa pn sn stk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem subBytesMergeUnifiedSpec_frameX30 (fresh : Bool) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (wt : WireType)
    (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac)
    (oldBs baseBs cur : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur
      pa sa pn sn stk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sub_bytes_merge_u_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (fresh : Bool) (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen)
    (hcan : mode = .canon → fresh = true ∧ ∃ newBs cur', mergeBytes wt cur = .ok (newBs, cur')) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur
        pa sa (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur) deps.bytesStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr
      (basePtr + BitVec.ofNat 64 k) dq oldBs cur pa sa
      (bytesCostP mode deps.bytesPhys wt cur) (bytesCostS mode deps.bytesSlots wt cur) deps.bytesStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.bytes_merge_ok fresh wt vecPtr bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k)
        dq oldBs cur pa sa hcur_max hcan))
  · dsimp only [subBytesMergeUnifiedSpec, AbiSpec.frame, prostBytesMergeUnifiedSpec, frameProp, k]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
        cur.length < 2 ^ 62 ∧ bytesCostP mode deps.bytesPhys wt cur ≤ pa ∧
        bytesCostS mode deps.bytesSlots wt cur ≤ sa⌝ ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs) ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa) (Entails.trans sub_cursor_lift_pre ?_); sep_perm
  · dsimp only [subBytesMergeUnifiedSpec, AbiSpec.frame, prostBytesMergeUnifiedSpec, frameProp]
    rcases hmb : mergeBytes wt cur with _ | ⟨newBs, cur'⟩
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pa - bytesCostP mode deps.bytesPhys wt cur ≤ pa' ∧ sa - bytesCostS mode deps.bytesSlots wt cur ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (SpqrByteVecOwn block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗
          ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hp (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (prostSubCursorOwn_rejoin_ptsTo basePtr dq baseBs cur hle hbnd hcur)))))
    · dsimp only; have ⟨hlt2, hd2⟩ := mergeBytes_suffix hmb
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64 ∧ pa - bytesCostP mode deps.bytesPhys wt cur ≤ pa' ∧ sa - bytesCostS mode deps.bytesSlots wt cur ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (SpqrByteVecOwn block vecPtr .full newBs ∗
          (ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left hp (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_))
      sep_perm

/-- Unified sub-cursor `message::merge` `AbiSpec` supporting distinct input/output ownership. -/
@[expose] def subMessageMergeUnifiedSpec {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = msgPtr ∧ rb.x2 = bufPtrPtr ∧
      depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    msgOwnIn block msgPtr .full msg ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rb' =>
    match mergeMessage mergeField wt msg cur depth with
    | .ok (msg', cur') =>
      ∃ₛ pa' sa' : Nat, ⌜rb'.x0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        msgOwnOut block msgPtr .full msg' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ mErr : M, ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        msgOwnOut block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block rb'.x0 maxStack ∗ heap pa' sa'

@[simp] theorem subMessageMergeUnifiedSpec_frameX16 {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr basePtr dq msg baseBs cur pa sa pn sn stk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem subMessageMergeUnifiedSpec_frameX30 {M : Type}
    (msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8)) (pa sa pn sn stk : Nat) :
    (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mf heap block wt depth maxStack msgPtr bufPtrPtr
      slicePtr basePtr dq msg baseBs cur pa sa pn sn stk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem sub_message_merge_u_ok {M : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr basePtr : BitVec 64}
    {dq : Dfrac} {msg : M} {baseBs cur : List (BitVec 8)} {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))
        dq msg cur pa sa physNeed slotsNeed stackNeed)) :
    AbiCallOk onExit entry ctx
      (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stackNeed) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq msg cur pa sa physNeed slotsNeed stackNeed).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) (AbiCallOk.frame frameProp hok)
  · dsimp only [subMessageMergeUnifiedSpec, AbiSpec.frame, prostMessageMergeUnifiedSpec, frameProp, k]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = msgPtr ∧ rb.x2 = bufPtrPtr ∧
        depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
        msgOwnIn block msgPtr .full msg) ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa) (Entails.trans sub_cursor_lift_pre ?_); sep_perm
  · dsimp only [subMessageMergeUnifiedSpec, AbiSpec.frame, prostMessageMergeUnifiedSpec, frameProp]
    rcases hmm : mergeMessage mergeField wt msg cur depth with _ | ⟨msg', cur'⟩
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro mErr
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (msgOwnOut block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗
          ProstDecodeErrOwn block rb'.x0 maxStack ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ mErr)
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hp (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (prostSubCursorOwn_rejoin_ptsTo basePtr dq baseBs cur hle hbnd hcur)))))
    · dsimp only; have ⟨hlt2, hd2⟩ := mergeMessage_suffix hmm
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (msgOwnOut block msgPtr .full msg' ∗
          (ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left hp (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_))
      sep_perm

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
