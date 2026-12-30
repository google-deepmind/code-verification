/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import

/-!
# Shared Canonical Step Evaluators, Flex Wrappers, & `SpqrProtoCodecDeps.toU` (`AutoArm64W1S3StepDefs`)

Provides:
1. `SpqrProtoCodecDeps.toU` lifting any linear `SpqrProtoCodecDeps` to `SpqrProtoCodecDepsU .linear`
   with `rfl`-identical costs and stack needs.
2. Unified stack-bound and entry-error discharge helpers (`stackNeedU_*`, `entry_err_*`, `need_ge_err_u`).
3. Remaining flex ownership wrappers for inlined `Unchunked` inner loops (`UcHdrSentFlexOwn`,
   `UcEkSentFlexOwn`, `UcHdrRecvFlexOwn`, `UcCt1SentEkRecvFlexOwn`), `maybeZeroCapByteVec_of_stp_str`,
   `maybeExactNestedByteVec_open`, and `maybeExactNestedByteVec_push`.
4. Exact canonical `stepCanon` functions for all 23 SPQR protobuf message types.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append length_leBytes64)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB ProtoAuthenticator EpochDirectionPB
  ChainEpochPB ChainPB VersionNegotiationPB PolynomialDecoder PolynomialEncoder
  V1State PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr decodeVarint mergeBytes
  mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep mergeMessageBin)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn
  UnchunkedHeaderSentPBOwn UnchunkedEkSentPBOwn UnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentEkReceivedPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergeMessage_suffix mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (SpqrProtoCodecDeps dealloc_no_refund_ok
  mergeMessage_of_bin_none)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (subs_hs_iff_le)
open LibsignalBinary.Proofs.Spqr.ProtoMergePolyVec (nested_byte_vec_grow_one_exact_ok
  spqrNestedByteVecOwn_push)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (polyCapAt polyGrowStepPhys polyGrowStepSlots6400)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode ExactNestedByteVecOwn LoopBudgetU MaybeExactNestedByteVecOwn MaybeZeroCapByteVecOwn
  SpqrProtoCodecDepsU bytesMergeCanonPhys bytesMergeCanonSlots exactNestedByteVec_push
  loopBudgetU_has_step_lin maybeZeroCapByteVec_of_words maybeZeroCapByteVec_to_spqrByteVecOwn
  mergeMsgCanon msgCanon_entry_props msgPhysNeedU msgSlotsNeedU polyCapAt_bounds
)

/-! ## 1. `SpqrProtoCodecDeps.toU` & Unified Stack / Entry Helpers -/

/-- Lifts any linear `SpqrProtoCodecDeps` to `SpqrProtoCodecDepsU .linear` with `rfl`-identical
cost and stack projections. -/
@[expose] noncomputable def spqrProtoCodecDepsToU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) :
    SpqrProtoCodecDepsU onExit pl ctx .linear m.Heap m.Block where
  heap_mono := fun hp hs => m.Heap_mono hp hs
  maxWireLen := deps.maxWireLen
  maxVecCap := deps.maxVecCap
  h_maxWireLen_lt := deps.h_maxWireLen_lt
  h_maxVecCap_req := fun _ => deps.h_maxVecCap_req
  varintPhys := deps.varintPhys
  varintSlots := deps.varintSlots
  varintStack := deps.varintStack
  skipPhys := deps.skipPhys
  skipSlots := deps.skipSlots
  skipStack := deps.skipStack
  bytesPhys := deps.bytesPhys
  bytesSlots := deps.bytesSlots
  bytesStack := deps.bytesStack
  growVecPhys := deps.growVecPhys
  growVecSlots := deps.growVecSlots
  growVecStack := 112 + Nat.max deps.allocStack deps.reallocStack
  allocStack := deps.allocStack
  reallocStack := deps.reallocStack
  freeStack := deps.freeStack
  h_canon_varint := fun h => nomatch h
  h_canon_stacks := fun h => nomatch h
  h_lin_growVecStack := fun _ => Nat.le_refl _
  decode_varint_ok := fun bufPtrPtr slicePtr dataPtr dq bs pa sa hlen _ =>
    deps.decode_varint_ok bufPtrPtr slicePtr dataPtr dq bs pa sa hlen
  skip_field_ok := fun _ wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa hlen =>
    deps.skip_field_ok wt tag depth bufPtrPtr slicePtr dataPtr dq bs pa sa hlen
  bytes_merge_ok := fun fresh wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa hlen _ =>
    AbiCallOk.conseq
      (spec := ProtoCodecDefs.prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr
        dataPtr dq oldBs bs pa sa deps.bytesPhys deps.bytesSlots deps.bytesStack)
      (Nat.le_refl _)
      (fun _ => sepConj_mono_right _ (sepConj_mono_left _
        (maybeZeroCapByteVec_to_spqrByteVecOwn fresh m.Block vecPtr oldBs)))
      (fun _ _ => Entails.rfl)
      (deps.bytes_merge_ok wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa hlen)
  err_from_ok := fun _ => deps.err_from_ok
  err_push_ok := fun _ => deps.err_push_ok
  grow_vec_ok := fun hdrPtr bufPtr vecs pa sa hmax hgrow_min _ =>
    nested_byte_vec_grow_one_exact_ok deps (hgrow_min rfl) hdrPtr bufPtr vecs pa sa hmax
  dealloc_ok := fun _ => dealloc_no_refund_ok deps

theorem spqrProtoCodecDepsToU_stepPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) :
    (spqrProtoCodecDepsToU deps).stepPhys = deps.stepPhys := rfl

theorem spqrProtoCodecDepsToU_stepSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) :
    (spqrProtoCodecDepsToU deps).stepSlots = deps.stepSlots := rfl

theorem spqrProtoCodecDepsToU_errPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) :
    (spqrProtoCodecDepsToU deps).errPhys = deps.errPhys := rfl

theorem spqrProtoCodecDepsToU_errSlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) :
    (spqrProtoCodecDepsToU deps).errSlots = deps.errSlots := rfl

theorem spqrProtoCodecDepsToU_stackNeedU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (lvl canonStk : Nat) :
    (spqrProtoCodecDepsToU deps).stackNeedU lvl canonStk = deps.levelStackNeed lvl := by
  induction lvl with
  | zero => rfl
  | succ k ih =>
    change 256 + (spqrProtoCodecDepsToU deps).levelStackNeed k = 256 + deps.levelStackNeed k
    exact congrArg (256 + ·) ih

private theorem levelStackNeed_ge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block) :
    ∀ l, 160 + 256 * l + deps.baseCalleeStack ≤ deps.levelStackNeed l
  | 0 => by dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega
  | k + 1 => by
    have ih := levelStackNeed_ge deps k
    dsimp only [SpqrProtoCodecDepsU.levelStackNeed]; omega

theorem stackNeedU_frame_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (lvl canonStk frame : Nat) (hlin_f : frame ≤ 160 + 256 * lvl) (hcan_f : frame ≤ canonStk) :
    frame ≤ deps.stackNeedU lvl canonStk := by
  cases mode with
  | canon => exact hcan_f
  | linear =>
    have hlvl := levelStackNeed_ge deps lvl
    dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega

theorem stackNeedU_varint_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (lvl canonStk frame : Nat) (hlin_f : frame ≤ 160 + 256 * lvl) (hcan_f : 5040 ≤ canonStk - frame) :
    deps.varintStack ≤ deps.stackNeedU lvl canonStk - frame := by
  cases mode with
  | canon => have := (deps.h_canon_stacks rfl).1; dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega
  | linear =>
    have hstk := deps.baseCalleeStack_bounds
    have hlvl := levelStackNeed_ge deps lvl
    dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega

theorem stackNeedU_bytes_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (lvl canonStk frame : Nat) (hlin_f : frame ≤ 160 + 256 * lvl) (hcan_f : 5264 ≤ canonStk - frame) :
    deps.bytesStack ≤ deps.stackNeedU lvl canonStk - frame := by
  cases mode with
  | canon => have := (deps.h_canon_stacks rfl).2.1; dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega
  | linear =>
    have hstk := deps.baseCalleeStack_bounds
    have hlvl := levelStackNeed_ge deps lvl
    dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega

theorem stackNeedU_growVec_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (lvl canonStk frame : Nat) (hlin_f : frame ≤ 160 + 256 * lvl) (hcan_f : 5072 ≤ canonStk - frame) :
    deps.growVecStack ≤ deps.stackNeedU lvl canonStk - frame := by
  cases mode with
  | canon => have := (deps.h_canon_stacks rfl).2.2; dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega
  | linear =>
    have hstk := deps.baseCalleeStack_bounds
    have hgv := deps.h_lin_growVecStack rfl
    have hlvl := levelStackNeed_ge deps lvl
    dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega

theorem stackNeedU_sub_le {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    (subLvl curLvl subCanon curCanon frame : Nat)
    (hlvl : subLvl < curLvl) (hframe : frame ≤ 256) (hcan : subCanon ≤ curCanon - frame) :
    deps.stackNeedU subLvl subCanon ≤ deps.stackNeedU curLvl curCanon - frame := by
  cases mode with
  | canon => dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega
  | linear =>
    have hmono : ∀ a b, a < b → deps.levelStackNeed a + 256 ≤ deps.levelStackNeed b := by
      intro a b hab
      induction b with
      | zero => omega
      | succ k ih =>
        dsimp only [SpqrProtoCodecDepsU.levelStackNeed]
        by_cases hEq : a = k
        · subst hEq; omega
        · have := ih (by omega); omega
    have := hmono subLvl curLvl hlvl
    dsimp only [SpqrProtoCodecDepsU.stackNeedU]; omega

theorem need_ge_varint_u {M F : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {k depth pa sa : Nat} {f0 : F} {m0 : M} {bs : List (BitVec 8)}
    (hk : 1 ≤ k)
    (hp : msgPhysNeedU mode mf sc deps.stepPhys deps.errPhys k .lengthDelimited f0 m0 bs depth ≤ pa)
    (hs : msgSlotsNeedU mode mf sc deps.stepSlots deps.errSlots k .lengthDelimited f0 m0 bs depth ≤ sa) :
    deps.varintPhys ≤ pa ∧ deps.varintSlots ≤ sa := by
  cases mode with
  | canon => have ⟨h0, h1⟩ := deps.h_canon_varint rfl; omega
  | linear =>
    have hep := deps.errPhys_bounds; have hes := deps.errSlots_bounds
    have hsp := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds
    have hne : ∀ {C E avail : Nat}, E ≤ C →
        mergePhysNeed mf C E k .lengthDelimited m0 bs depth ≤ avail → E ≤ avail := by
      intro C E avail hEC h
      unfold mergePhysNeed at h
      rcases hm : mergeMessage mf .lengthDelimited m0 bs depth with _ | ⟨_, bs'⟩ <;>
        rw [hm] at h <;> dsimp only at h
      · have : 1 * E ≤ (k + 1) * E := Nat.mul_le_mul_right E (by omega); omega
      · have ⟨hlt, _⟩ := mergeMessage_suffix hm
        have := Nat.mul_le_mul_left C (show 1 ≤ bs.length - bs'.length by omega); omega
    exact ⟨Nat.le_trans hep.2.1 (hne hsp.1 hp), Nat.le_trans hes.2.1 (hne hss.1 hs)⟩

theorem loopBudgetU_varint_le {M F : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode} {heap : Nat → Nat → SepProp}
    {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrProtoCodecDepsU onExit pl ctx mode heap block)
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {k pa sa limit depth depth' curP curS : Nat} {f0 curF : F} {m0 curM : M} {bs0 cur : List (BitVec 8)}
    (hgt : limit < cur.length)
    (hb : LoopBudgetU mode mf sc deps.stepPhys deps.errPhys deps.stepSlots deps.errSlots k pa sa
      f0 m0 bs0 depth curF curM cur limit depth' curP curS) :
    deps.varintPhys ≤ curP ∧ deps.varintSlots ≤ curS := by
  cases mode with
  | canon => have ⟨h0, h1⟩ := deps.h_canon_varint rfl; omega
  | linear =>
    have ⟨hcp, hcs⟩ := loopBudgetU_has_step_lin hgt rfl hb
    have hep := deps.errPhys_bounds; have hes := deps.errSlots_bounds
    have hsp := deps.stepPhys_bounds; have hss := deps.stepSlots_bounds
    omega

theorem entry_err_wt_is_linear {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {wt : WireType} {f0 : F} {m0 : M} {bs : List (BitVec 8)} {depth' : Nat}
    (hwt_ne : wt ≠ .lengthDelimited)
    (hcan : mode = .canon → (mergeMsgCanon mf sc wt f0 m0 bs (depth' + 1)).isSome = true) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon => exact absurd (msgCanon_entry_props (hcan rfl)).1 hwt_ne

theorem entry_dv_ok_or_lin {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f0 : F} {m0 : M} {bs : List (BitVec 8)} {depth' : Nat}
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited f0 m0 bs (depth' + 1)).isSome = true) :
    mode = .linear ∨ ∃ v r, decodeVarint bs = .ok (v, r) := by
  cases mode with
  | linear => exact Or.inl rfl
  | canon =>
    obtain ⟨_, len, rest0, _, _, _, hdv, _⟩ := msgCanon_entry_props (hcan rfl)
    exact Or.inr ⟨len, rest0, hdv⟩

theorem entry_err_dv_is_linear {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f0 : F} {m0 : M} {bs : List (BitVec 8)} {depth' : Nat} {edv : DecodeErr}
    (hdv : decodeVarint bs = .error edv)
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited f0 m0 bs (depth' + 1)).isSome = true) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, _, _, _, _, _, hdv', _⟩ := msgCanon_entry_props (hcan rfl)
    rw [hdv] at hdv'; nomatch hdv'

theorem entry_err_len_is_linear {M F : Type} {mode : BudgetMode}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {sc : F → M → BitVec 32 → WireType → List (BitVec 8) → Option (F × Nat × Nat)}
    {f0 : F} {m0 : M} {bs rest0 : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv : decodeVarint bs = .ok (len, rest0)) (hlt : rest0.length < len.toNat)
    (hcan : mode = .canon → (mergeMsgCanon mf sc .lengthDelimited f0 m0 bs (depth' + 1)).isSome = true) :
    mode = .linear := by
  cases mode with
  | linear => rfl
  | canon =>
    obtain ⟨_, len', rest0', _, _, _, hdv', hle', _⟩ := msgCanon_entry_props (hcan rfl)
    rw [hdv] at hdv'; simp only [Except.ok.injEq, Prod.mk.injEq] at hdv'
    rcases hdv' with ⟨rfl, rfl⟩; omega

theorem sub_len_bv_u {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) (hle : len.toNat ≤ n) :
    BitVec.ofNat 64 n - len = BitVec.ofNat 64 (n - len.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le ((subs_hs_iff_le hn).mpr hle),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

/-! ## 2. Additional Flex Ownership Wrappers & Exact-Nested Helpers -/

theorem maybeZeroCapByteVec_of_stp_str (fresh : Bool) (block : BitVec 64 → Nat → SepProp)
    (spFrame : BitVec 64) (hb : (spFrame + 8#64).toNat + 24 ≤ 2 ^ 64) :
    (ptsTo (spFrame + 8#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
      ptsTo (spFrame + 24#64) .full (leBytes64 0#64)) ⊢
      MaybeZeroCapByteVecOwn fresh block (spFrame + 8#64) [] := by
  have hsplit := ptsTo_append (addr := spFrame + 8#64) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 1#64) (by rw [length_leBytes64, length_leBytes64]; omega)
  have h8 : BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 := by rw [length_leBytes64]
  have h24 : (spFrame + 8#64) + 16#64 = spFrame + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [hsplit, h8, ← h24, sepConj_assoc]
  exact maybeZeroCapByteVec_of_words fresh block (spFrame + 8#64) 1#64 hb (by decide)

/-- Opens `MaybeExactNestedByteVecOwn` uniformly without splitting on `exact`. -/
theorem maybeExactNestedByteVec_open (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (vecs : List (List (BitVec 8))) :
    MaybeExactNestedByteVecOwn exact block hdrPtr vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(exact = true → cap = polyCapAt vecs.length ∧ vecs.length ≤ 16) ∧
          hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ vecs.length ≤ cap ∧ cap * 24 < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 24 ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
        (if cap = 0 then emp
         else SpqrByteVecSliceOwn block bufPtr .full vecs ∗
           (if (Dfrac.full : Dfrac) = .full then
             ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
             block bufPtr (cap * 24)
            else emp)) := by
  cases exact with
  | false =>
    unfold MaybeExactNestedByteVecOwn SpqrNestedByteVecOwn
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
      pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨(fun h => nomatch h), h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  | true =>
    unfold MaybeExactNestedByteVecOwn ExactNestedByteVecOwn
    simp only [↓reduceIte]
    refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨h1, h16, hnz, hal8, hbd⟩ => ?_
    have ⟨hle, h63⟩ := polyCapAt_bounds h16
    refine Entails.trans ?_ (sepExists_intro _ (polyCapAt vecs.length))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨fun _ => ⟨rfl, h16⟩, h1, hle, h63, hnz, hal8, hbd⟩ ?_
    by_cases h0 : polyCapAt vecs.length = 0 <;> simp only [h0, ↓reduceIte] <;> exact Entails.rfl

/-- Reassembles `MaybeExactNestedByteVecOwn` after pushing one `Vec<u8>`. -/
theorem maybeExactNestedByteVec_push (exact : Bool) (block : BitVec 64 → Nat → SepProp)
    (hdrPtr newPtr : BitVec 64) (newCap : Nat) (vecs : List (List (BitVec 8))) (newBs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlt : vecs.length < newCap)
    (hcap63 : newCap * 24 < 2 ^ 63) (hnz : newPtr ≠ 0#64) (hal8 : newPtr.toNat % 8 = 0)
    (hbnd : newPtr.toNat + newCap * 24 ≤ 2 ^ 64)
    (hex : exact = true → newCap = polyCapAt (vecs.length + 1) ∧ vecs.length < 16) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 (vecs.length + 1)) ∗
      SpqrByteVecSliceOwn block newPtr .full vecs ∗
      SpqrByteVecOwn block (newPtr + BitVec.ofNat 64 (vecs.length * 24)) .full newBs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 ((vecs.length + 1) * 24))
        ((newCap - (vecs.length + 1)) * 24) ∗ block newPtr (newCap * 24)) ⊢
      MaybeExactNestedByteVecOwn exact block hdrPtr (vecs ++ [newBs]) := by
  cases exact with
  | false =>
    exact spqrNestedByteVecOwn_push block hdrPtr newPtr newCap vecs newBs hhdr hlt hcap63 hnz hal8 hbnd
  | true =>
    obtain ⟨rfl, h16⟩ := hex rfl
    exact exactNestedByteVec_push block hdrPtr newPtr vecs newBs hhdr h16 hnz hal8 hbnd

@[expose] def UcHdrSentFlexOwn (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.HeaderSent) : SepProp :=
  ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr.1 block ptr u.ek ∗
  MaybeZeroCapByteVecOwn fr.2 block (ptr + 0x18#64) u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x30#64) .full u.auth ∗
  ptsToU64 (ptr + 0x60#64) .full u.epoch

theorem ucHdrSentFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.HeaderSent) :
    UcHdrSentFlexOwn (false, false) block ptr u = UnchunkedHeaderSentPBOwn block ptr .full u := rfl

theorem ucHdrSentFlexOwn_to_own (fr : Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.HeaderSent) :
    UcHdrSentFlexOwn fr block ptr u ⊢ UnchunkedHeaderSentPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr u.ek)
    (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2 block (ptr + 0x18#64) u.dk)))

@[expose] def UcEkSentFlexOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.EkSent) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr block ptr u.dk ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) .full u.auth ∗
  ptsToU64 (ptr + 0x48#64) .full u.epoch

theorem ucEkSentFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.EkSent) :
    UcEkSentFlexOwn false block ptr u = UnchunkedEkSentPBOwn block ptr .full u := rfl

theorem ucEkSentFlexOwn_to_own (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.EkSent) :
    UcEkSentFlexOwn fr block ptr u ⊢ UnchunkedEkSentPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block ptr u.dk))

@[expose] def UcHdrRecvFlexOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.HeaderReceived) : SepProp :=
  ⌜ptr.toNat + 0x50 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr block ptr u.hdr ∗
  OptProtoAuthenticatorOwn block (ptr + 0x18#64) .full u.auth ∗
  ptsToU64 (ptr + 0x48#64) .full u.epoch

theorem ucHdrRecvFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.HeaderReceived) :
    UcHdrRecvFlexOwn false block ptr u = UnchunkedHeaderReceivedPBOwn block ptr .full u := rfl

theorem ucHdrRecvFlexOwn_to_own (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.HeaderReceived) :
    UcHdrRecvFlexOwn fr block ptr u ⊢ UnchunkedHeaderReceivedPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block ptr u.hdr))

@[expose] def UcCt1SentEkRecvFlexOwn (fr : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) : SepProp :=
  ⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗
  MaybeZeroCapByteVecOwn fr.1 block ptr u.es ∗
  MaybeZeroCapByteVecOwn fr.2.1 block (ptr + 0x18#64) u.ek ∗
  MaybeZeroCapByteVecOwn fr.2.2 block (ptr + 0x30#64) u.ct1 ∗
  OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
  ptsToU64 (ptr + 0x78#64) .full u.epoch

theorem ucCt1SentEkRecvFlexOwn_false (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) :
    UcCt1SentEkRecvFlexOwn (false, false, false) block ptr u =
      UnchunkedCt1SentEkReceivedPBOwn block ptr .full u := rfl

theorem ucCt1SentEkRecvFlexOwn_to_own (fr : Bool × Bool × Bool) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (u : V1State.Unchunked.Ct1SentEkReceived) :
    UcCt1SentEkRecvFlexOwn fr block ptr u ⊢ UnchunkedCt1SentEkReceivedPBOwn block ptr .full u :=
  sepConj_mono_right _ (sepConj_mono
    (maybeZeroCapByteVec_to_spqrByteVecOwn fr.1 block ptr u.es)
    (sepConj_mono
      (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2.1 block (ptr + 0x18#64) u.ek)
      (sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr.2.2 block (ptr + 0x30#64) u.ct1))))

/-! ## 3. Canonical `stepCanon` Evaluators for All SPQR Protobuf Messages -/

@[expose] def chainParamsStepCanon (_ : Unit) (_ : ChainParamsPB) (tag : BitVec 32)
    (wt : WireType) (_ : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if (tag == 1#32 || tag == 2#32) && wt == .varint then some ((), 0, 0) else none

@[expose] def authStepCanon (fr : Bool × Bool) (_ : ProtoAuthenticator) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option ((Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 2#32 then
    if fr.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def epochDirStepCanon (fr : Bool × Bool) (_ : EpochDirectionPB) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option ((Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 3#32 then
    if fr.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def polyDecStepCanon (_ : Unit) (m : PolynomialDecoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 || tag == 2#32 || tag == 4#32 then
    if wt == .varint then some ((), 0, 0) else none
  else if tag == 3#32 then
    if m.pts.length < 16 && (mergeBytes wt rest).toOption.isSome then
      some ((),
        bytesMergeCanonPhys wt rest + polyGrowStepPhys m.pts.length,
        bytesMergeCanonSlots wt rest + polyGrowStepSlots6400 m.pts.length)
    else none
  else none

@[expose] def polyEncStepCanon (_ : Unit) (m : PolynomialEncoder) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some ((), 0, 0) else none
  else if tag == 2#32 then
    if m.pts.length < 16 && (mergeBytes wt rest).toOption.isSome then
      some ((),
        bytesMergeCanonPhys wt rest + polyGrowStepPhys m.pts.length,
        bytesMergeCanonSlots wt rest + polyGrowStepSlots6400 m.pts.length)
    else none
  else if tag == 3#32 then
    if m.polys.length < 16 && (mergeBytes wt rest).toOption.isSome then
      some ((),
        bytesMergeCanonPhys wt rest + polyGrowStepPhys m.polys.length,
        bytesMergeCanonSlots wt rest + polyGrowStepSlots6400 m.polys.length)
    else none
  else none

@[expose] def ucEkSentCt1RecvStepCanon (fr : Bool × Bool) (m : V1State.Unchunked.EkSentCt1Received)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) :
    Option ((Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 4#32 then
    if fr.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucCt1SentStepCanon (fr : Bool × Bool × Bool) (m : V1State.Unchunked.Ct1Sent)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) :
    Option ((Bool × Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2.1, fr.2.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 4#32 then
    if fr.2.1 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false, fr.2.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 5#32 then
    if fr.2.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, fr.2.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucKeysUnsampledStepCanon (_ : Unit) (m : V1State.Unchunked.KeysUnsampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some ((), 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some ((), p, s)
      | none => none
    else none
  else none

@[expose] def ucHeaderSentStepCanon (fr : Bool × Bool) (m : V1State.Unchunked.HeaderSent)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) :
    Option ((Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 4#32 then
    if fr.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucEkSentStepCanon (fr : Bool) (m : V1State.Unchunked.EkSent)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Bool × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr && (mergeBytes wt rest).toOption.isSome then
      some (false, bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucNoHeaderRecvStepCanon (_ : Unit) (m : V1State.Unchunked.NoHeaderReceived)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some ((), 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some ((), p, s)
      | none => none
    else none
  else none

@[expose] def ucHeaderRecvStepCanon (fr : Bool) (m : V1State.Unchunked.HeaderReceived)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Bool × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr && (mergeBytes wt rest).toOption.isSome then
      some (false, bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucCt1SentEkRecvStepCanon (fr : Bool × Bool × Bool)
    (m : V1State.Unchunked.Ct1SentEkReceived) (tag : BitVec 32) (wt : WireType)
    (rest : List (BitVec 8)) : Option ((Bool × Bool × Bool) × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some (fr, p, s)
      | none => none
    else none
  else if tag == 3#32 then
    if fr.1 && (mergeBytes wt rest).toOption.isSome then
      some ((false, fr.2.1, fr.2.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 4#32 then
    if fr.2.1 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, false, fr.2.2), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 5#32 then
    if fr.2.2 && (mergeBytes wt rest).toOption.isSome then
      some ((fr.1, fr.2.1, false), bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else none

@[expose] def ucCt2SentStepCanon (_ : Unit) (m : V1State.Unchunked.Ct2Sent)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 then
    if wt == .varint then some ((), 0, 0) else none
  else if tag == 2#32 then
    if m.auth.isNone then
      match mergeMsgCanon ProtoAuthenticator.mergeField authStepCanon wt (true, true) default rest 97 with
      | some (_, p, s) => some ((), p, s)
      | none => none
    else none
  else none

@[expose] def chunkedKUStepCanon (_ : Unit) (m : V1State.Chunked.KeysUnsampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.KeysUnsampled.mergeField ucKeysUnsampledStepCanon
        wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedKSStepCanon (_ : Unit) (m : V1State.Chunked.KeysSampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.HeaderSent.mergeField ucHeaderSentStepCanon
        wt (true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingHdr.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedHSStepCanon (_ : Unit) (m : V1State.Chunked.HeaderSent)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.EkSent.mergeField ucEkSentStepCanon
        wt true default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingEk.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 3#32 && m.receivingCt1.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedCRStepCanon (_ : Unit) (m : V1State.Chunked.Ct1Received)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
        wt (true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingEk.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedESCRStepCanon (_ : Unit) (m : V1State.Chunked.EkSentCt1Received)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.EkSentCt1Received.mergeField ucEkSentCt1RecvStepCanon
        wt (true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 3#32 && m.receivingCt2.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedNHRStepCanon (_ : Unit) (m : V1State.Chunked.NoHeaderReceived)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.NoHeaderReceived.mergeField ucNoHeaderRecvStepCanon
        wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.receivingHdr.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedHRStepCanon (_ : Unit) (m : V1State.Chunked.HeaderReceived)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.HeaderReceived.mergeField ucHeaderRecvStepCanon
        wt true default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.receivingEk.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedCSStepCanon (_ : Unit) (m : V1State.Chunked.Ct1Sampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        wt (true, true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingCt1.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 3#32 && m.receivingEk.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedERCSStepCanon (_ : Unit) (m : V1State.Chunked.EkReceivedCt1Sampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.Ct1SentEkReceived.mergeField ucCt1SentEkRecvStepCanon
        wt (true, true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingCt1.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedCAStepCanon (_ : Unit) (m : V1State.Chunked.Ct1Acknowledged)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.Ct1Sent.mergeField ucCt1SentStepCanon
        wt (true, true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.receivingEk.isNone then
    match mergeMsgCanon PolynomialDecoder.mergeField polyDecStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chunkedC2SStepCanon (_ : Unit) (m : V1State.Chunked.Ct2Sampled)
    (tag : BitVec 32) (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.uc.isNone then
    match mergeMsgCanon V1State.Unchunked.Ct2Sent.mergeField ucCt2SentStepCanon
        wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.sendingCt2.isNone then
    match mergeMsgCanon PolynomialEncoder.mergeField polyEncStepCanon wt () default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def v1StateStepCanon (_ : Unit) (m : V1State) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if !m.innerState.isNone then none
  else if tag == 1#32 then
    match mergeMsgCanon V1State.Chunked.KeysUnsampled.mergeField chunkedKUStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 2#32 then
    match mergeMsgCanon V1State.Chunked.KeysSampled.mergeField chunkedKSStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 3#32 then
    match mergeMsgCanon V1State.Chunked.HeaderSent.mergeField chunkedHSStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 4#32 then
    match mergeMsgCanon V1State.Chunked.Ct1Received.mergeField chunkedCRStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 5#32 then
    match mergeMsgCanon V1State.Chunked.EkSentCt1Received.mergeField chunkedESCRStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 6#32 then
    match mergeMsgCanon V1State.Chunked.NoHeaderReceived.mergeField chunkedNHRStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 7#32 then
    match mergeMsgCanon V1State.Chunked.HeaderReceived.mergeField chunkedHRStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 8#32 then
    match mergeMsgCanon V1State.Chunked.Ct1Sampled.mergeField chunkedCSStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 9#32 then
    match mergeMsgCanon V1State.Chunked.EkReceivedCt1Sampled.mergeField chunkedERCSStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 10#32 then
    match mergeMsgCanon V1State.Chunked.Ct1Acknowledged.mergeField chunkedCAStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else if tag == 11#32 then
    match mergeMsgCanon V1State.Chunked.Ct2Sampled.mergeField chunkedC2SStepCanon wt () default rest 99 with
    | some (_, p, s) => some ((), p, s) | none => none
  else none

@[expose] def vnStepCanon (fr : Bool) (m : VersionNegotiationPB) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Bool × Nat × Nat) :=
  if tag == 1#32 then
    if fr && (mergeBytes wt rest).toOption.isSome then
      some (false, bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 2#32 || tag == 3#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 4#32 && m.chainParams.isNone then
    match mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt () default rest 99 with
    | some (_, p, s) => some (fr, p, s)
    | none => none
  else none

@[expose] def chainEpochStepCanon (_ : Unit) (m : ChainEpochPB) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.send.isNone then
    match mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt (true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.recv.isNone then
    match mergeMsgCanon EpochDirectionPB.mergeField epochDirStepCanon wt (true, true) default rest 98 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

@[expose] def chainStepCanon (fr : Bool) (m : ChainPB) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Bool × Nat × Nat) :=
  if tag == 1#32 || tag == 2#32 || tag == 5#32 then
    if wt == .varint then some (fr, 0, 0) else none
  else if tag == 3#32 && m.links.length < 4 then
    match mergeMsgCanon ChainEpochPB.mergeField chainEpochStepCanon wt () default rest 99 with
    | some (_, p, s) =>
      some (fr,
        (if m.links.length = 0 then poolAllocPhys 448 else 0) + p,
        (if m.links.length = 0 then poolAllocSlots6400 448 else 0) + s)
    | none => none
  else if tag == 4#32 then
    if fr && (mergeBytes wt rest).toOption.isSome then
      some (false, bytesMergeCanonPhys wt rest, bytesMergeCanonSlots wt rest)
    else none
  else if tag == 6#32 && m.params.isNone then
    match mergeMsgCanon ChainParamsPB.mergeField chainParamsStepCanon wt () default rest 99 with
    | some (_, p, s) => some (fr, p, s)
    | none => none
  else none

@[expose] def pqRatchetStepCanon (_ : Unit) (m : PqRatchetState) (tag : BitVec 32)
    (wt : WireType) (rest : List (BitVec 8)) : Option (Unit × Nat × Nat) :=
  if tag == 1#32 && m.versionNegotiation.isNone then
    match mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 2#32 && m.chain.isNone then
    match mergeMsgCanon ChainPB.mergeField chainStepCanon wt true default rest 100 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else if tag == 3#32 && m.inner.isNone then
    match mergeMsgCanon V1State.mergeField v1StateStepCanon wt () default rest 100 with
    | some (_, p, s) => some ((), p, s)
    | none => none
  else none

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
