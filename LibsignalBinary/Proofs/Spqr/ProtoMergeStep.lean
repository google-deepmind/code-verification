/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.ProtoPB
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RawVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `prost` Callee Bundle, Sub-Cursor Wrappers, & `LoopBudget` (`ProtoMergeStep`)

Shared `SpqrProtoCodecDeps` bundle, linear `O(bs.length)` `LoopBudget` accounting, and reusable
`AbiCallOk` wrappers (`err_from_uninit_ok`, `err_push_wrap_ok`, `dealloc_no_refund_ok`,
`sub_decode_varint_ok`, `sub_skip_field_ok`, `sub_bytes_merge_ok`, `sub_message_merge_ok`) for
all SPQR `prost::encoding::message::merge` and `decode_state` proofs in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeStep

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_emp sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full bupd_frame_l bupd_frame_r length_leBytes64)
open Carbon.ObjLink (AtomId LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeVarint decodeKey skipField mergeBytes mergeMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (ProtoPrefixStep decodeVarint_length_lt
  decodeKey_length_lt mergeLoopBin mergeMessageBin mergeLoopBin_fuel
  mergeMessageBin_eq_proto_mergeMessage)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry ProstDecodeErrorInnerOwn
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter prostDecodeErrorFromSpec
  prostDecodeErrorPushSpec)
open LibsignalBinary.Proofs.Spqr.Defs (extRustDeallocSym extGrowOneVecU8Sym
  extProstDecodeErrorFromSym extProstDecodeErrorPushSym SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.RawVec (rawVecGrowOneCap rawVecGrowOneFreshSpec rawVecGrowOneGrowSpec)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstBufCursorOwn ProstKindNonOwning
  ProstDecodeErrOwn prostDecodeVarintSpec prostSkipFieldSpec prostBytesMergeSpec
  prostMessageMergeSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (decodeVarintAtom skipFieldAtom bytesMergeAtom
  decodeVarint_suffix skipField_suffix mergeBytes_suffix mergeMessage_suffix
  ProstSubCursorOwn prostSubCursorOwn_split prostSubCursorOwn_advance prostSubCursorOwn_rejoin_ptsTo
  prostErrStepPhys prostErrStepSlots malloc_72_le_step prostDecodeErrOwn_of_from
  prostPushBudget_of_step prostDecodeErrOwn_of_push mergePhysNeed)

/-! ## 1. Veneer Predicate & `SpqrProtoCodecDeps` -/

@[expose] def AtomNoVeneers (pl : LinkPlacement) (id : AtomId) (offs : List Nat) : Prop :=
  offs.all (fun off => pl.veneerAt id off == none) = true

theorem veneerAt_of_all {pl : LinkPlacement} {id : AtomId} {offs : List Nat} {off : Nat}
    (h : AtomNoVeneers pl id offs) (hmem : off ∈ offs := by decide) :
    pl.veneerAt id off = none :=
  beq_iff_eq.mp (List.all_eq_true.mp h off hmem)

structure SpqrProtoCodecDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) where
  maxWireLen : Nat
  maxVecCap : Nat
  h_maxWireLen_lt : maxWireLen < 2 ^ 62
  h_maxVecCap_req : 24 * rawVecGrowOneCap maxVecCap ≤ MAX_MALLOC_REQ
  varintPhys : Nat
  varintSlots : Nat
  varintStack : Nat
  skipPhys : Nat
  skipSlots : Nat
  skipStack : Nat
  bytesPhys : Nat
  bytesSlots : Nat
  bytesStack : Nat
  allocStack : Nat
  reallocStack : Nat
  freeStack : Nat
  decode_varint_ok : ∀ (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
        pa sa varintPhys varintSlots varintStack)
  skip_field_ok : ∀ (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat),
    bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr dataPtr dq bs
        pa sa skipPhys skipSlots skipStack)
  bytes_merge_ok : ∀ (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat), bs.length ≤ maxWireLen →
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        pa sa bytesPhys bytesSlots bytesStack)
  err_from_ok : ∀ (kindPtr : BitVec 64) (dq : Dfrac) (kindBytes : List (BitVec 8)) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostDecodeErrorFromSpec m.Heap m.Block kindPtr dq kindBytes pa sa allocStack)
  err_push_ok : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (boxPtr : BitVec 64)
    (kindBytes : List (BitVec 8)) (cap : Nat) (es : List ProstStackEntry)
    (entry : ProstStackEntry) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorPushSym) ctx
      (prostDecodeErrorPushSpec m.Heap m.Block selfPtr dq boxPtr kindBytes cap es entry
        pa sa allocStack reallocStack)
  grow_vec_fresh_ok : ∀ (selfPtr oldPtr : BitVec 64) (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (rawVecGrowOneFreshSpec m.Heap m.Block selfPtr oldPtr 24 pa sa allocStack)
  grow_vec_grow_ok : ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (rawVecGrowOneGrowSpec m.Heap m.Block selfPtr oldPtr 24 oldCap bs pa sa reallocStack)
  dealloc_ok : ∀ (ptr : BitVec 64) (req pa sa : Nat),
    AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStack)

namespace SpqrProtoCodecDeps

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
  {m : MallocngIface onExit pl}

@[expose] def growVecPhys (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := Nat.max (mallocPhysCost 96) (Nat.max 1081344 (reallocPhysCost (24 * rawVecGrowOneCap d.maxVecCap)))
@[expose] def growVecSlots (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := Nat.max (mallocSlotsCost 96) (Nat.max 36 (reallocSlotsCost (24 * rawVecGrowOneCap d.maxVecCap)))
@[expose] def errPhys (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := Nat.max prostErrStepPhys (Nat.max d.varintPhys d.skipPhys)
@[expose] def errSlots (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := Nat.max prostErrStepSlots (Nat.max d.varintSlots d.skipSlots)
@[expose] def stepPhys (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := d.bytesPhys + d.growVecPhys + d.errPhys
@[expose] def stepSlots (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat := d.bytesSlots + d.growVecSlots + d.errSlots

@[expose] def baseCalleeStack (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat :=
  Nat.max d.varintStack (Nat.max d.skipStack (Nat.max d.bytesStack (Nat.max d.freeStack (176 + Nat.max d.allocStack d.reallocStack))))

@[expose] def levelStackNeed (d : SpqrProtoCodecDeps onExit pl ctx m) : Nat → Nat
  | 0 => 160 + d.baseCalleeStack | k + 1 => 256 + d.levelStackNeed k

theorem errPhys_bounds (d : SpqrProtoCodecDeps onExit pl ctx m) : prostErrStepPhys ≤ d.errPhys ∧ d.varintPhys ≤ d.errPhys ∧ d.skipPhys ≤ d.errPhys := by
  unfold errPhys; simp only [Nat.max_def]; split_ifs <;> omega
theorem errSlots_bounds (d : SpqrProtoCodecDeps onExit pl ctx m) : prostErrStepSlots ≤ d.errSlots ∧ d.varintSlots ≤ d.errSlots ∧ d.skipSlots ≤ d.errSlots := by
  unfold errSlots; simp only [Nat.max_def]; split_ifs <;> omega
theorem stepPhys_bounds (d : SpqrProtoCodecDeps onExit pl ctx m) : d.errPhys ≤ d.stepPhys ∧ d.bytesPhys ≤ d.stepPhys ∧ d.bytesPhys + d.growVecPhys ≤ d.stepPhys := by unfold stepPhys; omega
theorem stepSlots_bounds (d : SpqrProtoCodecDeps onExit pl ctx m) : d.errSlots ≤ d.stepSlots ∧ d.bytesSlots ≤ d.stepSlots ∧ d.bytesSlots + d.growVecSlots ≤ d.stepSlots := by unfold stepSlots; omega

theorem baseCalleeStack_bounds (d : SpqrProtoCodecDeps onExit pl ctx m) :
    d.varintStack ≤ d.baseCalleeStack ∧ d.skipStack ≤ d.baseCalleeStack ∧ d.bytesStack ≤ d.baseCalleeStack ∧ d.freeStack ≤ d.baseCalleeStack ∧
      32 + d.allocStack ≤ d.baseCalleeStack ∧ 112 + d.allocStack ≤ d.baseCalleeStack ∧ 112 + d.reallocStack ≤ d.baseCalleeStack ∧
      176 + Nat.max d.allocStack d.reallocStack ≤ d.baseCalleeStack := by
  unfold baseCalleeStack; simp only [Nat.max_def]; split_ifs <;> omega

end SpqrProtoCodecDeps

/-! ## 2. Linear `LoopBudget` Invariant & Step Lemmas -/

@[expose] def LoopBudget {M : Type} (mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (C E k physAvail : Nat) (m0 : M) (bs0 : List (BitVec 8)) (depth : Nat) (curM : M) (cur : List (BitVec 8)) (limit depth' curPhys : Nat) : Prop :=
  match mergeLoopBin mf (cur.length - limit) curM cur limit depth' with
  | some _ => physAvail - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth + C * (cur.length - limit) ≤ curPhys
  | none => physAvail - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth + C * cur.length + (k + 1) * E ≤ curPhys

theorem loopBudget_init {M : Type} {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d)) {C E k physAvail : Nat} {m0 : M} {bs0 rest0 : List (BitVec 8)}
    {len : BitVec 64} {depth' : Nat} (hdv : decodeVarint bs0 = .ok (len, rest0)) (hle : len.toNat ≤ rest0.length)
    (hneed : mergePhysNeed mf C E k .lengthDelimited m0 bs0 (depth' + 1) ≤ physAvail) :
    LoopBudget mf C E k physAvail m0 bs0 (depth' + 1) m0 rest0 (rest0.length - len.toNat) depth' physAvail := by
  have hlt0 : rest0.length < bs0.length := decodeVarint_length_lt hdv
  have hbin := mergeMessageBin_eq_proto_mergeMessage hmf .lengthDelimited m0 bs0 depth'
  have hnot_lt : ¬ (rest0.length < len.toNat) := by omega
  unfold mergeMessageBin at hbin
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv, Except.toOption, hnot_lt] at hbin
  unfold LoopBudget; unfold mergePhysNeed at hneed ⊢
  rcases hloop : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' with _ | mFinal
  · rw [hloop] at hbin
    rcases hmm : mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) with _ | ⟨_, _⟩
    · rw [hmm] at hneed; dsimp only at hneed ⊢
      have := Nat.mul_le_mul_left C (show rest0.length ≤ bs0.length by omega); omega
    · rw [hmm] at hbin; nomatch hbin
  · rw [hloop] at hbin
    rcases hmm : mergeMessage mf .lengthDelimited m0 bs0 (depth' + 1) with _ | ⟨_, bs'⟩
    · rw [hmm] at hbin; nomatch hbin
    · rw [hmm] at hbin hneed; simp only [Option.some.injEq, Prod.mk.injEq] at hbin
      rcases hbin with ⟨_, rfl⟩; dsimp only at hneed ⊢; rw [List.length_drop] at hneed ⊢
      have := Nat.mul_le_mul_left C (show rest0.length - (rest0.length - len.toNat) ≤ bs0.length - (rest0.length - len.toNat) by omega)
      omega

theorem loopBudget_exit_ok {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E k physAvail : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)} {limit depth depth' curPhys : Nat}
    (heq : cur.length = limit)
    (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    physAvail - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth ≤ curPhys := by
  unfold LoopBudget at hb; subst heq; rw [mergeLoopBin.eq_def] at hb; simpa using hb

theorem loopBudget_err_direct {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E k physAvail : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)} {limit depth depth' curPhys : Nat}
    (hnone : mergeLoopBin mf (cur.length - limit) curM cur limit depth' = none)
    (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    E ≤ curPhys ∧ physAvail - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth ≤ curPhys - E := by
  unfold LoopBudget at hb; rw [hnone] at hb
  have hke : E ≤ (k + 1) * E := by rw [Nat.succ_mul]; exact Nat.le_add_left E (k * E)
  exact ⟨by omega, by omega⟩

theorem mergeLoopBin_limit_le_of_some {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {fuel : Nat} {m m' : M} {cur : List (BitVec 8)} {limit depth' : Nat}
    (h : mergeLoopBin mf fuel m cur limit depth' = some m') : limit ≤ cur.length := by
  rw [mergeLoopBin.eq_def] at h
  by_cases hle : cur.length ≤ limit
  · simp only [hle, ↓reduceIte] at h
    rcases heq : (cur.length == limit) with _ | _
    · simp [heq] at h
    · have := beq_iff_eq.mp heq; omega
  · omega

theorem loopBudget_step_ok {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {C E k physAvail : Nat} {m0 curM nextM : M} {bs0 cur rest rest' : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {limit depth depth' curPhys nextPhys cost : Nat}
    (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hstep : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcost : cost ≤ C * (cur.length - rest'.length)) (hafter : curPhys - cost ≤ nextPhys)
    (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    LoopBudget mf C E k physAvail m0 bs0 depth nextM rest' limit depth' nextPhys := by
  have hlt1 : rest.length < cur.length := decodeKey_length_lt hdk
  have hle2 : rest'.length ≤ rest.length := (hmf curM tag wt_f depth').length_le hstep
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
  have hstep_eq : mergeLoopBin mf (cur.length - limit) curM cur limit depth' =
      mergeLoopBin mf (rest'.length - limit) nextM rest' limit depth' := by
    rw [hf', mergeLoopBin.eq_def]
    simp only [show ¬ (cur.length ≤ limit) by omega, ↓reduceIte, hdk, hstep, Except.toOption]
    exact mergeLoopBin_fuel hmf (rest'.length - limit) rest' limit f' (rest'.length - limit)
      nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)
  unfold LoopBudget at hb ⊢; rw [hstep_eq] at hb
  rcases hnext : mergeLoopBin mf (rest'.length - limit) nextM rest' limit depth' with _ | mFinal
  · rw [hnext] at hb
    have hsplit : C * cur.length = C * (cur.length - rest'.length) + C * rest'.length := by
      rw [← Nat.left_distrib, Nat.sub_add_cancel (by omega)]
    omega
  · rw [hnext] at hb
    have hlim_le := mergeLoopBin_limit_le_of_some hnext
    have hsplit : C * (cur.length - limit) =
        C * (cur.length - rest'.length) + C * (rest'.length - limit) := by
      rw [← Nat.left_distrib, show (cur.length - rest'.length) + (rest'.length - limit) =
        cur.length - limit by omega]
    omega

theorem loopBudget_step_err {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8))}
    {C E k physAvail : Nat} {m0 curM : M} {bs0 cur rest : List (BitVec 8)}
    {tag : BitVec 32} {wt_f : WireType} {e : DecodeErr} {limit depth depth' curPhys : Nat}
    (hgt : limit < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr : mf curM tag wt_f rest depth' = .error e)
    (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    physAvail - mergePhysNeed mf C E k .lengthDelimited m0 bs0 depth +
      C * rest.length + C + (k + 1) * E ≤ curPhys := by
  have hlt1 : rest.length < cur.length := decodeKey_length_lt hdk
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - limit = f' + 1 := ⟨cur.length - limit - 1, by omega⟩
  have hnone : mergeLoopBin mf (cur.length - limit) curM cur limit depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ limit) by omega, hdk, herr, Except.toOption]
  unfold LoopBudget at hb; rw [hnone] at hb
  have hmul : C * rest.length + C ≤ C * cur.length := by
    have := Nat.mul_le_mul_left C (show rest.length + 1 ≤ cur.length by omega)
    rw [Nat.left_distrib, Nat.mul_one] at this; exact this
  omega

theorem mergeMessage_of_bin_none {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {wt : WireType} {m : M} {bs : List (BitVec 8)} {depth' : Nat}
    (hnone : mergeMessageBin mf wt m bs depth' = none) :
    ∃ e, mergeMessage mf wt m bs (depth' + 1) = .error e := by
  have h := mergeMessageBin_eq_proto_mergeMessage hmf wt m bs depth'; rw [hnone] at h
  rcases hmm : mergeMessage mf wt m bs (depth' + 1) with e | ⟨_, _⟩
  · exact ⟨e, rfl⟩
  · rw [hmm] at h; nomatch h

theorem mergeMessage_of_bin_some {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat →
      Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {wt : WireType} {m m' : M} {bs bs' : List (BitVec 8)} {depth' : Nat}
    (hsome : mergeMessageBin mf wt m bs depth' = some (m', bs')) :
    mergeMessage mf wt m bs (depth' + 1) = .ok (m', bs') := by
  have h := mergeMessageBin_eq_proto_mergeMessage hmf wt m bs depth'; rw [hsome] at h
  rcases hmm : mergeMessage mf wt m bs (depth' + 1) with _ | ⟨_, _⟩
  · rw [hmm] at h; nomatch h
  · rw [hmm] at h; simp only [Except.toOption, Option.some.injEq] at h; rw [← h]

/-! ## 3. `DecodeError`, Dealloc, & Sub-Cursor `AbiCallOk` Wrappers -/

@[expose] def freeBlockNoRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req pa sa freeStack : Nat) : AbiSpec where
  stackNeed := freeStack
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
  post := fun _ _ => heap pa sa

theorem dealloc_no_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m) (ptr : BitVec 64) (req pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.freeStack) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa deps.freeStack)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_) (deps.dealloc_ok ptr req pa sa)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

@[expose] def prostErrFromUninitSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa allocStack : Nat) : AbiSpec where
  stackNeed := 32 + allocStack
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    ptsTo kindPtr .full initBytes ∗
    ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗ heap pa sa
  post := fun _ rb' =>
    ptsToUninit kindPtr 48 ∗ ProstDecodeErrOwn block rb'.x0 maxStack ∗
    heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)

theorem err_from_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostErrFromUninitSpec m.Heap m.Block kindPtr initBytes maxStack pa sa deps.allocStack) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [prostErrFromUninitSpec]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      (∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    (ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
        ptsTo kindPtr .full initBytes ∗ m.Heap pa sa)))
    (Reaches.pure_left fun ⟨hx0, hbnd, hle48, hge8, ⟨k, hk11, htake8⟩, hp, hs⟩ => ?_)
  refine Reaches.materialize_uninit _ _ fun pad hpad => ?_
  have hfull_len : (initBytes ++ pad).length = 48 := by rw [List.length_append, hpad]; omega
  have hpts_join := (ptsTo_append (addr := kindPtr) (dq := .full) (bs1 := initBytes) (bs2 := pad) (by omega)).symm
  have hnonown : ProstKindNonOwning (initBytes ++ pad) :=
    ⟨k, hk11, by rw [List.take_append_of_le_length hge8, htake8]⟩
  have ⟨hm72p, hm72s⟩ := malloc_72_le_step
  have hcall := deps.err_from_ok kindPtr .full (initBytes ++ pad) pa sa rb (32 + deps.allocStack) hsp (Nat.le_refl _)
  dsimp only [prostDecodeErrorFromSpec] at hcall
  refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
  · refine Entails.trans (by sep_perm : _ ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
      ((ptsTo kindPtr .full initBytes ∗ ptsTo (kindPtr + BitVec.ofNat 64 initBytes.length) .full pad) ∗ m.Heap pa sa)) ?_
    rw [hpts_join]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hbnd, hfull_len, by omega, by omega⟩ Entails.rfl)))
  · refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜CalleeSavedPreserved rb rb'⌝ ∗
      (ptsTo kindPtr .full (initBytes ++ pad) ∗
        (regsOwn rb' ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
          ProstDecodeErrorInnerOwn m.Block rb'.x0 (initBytes ++ pad) 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
      (Reaches.pure_left fun hcs => ?_)
    refine Reaches.bupd_left
      (Q := ptsToUninit kindPtr 48 ∗ (regsOwn rb' ∗ StackBelow rb.sp (32 + deps.allocStack) ∗
        ProstDecodeErrOwn m.Block rb'.x0 maxStack ∗
        m.Heap (pa - prostErrStepPhys) (sa - prostErrStepSlots))) ?_ ?_
    · have herr := prostDecodeErrOwn_of_from m.Block rb'.x0 (initBytes ++ pad) maxStack hnonown
      have hheap := m.Heap_mono (by omega : pa - prostErrStepPhys ≤ pa - mallocPhysCost 72)
        (by omega : sa - prostErrStepSlots ≤ sa - mallocSlotsCost 72)
      have huninit : ptsTo kindPtr .full (initBytes ++ pad) ⊢ |==> ptsToUninit kindPtr 48 := by
        simpa [hfull_len] using ptsTo_uninit_of_full kindPtr (initBytes ++ pad)
      exact Entails.trans (sepConj_mono huninit (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono herr hheap))))
        (bupd_frame_r _ _)
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_; sep_perm

@[expose] def prostErrPushWrapSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa allocStack reallocStack : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max allocStack reallocStack
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ k ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
  post := fun _ _ =>
    ∃ₛ pa' sa' : Nat, ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa'

theorem err_push_wrap_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr extProstDecodeErrorPushSym) ctx
      (prostErrPushWrapSpec m.Heap m.Block selfPtr boxPtr entry k pa sa deps.allocStack deps.reallocStack) := by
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
      ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes stackCap es ∗ m.Heap pa sa)))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hk5, hp, hs⟩ =>
      Reaches.pure_left fun ⟨hne, hkind, hes, hcap⟩ => ?_)
  have ⟨hbud, hpa', hsa', hcap'⟩ := prostPushBudget_of_step (Nat.le_trans hes hk5) hcap hp hs
  have hcall := deps.err_push_ok selfPtr .full boxPtr kindBytes stackCap es entry pa sa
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
      (prostDecodeErrOwn_of_push m.Block boxPtr kindBytes stackCap k es entry hne hkind hes hcap')))

theorem prostSubCursorOwn_forget_slice (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs cur : List (BitVec 8)) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      |==> (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16) := by
  unfold ProstSubCursorOwn ProstBufCursorOwn
  apply pure_sepConj_elim_left; rintro ⟨_, _, _⟩
  apply pure_sepConj_elim_left; rintro ⟨_, hsl16, _⟩
  have hpair : (ptsToU64 slicePtr .full (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
      |==> ptsToUninit slicePtr 16 := by
    have hcat := (ptsTo_append (addr := slicePtr) (dq := .full)
      (bs1 := leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)))
      (bs2 := leBytes64 (BitVec.ofNat 64 cur.length))
      (by rw [length_leBytes64, length_leBytes64]; omega)).symm
    have h8 : (8#64 : BitVec 64) =
        BitVec.ofNat 64 (leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length))).length := by
      rw [length_leBytes64]
    have h16 : (leBytes64 (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) ++
        leBytes64 (BitVec.ofNat 64 cur.length)).length = 16 := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    change (ptsTo slicePtr .full _ ∗ ptsTo (slicePtr + 8#64) .full _) ⊢ _
    rw [h8, hcat, ← h16]
    exact ptsTo_uninit_of_full slicePtr _
  exact Entails.trans (sepConj_mono_right _ hpair) (bupd_frame_l _ _)

theorem prostSubCursorOwn_finish_ok (bufPtrPtr slicePtr basePtr : BitVec 64)
    (baseBs rest0 cur : List (BitVec 8)) (len : Nat)
    (hr0 : rest0 = baseBs.drop (baseBs.length - rest0.length))
    (hr0_le : rest0.length ≤ baseBs.length) (hlen_le : len ≤ rest0.length)
    (hcur_len : cur.length = rest0.length - len) :
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ⊢
      (⌜cur = rest0.drop len⌝ ∗
       ProstBufCursorOwn bufPtrPtr slicePtr
         (basePtr + BitVec.ofNat 64 (baseBs.length - (rest0.drop len).length))
         (rest0.drop len)) := by
  unfold ProstSubCursorOwn
  apply pure_sepConj_elim_left; rintro ⟨_, _, hcur_eq⟩
  have hdrop_eq : cur = rest0.drop len := by
    rw [hcur_eq, hr0, List.drop_drop]; congr 1; omega
  refine pure_sepConj_intro_left hdrop_eq ?_
  rw [← hdrop_eq]; exact Entails.rfl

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

@[expose] def subDecodeVarintSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rb' =>
    match decodeVarint cur with
    | .ok (val, cur') =>
      ⌜rb'.x0 = 0#64 ∧ rb'.x1 = val⌝ ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ pa' sa' : Nat, ⌜rb'.x0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block rb'.x1 0 ∗ heap pa' sa'

theorem sub_decode_varint_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa deps.varintPhys deps.varintSlots deps.varintStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k)
      dq cur pa sa deps.varintPhys deps.varintSlots deps.varintStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.decode_varint_ok bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq cur pa sa hcur_max))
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
          ProstDecodeErrOwn m.Block rb'.x1 0 ∗ m.Heap pa' sa'))) ?_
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
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ m.Heap pa sa))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine pure_sepConj_intro_left hp (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_)
      sep_perm

@[expose] def subSkipFieldSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧
      depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rb' =>
    match skipField wt tag cur depth with
    | .ok cur' =>
      ⌜rb'.x0 = 0#64⌝ ∗ ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
    | .error _ =>
      ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block rb'.x0 0 ∗ heap pa' sa'

theorem sub_skip_field_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (subSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur
        pa sa deps.skipPhys deps.skipSlots deps.skipStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostSkipFieldSpec m.Heap m.Block wt tag depth bufPtrPtr slicePtr
      (basePtr + BitVec.ofNat 64 k) dq cur pa sa deps.skipPhys deps.skipSlots deps.skipStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.skip_field_ok wt tag depth bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq cur pa sa hcur_max))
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
          ProstDecodeErrOwn m.Block rb'.x0 0 ∗ m.Heap pa' sa'))) ?_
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
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ m.Heap pa sa))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine pure_sepConj_intro_left hp (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur hle2 hd2)) ?_)
      sep_perm

@[expose] def subBytesMergeSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    SpqrByteVecOwn block vecPtr .full oldBs ∗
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

theorem sub_bytes_merge_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrProtoCodecDeps onExit pl ctx m)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8))
    (pa sa : Nat) (hcur_max : cur.length ≤ deps.maxWireLen) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (subBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur
        pa sa deps.bytesPhys deps.bytesSlots deps.bytesStack) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr
      (basePtr + BitVec.ofNat 64 k) dq oldBs cur pa sa deps.bytesPhys deps.bytesSlots deps.bytesStack).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_)
    (AbiCallOk.frame frameProp
      (deps.bytes_merge_ok wt vecPtr bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq oldBs cur pa sa hcur_max))
  · dsimp only [subBytesMergeSpec, AbiSpec.frame, prostBytesMergeSpec, frameProp, k]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
        cur.length < 2 ^ 62 ∧ deps.bytesPhys ≤ pa ∧ deps.bytesSlots ≤ sa⌝ ∗
        SpqrByteVecOwn m.Block vecPtr .full oldBs) ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ m.Heap pa sa) (Entails.trans sub_cursor_lift_pre ?_); sep_perm
  · dsimp only [subBytesMergeSpec, AbiSpec.frame, prostBytesMergeSpec, frameProp]
    rcases hmb : mergeBytes wt cur with _ | ⟨newBs, cur'⟩
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pa - deps.bytesPhys ≤ pa' ∧ sa - deps.bytesSlots ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (SpqrByteVecOwn m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
          (ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗
          ProstDecodeErrOwn m.Block rb'.x0 0 ∗ m.Heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      exact pure_sepConj_intro_left hp (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_left _ (prostSubCursorOwn_rejoin_ptsTo basePtr dq baseBs cur hle hbnd hcur)))))
    · dsimp only; have ⟨hlt2, hd2⟩ := mergeBytes_suffix hmb
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜rb'.x0 = 0#64 ∧ pa - deps.bytesPhys ≤ pa' ∧ sa - deps.bytesSlots ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (SpqrByteVecOwn m.Block vecPtr .full newBs ∗
          (ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ m.Heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left hp (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_))
      sep_perm

@[expose] def subMessageMergeSpec {M : Type}
    (msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp)
    (mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8)))
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (wt : WireType) (depth maxStack : Nat) (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8)) (pa sa physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = msgPtr ∧ rb.x2 = bufPtrPtr ∧
      depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
    msgOwn block msgPtr .full msg ∗
    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗ ptsTo basePtr dq baseBs ∗ heap pa sa
  post := fun _ rb' =>
    match mergeMessage mergeField wt msg cur depth with
    | .ok (msg', cur') =>
      ∃ₛ pa' sa' : Nat, ⌜rb'.x0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        msgOwn block msgPtr .full msg' ∗
        ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗ ptsTo basePtr dq baseBs ∗ heap pa' sa'
    | .error _ =>
      ∃ₛ mErr : M, ∃ₛ pa' sa' : Nat, ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        msgOwn block msgPtr .full mErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo basePtr dq baseBs ∗
        ProstDecodeErrOwn block rb'.x0 maxStack ∗ heap pa' sa'

theorem sub_message_merge_ok {M : Type} {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {wt : WireType} {depth maxStack : Nat} {msgPtr bufPtrPtr slicePtr basePtr : BitVec 64}
    {dq : Dfrac} {msg : M} {baseBs cur : List (BitVec 8)} {pa sa physNeed slotsNeed stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx
      (prostMessageMergeSpec msgOwn mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr
        (basePtr + BitVec.ofNat 64 (baseBs.length - cur.length)) dq msg cur pa sa physNeed slotsNeed stackNeed)) :
    AbiCallOk onExit entry ctx
      (subMessageMergeSpec msgOwn mergeField heap block wt depth maxStack
        msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stackNeed) := by
  let k := baseBs.length - cur.length
  let frameProp := ptsTo basePtr dq (baseBs.take k) ∗
    ⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝
  refine AbiCallOk.conseq
    (spec := (prostMessageMergeSpec msgOwn mergeField heap block wt depth maxStack
      msgPtr bufPtrPtr slicePtr (basePtr + BitVec.ofNat 64 k) dq msg cur pa sa physNeed slotsNeed stackNeed).frame frameProp)
    (Nat.le_refl _) (fun rb => ?_) (fun _ rb' => ?_) (AbiCallOk.frame frameProp hok)
  · dsimp only [subMessageMergeSpec, AbiSpec.frame, prostMessageMergeSpec, frameProp, k]
    refine Entails.trans (by sep_perm : _ ⊢
      (⌜rb.x0.truncate 8 = wt.toU32.truncate 8 ∧ rb.x1 = msgPtr ∧ rb.x2 = bufPtrPtr ∧
        depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
        msgOwn block msgPtr .full msg) ∗
      ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
      ptsTo basePtr dq baseBs ∗ heap pa sa) (Entails.trans sub_cursor_lift_pre ?_); sep_perm
  · dsimp only [subMessageMergeSpec, AbiSpec.frame, prostMessageMergeSpec, frameProp]
    rcases hmm : mergeMessage mergeField wt msg cur depth with _ | ⟨msg', cur'⟩
    · dsimp only; rw [sepExists_sepConj_left]; apply sepExists_elim; intro mErr
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro pa'
      rw [sepExists_sepConj_left]; apply sepExists_elim; intro sa'
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
        (⌜cur.length ≤ baseBs.length ∧ basePtr.toNat + baseBs.length ≤ 2 ^ 64 ∧ cur = baseBs.drop k⌝ ∗
         (msgOwn block msgPtr .full mErr ∗ ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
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
         (msgOwn block msgPtr .full msg' ∗
          (ProstBufCursorOwn bufPtrPtr slicePtr
            ((basePtr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (cur.length - cur'.length)) cur' ∗
           ptsTo (basePtr + BitVec.ofNat 64 k) dq cur ∗ ptsTo basePtr dq (baseBs.take k)) ∗ heap pa' sa'))) ?_
      apply pure_sepConj_elim_left; intro hp; apply pure_sepConj_elim_left; rintro ⟨hle, hbnd, hcur⟩
      refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
      refine pure_sepConj_intro_left hp (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _
        (prostSubCursorOwn_advance bufPtrPtr slicePtr basePtr dq baseBs cur cur' hle hbnd hcur (Nat.le_of_lt hlt2) hd2)) ?_))
      sep_perm

end LibsignalBinary.Proofs.Spqr.ProtoMergeStep
