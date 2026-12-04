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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMutators1

/-!
# `RatchetState::consume_message_key` Spec, Budgets, & Slice Helpers (`Protocol.DoubleRatchet2a`)

Defines `ratchetConsumeMessageKeySpec` (`rfl`-identical to
`Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec`), branch-exact heap/stack budgets,
`ProtoMessageKeySliceOwn` byte-relocation and `memmove` slice-shift lemmas, epilogue helper
`consume_epilogue_7b0`, and `RatchetState` / `ProtoChain` packers for `P109` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  sepExists_intro sepExists_elim sepExists_mono sepImp_intro sepImp_mp
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  bupd_intro bupd_frame_r
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (
  ShaCompress PublicKey ChainKey MessageKeyGenerator ReceiverChain RatchetState
  MessageType SignalProtocolError maxMessageKeys
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  messageTypeByte RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn
  OptSenderChainAt RatchetStateOwn
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp SimdCsEq simdCsEq_refl simdCsEq_upd simdCsEq_v8_15 simdCsEq_step
  RelocAt reloc_ptsTo reloc_pure reloc_exists reloc_pair reloc_congr reloc_vecU8
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_forget_vec_data)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (MessageKeyGenVal)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (
  ratchetConsumeMessageKeyAtom ConsumeMessageKeyResultOwn protoChainSliceOwn_split
)

/-! ## 1. `RatchetState::consume_message_key` `AbiSpec` & Exact Heap/Stack Budgets -/

/-- `RatchetState::consume_message_key(rs @ x0, theirEk @ x1, ck @ x2, counter @ w3,
msgType @ w4, addr @ x5/x6, sret @ x8 : 88 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.ratchetConsumeMessageKeySpec`). -/
@[expose] def ratchetConsumeMessageKeySpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = rsPtr ∧ rb.x1 = theirEkPtr ∧ rb.x2 = ckPtr ∧
      rb.x3.truncate 32 = counter ∧ rb.x4.truncate 8 = messageTypeByte msgType ∧
      rb.x5 = addrStrPtr ∧ rb.x6 = BitVec.ofNat 64 addrStr.length ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      addrStr.length < 2 ^ 63 ∧ addrStrPtr.toNat + addrStr.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x58 ∗
    RatchetStateOwn block rsPtr .full rs ∗
    PublicKeyAt theirEkPtr dqEk theirEk ∗
    ChainKeyAt ckPtr dqCk ck ∗
    ptsTo addrStrPtr dqAddr addrStr ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    let (res, rs') := RatchetState.consumeMessageKey F theirEk ck counter msgType rs
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      ConsumeMessageKeyResultOwn block sretPtr .full (res.map MessageKeyGenVal.seed) ∗
      RatchetStateOwn block rsPtr .full rs' ∗
      PublicKeyAt theirEkPtr dqEk theirEk ∗
      ptsToUninit ckPtr 36 ∗
      ptsTo addrStrPtr dqAddr addrStr ∗
      heap pa sa

@[simp] theorem ratchetConsumeMessageKeySpec_frameX16 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (pa sa pn sln sn : Nat) :
    (ratchetConsumeMessageKeySpec F heap block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem ratchetConsumeMessageKeySpec_frameX30 (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (pa sa pn sln sn : Nat) :
    (ratchetConsumeMessageKeySpec F heap block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
      dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Remaining `RawVec<MessageKey>::grow_one` doublings before capacity exceeds `2000` (`≤ 11`). -/
@[expose] def growCredits (cap : Nat) : Nat :=
  if 2001 ≤ cap then 0
  else if 1001 ≤ cap then 1
  else if 501 ≤ cap then 2
  else if 251 ≤ cap then 3
  else if 126 ≤ cap then 4
  else if 63 ≤ cap then 5
  else if 32 ≤ cap then 6
  else if 16 ≤ cap then 7
  else if 8 ≤ cap then 8
  else if 4 ≤ cap then 9
  else if 1 ≤ cap then 10
  else 11

theorem growCredits_le_11 (cap : Nat) : growCredits cap ≤ 11 := by
  unfold growCredits
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem if_t {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : c) :
    (if c then t else e) = t := by
  split
  · rfl
  · contradiction

private theorem if_f {α : Sort _} {c : Prop} [Decidable c] {t e : α} (h : ¬ c) :
    (if c then t else e) = e := by
  split
  · contradiction
  · rfl

theorem growCredits_step {cap : Nat} (hle : cap ≤ 2000) :
    growCredits (rawVecGrowOneCap cap) + 1 ≤ growCredits cap := by
  have hcases :
      cap = 0 ∨ cap = 1 ∨ cap = 2 ∨ cap = 3 ∨
      (4 ≤ cap ∧ cap ≤ 7) ∨ (8 ≤ cap ∧ cap ≤ 15) ∨
      (16 ≤ cap ∧ cap ≤ 31) ∨ (32 ≤ cap ∧ cap ≤ 62) ∨
      (63 ≤ cap ∧ cap ≤ 125) ∨ (126 ≤ cap ∧ cap ≤ 250) ∨
      (251 ≤ cap ∧ cap ≤ 500) ∨ (501 ≤ cap ∧ cap ≤ 1000) ∨
      (1001 ≤ cap ∧ cap ≤ 2000) := by omega
  rcases hcases with rfl | rfl | rfl | rfl | h | h | h | h | h | h | h | h | h
  · decide
  · decide
  · decide
  · decide
  all_goals {
    have hm : rawVecGrowOneCap cap = 2 * cap := by unfold rawVecGrowOneCap; rw [Nat.max_eq_max]; omega
    rw [hm]; unfold growCredits
    repeat (first | rw [if_f (by omega)] | rw [if_t (by omega)])
  }

/-- Branch-exact physical-memory ceiling for `RatchetState::consume_message_key`. -/
@[expose] def ratchetConsumeMkPhysNeed (rs : RatchetState) (ck : ChainKey)
    (counter : BitVec 32) : Nat :=
  if counter < ck.index then 0
  else
    let jump := (counter - ck.index).toNat
    if rs.maxForwardJumps < jump then mallocPhysCost 36
    else (jump + 2) * mallocPhysCost 32 + 11 * reallocPhysCost 20000

/-- Branch-exact `vaSlots` ceiling for `RatchetState::consume_message_key`. -/
@[expose] def ratchetConsumeMkSlotsNeed (rs : RatchetState) (ck : ChainKey)
    (counter : BitVec 32) : Nat :=
  if counter < ck.index then 0
  else
    let jump := (counter - ck.index).toNat
    if rs.maxForwardJumps < jump then mallocSlotsCost 36
    else (jump + 2) * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000

theorem ratchetConsumeMkPhysNeed_le_max (rs : RatchetState) (ck : ChainKey)
    (counter : BitVec 32) :
    ratchetConsumeMkPhysNeed rs ck counter ≤
      Nat.max (mallocPhysCost 36)
        ((rs.maxForwardJumps + 2) * mallocPhysCost 32 + 11 * reallocPhysCost 20000) := by
  unfold ratchetConsumeMkPhysNeed
  split
  · omega
  · dsimp only
    split
    · exact Nat.le_max_left _ _
    · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

theorem ratchetConsumeMkSlotsNeed_le_max (rs : RatchetState) (ck : ChainKey)
    (counter : BitVec 32) :
    ratchetConsumeMkSlotsNeed rs ck counter ≤
      Nat.max (mallocSlotsCost 36)
        ((rs.maxForwardJumps + 2) * mallocSlotsCost 32 + 11 * reallocSlotsCost 20000) := by
  unfold ratchetConsumeMkSlotsNeed
  split
  · omega
  · dsimp only
    split
    · exact Nat.le_max_left _ _
    · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

/-- Stack ceiling for `RatchetState::consume_message_key` (`480` B frame + max callee stack). -/
@[expose] def ratchetConsumeMkStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (panicStack : Nat := 0) : Nat :=
  480 + Nat.max 5120
    (Nat.max (112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed))
      (Nat.max m.freeStackNeed (240 + panicStack)))

/-! ## 2. Saved Stack Frame, Epilogue `+0x7b0`, & `ProtoMessageKeySliceOwn` Relocation -/

/-- Callee-saved register spill area at `spF + 0x180 .. spF + 0x1e0` (`spF = rb0.sp - 480#64`). -/
@[expose] def ConsumeSavedRegs (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spF + 0x1b0#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x1c0#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0x1d0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Shared epilogue `+0x7b0 .. +0x7cc` (`ldp x20, x19 .. ldp x29, x30; add sp, sp, #0x1e0; ret`). -/
theorem consume_epilogue_7b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rbE : MachineRegs) (stackRem : Nat) (R : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hsp_bound : 480 ≤ rb0.sp.toNat)
    (hsp_al : (rb0.sp - 480#64).toNat % 16 = 0)
    (hspE : rbE.sp = rb0.sp - 480#64)
    (hsimd : SimdCsEq rb0 rbE) :
    Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x7b0#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 480#64) stackRem ∗
        ptsToUninit (rb0.sp - 480#64) 0x180 ∗
        ConsumeSavedRegs (rb0.sp - 480#64) rb0 ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (480 + stackRem) ∗ R) := by
  have hsp_lt := rb0.sp.isLt
  have hsp_tn : (rb0.sp - 480#64).toNat = rb0.sp.toNat - 480 := by bv_omega
  unfold ConsumeSavedRegs
  rw [hspE.symm]
  have hspE_al : rbE.sp.toNat % 16 = 0 := hspE ▸ hsp_al
  have hspE_bnd : rbE.sp.toNat + 480 ≤ 2 ^ 64 := by rw [hspE, hsp_tn]; omega
  sym_steps
  rw [hspE]
  have hrestore : (rb0.sp - 480#64) + 480#64 = rb0.sp := by bv_omega
  rw [hrestore]
  stack_frame join (rb0.sp - 480#64)
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  sym_ret

/-- `RelocAt` for a single `104`-byte `ProtoMessageKeyOwn`. -/
theorem reloc_protoMessageKey (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mk : ProtoMessageKeyData) :
    RelocAt (fun p => ProtoMessageKeyOwn block p dq mk) dq 104 := by
  dsimp only [ProtoMessageKeyOwn]
  refine reloc_exists fun pad => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hpad⟩ => ?_
  have h104 := reloc_pair
    (reloc_pair (reloc_pair (reloc_pair
      (reloc_vecU8 block dq mk.cipherKey)
      (reloc_vecU8 block dq mk.macKey))
      (reloc_vecU8 block dq mk.iv))
      (reloc_vecU8 block dq mk.seed))
    (reloc_pair (reloc_ptsTo dq (leBytes32 mk.index))
      (hpad ▸ reloc_ptsTo dq pad : RelocAt (fun q => ptsTo q dq pad) dq 4)) src dst hdst
  dsimp only [Carbon.Pure.leBytes32_length] at h104
  have heq : ∀ p : BitVec 64,
      (RustVecU8Own block p dq mk.cipherKey ∗
        RustVecU8Own block (p + 24#64) dq mk.macKey ∗
        RustVecU8Own block (p + 48#64) dq mk.iv ∗
        RustVecU8Own block (p + 72#64) dq mk.seed ∗
        ptsToU32 (p + 96#64) dq mk.index ∗
        ptsTo (p + 100#64) dq pad) =
      ((((RustVecU8Own block p dq mk.cipherKey ∗
          RustVecU8Own block (p + 24#64) dq mk.macKey) ∗
         RustVecU8Own block ((p + 24#64) + 24#64) dq mk.iv) ∗
        RustVecU8Own block (((p + 24#64) + 24#64) + 24#64) dq mk.seed) ∗
       (ptsTo ((((p + 24#64) + 24#64) + 24#64) + 24#64) dq (leBytes32 mk.index) ∗
        ptsTo (((((p + 24#64) + 24#64) + 24#64) + 24#64) + 4#64) dq pad)) := by
    intro p
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32, sepConj_assoc]
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd] at h104
  rw [heq src]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans h104 (sepExists_mono fun raw =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hpad⟩, emp_sepConj, heq dst]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact sepImp_mp _ _

/-- `RelocAt` for a contiguous slice `ProtoMessageKeySliceOwn` (`104 * mks.length` bytes). -/
theorem reloc_protoMessageKeySlice (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (mks : List ProtoMessageKeyData),
      RelocAt (fun p => ProtoMessageKeySliceOwn block p dq mks) dq (104 * mks.length)
  | [] => by
    have h0 := reloc_ptsTo dq ([] : List (BitVec 8))
    simpa only [List.length_nil, Carbon.ptsTo_nil, ProtoMessageKeySliceOwn, Nat.mul_zero] using h0
  | mk :: rest => by
    have h := reloc_pair (reloc_protoMessageKey block dq mk)
      (reloc_protoMessageKeySlice block dq rest)
    have hn : 104 + 104 * rest.length = 104 * (mk :: rest).length := by
      simp [List.length_cons, Nat.mul_add, Nat.add_comm]
    rw [hn] at h
    exact reloc_congr (fun _ => rfl) h

theorem protoMessageKeySliceOwn_split (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (mks : List ProtoMessageKeyData) :
    ∀ (basePtr : BitVec 64) (idx : Nat) (mk : ProtoMessageKeyData),
      mks[idx]? = some mk →
      ProtoMessageKeySliceOwn block basePtr dq mks =
        (ProtoMessageKeySliceOwn block basePtr dq (mks.take idx) ∗
          ProtoMessageKeyOwn block (basePtr + BitVec.ofNat 64 (104 * idx)) dq mk ∗
          ProtoMessageKeySliceOwn block (basePtr + BitVec.ofNat 64 (104 * (idx + 1))) dq
            (mks.drop (idx + 1))) := by
  induction mks with
  | nil => intro _ _ _ h; simp at h
  | cons m ms ih =>
    intro basePtr idx mk h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have ha0 : basePtr + BitVec.ofNat 64 (104 * 0) = basePtr := by bv_omega
      have ha01 : basePtr + BitVec.ofNat 64 (104 * (0 + 1)) = basePtr + 104#64 := by bv_omega
      rw [ha0, ha01]
      simp only [List.take, List.drop, ProtoMessageKeySliceOwn, emp_sepConj]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, ProtoMessageKeySliceOwn]
      rw [ih (basePtr + 104#64) k mk h]
      have ha1 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * k) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1)) := by bv_omega
      have ha2 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * (k + 1)) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1 + 1)) := by bv_omega
      rw [ha1, ha2]; simp only [sepConj_assoc]

theorem protoMessageKeySliceOwn_append (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) :
    ∀ (xs ys : List ProtoMessageKeyData) (basePtr : BitVec 64),
      ProtoMessageKeySliceOwn block basePtr dq (xs ++ ys) =
        (ProtoMessageKeySliceOwn block basePtr dq xs ∗
          ProtoMessageKeySliceOwn block (basePtr + BitVec.ofNat 64 (104 * xs.length)) dq ys)
  | [], ys, basePtr => by
    have h0 : basePtr + BitVec.ofNat 64 (104 * 0) = basePtr := by bv_omega
    rw [List.nil_append, List.length_nil, h0]
    simp [ProtoMessageKeySliceOwn, emp_sepConj]
  | x :: xs, ys, basePtr => by
    simp only [List.cons_append, List.length_cons, ProtoMessageKeySliceOwn]
    rw [protoMessageKeySliceOwn_append block dq xs ys (basePtr + 104#64)]
    have hadd : (basePtr + 104#64) + BitVec.ofNat 64 (104 * xs.length) =
        basePtr + BitVec.ofNat 64 (104 * (xs.length + 1)) := by bv_omega
    rw [hadd, sepConj_assoc]

/-- `memmove(base + 104, base, raw.length)` on `raw ++ u104` (`104 ≤ raw.length`, `u104.length = 104`)
shifts `raw` forward by `104` bytes, leaving `raw.take 104` in the front slot. -/
theorem writeSlice_prepend_104 {raw u104 : List (BitVec 8)}
    (hge : 104 ≤ raw.length) (hu104 : u104.length = 104) :
    Carbon.Pure.writeSlice (raw ++ u104) 104
      (Carbon.Pure.readSlice (raw ++ u104) 0 raw.length) =
    raw.take 104 ++ raw ∧ (raw.take 104).length = 104 := by
  have hr : Carbon.Pure.readSlice (raw ++ u104) 0 raw.length = raw := by
    simp [Carbon.Pure.readSlice]
  rw [hr]; unfold Carbon.Pure.writeSlice
  have ht : (raw ++ u104).take 104 = raw.take 104 := List.take_append_of_le_length hge
  have hd : (raw ++ u104).drop (104 + raw.length) = [] := by
    apply List.drop_eq_nil_of_le; simp [hu104]; omega
  rw [ht, hd, List.append_nil]
  exact ⟨rfl, List.length_take_of_le hge⟩

/-- `memmove(p, p + 104, tailRaw.length)` on `hdr104 ++ tailRaw` (`hdr104.length = 104`) shifts
`tailRaw` left by `104` bytes, leaving a `104`-byte trailing remainder. -/
theorem writeSlice_erase_104 {hdr104 tailRaw : List (BitVec 8)} (hhdr : hdr104.length = 104) :
    ∃ rem104 : List (BitVec 8), rem104.length = 104 ∧
      Carbon.Pure.writeSlice (hdr104 ++ tailRaw) 0
        (Carbon.Pure.readSlice (hdr104 ++ tailRaw) 104 tailRaw.length) =
      tailRaw ++ rem104 := by
  have hr : Carbon.Pure.readSlice (hdr104 ++ tailRaw) 104 tailRaw.length = tailRaw := by
    unfold Carbon.Pure.readSlice
    rw [← hhdr, List.drop_left, List.take_length]
  rw [hr]
  refine ⟨(hdr104 ++ tailRaw).drop tailRaw.length, ?_, ?_⟩
  · simp [hhdr]
  · unfold Carbon.Pure.writeSlice; simp

/-- Re-packs `ProtoChainSliceOwn` after updating element `idx < chs.length` to `ch'`. -/
theorem protoChainSliceOwn_set (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chs : List ProtoChainData) (basePtr : BitVec 64) (idx : Nat) (ch' : ProtoChainData)
    (hidx : idx < chs.length) :
    (ProtoChainSliceOwn block basePtr dq (chs.take idx) ∗
      ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * idx)) dq ch' ∗
      ProtoChainSliceOwn block (basePtr + BitVec.ofNat 64 (104 * (idx + 1))) dq
        (chs.drop (idx + 1))) =
    ProtoChainSliceOwn block basePtr dq (chs.set idx ch') := by
  have hget : (chs.set idx ch')[idx]? = some ch' := by simp [hidx]
  rw [protoChainSliceOwn_split block dq (chs.set idx ch') basePtr idx ch' hget,
    List.take_set_of_le (by omega), List.drop_set_of_lt (by omega)]

/-! ## 3. Shared `RatchetState` / `ProtoChain` Packers -/

theorem vecProtoChain_payload_split (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (cap : Nat) (rcs : List ReceiverChain) (hle : rcs.length ≤ cap) :
    (if cap = 0 then emp
     else ProtoChainSliceOwn block bufPtr .full (rcs.map .ofReceiverChain) ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
          block bufPtr (104 * cap)
        else emp)) =
    (ProtoChainSliceOwn block bufPtr .full (rcs.map .ofReceiverChain) ∗
      if cap = 0 then emp
      else ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rcs.length)) (104 * (cap - rcs.length)) ∗
        block bufPtr (104 * cap)) := by
  by_cases h0 : cap = 0
  · subst h0
    have hnil : rcs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp [ProtoChainSliceOwn]
  · simp [h0]

/-- Optional heap block for deallocating a `Vec<u8>` buffer after forgetting its data bytes. -/
@[expose] def OptVecBlock (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) : SepProp :=
  if cap = 0 then emp else ptsToUninit bufPtr cap ∗ block bufPtr cap

theorem reaches_vec_payload_to_optBlock {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢
      (if cap = 0 then emp
       else ptsTo bufPtr .full bs ∗
         (if Dfrac.full = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
          else emp)) ∗ R)
    (hk : Reaches onExit pc (OptVecBlock block cap bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  by_cases hc0 : cap = 0
  · subst hc0
    exact Reaches.mono_pre (Entails.trans hperm (Entails.of_eq (by simp [OptVecBlock]))) hk
  · refine Reaches.mono_pre (Entails.trans hperm (Entails.of_eq (by simp [hc0, sepConj_assoc]; rfl))) ?_
    refine reaches_forget_vec_data bufPtr cap bs hle (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by simp [OptVecBlock, hc0]; sep_frame) hk

theorem pack_ratchetState_full (block : BitVec 64 → Nat → SepProp)
    (rsPtr : BitVec 64) (rs : RatchetState) (padRs : List (BitVec 8))
    (cap : Nat) (bufPtr : BitVec 64)
    (hrs176 : rsPtr.toNat + 176 ≤ 2 ^ 64) (hpadRs : padRs.length = 4)
    (hrs24 : rsPtr.toNat + 24 ≤ 2 ^ 64)
    (hcap_le : rs.receiverChains.length ≤ cap)
    (hcap63 : cap < 2 ^ 63) (h104cap : 104 * cap < 2 ^ 63)
    (hbufNz : bufPtr ≠ 0#64) (hbufAl : bufPtr.toNat % 8 = 0)
    (hbufBnd : bufPtr.toNat + 104 * cap ≤ 2 ^ 64) :
    (ptsToU64 rsPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rsPtr + 8#64) .full bufPtr ∗
      ptsToU64 (rsPtr + 16#64) .full (BitVec.ofNat 64 rs.receiverChains.length) ∗
      (if cap = 0 then emp
       else ProtoChainSliceOwn block bufPtr .full (rs.receiverChains.map .ofReceiverChain) ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * rs.receiverChains.length))
           (104 * (cap - rs.receiverChains.length)) ∗
         block bufPtr (104 * cap)) ∗
      OptSenderChainAt (rsPtr + 0x18#64) .full rs.senderChain ∗
      ptsTo (rsPtr + 0x80#64) .full (keyToBytes32 rs.rootKey) ∗
      ptsToU64 (rsPtr + 0xa0#64) .full (BitVec.ofNat 64 rs.maxForwardJumps) ∗
      ptsToU32 (rsPtr + 0xa8#64) .full rs.previousCounter ∗
      ptsTo (rsPtr + 0xac#64) .full padRs) ⊢
    RatchetStateOwn block rsPtr .full rs := by
  dsimp only [RatchetStateOwn]
  refine Entails.trans ?_ (sepExists_intro _ padRs)
  rw [pure_eq_emp ⟨hrs176, hpadRs⟩, emp_sepConj]
  sep_cancel
  dsimp only [VecProtoChainOwn]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [List.length_map, ↓reduceIte]
  rw [pure_eq_emp ⟨hrs24, hcap_le, hcap63, h104cap, hbufNz, hbufAl, hbufBnd⟩, emp_sepConj]
  sep_frame

end LibsignalBinary.Proofs.Protocol.DoubleRatchet2a
