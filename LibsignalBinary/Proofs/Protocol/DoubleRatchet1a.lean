/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1a -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `RatchetState::find_receiver_chain_index` & Slice Helpers (`Protocol.DoubleRatchet1a`)

Shared Double Ratchet result envelopes (`FindRecvChainKeyResultOwn`, `ConsumeMessageKeyResultOwn`),
`protoChainSliceOwn_split`, and `0-sorry` proof for `RatchetState::find_receiver_chain_index`
(`P113`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.DoubleRatchet1a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro
  sepConj_assoc emp_sepConj sepConj_emp sepConj_mono_left sepConj_mono_right
  pers_dup
)
open Carbon.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.LibsignalSession (
  PublicKey ChainKey ReceiverChain SignalProtocolError
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolSessionCtx ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx
  maxLogLevelFilterSym subtleBlackBoxDalekSym ro_alias_cst16_off1a0
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustVecU8Own PublicKeyAt ChainKeyAt
  ProtoChainData ProtoChainOwn ProtoChainSliceOwn
  SignalProtocolErrorOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  subtleBlackBoxU8Spec publicKeyEqSym publicKeyDeserializeSym
  publicKeyEqSpec CurvePubKeyResultOwn publicKeyDeserializeSpec
  public_key_eq_sym_ok public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1a (
  MessageKeyGenVal MessageKeyGenValOwn leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Generated.Protocol (
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom
  cst16_off1a0Atom cst16_off1b0Atom cst8_off38Atom
)

abbrev findRecvChainIdxAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState25find_receiver_chain_indexAtom

abbrev ratchetFindRecvChainKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_keyAtom

abbrev ratchetConsumeMessageKeyAtom :=
  rNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_keyAtom

@[expose] def ratchetFindRecvChainKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState23find_receiver_chain_key"

@[expose] def ratchetConsumeMessageKeySym : String :=
  "_RNvMs1_NtCsaH01afIOROt_18libsignal_protocol14double_ratchetNtB5_12RatchetState19consume_message_key"

/-! ## 1. Double Ratchet Result Envelopes (`rfl`-Aligned with `Cli`) -/

/-- `40 = 0x28`-byte `Result<Option<ChainKey>, InvalidSessionError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.FindRecvChainKeyResultOwn`). -/
@[expose] def FindRecvChainKeyResultOwn (sretPtr : BitVec 64)
    (res : Option (Option ChainKey)) : SepProp :=
  match res with
  | some none =>
    ∃ₛ tail36 : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ tail36.length = 36⌝ ∗
      ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full tail36
  | some (some ck) =>
    ⌜sretPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToU32 sretPtr .full 1#32 ∗
    ChainKeyAt (sretPtr + 4#64) .full ck
  | none =>
    ∃ₛ pad4 tail16 : List (BitVec 8), ∃ₛ sPtr : BitVec 64, ∃ₛ sBs : List (BitVec 8),
      ⌜sretPtr.toNat + 40 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16 ∧
        sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
      ptsToU32 sretPtr .full 2#32 ∗
      ptsTo (sretPtr + 4#64) .full pad4 ∗
      ptsToU64 (sretPtr + 8#64) .full sPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 sBs.length) ∗
      ptsTo (sretPtr + 24#64) .full tail16 ∗
      ptsTo sPtr .discarded sBs

/-- `88 = 0x58`-byte `Result<MessageKeyGenerator, SignalProtocolError>`
(`rfl`-identical to `Cli.ExtDepsProtocolLayout.ConsumeMessageKeyResultOwn`). -/
@[expose] def ConsumeMessageKeyResultOwn (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (dq : Dfrac)
    (res : Except SignalProtocolError MessageKeyGenVal) : SepProp :=
  match res with
  | .ok v => MessageKeyGenValOwn block sretPtr dq v
  | .error err =>
    ∃ₛ pad4 tail32 : List (BitVec 8),
      ⌜sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
        pad4.length = 4 ∧ tail32.length = 32⌝ ∗
      ptsToU32 sretPtr dq 2#32 ∗
      ptsTo (sretPtr + 4#64) dq pad4 ∗
      SignalProtocolErrorOwn block (sretPtr + 8#64) dq err ∗
      ptsTo (sretPtr + 0x38#64) dq tail32

/-! ## 2. Pure & Spatial Slice Helpers -/

theorem publicKey_deserialize_serialize (pk : PublicKey) :
    PublicKey.deserialize pk.serialize = .ok pk := by
  rcases pk with ⟨⟨bs, hbs⟩⟩
  have ht : bs.take 32 = bs := List.take_of_length_le (by omega)
  simp [PublicKey.serialize, PublicKey.deserialize, List.Vector.toList, hbs, ht]

theorem protoChainSliceOwn_split (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (chs : List ProtoChainData) :
    ∀ (basePtr : BitVec 64) (idx : Nat) (ch : ProtoChainData),
      chs[idx]? = some ch →
      ProtoChainSliceOwn block basePtr dq chs =
        (ProtoChainSliceOwn block basePtr dq (chs.take idx) ∗
          ProtoChainOwn block (basePtr + BitVec.ofNat 64 (104 * idx)) dq ch ∗
          ProtoChainSliceOwn block (basePtr + BitVec.ofNat 64 (104 * (idx + 1))) dq
            (chs.drop (idx + 1))) := by
  induction chs with
  | nil =>
    intro _ _ _ h
    simp at h
  | cons c cs ih =>
    intro basePtr idx ch h
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have ha0 : basePtr + BitVec.ofNat 64 (104 * 0) = basePtr := by bv_omega
      have ha01 : basePtr + BitVec.ofNat 64 (104 * (0 + 1)) = basePtr + 104#64 := by bv_omega
      rw [ha0, ha01]
      simp only [List.take, List.drop, ProtoChainSliceOwn, emp_sepConj]
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.drop_succ_cons, ProtoChainSliceOwn]
      rw [ih (basePtr + 104#64) k ch h]
      have ha1 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * k) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1)) := by bv_omega
      have ha2 : (basePtr + 104#64) + BitVec.ofNat 64 (104 * (k + 1)) =
          basePtr + BitVec.ofNat 64 (104 * (k + 1 + 1)) := by bv_omega
      rw [ha1, ha2]
      simp only [sepConj_assoc]

@[expose] def findIdxFrom {α : Type} (p : α → Bool) : Nat → List α → Option Nat
  | _, [] => none
  | idx, x :: xs => if p x then some idx else findIdxFrom p (idx + 1) xs

theorem findIdxFrom_eq_go {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (idx : Nat), findIdxFrom p idx xs = List.findIdx?.go p xs idx
  | [], _ => rfl
  | x :: xs, idx => by
    simp only [findIdxFrom, List.findIdx?.go]
    split
    · rfl
    · exact findIdxFrom_eq_go p xs (idx + 1)

theorem findIdxFrom_zero {α : Type} (p : α → Bool) (xs : List α) :
    findIdxFrom p 0 xs = xs.findIdx? p :=
  findIdxFrom_eq_go p xs 0

theorem findIdx_lt_length {α : Type} {p : α → Bool} {xs : List α} {idx : Nat}
    (h : xs.findIdx? p = some idx) : idx < xs.length :=
  (List.findIdx?_eq_some_iff_findIdx_eq.mp h).1

@[expose] def SimdCs9_15 (r0 r : MachineRegs) : Prop :=
  r.simd.v9.truncate 64 = r0.simd.v9.truncate 64 ∧
  r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

theorem simdCs9_15_refl (r : MachineRegs) : SimdCs9_15 r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem simdCs9_15_step {r0 r1 r1' r2 : MachineRegs} (h1 : SimdCs9_15 r0 r1)
    (h2 : CalleeSavedPreserved r1' r2)
    (h9 : r1.simd.v9 = r1'.simd.v9 := by rfl)
    (h10 : r1.simd.v10 = r1'.simd.v10 := by rfl)
    (h11 : r1.simd.v11 = r1'.simd.v11 := by rfl)
    (h12 : r1.simd.v12 = r1'.simd.v12 := by rfl)
    (h13 : r1.simd.v13 = r1'.simd.v13 := by rfl)
    (h14 : r1.simd.v14 = r1'.simd.v14 := by rfl)
    (h15 : r1.simd.v15 = r1'.simd.v15 := by rfl) : SimdCs9_15 r0 r2 := by
  rcases h1 with ⟨e9, e10, e11, e12, e13, e14, e15⟩
  exact ⟨h2.d9_eq.trans (by rw [← h9]; exact e9),
    h2.d10_eq.trans (by rw [← h10]; exact e10),
    h2.d11_eq.trans (by rw [← h11]; exact e11),
    h2.d12_eq.trans (by rw [← h12]; exact e12),
    h2.d13_eq.trans (by rw [← h13]; exact e13),
    h2.d14_eq.trans (by rw [← h14]; exact e14),
    h2.d15_eq.trans (by rw [← h15]; exact e15)⟩

theorem d8_restore_eq (v : BitVec 128) :
    (BitVec.zeroExtend 128 (word64OfBytesLE (leBytes64 (v.truncate 64)) 0)).truncate 64 =
      v.truncate 64 := by
  rw [Carbon.word64OfBytesLE_leBytes64]
  bv_omega

private theorem mul104_ne104 (n : Nat) (h : 104 * (n + 2) < 2 ^ 63) :
    BitVec.ofNat 64 (104 * (n + 2)) ≠ 104#64 := by
  intro heq
  have htn := congrArg BitVec.toNat heq
  have hlt : 104 * (n + 2) < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (104#64 : BitVec 64).toNat = 104 from rfl] at htn
  omega

private theorem mul104_sub_eq (n : Nat) :
    BitVec.ofNat 64 (104 * (n + 2)) - 104#64 = BitVec.ofNat 64 (104 * (n + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem add1_ofNat_eq (idx : Nat) :
    BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
  bv_omega

private theorem add120_eq (p : BitVec 64) :
    p + 120#64 = (p + 104#64) + 16#64 := by
  bv_omega

private theorem mul104_ofNat_eq (n : Nat) :
    BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) =
      BitVec.ofNat 64 (104 * n) := by
  show BitVec.ofNat 64 n * 104#64 = BitVec.ofNat 64 (104 * n)
  bv_omega

theorem orr1_eq_add1 {p : BitVec 64} (hal : p.toNat % 8 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hlt := p.isLt
  have hadd_tn : (p + 1#64).toNat = p.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  ext i hi
  rw [BitVec.getElem_or]
  simp only [BitVec.getElem_eq_testBit_toNat, hadd_tn,
    show (1#64 : BitVec 64).toNat = 1 from rfl]
  cases i with
  | zero =>
    simp [show p.toNat % 2 = 0 by omega, show (p.toNat + 1) % 2 = 1 by omega]
  | succ j =>
    simp [Nat.testBit_succ, show (p.toNat + 1) / 2 = p.toNat / 2 by omega]

theorem intro_ro_atom {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : ObjDataAtom) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  have hbnd : RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗ RODataAtomLoaded atom pl :=
    Carbon.assert_pure_left (roDataAtomLoaded_bounds atom pl)
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    roDataAtomLoaded_noRelocs (atom := atom) (pl := pl) hnorel hlen
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (Entails.trans hbnd (sepConj_mono_right _ hpts))))

/-! ## 3. `RatchetState::find_receiver_chain_index` (`P113`, `0x265618`, `79i`) -/

@[expose] def FindIdxRetRegs (rb' : MachineRegs) (res : Option Nat) : Prop :=
  match res with
  | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx
  | none => rb'.x0 = 0#64

/-- `RatchetState::find_receiver_chain_index(bufPtr @ x0, len @ x1, theirEkPtr @ x2)`
returning `Option<usize>` in `(x0, x1)`. -/
@[expose] def findReceiverChainIndexSpec (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) : AbiSpec where
  stackNeed := 384
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 rcs.length ∧ rb.x2 = theirEkPtr ∧
      104 * rcs.length < 2 ^ 63 ∧
      (rcs.length = 0 ∨ bufPtr.toNat + 104 * rcs.length ≤ 2 ^ 64)⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk
  post := fun _ rb' =>
    ⌜FindIdxRetRegs rb' (rcs.findIdx? (fun c => c.senderRatchetKey == theirEk))⌝ ∗
    ProtoChainSliceOwn block bufPtr dqRs (rcs.map .ofReceiverChain) ∗
    PublicKeyAt theirEkPtr dqEk theirEk

@[simp] theorem findReceiverChainIndexSpec_frameX16 (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) :
    (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem findReceiverChainIndexSpec_frameX30 (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey) :
    (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def FindIdxSavedStack (rb0 : MachineRegs) : SepProp :=
  ptsToUninit (rb0.sp - 304#64) 40 ∗
  ptsToUninit ((rb0.sp - 304#64) + 112#64) 80 ∗
  ptsTo ((rb0.sp - 304#64) + 192#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsToUninit ((rb0.sp - 304#64) + 200#64) 8 ∗
  ptsTo ((rb0.sp - 304#64) + 208#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo ((rb0.sp - 304#64) + 224#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo ((rb0.sp - 304#64) + 240#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo ((rb0.sp - 304#64) + 256#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo ((rb0.sp - 304#64) + 272#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo ((rb0.sp - 304#64) + 288#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem find_idx_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (rb0 rbE : MachineRegs) (res : Option Nat) (R : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl)
    (hsp_bound : 304 ≤ rb0.sp.toNat)
    (hsp_al16 : (rb0.sp - 304#64).toNat % 16 = 0)
    (hspE : rbE.sp = rb0.sp - 304#64)
    (hretE : match res with
      | some idx => rbE.x21 = 1#64 ∧ rbE.x19 = BitVec.ofNat 64 idx
      | none => rbE.x21 = 0#64)
    (hsimd : SimdCs9_15 rb0 rbE) :
    Reaches onExit (pl.atomAddr findRecvChainIdxAtom.id + 0x110#64)
      (ctx ∗ regsOwn rbE ∗ StackBelow (rb0.sp - 304#64) 80 ∗
        ptsToUninit ((rb0.sp - 304#64) + 40#64) 40 ∗
        ptsToUninit ((rb0.sp - 304#64) + 80#64) 32 ∗
        FindIdxSavedStack rb0 ∗ R)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 384 ∗
          (⌜FindIdxRetRegs rb' res⌝ ∗ R)) := by
  have hrE : rbE = { rbE with sp := rb0.sp - 304#64 } := by
    cases rbE; dsimp only at hspE ⊢; rw [hspE]
  rw [hrE]
  dsimp only [FindIdxSavedStack]
  sym_steps
  sym_stack_free
  obtain ⟨hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hsimd
  have hd8 := d8_restore_eq rb0.simd.v8
  sym_ret

set_option maxHeartbeats 400000 in
private theorem find_idx_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (theirEk : PublicKey) (rb0 : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs))
    (hsp_bound : 304 ≤ rb0.sp.toNat)
    (hsp_al16 : (rb0.sp - 304#64).toNat % 16 = 0) :
    ∀ (rem : List ReceiverChain) (idx : Nat) (curPtr : BitVec 64) (R : SepProp)
      (rbL : MachineRegs),
      rem ≠ [] →
      104 * (idx + rem.length) < 2 ^ 63 →
      curPtr.toNat + 104 * rem.length ≤ 2 ^ 64 →
      rbL.sp = rb0.sp - 304#64 →
      rbL.x29 = (rb0.sp - 304#64) + 208#64 →
      rbL.x19 = BitVec.ofNat 64 idx →
      rbL.x20 = theirEkPtr →
      rbL.x21 = 1#64 →
      rbL.x22 = curPtr + 16#64 →
      rbL.x23 = BitVec.ofNat 64 (104 * rem.length) →
      rbL.x24 = (rb0.sp - 304#64) + 41#64 →
      SimdCs9_15 rb0 rbL →
      Reaches onExit (pl.atomAddr findRecvChainIdxAtom.id + 0xac#64)
        (ctx ∗ regsOwn rbL ∗ StackBelow (rb0.sp - 304#64) 80 ∗
          ptsToUninit ((rb0.sp - 304#64) + 40#64) 40 ∗
          ptsToUninit ((rb0.sp - 304#64) + 80#64) 32 ∗
          FindIdxSavedStack rb0 ∗
          ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ R)
        (fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp 384 ∗
            (⌜FindIdxRetRegs rb'
                (findIdxFrom (fun c => c.senderRatchetKey == theirEk) idx rem)⌝ ∗
              (ProtoChainSliceOwn block curPtr dqRs (rem.map .ofReceiverChain) ∗
                PublicKeyAt theirEkPtr dqEk theirEk ∗ R))) := by
  intro rem
  induction rem with
  | nil =>
    intro _ _ _ _ hne
    exact absurd rfl hne
  | cons rc rest ih =>
    intro idx curPtr R rbL _ h104 hcurBnd hspL hx29 hx19 hx20 hx21 hx22 hx23 hx24 hsimd
    have v94 := hpl.no_veneers findRecvChainIdxAtom.id 0x94
    have vb4 := hpl.no_veneers findRecvChainIdxAtom.id 0xb4
    have hsp_lt := rb0.sp.isLt
    have hsp_tn : (rb0.sp - 304#64).toNat = rb0.sp.toNat - 304 := by bv_omega
    have hrL : rbL = { rbL with
        sp := rb0.sp - 304#64, x29 := (rb0.sp - 304#64) + 208#64, x19 := BitVec.ofNat 64 idx,
        x20 := theirEkPtr, x21 := 1#64, x22 := curPtr + 16#64,
        x23 := BitVec.ofNat 64 (104 * (rc :: rest).length),
        x24 := (rb0.sp - 304#64) + 41#64 } := by
      cases rbL
      dsimp only at hspL hx29 hx19 hx20 hx21 hx22 hx23 hx24 ⊢
      rw [hspL, hx29, hx19, hx20, hx21, hx22, hx23, hx24]
    rw [hrL]
    conv =>
      enter [3]
      simp only [List.map_cons, ProtoChainSliceOwn]
      conv in ProtoChainOwn block curPtr dqRs _ =>
        unfold ProtoChainOwn ProtoChainData.ofReceiverChain
        dsimp only
    conv in RustVecU8Own block curPtr dqRs _ => unfold RustVecU8Own
    sym_open_inv as ⟨srkCap, srkBuf, hcur104, hcur24, hsrk_le, hsrk_63, hsrk_nz, hsrk_bnd⟩
    have hser_len : rc.senderRatchetKey.serialize.length = 33 := by
      simp [PublicKey.serialize]
    have hsrkCap_ne0 : ¬ srkCap = 0 := by omega
    simp only [hsrkCap_ne0, ↓reduceIte]
    sym_steps
    have hdeser := hpkDeser ((rb0.sp - 304#64) + 40#64) srkBuf dqRs rc.senderRatchetKey.serialize
    sym_call hdeser
    have hsimd1 := simdCs9_15_step hsimd ‹CalleeSavedPreserved _ _›
    rw [publicKey_deserialize_serialize]
    dsimp only [CurvePubKeyResultOwn]
    sym_open_inv as ⟨pad7, _, hpad7⟩
    conv in PublicKeyAt ((rb0.sp - 304#64) + 40#64 + 1#64) _ _ => unfold PublicKeyAt
    sym_open_inv as ⟨_⟩
    sym_steps
    have hpk32 : rc.senderRatchetKey.bytes.toList.length = 32 := by simp
    have hrs32 : Carbon.Pure.readSlice rc.senderRatchetKey.bytes.toList 0 32 =
        rc.senderRatchetKey.bytes.toList := by
      simp [Carbon.Pure.readSlice, List.take_of_length_le (by omega : rc.senderRatchetKey.bytes.toList.length ≤ 32)]
    rw [hrs32, leBytes128_pair_of_len32 hpk32]
    have hpk50_bnd : ((rb0.sp - 304#64) + 80#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have hfold50 :
        ptsTo ((rb0.sp - 304#64) + 80#64) .full rc.senderRatchetKey.bytes.toList =
          PublicKeyAt ((rb0.sp - 304#64) + 80#64) .full rc.senderRatchetKey := by
      unfold PublicKeyAt
      rw [pure_eq_emp hpk50_bnd, emp_sepConj]
    rw [hfold50]
    have heqCall := hpkEq ((rb0.sp - 304#64) + 80#64) theirEkPtr .full dqEk rc.senderRatchetKey theirEk
    sym_call heqCall
    have hsimd2 := simdCs9_15_step hsimd1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hx0_eq⟩
    rw [← hfold50]
    have hpack_srk :
        (ptsToU64 curPtr dqRs (BitVec.ofNat 64 srkCap) ∗
          ptsToU64 (curPtr + 8#64) dqRs srkBuf ∗
          ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 rc.senderRatchetKey.serialize.length) ∗
          ptsTo srkBuf dqRs rc.senderRatchetKey.serialize ∗
          (if dqRs = .full then
             ptsToUninit (srkBuf + BitVec.ofNat 64 rc.senderRatchetKey.serialize.length)
               (srkCap - rc.senderRatchetKey.serialize.length) ∗ block srkBuf srkCap
           else emp)) ⊢
        RustVecU8Own block curPtr dqRs rc.senderRatchetKey.serialize := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ srkCap)
      refine Entails.trans ?_ (sepExists_intro _ srkBuf)
      rw [pure_eq_emp ⟨hcur24, hsrk_le, hsrk_63, hsrk_nz, hsrk_bnd⟩, emp_sepConj]
      simp only [hsrkCap_ne0, ↓reduceIte]
      sep_frame
    have hpack_cur :
        (ptsToU64 curPtr dqRs (BitVec.ofNat 64 srkCap) ∗
          ptsToU64 (curPtr + 8#64) dqRs srkBuf ∗
          ptsToU64 (curPtr + 16#64) dqRs (BitVec.ofNat 64 rc.senderRatchetKey.serialize.length) ∗
          ptsTo srkBuf dqRs rc.senderRatchetKey.serialize ∗
          (if dqRs = .full then
             ptsToUninit (srkBuf + BitVec.ofNat 64 rc.senderRatchetKey.serialize.length)
               (srkCap - rc.senderRatchetKey.serialize.length) ∗ block srkBuf srkCap
           else emp) ∗
          RustVecU8Own block (curPtr + 24#64) dqRs [] ∗
          DefsLayout.VecProtoMessageKeyOwn block (curPtr + 48#64) dqRs
            (rc.messageKeys.map .ofGenerator) ∗
          DefsLayout.OptProtoChainKeyOwn block (curPtr + 72#64) dqRs
            (rc.chainKey.map .ofChainKey)) ⊢
        ProtoChainOwn block curPtr dqRs (.ofReceiverChain rc) := by
      unfold ProtoChainOwn ProtoChainData.ofReceiverChain
      dsimp only
      rw [pure_eq_emp hcur104, emp_sepConj]
      sep_rw [hpack_srk]
      sep_frame
    sep_rw [hpack_cur]
    refine reaches_forget_ptsTo ((rb0.sp - 304#64) + 40#64) 1 (by unfold ptsToU8; sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_forget_ptsTo ((rb0.sp - 304#64) + 40#64 + 1#64) 32 (by sep_frame; exact Entails.rfl) hpk32 ?_
    refine reaches_forget_ptsTo ((rb0.sp - 304#64) + 40#64 + 33#64) 7 (by sep_frame; exact Entails.rfl) hpad7 ?_
    refine reaches_forget_ptsTo ((rb0.sp - 304#64) + 80#64) 32 (by sep_frame; exact Entails.rfl) hpk32 ?_
    refine reaches_merge_uninit ((rb0.sp - 304#64) + 40#64) 1 32 (by decide) (by
      rw [show ((rb0.sp - 304#64) + 40#64) + BitVec.ofNat 64 1 = (rb0.sp - 304#64) + 40#64 + 1#64 by rfl]
      sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 304#64) + 40#64) 33 7 (by decide) (by
      rw [show ((rb0.sp - 304#64) + 40#64) + BitVec.ofNat 64 33 = (rb0.sp - 304#64) + 40#64 + 33#64 by rfl]
      sep_frame; exact Entails.rfl) ?_
    simp only [findIdxFrom]
    sym_branch hbr
    · have hmatch : (rc.senderRatchetKey == theirEk) = true := by
        cases hm : (rc.senderRatchetKey == theirEk)
        · simp [hm] at hx0_eq; simp [hx0_eq] at hbr
        · rfl
      simp only [hmatch, ↓reduceIte]
      sym_bind_regs rbHit
      have hepi := find_idx_epilogue (onExit := onExit) rb0 rbHit (some idx)
        (ProtoChainSliceOwn block curPtr dqRs ((rc :: rest).map .ofReceiverChain) ∗
          PublicKeyAt theirEkPtr dqEk theirEk ∗ R)
        hcode hsp_bound hsp_al16 rfl ⟨rfl, rfl⟩ hsimd2
      exact Reaches.mono_pre (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_frame) hepi
    · have hmatchF : (rc.senderRatchetKey == theirEk) = false := by
        cases hm : (rc.senderRatchetKey == theirEk)
        · rfl
        · simp [hm] at hx0_eq; simp [hx0_eq] at hbr
      simp only [hmatchF, Bool.false_eq_true, ↓reduceIte]
      cases rest with
      | nil =>
        simp only [findIdxFrom]
        sym_steps to 0x110
        sym_bind_regs rbMiss
        have hepi := find_idx_epilogue (onExit := onExit) rb0 rbMiss none
          (ProtoChainSliceOwn block curPtr dqRs ([rc].map .ofReceiverChain) ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗ R)
          hcode hsp_bound hsp_al16 rfl rfl hsimd2
        exact Reaches.mono_pre
          (by simp only [List.map_cons, List.map_nil, ProtoChainSliceOwn]; sep_frame) hepi
      | cons rc2 rest2 =>
        have hne104 : BitVec.ofNat 64 (104 * (rest2.length + 1 + 1)) ≠ 104#64 :=
          mul104_ne104 rest2.length (by simp only [List.length_cons] at h104; omega)
        sym_steps
        sym_branch hbeq_end
        · exfalso
          apply hne104
          simpa [beq_iff_eq] using hbeq_end
        · sym_bind_regs rbNext
          have hrec := ih (idx + 1) (curPtr + 104#64)
            (ProtoChainOwn block curPtr dqRs (.ofReceiverChain rc) ∗ R) rbNext
            (by simp)
            (by simp only [List.length_cons] at h104 ⊢; omega)
            (by simp only [List.length_cons] at hcurBnd ⊢; bv_omega)
            rfl rfl
            (add1_ofNat_eq idx)
            rfl rfl
            (add120_eq curPtr)
            (mul104_sub_eq rest2.length)
            rfl
            hsimd2
          refine Reaches.mono_pre
            (by simp only [List.map_cons, ProtoChainSliceOwn]; sep_frame)
            (Reaches.mono_post ?_ hrec)
          intro pc'
          refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
          simp only [List.map_cons, ProtoChainSliceOwn]
          sep_frame

set_option maxHeartbeats 400000 in
/-- `RatchetState::find_receiver_chain_index` (`P113`) satisfies `findReceiverChainIndexSpec`,
parameterized over the two `CoreCurve` callees (`publicKeyEqSym`, `publicKeyDeserializeSym`). -/
theorem find_receiver_chain_index_of_curve {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hpkEq : ∀ ptrA ptrB dqA dqB pkA pkB,
      AbiCallOk onExit (pl.symAddr publicKeyEqSym) ctx
        (publicKeyEqSpec ptrA ptrB dqA dqB pkA pkB))
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AbiCallOk onExit (pl.symAddr publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs)) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) := by
  have hcode : ctx ⊢ CodeAtomLoaded findRecvChainIdxAtom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro1a0 : ctx ⊢ RODataAtomLoaded cst16_off1a0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel)
      (ro_alias_cst16_off1a0 hpl))
  have hro1b0 : ctx ⊢ RODataAtomLoaded cst16_off1b0Atom pl :=
    Entails.trans hrat (by unfold ProtocolRatchetPqxdhCtx; sep_cancel)
  have hro38 : ctx ⊢ RODataAtomLoaded cst8_off38Atom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [findReceiverChainIndexSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, h104, hbufOr⟩ => ?_
  subst bufPtr theirEkPtr
  cases rcs with
  | nil =>
    simp only [List.length_nil] at hx1
    have hr0 : rb0 = { rb0 with x1 := 0#64 } := by
      cases rb0; dsimp only at hx1 ⊢; rw [hx1]
    simp only [List.findIdx?_nil, List.map_nil, ProtoChainSliceOwn]
    sym_stack_alloc 304
    conv in regsOwn rb0 => rw [hr0]
    sym_steps
    sym_stack_free
    have hd8 := d8_restore_eq rb0.simd.v8
    sym_ret
    simp only [FindIdxRetRegs]
  | cons rc rest =>
    have hlen_ne0 : BitVec.ofNat 64 (rc :: rest).length ≠ 0#64 := by
      simp only [List.length_cons] at h104 ⊢
      bv_omega
    have hr0 : rb0 = { rb0 with x1 := BitVec.ofNat 64 (rc :: rest).length } := by
      cases rb0; dsimp only at hx1 ⊢; rw [hx1]
    have hcurBnd : rb0.x0.toNat + 104 * (rc :: rest).length ≤ 2 ^ 64 := by
      rcases hbufOr with h0 | hb
      · simp at h0
      · exact hb
    refine Reaches.mono_pre (sepConj_mono_left _ (intro_ro_atom cst16_off1a0Atom hro1a0)) ?_
    refine Reaches.mono_pre (sepConj_mono_left _ (sepConj_mono_left _
      (intro_ro_atom cst16_off1b0Atom hro1b0))) ?_
    refine Reaches.mono_pre (sepConj_mono_left _ (sepConj_mono_left _ (sepConj_mono_left _
      (intro_ro_atom cst8_off38Atom hro38)))) ?_
    sym_stack_alloc 304
    conv in regsOwn rb0 => rw [hr0]
    have hsp_lt := rb0.sp.isLt
    have hsp_tn : (rb0.sp - 304#64).toNat = rb0.sp.toNat - 304 := by bv_omega
    have hsp_al16 : (rb0.sp - 304#64).toNat % 16 = 0 := by omega
    have horr : (((rb0.sp - 304#64) + 40#64) ||| 1#64) = (rb0.sp - 304#64) + 41#64 := by
      rw [orr1_eq_add1 (by bv_omega)]; bv_omega
    sym_steps
    sym_branch hcbz
    · exfalso
      apply hlen_ne0
      simpa [beq_iff_eq] using hcbz
    · sym_steps
      refine reaches_forget_ptsTo (rb0.sp - 304#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo ((rb0.sp - 304#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) (Carbon.Pure.leBytes128_length _) ?_
      refine reaches_merge_uninit (rb0.sp - 304#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (rb0.sp - 304#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      stack_frame split ((rb0.sp - 304#64) + 40#64) [40, 32, 80]
      sym_bind_regs rbInit
      rw [← findIdxFrom_zero]
      have hloop := find_idx_loop block rb0.x2 dqRs dqEk theirEk rb0
        hpl hcode hpkEq hpkDeser ‹304 ≤ rb0.sp.toNat› hsp_al16
        (rc :: rest) 0 rb0.x0
        (ptsTo (pl.atomAddr cst16_off1a0Atom.id) .discarded cst16_off1a0Atom.bytes ∗
          ptsTo (pl.atomAddr cst16_off1b0Atom.id) .discarded cst16_off1b0Atom.bytes ∗
          ptsTo (pl.atomAddr cst8_off38Atom.id) .discarded cst8_off38Atom.bytes) rbInit
        (by simp) (by simpa using h104) hcurBnd
        rfl rfl rfl rfl rfl rfl
        (mul104_ofNat_eq (rc :: rest).length)
        horr
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Reaches.mono_pre
        (by unfold FindIdxSavedStack; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame)
        (Reaches.mono_post ?_ hloop)
      intro pc'
      refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
      sep_cancel

/-- `RatchetState::find_receiver_chain_index` (`P113`) closed against `CoreCurve` (`0-sorry`). -/
theorem find_receiver_chain_index_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp)
    (bufPtr theirEkPtr : BitVec 64) (dqRs dqEk : Dfrac)
    (rcs : List ReceiverChain) (theirEk : PublicKey)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
      (findReceiverChainIndexSpec block bufPtr theirEkPtr dqRs dqEk rcs theirEk) :=
  find_receiver_chain_index_of_curve block bufPtr theirEkPtr dqRs dqEk rcs theirEk
    hpl hrat hsess hro
    (fun ptrA ptrB dqA dqB pkA pkB =>
      public_key_eq_sym_ok ptrA ptrB dqA dqB pkA pkB hpl hcore hbb)
    (fun sretPtr slicePtr dqSlice bs =>
      public_key_deserialize_sym_ok sretPtr slicePtr dqSlice bs hpl hcore hlog hlog_align hlog_bnd)

end LibsignalBinary.Proofs.Protocol.DoubleRatchet1a
