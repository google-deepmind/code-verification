/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5ChainEncodedLenDecomp
import GeneratedLean.VDec.ProtoV5SessionStructEncodedLenDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-! # `prost::Message::encoded_len` Composite Contracts (`Protocol.CodecsEncodedLen`) -/
set_option autoImplicit false
set_option maxHeartbeats 400000
public section
namespace LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded sepExists_intro sepConj_mono sepConj_mono_left
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_elim)
open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val W SymId evalOvfPred bvClz)
open ProofLib.Arm64.V4 (Arm64EnvCtx FrameChunksAbLayout arm64V4Arch atomLiveVeneersLoaded_of_noVeneers)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx ite_true_branch ite_false_branch)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked aapcs64GprVals matchGprList arm64ExtSound_empty
  arm64ExtSound_withCallFam_abiCallOk_gpr arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr)
open GeneratedLean.VDec.ProtoV5ChainEncodedLenDecomp (chainEncodedLen_ccTable
  chainEncodedLen_hints chainEncodedLen_l2 chainEncodedLen_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.ProtoV5SessionStructEncodedLenDecomp (sessionStructEncodedLen_ccTable
  sessionStructEncodedLen_hints sessionStructEncodedLen_l2 sessionStructEncodedLen_lowerSoundWith)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  ProtoMessageKeyOwn ProtoMessageKeySliceOwn VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn
  ProtoChainData ProtoChainOwn OptProtoChainOwn ProtoChainSliceOwn VecProtoChainOwn ProtoPendingPreKeyData
  OptPendingPreKeyOwn ProtoPendingKyberData OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (varintLen varintLen_bounds u32Proto3FieldLen
  i32Proto3FieldLen u64Proto3FieldLen bytesProto3FieldLen optU32FieldLen nestedMsgFieldLen
  protoMessageKeyEncodedLen VecBufRest rustVecU8Own_eq_rest bv_ofNat_add cap_add_one_beq_zero_ne_true
  hw_varint_raw hw_varint_plus_one hw_bytes_field_len ofNat64_eq_zero_iff ofNat64_ne_zero_iff
  bytesProto3FieldLen_pos_lt encLenMessageKeyAtom messageKeyEncodedLenSpec message_key_encoded_len_atom_ok)
open LibsignalBinary.Generated.Protocol (
  rNvXs1_NtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB5_5ChainNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
  rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB5_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom)
abbrev encLenChainAtom := rNvXs1_NtNtNtCsaH01afIOROt_18libsignal_protocol5proto7storage17session_structureNtB5_5ChainNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom
abbrev encLenSessionStructureAtom := rNvXs1_NtNtCsaH01afIOROt_18libsignal_protocol5proto7storageNtB5_16SessionStructureNtNtCslxaXlBbp2xk_5prost7message7Message11encoded_lenAtom

/-! ## 1. Pure Protobuf `encodedLen` Models for `Chain` & `SessionStructure` -/
@[expose] def protoChainKeyEncodedLen (ck : ProtoChainKeyData) : Nat := u32Proto3FieldLen ck.index + bytesProto3FieldLen ck.key.length
@[expose] def optChainKeyFieldLen : Option ProtoChainKeyData → Nat | none => 0 | some ck => nestedMsgFieldLen (protoChainKeyEncodedLen ck)
@[expose] def protoMessageKeyBodySum : List ProtoMessageKeyData → Nat
  | [] => 0 | mk :: mks => (protoMessageKeyEncodedLen mk + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk))) + protoMessageKeyBodySum mks
@[expose] def protoMessageKeyListEncodedLen : List ProtoMessageKeyData → Nat
  | [] => 0 | mk :: mks => nestedMsgFieldLen (protoMessageKeyEncodedLen mk) + protoMessageKeyListEncodedLen mks
theorem protoMessageKeyBodySum_add_length (mks : List ProtoMessageKeyData) : protoMessageKeyBodySum mks + mks.length = protoMessageKeyListEncodedLen mks := by
  induction mks with | nil => rfl | cons _ _ ih => simp only [protoMessageKeyBodySum, protoMessageKeyListEncodedLen, nestedMsgFieldLen, List.length_cons]; omega
@[expose] def protoChainEncodedLen (ch : ProtoChainData) : Nat :=
  bytesProto3FieldLen ch.senderRatchetKey.length + bytesProto3FieldLen ch.senderRatchetKeyPrivate.length + optChainKeyFieldLen ch.chainKey + protoMessageKeyListEncodedLen ch.messageKeys
@[expose] def optChainFieldLen : Option ProtoChainData → Nat | none => 0 | some ch => nestedMsgFieldLen (protoChainEncodedLen ch)
@[expose] def protoChainBodySum : List ProtoChainData → Nat
  | [] => 0 | ch :: chs => (protoChainEncodedLen ch + varintLen (BitVec.ofNat 64 (protoChainEncodedLen ch))) + protoChainBodySum chs
@[expose] def protoChainListEncodedLen : List ProtoChainData → Nat
  | [] => 0 | ch :: chs => nestedMsgFieldLen (protoChainEncodedLen ch) + protoChainListEncodedLen chs
theorem protoChainBodySum_add_length (chs : List ProtoChainData) : protoChainBodySum chs + chs.length = protoChainListEncodedLen chs := by
  induction chs with | nil => rfl | cons _ _ ih => simp only [protoChainBodySum, protoChainListEncodedLen, nestedMsgFieldLen, List.length_cons]; omega
@[expose] def protoPendingPreKeyEncodedLen (p : ProtoPendingPreKeyData) : Nat :=
  optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length + i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp
@[expose] def optPendingPreKeyFieldLen : Option ProtoPendingPreKeyData → Nat | none => 0 | some p => nestedMsgFieldLen (protoPendingPreKeyEncodedLen p)
@[expose] def protoPendingKyberEncodedLen (p : ProtoPendingKyberData) : Nat := u32Proto3FieldLen p.preKeyId + bytesProto3FieldLen p.ciphertext.length
@[expose] def optPendingKyberFieldLen : Option ProtoPendingKyberData → Nat | none => 0 | some p => nestedMsgFieldLen (protoPendingKyberEncodedLen p)
@[expose] def sessionStructureEncodedLen (sd : ProtoSessionData) : Nat :=
  u32Proto3FieldLen sd.sessionVersion + bytesProto3FieldLen sd.localIdentityPublic.length + bytesProto3FieldLen sd.remoteIdentityPublic.length +
    bytesProto3FieldLen sd.rootKey.length + u32Proto3FieldLen sd.previousCounter + optChainFieldLen sd.senderChain +
    protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId +
    u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length

/-! ## 2. Shared ProofLib V5 Helpers & `Chain::encoded_len` (`encLenChainAtom`) -/

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = Arm64.countLeadingZeros v := by
  suffices ∀ k, bvClz.go v k = AsmCore.countLeadingZeros.loop v k from this n
  intro k; induction k with
  | zero => rfl
  | succ k ih => unfold bvClz.go AsmCore.countLeadingZeros.loop; split <;> [rfl; exact ih]
private theorem hw_varint_raw_v5 (v : BitVec 64) :
    ((((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3)) +
      73#64) >>> 6) = BitVec.ofNat 64 (varintLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_varint_raw v
private theorem hw_varint_plus_one_v5 (v : BitVec 64) :
    ((((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3)) +
      73#64) >>> 6) + 1#64 = BitVec.ofNat 64 (1 + varintLen v) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_varint_plus_one v
private theorem hw_bytes_field_len_v5 {len : Nat} (hlen : 1 + varintLen (BitVec.ofNat 64 len) + len < 2 ^ 64) :
    BitVec.ofNat 64 len + ((((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) +
      ((BitVec.ofNat 64 (bvClz (BitVec.ofNat 64 len ||| 1#64)) ^^^ 63#64) <<< 3)) +
      73#64) >>> 6) + 1#64 = BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 len) + len) := by
  rw [bvClz_eq_countLeadingZeros]; exact hw_bytes_field_len hlen
private theorem addU_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [evalOvfPred, W.bits, BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
private theorem addU_zero_left_false (x : BitVec 64) : evalOvfPred .addU .w64 0#64 x = false := by
  simp only [evalOvfPred, W.bits]; exact decide_eq_false (by have := x.isLt; simp; omega)
private theorem add_cap_one_eq_zero_false {cap : Nat} (h : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
  Bool.eq_false_iff.mpr (cap_add_one_beq_zero_ne_true h)
private theorem add_niche_one_eq_zero_true : (vecNoneNicheWord + 1#64 == 0#64) = true := by
  decide +kernel
private theorem sub_ofNat_succ (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl]; omega
private theorem ule_ofNat_false {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = false := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)
private theorem bne_one_ofNat_succ {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (n + 1) != 1#64) = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst h; decide +kernel
  · simp only [decide_eq_true h, bne_iff_ne, ne_eq]
    intro heq; have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at ht; omega

private theorem pull_ex {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (hk : ∀ x, Φ x ∗ R ⊢ Q) : (∃ₛ x, Φ x) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left Φ R)) (sepExists_elim hk)
private theorem pull_pure {φ : Prop} {P R Q : SepProp}
    (hk : φ → P ∗ R ⊢ Q) : (⌜φ⌝ ∗ P) ∗ R ⊢ Q :=
  Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_sepConj_elim_left hk)
private theorem name_frame {A R P Q : SepProp} (h1 : P ⊢ A ∗ R) (h2 : A ∗ R ⊢ P)
    (hk : ∀ F : SepProp, (A ∗ F ⊢ P) → A ∗ F ⊢ Q) : P ⊢ Q :=
  Entails.trans h1 (hk R h2)
private theorem open_vec {R Q : SepProp} (block : BitVec 64 → Nat → SepProp) (vptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hk : ∀ (vCap : Nat) (vBuf : BitVec 64), bs.length ≤ vCap → vCap < 2 ^ 63 →
      ((ptsToU64 vptr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (vptr + 8#64) dq vBuf ∗ ptsToU64 (vptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block vBuf dq vCap bs) ⊢ RustVecU8Own block vptr dq bs) →
      (ptsToU64 vptr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (vptr + 8#64) dq vBuf ∗ ptsToU64 (vptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block vBuf dq vCap bs) ∗ R ⊢ Q) :
    RustVecU8Own block vptr dq bs ∗ R ⊢ Q := by
  rw [rustVecU8Own_eq_rest block vptr]
  refine pull_ex fun vCap => pull_ex fun vBuf => pull_pure fun hp => ?_
  refine Entails.trans (by sep_perm) (hk vCap vBuf hp.2.1 hp.2.2.1 ?_)
  rw [rustVecU8Own_eq_rest block vptr]
  refine Entails.trans ?_ (sepExists_intro _ vCap); refine Entails.trans ?_ (sepExists_intro _ vBuf)
  exact pure_sepConj_intro_left hp Entails.rfl

@[expose] def chainEncodedLenSpec (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoChainEncodedLen ch < 2 ^ 64⌝ ∗ ProtoChainOwn block ptr dq ch
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoChainEncodedLen ch)⌝ ∗ ProtoChainOwn block ptr dq ch

private def chainSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenMessageKeyAtom.id
  | 10 => pl.atomAddr encLenChainAtom.id
  | s =>
      match chainEncodedLen_hints.callees.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
          match chainEncodedLen_hints.syms.find? (·.sym == s) with
          | some d => pl.resolveTarget d.target d.addend
          | none => 0#64

private def chainStackOf : SymId → Nat
  | 0 => 16
  | 10 => 80
  | _ => 0

private def chainExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (chainSymAddr pl) chainEncodedLen_ccTable).withCallFam 0 1
    (fun x : BitVec 64 × ProtoMessageKeyData =>
      mkV4GprSpec 1 1 1
        (fun xs => ⌜xs = [x.1] ∧ protoMessageKeyEncodedLen x.2 < 2 ^ 64⌝ ∗ ProtoMessageKeyOwn block x.1 dq x.2)
        (fun _ rs => ⌜rs = [BitVec.ofNat 64 (protoMessageKeyEncodedLen x.2)]⌝ ∗ ProtoMessageKeyOwn block x.1 dq x.2))

private def chainProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := chainEncodedLen_l2, cc := 0,
      abPred := FrameChunksAbLayout chainEncodedLen_hints.frameSize chainEncodedLen_hints.chunks }

private abbrev chainBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : Nat → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := chainProg
  ext := chainExt pl block dq
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := chainEncodedLen_l2
  ab := ab
  post := post

-- Step a 3-block bytes field (`loadLen -> eqZero64 ? join : varint -> join(ovf addU) -> next`) with 1-cell framing.
set_option hygiene false in
local macro "v5_bytes_field" addr:term:max len:term:max next:ident : tactic => `(tactic| {
  dsimp only [R]
  refine name_frame (A := ptsToU64 $addr dq (BitVec.ofNat 64 $len)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  prog_enter; prog_steps_block
  cases hbr : (BitVec.ofNat 64 $len == 0#64) with
  | true =>
    rw [ite_true_branch rfl]
    have hz := (ofNat64_eq_zero_iff (by omega)).mp hbr
    have h0 : bytesProto3FieldLen $len = 0 := by simp [bytesProto3FieldLen, hz]
    prog_enter; prog_steps_block
    rw [hz, ite_false_branch (addU_zero_left_false _), BitVec.zero_add]
    exact Entails.trans (by rw [← hz]; exact hFP0) ($next acc (by omega))
  | false =>
    rw [ite_false_branch rfl]
    have hnz : $len ≠ 0 := fun hz => Bool.eq_false_iff.mp hbr ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    have hv : bytesProto3FieldLen $len = 1 + varintLen (BitVec.ofNat 64 $len) + $len := by simp [bytesProto3FieldLen, hnz]
    prog_enter; prog_steps_block
    rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
    prog_enter; prog_steps_block
    rw [ite_false_branch (addU_ofNat_false (by omega)), bv_ofNat_add (by omega)]
    exact Entails.trans hFP0 ($next _ (by omega)) })

-- Step a 3-block `u32` field (`load32 -> eqZero32 ? zeroBlk(ovf addU) : nzBlk(varint + ovf addU) -> next`) with 1-cell framing.
set_option hygiene false in
local macro "v5_u32_field" addr:term:max val:term:max next:ident : tactic => `(tactic| {
  intro acc hacc; dsimp only [R]
  refine name_frame (A := ptsToU32 $addr dq $val) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  prog_enter; prog_steps_block
  cases hbr : ($val == 0#32) with
  | true =>
    rw [ite_true_branch rfl]
    have hz : $val = 0#32 := by simpa [beq_iff_eq] using hbr
    have h0 : u32Proto3FieldLen $val = 0 := by simp [u32Proto3FieldLen, hz]
    prog_enter; prog_steps_block
    rw [ite_false_branch (addU_zero_left_false _)]
    exact Entails.trans hFP0 ($next acc (by omega))
  | false =>
    rw [ite_false_branch rfl]
    have hnz : $val ≠ 0#32 := fun hz => by simp [hz] at hbr
    have hv : u32Proto3FieldLen $val = 1 + varintLen (BitVec.zeroExtend 64 $val) := by simp [u32Proto3FieldLen, hnz]
    prog_enter; prog_steps_block
    rw [hw_varint_plus_one_v5, ite_false_branch (addU_ofNat_false (by omega)), bv_ofNat_add (by omega)]
    exact Entails.trans hFP0 ($next _ (by omega)) })

-- Step an `Option<(u32, Vec<u8>)>` nested message field (`Chain.chainKey`, `SessionStructure.pendingKyberPreKey`).
set_option hygiene false in
local macro "v5_opt_u32_bytes" blkCtx:ident joinBid:num basePtr:term:max ownTerm:term:max opt:term:max idxProj:ident bsProj:ident innerFn:ident optFn:ident next:ident : tactic => `(tactic| {
  intro acc hacc; dsimp only [R]
  refine name_frame (A := $ownTerm) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  cases hopt : $opt with
  | none =>
    have h0 : $optFn $opt = 0 := by simp [hopt, $optFn:ident]
    dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
    refine pull_ex fun tail => pull_pure fun hp => ?_
    prog_enter; prog_steps_block
    rw [ite_true_branch add_niche_one_eq_zero_true]
    prog_enter; prog_steps_block
    rw [ite_false_branch (addU_zero_left_false _)]
    refine Entails.trans ?_ ($next acc (by omega))
    have hre : (ptsToU64 $basePtr dq vecNoneNicheWord ∗ ptsTo ($basePtr + 8#64) dq tail) ⊢ $ownTerm := by
      rw [hopt]; dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
    exact Entails.trans (sepConj_mono_left F hre) hFP0
  | some x =>
    have hoptEq : $optFn $opt = nestedMsgFieldLen ($innerFn x) := by simp [hopt, $optFn:ident]
    have hinnerBnd : 1 + varintLen (BitVec.ofNat 64 ($innerFn x)) + $innerFn x < 2 ^ 64 := by simp only [hoptEq, nestedMsgFieldLen] at hacc; omega
    have hdefInner : $innerFn x = u32Proto3FieldLen ($idxProj x) + bytesProto3FieldLen (List.length ($bsProj x)) := rfl
    dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
    refine pull_ex fun pad => pull_pure fun hp => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (open_vec _ _ _ _ fun vCap vBuf hLen hCap63 hRep => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep ⊢
    have hre : ((ptsToU64 $basePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 ($basePtr + 8#64) dq vBuf ∗ ptsToU64 ($basePtr + 16#64) dq (BitVec.ofNat 64 (List.length ($bsProj x))) ∗ VecBufRest block vBuf dq vCap ($bsProj x)) ∗ ptsToU32 ($basePtr + 24#64) dq ($idxProj x) ∗ ptsTo ($basePtr + 28#64) dq pad) ⊢ $ownTerm := by
      rw [hopt]; dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left hp ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep ⊢; exact sepConj_mono hRep Entails.rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
    have hpack : ∀ S, (S ⊢ ((ptsToU64 $basePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 ($basePtr + 8#64) dq vBuf ∗ ptsToU64 ($basePtr + 16#64) dq (BitVec.ofNat 64 (List.length ($bsProj x))) ∗ VecBufRest block vBuf dq vCap ($bsProj x)) ∗ ptsToU32 ($basePtr + 24#64) dq ($idxProj x) ∗ ptsTo ($basePtr + 28#64) dq pad) ∗ F) → S ⊢ P0 := by
      intro S hS; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS; exact Entails.trans hS (Entails.trans (sepConj_mono_left F hre) hFP0)
    have hjoin : ∀ (uLen bLen : Nat) (Rcur : SepProp), uLen = u32Proto3FieldLen ($idxProj x) → bLen = bytesProto3FieldLen (List.length ($bsProj x)) → (Rcur ⊢ P0) →
        Rcur ⊢ ($blkCtx).wpBlk $joinBid [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 bLen), .int .w64 (BitVec.ofNat 64 uLen)] := by
      intro uLen bLen Rcur hu hb hR
      prog_enter; prog_steps_block
      rw [bv_ofNat_add (by omega), show bLen + uLen = $innerFn x by omega, hw_bytes_field_len_v5 hinnerBnd,
        ite_false_branch (addU_ofNat_false (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)),
        bv_ofNat_add (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]
      exact Entails.trans hR ($next _ (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega))
    prog_enter; prog_steps_block
    rw [ite_false_branch (add_cap_one_eq_zero_false hCap63)]
    prog_enter; prog_steps_block
    cases hi0 : ($idxProj x == 0#32) with
    | true =>
      rw [ite_true_branch rfl]
      have hiz : $idxProj x = 0#32 := by simpa [beq_iff_eq] using hi0
      have hu0 : u32Proto3FieldLen ($idxProj x) = 0 := by simp [u32Proto3FieldLen, hiz]
      prog_enter; prog_steps_block
      cases hbne : (BitVec.ofNat 64 (List.length ($bsProj x)) != 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        have hbnz : List.length ($bsProj x) ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hbne
        have hbv : bytesProto3FieldLen (List.length ($bsProj x)) = 1 + varintLen (BitVec.ofNat 64 (List.length ($bsProj x))) + List.length ($bsProj x) := by simp [bytesProto3FieldLen, hbnz]
        prog_enter; prog_steps_block
        rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
        refine hjoin 0 _ _ hu0.symm hbv.symm (hpack _ ?_)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      | false =>
        rw [ite_false_branch rfl]
        have hbz : List.length ($bsProj x) = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hbne ((ofNat64_ne_zero_iff (by omega)).mpr h)
        prog_enter; prog_steps 1; rw [hbz]
        refine hjoin 0 0 _ hu0.symm (by simp [bytesProto3FieldLen, hbz]) (hpack _ ?_)
        rw [hbz]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    | false =>
      rw [ite_false_branch rfl]
      have hinz : $idxProj x ≠ 0#32 := fun h => by simp [h] at hi0
      have huv : u32Proto3FieldLen ($idxProj x) = 1 + varintLen (BitVec.zeroExtend 64 ($idxProj x)) := by simp [u32Proto3FieldLen, hinz]
      prog_enter; prog_steps_block
      rw [hw_varint_plus_one_v5]
      cases hb0 : (BitVec.ofNat 64 (List.length ($bsProj x)) == 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        have hbz := (ofNat64_eq_zero_iff (by omega)).mp hb0; rw [hbz]
        refine hjoin _ 0 _ huv.symm (by simp [bytesProto3FieldLen, hbz]) (hpack _ ?_)
        rw [hbz]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
      | false =>
        rw [ite_false_branch rfl]
        have hbnz : List.length ($bsProj x) ≠ 0 := fun hz => Bool.eq_false_iff.mp hb0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
        have hbv : bytesProto3FieldLen (List.length ($bsProj x)) = 1 + varintLen (BitVec.ofNat 64 (List.length ($bsProj x))) + List.length ($bsProj x) := by simp [bytesProto3FieldLen, hbnz]
        prog_enter; prog_steps_block
        rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
        refine hjoin _ _ _ huv.symm hbv.symm (hpack _ ?_)
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm })

-- Step a repeated-message `Vec` loop field (`Chain.messageKeys`, `SessionStructure.receiverChains`).
set_option hygiene false in
local macro "v5_vec_loop_field" xs:term:max capVar:ident bufVar:ident sliceOwn:ident listLenFn:ident sumEqThm:ident loopCall:term:max next:ident : tactic => `(tactic| {
  intro acc hacc; dsimp only [R, P0]
  prog_enter; prog_steps_block
  cases hlen0 : (BitVec.ofNat 64 (List.length $xs) == 0#64) with
  | true =>
    rw [ite_true_branch rfl]
    have hz := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    have hnil : $xs = [] := List.eq_nil_of_length_eq_zero hz
    have hl0 : $listLenFn $xs = 0 := by simp [hnil, $listLenFn:ident]
    rw [hz]; prog_enter; prog_steps_block; prog_enter; prog_steps_block
    rw [ite_false_branch (addU_zero_left_false _)]
    exact Entails.trans (by dsimp only [P0]; rw [hz]; simp only [show BitVec.ofNat 64 (104 * 0) = 0#64 from rfl, BitVec.add_zero]; sep_perm) ($next acc (by omega))
  | false =>
    rw [ite_false_branch rfl]
    have hnz : List.length $xs ≠ 0 := fun hz => Bool.eq_false_iff.mp hlen0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    have hcapNz : $capVar ≠ 0 := by omega
    cases hxs : $xs with
    | nil => simp [hxs] at hnz
    | cons hd tl =>
      have hsumEq := $sumEqThm (hd :: tl)
      simp only [hcapNz, ↓reduceIte]; prog_enter; prog_steps_block
      refine Entails.trans (Q := $sliceOwn block $bufVar dq (hd :: tl) ∗ _) (by sep_frame; exact Entails.rfl)
        ($loopCall (BitVec.ofNat 64 acc) (BitVec.ofNat 64 (hd :: tl).length) tl hd $bufVar 0 _
          (by rw [← hxs] at hsumEq ⊢; omega) (by rw [← hxs]; omega) ?_)
      prog_enter; prog_steps_block
      rw [Nat.zero_add, ite_false_branch (addU_ofNat_false (by rw [← hxs] at hsumEq ⊢; omega)),
        bv_ofNat_add (by rw [← hxs] at hsumEq ⊢; omega), hsumEq]
      prog_enter; prog_steps_block
      rw [ite_false_branch (addU_ofNat_false (by rw [← hxs]; omega)), bv_ofNat_add (by rw [← hxs]; omega)]
      exact Entails.trans (by dsimp only [P0]; simp only [hcapNz, ↓reduceIte, hxs]; sep_perm) ($next _ (by rw [← hxs]; omega)) })

-- Step one loop iteration (`call encoded_len -> varint -> add -> add`) shared by `chain_mk_loop_v5` and `ss_chain_loop_v5`.
set_option hygiene false in
local macro "v5_loop_step" elemLen:ident bodySum:ident sliceOwn:ident elem:ident : tactic => `(tactic| (
  have hBnd : $elemLen $elem + varintLen (BitVec.ofNat 64 ($elemLen $elem)) < 2 ^ 64 := by
    simp only [$bodySum:ident] at hsum; omega
  prog_enter; prog_steps_block
  dsimp only [$sliceOwn:ident]
  prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 _ (curPtr, $elem)) => rv
  · dsimp only; exact ⟨rfl, by omega⟩
  dsimp only; refine pull_pure fun hrv => ?_
  have hrv' : rv = BitVec.ofNat 64 ($elemLen $elem) := (List.cons.inj hrv).1
  subst rv
  prog_steps_block
  rw [hw_varint_raw_v5, addU_ofNat_false hBnd, bv_ofNat_add hBnd]; simp only [Bool.false_eq_true, ↓reduceIte]
  prog_enter; prog_steps_block
  rw [addU_ofNat_false (by simp only [$bodySum:ident] at hsum; omega), bv_ofNat_add (by simp only [$bodySum:ident] at hsum; omega)]
  simp only [Bool.false_eq_true, ↓reduceIte] ))

private theorem chain_mk_loop_v5 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : Nat → BitVec 64)
    (post : List Val → SepProp) (preAcc totalLen : BitVec 64)
    (mks : List ProtoMessageKeyData) (mk : ProtoMessageKeyData) (curPtr : BitVec 64) (acc : Nat) (F : SepProp)
    (hsum : acc + protoMessageKeyBodySum (mk :: mks) < 2 ^ 64) (hlen : (mk :: mks).length < 2 ^ 63)
    (hcont : (ProtoMessageKeySliceOwn block curPtr dq (mk :: mks) ∗ F) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 17
        [.int .w64 preAcc, .int .w64 totalLen, .int .w64 (BitVec.ofNat 64 (acc + protoMessageKeyBodySum (mk :: mks)))]) :
    (ProtoMessageKeySliceOwn block curPtr dq (mk :: mks) ∗ F) ⊢
      (chainBlkCtx onExit pl block dq ab post).wpBlk 14
        [.int .w64 preAcc, .int .w64 totalLen, .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (BitVec.ofNat 64 (mk :: mks).length)] := by
  induction mks generalizing mk curPtr acc F with
  | nil =>
    v5_loop_step protoMessageKeyEncodedLen protoMessageKeyBodySum ProtoMessageKeySliceOwn mk
    prog_enter; prog_steps_block
    exact Entails.trans (Q := ProtoMessageKeySliceOwn block curPtr dq [mk] ∗ F)
      (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm)
      (by simpa [protoMessageKeyBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)
  | cons mk2 rest ih =>
    v5_loop_step protoMessageKeyEncodedLen protoMessageKeyBodySum ProtoMessageKeySliceOwn mk
    prog_enter; prog_steps_block
    rw [List.length_cons, bne_one_ofNat_succ (by simp only [List.length_cons] at hlen ⊢; omega),
      decide_eq_true (List.length_pos_of_ne_nil (List.cons_ne_nil mk2 rest)).ne', sub_ofNat_succ]
    simp only [↓reduceIte]
    refine Entails.trans (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm)
      (ih mk2 (curPtr + 104#64)
        (protoMessageKeyEncodedLen mk + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)) + acc)
        (ProtoMessageKeyOwn block curPtr dq mk ∗ F)
        (by simp only [protoMessageKeyBodySum] at hsum ⊢; omega)
        (by simp only [List.length_cons] at hlen ⊢; omega) ?_)
    exact Entails.trans (Q := ProtoMessageKeySliceOwn block curPtr dq (mk :: mk2 :: rest) ∗ F)
      (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm)
      (by simpa only [protoMessageKeyBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)

theorem chain_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkCode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx (chainEncodedLenSpec block ptr dq ch) := by
  have hExt : Arm64ExtSound onExit ctx (chainExt pl block dq) chainStackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1)
      (abiSpec := fun x : BitVec 64 × ProtoMessageKeyData => messageKeyEncodedLenSpec block x.1 dq x.2)
      (arm64ExtSound_empty (chainSymAddr pl) chainEncodedLen_ccTable chainStackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun x rb => by
        dsimp only [aapcs64GprVals, messageKeyEncodedLenSpec]
        exact pure_sepConj_elim_left fun ⟨hxs, hlt⟩ =>
          pure_sepConj_intro_left ⟨(List.cons.inj hxs).1, hlt⟩ Entails.rfl)
      (fun x rb rb' => by
        dsimp only [aapcs64GprVals, messageKeyEncodedLenSpec]
        exact pure_sepConj_elim_left fun hret =>
          pure_sepConj_intro_left (by simp [hret]) Entails.rfl)
      (fun x => message_key_encoded_len_atom_ok block x.1 dq x.2 hmkCode)
  have hLinked : Arm64ProgLinked onExit ctx chainProg (chainExt pl block dq) chainStackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hEnv => by
      refine chainEncodedLen_lowerSoundWith_liveVeneers onExit pl ctx envCtx 16 (fun d => chainStackOf d.sym)
        hcode (Entails.trans (by sep_cancel) (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers _)))
        (by intro d hd; simp only [chainEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide +kernel)
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [chainEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨rfl, ?_⟩
            have haddr : pl.resolveTarget (.atom encLenMessageKeyAtom.id 0) 0 = (chainExt pl block dq).symAddr 0 := by
              rw [LinkPlacement.resolveTarget_atom_zero]; rfl
            exact haddr ▸ hEnv 0 1 calleeCc sig spec hcc hsig hcall
          · exact ⟨rfl, hEnv 2 2 calleeCc sig spec hcc hsig hcall⟩)
        (fun desc hmem => by
          rw [hSym]; simp only [chainEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl <;> rfl)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [ptr] ∧ protoChainEncodedLen ch < 2 ^ 64⌝ ∗ ProtoChainOwn block ptr dq ch)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (protoChainEncodedLen ch)]⌝ ∗ ProtoChainOwn block ptr dq ch)
    (fun rb => by
      dsimp only [aapcs64GprVals, chainEncodedLenSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, hlt⟩ => pure_sepConj_intro_left ⟨by simp [hx0], hlt⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [aapcs64GprVals, chainEncodedLenSpec]
      exact pure_sepConj_elim_left fun hrs =>
        pure_sepConj_intro_left (List.cons.inj hrs |>.1) Entails.rfl)
    (fun xs hLen => ?_)
  rcases xs with _ | ⟨a0, _ | _⟩
  · simp at hLen
  · refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, htot⟩ => ?_
    have ha0' : a0 = ptr := (List.cons.inj ha0).1
    subst a0
    prog_inline; intro ab _
    refine Entails.trans (Q := _) (by dsimp only [ProtoChainOwn]; exact Entails.rfl) (pure_sepConj_elim_left fun hptrBnd => ?_)
    have hdef := htot; dsimp only [protoChainEncodedLen] at hdef
    refine open_vec block ptr dq ch.senderRatchetKey fun c0 b0 _ hc0 hRep0 => ?_
    refine Entails.trans (Q := RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗ _) (by sep_frame; exact Entails.rfl) (open_vec block (ptr + 24#64) dq ch.senderRatchetKeyPrivate fun c1 b1 _ hc1 hRep1 => ?_)
    refine Entails.trans (Q := VecProtoMessageKeyOwn block (ptr + 48#64) dq ch.messageKeys ∗ _) (by sep_frame; exact Entails.rfl) ?_
    refine Entails.trans (Q := _) (by dsimp only [VecProtoMessageKeyOwn]; exact Entails.rfl) (pull_ex fun mCap => pull_ex fun mBuf => pull_pure fun hm => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep0 hRep1 ⊢
    let P0 : SepProp := (ptsToU64 ptr dq (BitVec.ofNat 64 c0) ∗ ptsToU64 (ptr + 8#64) dq b0 ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ VecBufRest block b0 dq c0 ch.senderRatchetKey) ∗
        (ptsToU64 (ptr + 24#64) dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (ptr + 32#64) dq b1 ∗ ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ VecBufRest block b1 dq c1 ch.senderRatchetKeyPrivate) ∗
        (ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 mCap) ∗ ptsToU64 (ptr + 56#64) dq mBuf ∗ ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if mCap = 0 then emp else ProtoMessageKeySliceOwn block mBuf dq ch.messageKeys ∗ if dq = .full then ptsToUninit (mBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mCap - ch.messageKeys.length)) ∗ block mBuf (104 * mCap) else emp)) ∗
        OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey
    refine Entails.trans (Q := P0) (by dsimp only [P0]; sep_perm) ?_
    have hpackAll : P0 ⊢ ProtoChainOwn block ptr dq ch := by
      dsimp only [P0]; refine pure_sepConj_intro_left hptrBnd (sepConj_mono hRep0 (sepConj_mono hRep1 (sepConj_mono ?_ Entails.rfl)))
      dsimp only [VecProtoMessageKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ mCap); refine Entails.trans ?_ (sepExists_intro _ mBuf); exact pure_sepConj_intro_left hm Entails.rfl
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs => ⌜rs = [BitVec.ofNat 64 (protoChainEncodedLen ch)]⌝ ∗ ProtoChainOwn block ptr dq ch)
    let blkCtx := chainBlkCtx onExit pl block dq ab post
    let R bid args := P0 ⊢ blkCtx.wpBlk bid args
    have hret : ∀ acc, acc = protoChainEncodedLen ch → R 19 [.int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; dsimp only [R]; prog_enter; prog_steps_block
      dsimp only [blkCtx, chainBlkCtx, post, matchGprList]; exact pure_sepConj_intro_left (by simp [hacc]) hpackAll
    have h12 : ∀ acc, acc + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch →
        R 12 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_vec_loop_field ch.messageKeys mCap mBuf ProtoMessageKeySliceOwn protoMessageKeyListEncodedLen protoMessageKeyBodySum_add_length (chain_mk_loop_v5 pl block dq ab post) hret
    have h5 : ∀ acc, acc + optChainKeyFieldLen ch.chainKey + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch →
        R 5 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_opt_u32_bytes blkCtx 9 (ptr + 72#64) (OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey) (ch.chainKey) ProtoChainKeyData.index ProtoChainKeyData.key protoChainKeyEncodedLen optChainKeyFieldLen h12
    have h2 : ∀ acc, acc + bytesProto3FieldLen ch.senderRatchetKeyPrivate.length + optChainKeyFieldLen ch.chainKey + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch →
        R 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; v5_bytes_field (ptr + 40#64) ch.senderRatchetKeyPrivate.length h5
    refine name_frame (A := ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    prog_enter; prog_steps_block
    cases h0 : (BitVec.ofNat 64 ch.senderRatchetKey.length == 0#64) with
    | true =>
      rw [ite_true_branch rfl]
      have hz := (ofNat64_eq_zero_iff (by omega)).mp h0
      have hs0 : bytesProto3FieldLen ch.senderRatchetKey.length = 0 := by simp [bytesProto3FieldLen, hz]
      rw [hz]; exact Entails.trans (by rw [← hz]; exact hFP0) (h2 0 (by simp [protoChainEncodedLen, hs0]))
    | false =>
      rw [ite_false_branch rfl]
      have hnz : ch.senderRatchetKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp h0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
      have hv : bytesProto3FieldLen ch.senderRatchetKey.length = 1 + varintLen (BitVec.ofNat 64 ch.senderRatchetKey.length) + ch.senderRatchetKey.length := by simp [bytesProto3FieldLen, hnz]
      prog_enter; prog_steps_block
      rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
      exact Entails.trans hFP0 (h2 _ (by simp [protoChainEncodedLen, hv]))
  · simp at hLen

theorem chain_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx (chainEncodedLenSpec block ptr dq ch) :=
  chain_encoded_len_atom_ok block ptr dq ch hpl (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel)) (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel))
theorem chain_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenChainAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (chainEncodedLenSpec block ptr dq ch) := hsym ▸ chain_encoded_len_ctx_ok block ptr dq ch hpl hctx

/-! ## 3. `SessionStructure::encoded_len` (`encLenSessionStructureAtom`) -/

@[expose] def sessionStructureEncodedLenSpec (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : AbiSpec where
  stackNeed := 144
  pre := fun rb => ⌜rb.x0 = ptr ∧ sessionStructureEncodedLen sd < 2 ^ 64⌝ ∗ SessionStructureOwn block ptr dq sd
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (sessionStructureEncodedLen sd)⌝ ∗ SessionStructureOwn block ptr dq sd

private def ssSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr encLenChainAtom.id
  | 10 => pl.atomAddr encLenSessionStructureAtom.id
  | s =>
      match sessionStructEncodedLen_hints.callees.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
          match sessionStructEncodedLen_hints.syms.find? (·.sym == s) with
          | some d => pl.resolveTarget d.target d.addend
          | none => 0#64

private def ssStackOf : SymId → Nat
  | 0 => 80
  | 10 => 144
  | _ => 0

private def ssExt (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (ssSymAddr pl) sessionStructEncodedLen_ccTable).withCallFam 0 1
    (fun x : BitVec 64 × ProtoChainData =>
      mkV4GprSpec 1 1 1
        (fun xs => ⌜xs = [x.1] ∧ protoChainEncodedLen x.2 < 2 ^ 64⌝ ∗ ProtoChainOwn block x.1 dq x.2)
        (fun _ rs => ⌜rs = [BitVec.ofNat 64 (protoChainEncodedLen x.2)]⌝ ∗ ProtoChainOwn block x.1 dq x.2))

private def ssProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := sessionStructEncodedLen_l2, cc := 0,
      abPred := FrameChunksAbLayout sessionStructEncodedLen_hints.frameSize sessionStructEncodedLen_hints.chunks }

private abbrev ssBlkCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : Nat → BitVec 64)
    (post : List Val → SepProp) : MidBlockCtx arm64V4Arch .erased where
  prog := ssProg
  ext := ssExt pl block dq
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := sessionStructEncodedLen_l2
  ab := ab
  post := post

private theorem ss_chain_loop_v5 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) (ab : Nat → BitVec 64)
    (post : List Val → SepProp) (ptr preAcc totalLen : BitVec 64)
    (chs : List ProtoChainData) (ch : ProtoChainData) (curPtr : BitVec 64) (acc : Nat) (F : SepProp)
    (hsum : acc + protoChainBodySum (ch :: chs) < 2 ^ 64) (hlen : (ch :: chs).length < 2 ^ 63)
    (hcont : (ProtoChainSliceOwn block curPtr dq (ch :: chs) ∗ F) ⊢
      (ssBlkCtx onExit pl block dq ab post).wpBlk 25
        [.int .w64 ptr, .int .w64 preAcc, .int .w64 totalLen, .int .w64 (BitVec.ofNat 64 (acc + protoChainBodySum (ch :: chs)))]) :
    (ProtoChainSliceOwn block curPtr dq (ch :: chs) ∗ F) ⊢
      (ssBlkCtx onExit pl block dq ab post).wpBlk 22
        [.int .w64 ptr, .int .w64 curPtr, .int .w64 preAcc, .int .w64 totalLen,
         .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 (ch :: chs).length)] := by
  induction chs generalizing ch curPtr acc F with
  | nil =>
    v5_loop_step protoChainEncodedLen protoChainBodySum ProtoChainSliceOwn ch
    prog_enter; prog_steps_block
    exact Entails.trans (Q := ProtoChainSliceOwn block curPtr dq [ch] ∗ F)
      (by dsimp only [ProtoChainSliceOwn]; sep_perm)
      (by simpa [protoChainBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)
  | cons ch2 rest ih =>
    v5_loop_step protoChainEncodedLen protoChainBodySum ProtoChainSliceOwn ch
    prog_enter; prog_steps_block
    rw [List.length_cons, bne_one_ofNat_succ (by simp only [List.length_cons] at hlen ⊢; omega),
      decide_eq_true (List.length_pos_of_ne_nil (List.cons_ne_nil ch2 rest)).ne', sub_ofNat_succ]
    simp only [↓reduceIte]
    refine Entails.trans (by dsimp only [ProtoChainSliceOwn]; sep_perm)
      (ih ch2 (curPtr + 104#64)
        (protoChainEncodedLen ch + varintLen (BitVec.ofNat 64 (protoChainEncodedLen ch)) + acc)
        (ProtoChainOwn block curPtr dq ch ∗ F)
        (by simp only [protoChainBodySum] at hsum ⊢; omega)
        (by simp only [List.length_cons] at hlen ⊢; omega) ?_)
    exact Entails.trans (Q := ProtoChainSliceOwn block curPtr dq (ch :: ch2 :: rest) ∗ F)
      (by dsimp only [ProtoChainSliceOwn]; sep_perm)
      (by simpa only [protoChainBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)

theorem session_structure_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded encLenSessionStructureAtom pl) (hchCode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkCode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenSessionStructureAtom.id) ctx (sessionStructureEncodedLenSpec block ptr dq sd) := by
  have hExt : Arm64ExtSound onExit ctx (ssExt pl block dq) ssStackOf .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr (nArgs := 1) (nRets := 1)
      (abiSpec := fun x : BitVec 64 × ProtoChainData => chainEncodedLenSpec block x.1 dq x.2)
      (arm64ExtSound_empty (ssSymAddr pl) sessionStructEncodedLen_ccTable ssStackOf)
      rfl (fun _ => Nat.le_refl _)
      (fun x rb => by
        dsimp only [aapcs64GprVals, chainEncodedLenSpec]
        exact pure_sepConj_elim_left fun ⟨hxs, hlt⟩ =>
          pure_sepConj_intro_left ⟨(List.cons.inj hxs).1, hlt⟩ Entails.rfl)
      (fun x rb rb' => by
        dsimp only [aapcs64GprVals, chainEncodedLenSpec]
        exact pure_sepConj_elim_left fun hret =>
          pure_sepConj_intro_left (by simp [hret]) Entails.rfl)
      (fun x => chain_encoded_len_atom_ok block x.1 dq x.2 hpl hchCode hmkCode)
  have hLinked : Arm64ProgLinked onExit ctx ssProg (ssExt pl block dq) ssStackOf .sysv :=
    (arm64ProgLinked_empty hExt).add rfl fun envCtx hSym _ _ hEnv => by
      refine sessionStructEncodedLen_lowerSoundWith onExit pl ctx envCtx 80 (fun d => ssStackOf d.sym)
        hcode (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hpl.no_veneers _)))
        (by intro d hd; simp only [sessionStructEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl <;> decide +kernel)
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [sessionStructEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl
          · refine ⟨rfl, ?_⟩
            have haddr : pl.resolveTarget (.atom encLenChainAtom.id 0) 0 = (ssExt pl block dq).symAddr 0 := by
              rw [LinkPlacement.resolveTarget_atom_zero]; rfl
            exact haddr ▸ hEnv 0 1 calleeCc sig spec hcc hsig hcall
          · exact ⟨rfl, hEnv 2 2 calleeCc sig spec hcc hsig hcall⟩)
        (fun desc hmem => by
          rw [hSym]; simp only [sessionStructEncodedLen_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> rfl)
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 1) (nRets := 1)
    hLinked rfl (Nat.le_refl _)
    (fun xs => ⌜xs = [ptr] ∧ sessionStructureEncodedLen sd < 2 ^ 64⌝ ∗ SessionStructureOwn block ptr dq sd)
    (fun _ rs => ⌜rs = [BitVec.ofNat 64 (sessionStructureEncodedLen sd)]⌝ ∗ SessionStructureOwn block ptr dq sd)
    (fun rb => by
      dsimp only [aapcs64GprVals, sessionStructureEncodedLenSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, hlt⟩ => pure_sepConj_intro_left ⟨by simp [hx0], hlt⟩ Entails.rfl)
    (fun rb rb' => by
      dsimp only [aapcs64GprVals, sessionStructureEncodedLenSpec]
      exact pure_sepConj_elim_left fun hrs =>
        pure_sepConj_intro_left (List.cons.inj hrs |>.1) Entails.rfl)
    (fun xs hLen => ?_)
  rcases xs with _ | ⟨a0, _ | _⟩
  · simp at hLen
  · refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine pure_sepConj_elim_left fun ⟨ha0, htot⟩ => ?_
    have ha0' : a0 = ptr := (List.cons.inj ha0).1
    subst a0
    prog_inline; intro ab _
    refine Entails.trans (Q := _) (by dsimp only [SessionStructureOwn]; exact Entails.rfl) (pure_sepConj_elim_left fun hptrBnd => ?_)
    have hdef := htot; dsimp only [sessionStructureEncodedLen] at hdef
    refine open_vec block ptr dq sd.localIdentityPublic fun c0 b0 _ hc0 hRep0 => ?_
    refine Entails.trans (Q := RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗ _) (by sep_frame; exact Entails.rfl) (open_vec block (ptr + 0x18#64) dq sd.remoteIdentityPublic fun c1 b1 _ hc1 hRep1 => ?_)
    refine Entails.trans (Q := RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗ _) (by sep_frame; exact Entails.rfl) (open_vec block (ptr + 0x30#64) dq sd.rootKey fun c2 b2 _ hc2 hRep2 => ?_)
    refine Entails.trans (Q := RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗ _) (by sep_frame; exact Entails.rfl) (open_vec block (ptr + 0x60#64) dq sd.aliceBaseKey fun c3 b3 _ hc3 hRep3 => ?_)
    refine Entails.trans (Q := RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗ _) (by sep_frame; exact Entails.rfl) (open_vec block (ptr + 0x78#64) dq sd.pqRatchetState fun c4 b4 _ hc4 hRep4 => ?_)
    refine Entails.trans (Q := VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗ _) (by sep_frame; exact Entails.rfl) ?_
    refine Entails.trans (Q := _) (by dsimp only [VecProtoChainOwn]; exact Entails.rfl) (pull_ex fun rCap => pull_ex fun rBuf => pull_pure fun hr => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep0 hRep1 hRep2 hRep3 hRep4 ⊢
    let P0 : SepProp := (ptsToU64 ptr dq (BitVec.ofNat 64 c0) ∗ ptsToU64 (ptr + 8#64) dq b0 ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ VecBufRest block b0 dq c0 sd.localIdentityPublic) ∗
        (ptsToU64 (ptr + 24#64) dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (ptr + 32#64) dq b1 ∗ ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ VecBufRest block b1 dq c1 sd.remoteIdentityPublic) ∗
        (ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (ptr + 56#64) dq b2 ∗ ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 sd.rootKey.length) ∗ VecBufRest block b2 dq c2 sd.rootKey) ∗
        (ptsToU64 (ptr + 72#64) dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ptr + 80#64) dq rBuf ∗ ptsToU64 (ptr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if rCap = 0 then emp else ProtoChainSliceOwn block rBuf dq sd.receiverChains ∗ if dq = .full then ptsToUninit (rBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rCap - sd.receiverChains.length)) ∗ block rBuf (104 * rCap) else emp)) ∗
        (ptsToU64 (ptr + 96#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (ptr + 104#64) dq b3 ∗ ptsToU64 (ptr + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ VecBufRest block b3 dq c3 sd.aliceBaseKey) ∗
        (ptsToU64 (ptr + 120#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (ptr + 128#64) dq b4 ∗ ptsToU64 (ptr + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ VecBufRest block b4 dq c4 sd.pqRatchetState) ∗
        OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
        ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗ ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId
    refine Entails.trans (Q := P0) (by dsimp only [P0]; sep_perm) ?_
    have hpackAll : P0 ⊢ SessionStructureOwn block ptr dq sd := by
      dsimp only [P0]; refine pure_sepConj_intro_left hptrBnd (sepConj_mono hRep0 (sepConj_mono hRep1 (sepConj_mono hRep2 (sepConj_mono ?_ (sepConj_mono hRep3 (sepConj_mono hRep4 Entails.rfl))))))
      dsimp only [VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans ?_ (sepExists_intro _ rCap); refine Entails.trans ?_ (sepExists_intro _ rBuf); exact pure_sepConj_intro_left hr Entails.rfl
    let post : List Val → SepProp := fun rets =>
      matchGprList 1 rets (fun rs => ⌜rs = [BitVec.ofNat 64 (sessionStructureEncodedLen sd)]⌝ ∗ SessionStructureOwn block ptr dq sd)
    let blkCtx := ssBlkCtx onExit pl block dq ab post
    let R bid args := P0 ⊢ blkCtx.wpBlk bid args
    have hret : ∀ acc, acc = sessionStructureEncodedLen sd → R 62 [.int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; dsimp only [R]; prog_enter; prog_steps_block
      dsimp only [blkCtx, ssBlkCtx, post, matchGprList]; exact pure_sepConj_intro_left (by simp [hacc]) hpackAll
    have h59 : ∀ acc {u : Val}, acc + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 59 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), u] := by
      intro acc _ hacc; v5_bytes_field (ptr + 136#64) sd.pqRatchetState.length hret
    have h52 : ∀ acc, acc + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 52 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_opt_u32_bytes blkCtx 56 (ptr + 0x128#64) (OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey) (sd.pendingKyberPreKey) ProtoPendingKyberData.preKeyId ProtoPendingKyberData.ciphertext protoPendingKyberEncodedLen optPendingKyberFieldLen h59
    have h49 : ∀ acc, acc + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 49 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; v5_bytes_field (ptr + 112#64) sd.aliceBaseKey.length h52
    have h45 : ∀ acc, acc + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 45 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_u32_field (ptr + 0x154#64) sd.localRegistrationId h49
    have h41 : ∀ acc, acc + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 41 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_u32_field (ptr + 0x150#64) sd.remoteRegistrationId h45
    have h27 : ∀ acc, acc + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 27 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; dsimp only [R]
      refine name_frame (A := OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
      cases hppk : sd.pendingPreKey with
      | none =>
        have h0 : optPendingPreKeyFieldLen sd.pendingPreKey = 0 := by simp [hppk, optPendingPreKeyFieldLen]
        dsimp only [OptPendingPreKeyOwn]; refine pull_ex fun tail => pull_pure fun hp => ?_
        prog_enter; prog_steps_block
        rw [ite_true_branch add_niche_one_eq_zero_true]
        prog_enter; prog_steps_block
        prog_enter; prog_steps_block
        rw [ite_false_branch (addU_zero_left_false _)]
        refine Entails.trans ?_ (h41 acc (by omega))
        have hre : (ptsToU64 (ptr + 0xf8#64) dq vecNoneNicheWord ∗ ptsTo (ptr + 0xf8#64 + 8#64) dq tail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
          rw [hppk]; dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
        exact Entails.trans (sepConj_mono_left F hre) hFP0
      | some p =>
        have hoptEq : optPendingPreKeyFieldLen sd.pendingPreKey = nestedMsgFieldLen (protoPendingPreKeyEncodedLen p) := by simp [hppk, optPendingPreKeyFieldLen]
        have hinnerBnd : 1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) + protoPendingPreKeyEncodedLen p < 2 ^ 64 := by simp only [hoptEq, nestedMsgFieldLen] at hacc; omega
        have hdefP : protoPendingPreKeyEncodedLen p = optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length + i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
        dsimp only [OptPendingPreKeyOwn]; refine pull_ex fun pad => pull_pure fun hp => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (open_vec block (ptr + 0xf8#64) dq p.baseKey fun bkCap bkBuf hbkLen hbkCap63 hbkRep => ?_)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbkRep ⊢
        let bkCells := ptsToU64 (ptr + 0xf8#64) dq (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (ptr + 0x100#64) dq bkBuf ∗ ptsToU64 (ptr + 0x108#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ VecBufRest block bkBuf dq bkCap p.baseKey
        let ppkTail := ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsTo (ptr + 0x124#64) dq pad
        have h39 : ∀ (bkF pkF spkF tsF : Nat) (Rppk : SepProp), bkF = bytesProto3FieldLen p.baseKey.length → pkF = optU32FieldLen p.preKeyId → spkF = i32Proto3FieldLen p.signedPreKeyId → tsF = u64Proto3FieldLen p.timestamp → (Rppk ⊢ P0) →
            Rppk ⊢ blkCtx.wpBlk 39 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 pkF), .int .w64 (BitVec.ofNat 64 bkF), .int .w64 (BitVec.ofNat 64 spkF), .int .w64 (BitVec.ofNat 64 tsF)] := by
          intro bkF pkF spkF tsF Rppk h1 h2 h3 h4 hR
          prog_enter; prog_steps_block
          rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega),
            show (bkF + pkF) + (spkF + tsF) = protoPendingPreKeyEncodedLen p by omega, hw_bytes_field_len_v5 hinnerBnd]
          prog_enter; prog_steps_block
          rw [ite_false_branch (addU_ofNat_false (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)),
            bv_ofNat_add (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]
          exact Entails.trans hR (h41 _ (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega))
        have h36 : ∀ (bkF pkF : Nat) (Rppk RestP : SepProp), bkF = bytesProto3FieldLen p.baseKey.length → pkF = optU32FieldLen p.preKeyId →
            (Rppk ⊢ ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ RestP) → (ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ RestP ⊢ P0) →
            Rppk ⊢ blkCtx.wpBlk 36 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 pkF), .int .w64 (BitVec.ofNat 64 bkF)] := by
          intro bkF pkF Rppk RestP h1 h2 hcells hpack; refine Entails.trans hcells ?_
          prog_enter; prog_steps_block
          cases hspk0 : (p.signedPreKeyId == 0#32) with
          | true =>
            rw [ite_true_branch rfl]
            have hspkz : p.signedPreKeyId = 0#32 := by simpa [beq_iff_eq] using hspk0
            have hspkv : i32Proto3FieldLen p.signedPreKeyId = 0 := by simp [i32Proto3FieldLen, hspkz]
            prog_enter; prog_steps_block
            cases htsne : (p.timestamp != 0#64) with
            | true =>
              rw [ite_true_branch rfl]
              have htsnz : p.timestamp ≠ 0#64 := by simpa [bne_iff_ne] using htsne
              have htsv : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsnz]
              prog_enter; prog_steps_block; rw [hw_varint_plus_one_v5]
              exact h39 bkF pkF 0 _ _ h1 h2 hspkv.symm htsv.symm (Entails.trans (by sep_perm) hpack)
            | false =>
              rw [ite_false_branch rfl]
              have htsz : p.timestamp = 0#64 := by simpa [bne_iff_ne] using htsne
              prog_enter; prog_steps 1; rw [htsz]
              exact h39 bkF pkF 0 0 _ h1 h2 hspkv.symm (by simp [u64Proto3FieldLen, htsz]) (Entails.trans (by rw [htsz]; sep_perm) hpack)
          | false =>
            rw [ite_false_branch rfl]
            have hspknz : p.signedPreKeyId ≠ 0#32 := fun h => by simp [h] at hspk0
            have hspkv : i32Proto3FieldLen p.signedPreKeyId = 1 + varintLen (p.signedPreKeyId.signExtend 64) := by simp [i32Proto3FieldLen, hspknz]
            prog_enter; prog_steps_block; rw [hw_varint_plus_one_v5]
            cases hts0 : (p.timestamp == 0#64) with
            | true =>
              rw [ite_true_branch rfl]
              have htsz : p.timestamp = 0#64 := by simpa [beq_iff_eq] using hts0
              rw [htsz]; exact h39 bkF pkF _ 0 _ h1 h2 hspkv.symm (by simp [u64Proto3FieldLen, htsz]) (Entails.trans (by rw [htsz]; sep_perm) hpack)
            | false =>
              rw [ite_false_branch rfl]
              have htsnz : p.timestamp ≠ 0#64 := fun h => by simp [h] at hts0
              have htsv : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsnz]
              prog_enter; prog_steps_block; rw [hw_varint_plus_one_v5]
              exact h39 bkF pkF _ _ _ h1 h2 hspkv.symm htsv.symm (Entails.trans (by sep_perm) hpack)
        prog_enter; prog_steps_block
        rw [ite_false_branch (add_cap_one_eq_zero_false hbkCap63)]
        cases hid : p.preKeyId with
        | none =>
          dsimp only
          refine Entails.trans (Q := (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ _) (by sep_frame; exact Entails.rfl) ?_
          refine pull_ex fun padId => pull_pure fun hpid => ?_
          have hpk0 : optU32FieldLen p.preKeyId = 0 := by simp [hid, optU32FieldLen]
          have hreN : (bkCells ∗ (ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ ppkTail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
            rw [hppk]; dsimp only [OptPendingPreKeyOwn, bkCells, ppkTail]; simp only [hid, BitVec.add_assoc, BitVec.reduceAdd]
            refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left hp (sepConj_mono hbkRep (sepConj_mono ?_ Entails.rfl))
            refine Entails.trans ?_ (sepExists_intro _ padId); exact pure_sepConj_intro_left hpid Entails.rfl
          have hpackN : ∀ S, (S ⊢ (bkCells ∗ (ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ ppkTail) ∗ F) → S ⊢ P0 :=
            fun _ hS => Entails.trans hS (Entails.trans (sepConj_mono_left F hreN) hFP0)
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block
          cases hbk0 : (BitVec.ofNat 64 p.baseKey.length == 0#64) with
          | true =>
            rw [ite_true_branch rfl]
            have hbkz := (ofNat64_eq_zero_iff (by omega)).mp hbk0; rw [hbkz]
            refine h36 0 0 _ _ (by simp [bytesProto3FieldLen, hbkz]) hpk0.symm (by sep_perm) (hpackN _ ?_)
            dsimp only [bkCells, ppkTail]; rw [hbkz]; sep_perm
          | false =>
            rw [ite_false_branch rfl]
            have hbknz : p.baseKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hbk0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
            have hbkv : bytesProto3FieldLen p.baseKey.length = 1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length := by simp [bytesProto3FieldLen, hbknz]
            prog_enter; prog_steps_block; rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
            refine h36 _ 0 _ _ hbkv.symm hpk0.symm (by sep_perm) (hpackN _ ?_)
            dsimp only [bkCells, ppkTail]; sep_perm
        | some id =>
          dsimp only
          have hpkv : optU32FieldLen p.preKeyId = 1 + varintLen (id.zeroExtend 64) := by simp [hid, optU32FieldLen]
          have hreS : (bkCells ∗ ptsToU32 (ptr + 0x110#64) dq 1#32 ∗ ptsToU32 (ptr + 0x114#64) dq id ∗ ppkTail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
            rw [hppk]; dsimp only [OptPendingPreKeyOwn, bkCells, ppkTail]; simp only [hid, BitVec.add_assoc, BitVec.reduceAdd]
            refine Entails.trans ?_ (sepExists_intro _ pad); exact pure_sepConj_intro_left hp (sepConj_mono hbkRep (by sep_perm))
          have hpackS : ∀ S, (S ⊢ (bkCells ∗ ptsToU32 (ptr + 0x110#64) dq 1#32 ∗ ptsToU32 (ptr + 0x114#64) dq id ∗ ppkTail) ∗ F) → S ⊢ P0 :=
            fun _ hS => Entails.trans hS (Entails.trans (sepConj_mono_left F hreS) hFP0)
          prog_enter; prog_steps_block
          prog_enter; prog_steps_block; rw [hw_varint_plus_one_v5]
          cases hbkne : (BitVec.ofNat 64 p.baseKey.length != 0#64) with
          | true =>
            rw [ite_true_branch rfl]
            have hbknz := (ofNat64_ne_zero_iff (by omega)).mp hbkne
            have hbkv : bytesProto3FieldLen p.baseKey.length = 1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length := by simp [bytesProto3FieldLen, hbknz]
            prog_enter; prog_steps_block; rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
            refine h36 _ _ _ _ hbkv.symm hpkv.symm (by sep_perm) (hpackS _ ?_)
            dsimp only [bkCells, ppkTail]; sep_perm
          | false =>
            rw [ite_false_branch rfl]
            have hbkz : p.baseKey.length = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hbkne ((ofNat64_ne_zero_iff (by omega)).mpr h)
            prog_enter; prog_steps 1; rw [hbkz]
            refine h36 0 _ _ _ (by simp [bytesProto3FieldLen, hbkz]) hpkv.symm (by sep_perm) (hpackS _ ?_)
            dsimp only [bkCells, ppkTail]; rw [hbkz]; sep_perm
    have h20 : ∀ acc, acc + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 20 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_vec_loop_field sd.receiverChains rCap rBuf ProtoChainSliceOwn protoChainListEncodedLen protoChainBodySum_add_length (ss_chain_loop_v5 pl block dq ab post ptr) h27
    have h15 : ∀ acc, acc + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 15 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; dsimp only [R]
      refine name_frame (A := OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
      cases hsc : sd.senderChain with
      | none =>
        have h0 : optChainFieldLen sd.senderChain = 0 := by simp [hsc, optChainFieldLen]
        dsimp only [OptProtoChainOwn]; refine pull_ex fun tail => pull_pure fun hp => ?_
        prog_enter; prog_steps_block
        rw [ite_true_branch add_niche_one_eq_zero_true]
        prog_enter; prog_steps_block
        rw [ite_false_branch (addU_zero_left_false _)]
        refine Entails.trans ?_ (h20 acc (by omega))
        have hre : (ptsToU64 (ptr + 0x90#64) dq vecNoneNicheWord ∗ ptsTo (ptr + 0x90#64 + 8#64) dq tail) ⊢ OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain := by
          rw [hsc]; dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
        exact Entails.trans (sepConj_mono_left F hre) hFP0
      | some sc =>
        have hscEq : optChainFieldLen sd.senderChain = nestedMsgFieldLen (protoChainEncodedLen sc) := by simp [hsc, optChainFieldLen]
        have hscBnd : 1 + varintLen (BitVec.ofNat 64 (protoChainEncodedLen sc)) + protoChainEncodedLen sc < 2 ^ 64 := by simp only [hscEq, nestedMsgFieldLen] at hacc; omega
        have hvb := varintLen_bounds (BitVec.ofNat 64 (protoChainEncodedLen sc))
        dsimp only [OptProtoChainOwn, ProtoChainOwn]; refine pull_pure fun hscPtr => ?_
        refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (open_vec block (ptr + 0x90#64) dq sc.senderRatchetKey fun scCap scBuf _ hscCap63 hscRep => ?_)
        prog_enter; prog_steps_block
        rw [ite_false_branch (add_cap_one_eq_zero_false hscCap63)]
        prog_enter
        refine Entails.trans (Q := ProtoChainOwn block (ptr + 0x90#64) dq sc ∗ F)
          (by refine Entails.trans (by sep_perm) (sepConj_mono_left F (pure_sepConj_intro_left hscPtr (sepConj_mono hscRep Entails.rfl)))) ?_
        prog_ext_call! (ProofLib.Arm64.V4.Arm64EnvCtx.withCallFam_self _ 0 1 _ (ptr + 0x90#64, sc)) => rv
        · dsimp only; exact ⟨rfl, by omega⟩
        dsimp only; refine pull_pure fun hrv => ?_
        have hrv' : rv = BitVec.ofNat 64 (protoChainEncodedLen sc) := (List.cons.inj hrv).1
        subst rv
        prog_steps_block
        rw [hw_varint_raw_v5, bv_ofNat_add (by omega), bv_ofNat_add (by omega),
          show protoChainEncodedLen sc + varintLen (BitVec.ofNat 64 (protoChainEncodedLen sc)) + 1 = nestedMsgFieldLen (protoChainEncodedLen sc) by simp [nestedMsgFieldLen]; omega,
          ite_false_branch (ule_ofNat_false (by simp [nestedMsgFieldLen]; omega) (by simp [nestedMsgFieldLen]; omega))]
        prog_enter; prog_steps_block
        rw [ite_false_branch (addU_ofNat_false (by omega)), bv_ofNat_add (by omega)]
        exact Entails.trans (Entails.trans (by rw [hsc]; dsimp only [OptProtoChainOwn]; exact Entails.rfl) hFP0) (h20 _ (by omega))
    have h8 : ∀ acc, acc + u32Proto3FieldLen sd.previousCounter + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 8 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      v5_u32_field (ptr + 0x14c#64) sd.previousCounter h15
    have h5 : ∀ acc, acc + bytesProto3FieldLen sd.rootKey.length + u32Proto3FieldLen sd.previousCounter + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd →
        R 5 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc; v5_bytes_field (ptr + 64#64) sd.rootKey.length h8
    have h4 : ∀ riF acc {u : Val}, riF = bytesProto3FieldLen sd.remoteIdentityPublic.length → acc = u32Proto3FieldLen sd.sessionVersion + bytesProto3FieldLen sd.localIdentityPublic.length →
        R 4 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 riF), u] := by
      intro riF acc u hri hacc; dsimp only [R]
      prog_enter; prog_steps_block
      rw [ite_false_branch (addU_ofNat_false (by omega)), bv_ofNat_add (by omega)]
      exact h5 _ (by simp [sessionStructureEncodedLen]; omega)
    have h3 : ∀ acc, sd.remoteIdentityPublic.length ≠ 0 → acc = u32Proto3FieldLen sd.sessionVersion + bytesProto3FieldLen sd.localIdentityPublic.length →
        R 3 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length)] := by
      intro acc hnz hacc; dsimp only [R]
      prog_enter; prog_steps_block
      rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega))]
      exact h4 _ acc (by simp [bytesProto3FieldLen, hnz]) hacc
    have h12_ri : ∀ acc, acc = u32Proto3FieldLen sd.sessionVersion → sd.localIdentityPublic.length = 0 →
        R 12 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc)] := by
      intro acc hacc hliz; dsimp only [R]
      have hli0 : bytesProto3FieldLen sd.localIdentityPublic.length = 0 := by simp [bytesProto3FieldLen, hliz]
      refine name_frame (A := ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
      prog_enter; prog_steps_block
      cases hrine : (BitVec.ofNat 64 sd.remoteIdentityPublic.length != 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        exact Entails.trans hFP0 (h3 acc ((ofNat64_ne_zero_iff (by omega)).mp hrine) (by omega))
      | false =>
        rw [ite_false_branch rfl]
        have hriz : sd.remoteIdentityPublic.length = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hrine ((ofNat64_ne_zero_iff (by omega)).mpr h)
        prog_enter; prog_steps_block; rw [hriz]
        exact Entails.trans (by rw [← hriz]; exact hFP0) (h4 0 acc (by simp [bytesProto3FieldLen, hriz]) (by omega))
    have h2_li : ∀ acc, sd.localIdentityPublic.length ≠ 0 → acc = u32Proto3FieldLen sd.sessionVersion →
        R 2 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 acc), .int .w64 (BitVec.ofNat 64 sd.localIdentityPublic.length)] := by
      intro acc hlinz hacc; dsimp only [R]
      have hliv : bytesProto3FieldLen sd.localIdentityPublic.length = 1 + varintLen (BitVec.ofNat 64 sd.localIdentityPublic.length) + sd.localIdentityPublic.length := by simp [bytesProto3FieldLen, hlinz]
      refine name_frame (A := ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
      prog_enter; prog_steps_block
      rw [hw_bytes_field_len_v5 (bytesProto3FieldLen_pos_lt (by omega)), bv_ofNat_add (by omega)]
      cases hri0 : (BitVec.ofNat 64 sd.remoteIdentityPublic.length == 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        have hriz := (ofNat64_eq_zero_iff (by omega)).mp hri0; rw [hriz]
        exact Entails.trans (by rw [← hriz]; exact hFP0) (h4 0 _ (by simp [bytesProto3FieldLen, hriz]) (by omega))
      | false =>
        rw [ite_false_branch rfl]
        exact Entails.trans hFP0 (h3 _ (fun hz => Bool.eq_false_iff.mp hri0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)) (by omega))
    refine name_frame (A := ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    prog_enter; prog_steps_block
    cases hsv0 : (sd.sessionVersion == 0#32) with
    | true =>
      rw [ite_true_branch rfl]
      have hsvz : sd.sessionVersion = 0#32 := by simpa [beq_iff_eq] using hsv0
      have hsvv : u32Proto3FieldLen sd.sessionVersion = 0 := by simp [u32Proto3FieldLen, hsvz]
      prog_enter; prog_steps_block
      cases hline : (BitVec.ofNat 64 sd.localIdentityPublic.length != 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        exact Entails.trans (Entails.trans (by sep_perm) hFP0) (h2_li 0 ((ofNat64_ne_zero_iff (by omega)).mp hline) hsvv.symm)
      | false =>
        rw [ite_false_branch rfl]
        exact Entails.trans (Entails.trans (by sep_perm) hFP0) (h12_ri 0 hsvv.symm (Classical.byContradiction fun h => Bool.eq_false_iff.mp hline ((ofNat64_ne_zero_iff (by omega)).mpr h)))
    | false =>
      rw [ite_false_branch rfl]
      have hsvnz : sd.sessionVersion ≠ 0#32 := fun h => by simp [h] at hsv0
      have hsvv : u32Proto3FieldLen sd.sessionVersion = 1 + varintLen (sd.sessionVersion.zeroExtend 64) := by simp [u32Proto3FieldLen, hsvnz]
      prog_enter; prog_steps_block; rw [hw_varint_plus_one_v5]
      cases hli0 : (BitVec.ofNat 64 sd.localIdentityPublic.length == 0#64) with
      | true =>
        rw [ite_true_branch rfl]
        exact Entails.trans (Entails.trans (by sep_perm) hFP0) (h12_ri _ hsvv.symm ((ofNat64_eq_zero_iff (by omega)).mp hli0))
      | false =>
        rw [ite_false_branch rfl]
        exact Entails.trans (Entails.trans (by sep_perm) hFP0) (h2_li _ (fun hz => Bool.eq_false_iff.mp hli0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)) hsvv.symm)
  · simp at hLen

theorem session_structure_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenSessionStructureAtom.id) ctx (sessionStructureEncodedLenSpec block ptr dq sd) :=
  session_structure_encoded_len_atom_ok block ptr dq sd hpl (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel))
    (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel)) (Entails.trans hctx (by unfold ProtocolSessionCoreCtx; sep_cancel))
theorem session_structure_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenSessionStructureAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCoreCtx pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (sessionStructureEncodedLenSpec block ptr dq sd) :=
  hsym ▸ session_structure_encoded_len_ctx_ok block ptr dq sd hpl hctx

end LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
