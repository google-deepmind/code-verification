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
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import ProofLib.VDec.High.Fuse
import GeneratedLean.VDec.ChainEncodedLenDecomp
import GeneratedLean.VDec.SessionStructEncodedLenDecomp

/-! # `prost::Message::encoded_len` Composite Contracts (`Protocol.CodecsEncodedLen`) -/
set_option autoImplicit false
set_option maxHeartbeats 400000
public section
namespace LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk addPState subPState
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded sepExists_intro sepConj_mono sepConj_mono_left
  pure_sepConj_intro_left)
open VDec.IR (IRFn IRReaches IRCallSpec CalleeEnv wpOps_call1 sepPure_intro sepPure_elim)
open VDec.Lift (calleeEnvOfList calleeAbiEnv_1 calleeEntryOk_abi_atom abiCallSpec abiCallPost
  irFnOk_abi1 irReaches_noAllocas liftFnAtom_abi_sound_withMaxCalleeStack)
open VDec.High (fuse_add_EQ fuse_add_CS fuse_add_CC fuse_sub_NE fuse_sub_LS)
open GeneratedLean.VDec.ChainEncodedLenDecomp (chainEncodedLenMachCFG chainEncodedLenHints
  chainEncodedLenIR chainEncodedLen_decompiled chainEncodedLen_all64)
open GeneratedLean.VDec.SessionStructEncodedLenDecomp (sessionStructEncodedLenMachCFG
  sessionStructEncodedLenHints sessionStructEncodedLenIR sessionStructEncodedLen_decompiled
  sessionStructEncodedLen_all64)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolSessionCtx)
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

/-! ## 2. Shared VDec `LowIR` Helpers & `Chain::encoded_len` (`encLenChainAtom`) -/

private theorem cs_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) : ConditionHolds .CS (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_add_CS]; simp only [BitVec.toNat_ofNat]; exact decide_eq_false (by omega)
private theorem cc_add_ofNat {a b : Nat} (h : a + b < 2 ^ 64) : ConditionHolds .CC (addPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = true := by
  rw [fuse_add_CC]; simp only [BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
private theorem cs_zero_add (x : BitVec 64) : ConditionHolds .CS (addPState 0#64 x) = false := by
  rw [fuse_add_CS]; exact decide_eq_false (by have := x.isLt; simp; omega)
private theorem cc_zero_add (x : BitVec 64) : ConditionHolds .CC (addPState 0#64 x) = true := by
  rw [fuse_add_CC]; exact decide_eq_true (by have := x.isLt; simp; omega)
private theorem eq_cap_add1 {cap : Nat} (h : cap < 2 ^ 63) : ConditionHolds .EQ (addPState (BitVec.ofNat 64 cap) 1#64) = false := by
  rw [fuse_add_EQ]; exact Bool.eq_false_iff.mpr (cap_add_one_beq_zero_ne_true h)
private theorem eq_niche_add1 : ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true := by decide
private theorem ls_sub_ofNat {a b : Nat} (hlt : b < a) (ha : a < 2 ^ 64) :
    ConditionHolds .LS (subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = false := by
  rw [fuse_sub_LS]; simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact decide_eq_false (by omega)
private theorem ne_sub_ofNat {n : Nat} (hn : n < 2 ^ 64) :
    ConditionHolds .NE (subPState (BitVec.ofNat 64 (n + 1)) 1#64) = decide (n ≠ 0) := by
  rw [fuse_sub_NE]; by_cases h : n = 0
  · subst h; decide
  · simp only [decide_eq_true h, bne_iff_ne, ne_eq]; intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega : n + 1 < 2 ^ 64)] at ht; omega
private theorem signExtend_truncate_32 (w : BitVec 32) : (w.signExtend 64).truncate 32 = w := by
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega
private theorem sub_ofNat_succ (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl]; omega
private theorem mod64_6 : 6 % 64 = 6 := rfl

private theorem ir_pull_ex {fn : IRFn} {callees : CalleeEnv} {ab : Nat → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : Nat} {args : List VDec.IR.Val} {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, IRReaches fn callees ab post bid args (Φ x ∗ R)) : IRReaches fn callees ab post bid args ((∃ₛ x, Φ x) ∗ R) :=
  IRReaches.conseq (Entails.of_eq (Carbon.sepExists_sepConj_left Φ R)) (IRReaches.exists_left hk)
private theorem ir_pull_pure {fn : IRFn} {callees : CalleeEnv} {ab : Nat → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : Nat} {args : List VDec.IR.Val} {φ : Prop} {P R : SepProp}
    (hk : φ → IRReaches fn callees ab post bid args (P ∗ R)) : IRReaches fn callees ab post bid args ((⌜φ⌝ ∗ P) ∗ R) :=
  IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (IRReaches.pure_left hk)
private theorem ir_name_frame {fn : IRFn} {callees : CalleeEnv} {ab : Nat → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : Nat} {args : List VDec.IR.Val} {A R P : SepProp} (h1 : P ⊢ A ∗ R) (h2 : A ∗ R ⊢ P)
    (hk : ∀ F : SepProp, (A ∗ F ⊢ P) → IRReaches fn callees ab post bid args (A ∗ F)) :
    IRReaches fn callees ab post bid args P := IRReaches.conseq h1 (hk R h2)
private theorem ir_open_vec {fn : IRFn} {callees : CalleeEnv} {ab : Nat → BitVec 64} {post : List VDec.IR.Val → SepProp}
    {bid : Nat} {args : List VDec.IR.Val} {R : SepProp} (block : BitVec 64 → Nat → SepProp) (vptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hk : ∀ (vCap : Nat) (vBuf : BitVec 64), bs.length ≤ vCap → vCap < 2 ^ 63 →
      ((ptsToU64 vptr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (vptr + 8#64) dq vBuf ∗ ptsToU64 (vptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block vBuf dq vCap bs) ⊢ RustVecU8Own block vptr dq bs) →
      IRReaches fn callees ab post bid args ((ptsToU64 vptr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (vptr + 8#64) dq vBuf ∗ ptsToU64 (vptr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗ VecBufRest block vBuf dq vCap bs) ∗ R)) :
    IRReaches fn callees ab post bid args (RustVecU8Own block vptr dq bs ∗ R) := by
  rw [rustVecU8Own_eq_rest block vptr]
  refine ir_pull_ex fun vCap => ir_pull_ex fun vBuf => ir_pull_pure fun hp => ?_
  refine IRReaches.conseq (by sep_perm) (hk vCap vBuf hp.2.1 hp.2.2.1 ?_)
  rw [rustVecU8Own_eq_rest block vptr]
  refine Entails.trans ?_ (sepExists_intro _ vCap); refine Entails.trans ?_ (sepExists_intro _ vBuf)
  exact pure_sepConj_intro_left hp Entails.rfl

-- Step a 3-block bytes field (`loadLen -> eqZero64 ? join : varint -> join(addFlags CS) -> next`) with 1-cell framing.
set_option hygiene false in
local macro "ir_bytes_field" addr:term:max len:term:max next:ident : tactic => `(tactic| {
  intro acc hacc
  refine ir_name_frame (A := ptsToU64 $addr dq (BitVec.ofNat 64 $len)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  ir_enter; ir_steps; constructor <;> intro hbr
  · have hz := (ofNat64_eq_zero_iff (by omega)).mp hbr
    have h0 : bytesProto3FieldLen $len = 0 := by simp [bytesProto3FieldLen, hz]
    ir_enter; rw [hz, cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [BitVec.zero_add]; exact IRReaches.conseq (by rw [← hz]; exact hFP0) ($next acc (by omega))
  · have hnz : $len ≠ 0 := fun hz => Bool.eq_false_iff.mp hbr ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    have hv : bytesProto3FieldLen $len = 1 + varintLen (BitVec.ofNat 64 $len) + $len := by simp [bytesProto3FieldLen, hnz]
    ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]
    ir_enter; rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [bv_ofNat_add (by omega)]; exact IRReaches.conseq hFP0 ($next _ (by omega)) })

-- Step a 3-block `u32` field (`load32 -> eqZero32 ? zeroBlk(addFlags CS) : nzBlk(varint + addFlags CC) -> next`) with 1-cell framing.
set_option hygiene false in
local macro "ir_u32_field" addr:term:max val:term:max next:ident : tactic => `(tactic| {
  intro acc hacc
  refine ir_name_frame (A := ptsToU32 $addr dq $val) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  ir_enter; ir_steps; constructor <;> intro hbr
  · have hz : $val = 0#32 := by simpa [beq_iff_eq] using hbr
    have h0 : u32Proto3FieldLen $val = 0 := by simp [u32Proto3FieldLen, hz]
    ir_enter; rw [cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [BitVec.zero_add]; exact IRReaches.conseq hFP0 ($next acc (by omega))
  · have hnz : $val ≠ 0#32 := fun hz => by simp [hz] at hbr
    have hv : u32Proto3FieldLen $val = 1 + varintLen (BitVec.zeroExtend 64 $val) := by simp [u32Proto3FieldLen, hnz]
    ir_enter; rw [mod64_6, hw_varint_plus_one, cc_add_ofNat (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [bv_ofNat_add (by omega)]; exact IRReaches.conseq hFP0 ($next _ (by omega)) })

-- Step an `Option<(u32, Vec<u8>)>` nested message field (`Chain.chainKey`, `SessionStructure.pendingKyberPreKey`).
set_option hygiene false in
local macro "ir_opt_u32_bytes" fnId:ident calleesTerm:term:max joinBid:num basePtr:term:max ownTerm:term:max opt:term:max idxProj:ident bsProj:ident innerFn:ident optFn:ident next:ident : tactic => `(tactic| {
  intro acc hacc
  refine ir_name_frame (A := $ownTerm) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  cases hopt : $opt with
  | none =>
    have h0 : $optFn $opt = 0 := by simp [hopt, $optFn:ident]
    dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
    refine ir_pull_ex fun tail => ir_pull_pure fun hp => ?_
    ir_enter; ir_steps; rw [eq_niche_add1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    ir_enter; rw [cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [BitVec.zero_add]; refine IRReaches.conseq ?_ ($next acc (by omega))
    have hre : (ptsToU64 $basePtr dq vecNoneNicheWord ∗ ptsTo ($basePtr + 8#64) dq tail) ⊢ $ownTerm := by
      rw [hopt]; dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
    exact Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _).symm) (Entails.trans (sepConj_mono_left F hre) hFP0)
  | some x =>
    have hoptEq : $optFn $opt = nestedMsgFieldLen ($innerFn x) := by simp [hopt, $optFn:ident]
    have hinnerBnd : 1 + varintLen (BitVec.ofNat 64 ($innerFn x)) + $innerFn x < 2 ^ 64 := by simp only [hoptEq, nestedMsgFieldLen] at hacc; omega
    have hdefInner : $innerFn x = u32Proto3FieldLen ($idxProj x) + bytesProto3FieldLen (List.length ($bsProj x)) := rfl
    dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
    refine ir_pull_ex fun pad => ir_pull_pure fun hp => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (ir_open_vec _ _ _ _ fun vCap vBuf hLen hCap63 hRep => ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep ⊢
    have hre : ((ptsToU64 $basePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 ($basePtr + 8#64) dq vBuf ∗ ptsToU64 ($basePtr + 16#64) dq (BitVec.ofNat 64 (List.length ($bsProj x))) ∗ VecBufRest block vBuf dq vCap ($bsProj x)) ∗ ptsToU32 ($basePtr + 24#64) dq ($idxProj x) ∗ ptsTo ($basePtr + 28#64) dq pad) ⊢ $ownTerm := by
      rw [hopt]; dsimp only [OptProtoChainKeyOwn, OptPendingKyberOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left hp ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep ⊢; exact sepConj_mono hRep Entails.rfl
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
    have hpack : ∀ S, (S ⊢ ((ptsToU64 $basePtr dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 ($basePtr + 8#64) dq vBuf ∗ ptsToU64 ($basePtr + 16#64) dq (BitVec.ofNat 64 (List.length ($bsProj x))) ∗ VecBufRest block vBuf dq vCap ($bsProj x)) ∗ ptsToU32 ($basePtr + 24#64) dq ($idxProj x) ∗ ptsTo ($basePtr + 28#64) dq pad) ∗ F) → S ⊢ P0 := by
      intro S hS; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hS; exact Entails.trans hS (Entails.trans (sepConj_mono_left F hre) hFP0)
    have hjoin : ∀ (uLen bLen : Nat) (Rcur : SepProp), uLen = u32Proto3FieldLen ($idxProj x) → bLen = bytesProto3FieldLen (List.length ($bsProj x)) → (Rcur ⊢ P0) →
        IRReaches $fnId $calleesTerm ab post $joinBid [.i64 (BitVec.ofNat 64 bLen), .i64 (BitVec.ofNat 64 uLen), .i64 (BitVec.ofNat 64 acc), .i64 ptr] Rcur := by
      intro uLen bLen Rcur hu hb hR; ir_enter
      rw [bv_ofNat_add (by omega), show bLen + uLen = $innerFn x by omega, mod64_6, hw_bytes_field_len hinnerBnd, cc_add_ofNat (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]
      refine ⟨fun _ => ?_, Bool.noConfusion⟩; rw [bv_ofNat_add (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]
      exact IRReaches.conseq hR ($next _ (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega))
    ir_enter; ir_steps; rw [eq_cap_add1 hCap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    ir_enter; ir_steps; constructor <;> intro hi0
    · have hiz : $idxProj x = 0#32 := by simpa [beq_iff_eq] using hi0
      have hu0 : u32Proto3FieldLen ($idxProj x) = 0 := by simp [u32Proto3FieldLen, hiz]
      ir_enter; ir_steps; constructor <;> intro hbne
      · have hbnz : List.length ($bsProj x) ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hbne
        have hbv : bytesProto3FieldLen (List.length ($bsProj x)) = 1 + varintLen (BitVec.ofNat 64 (List.length ($bsProj x))) + List.length ($bsProj x) := by simp [bytesProto3FieldLen, hbnz]
        ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]; exact hjoin 0 _ _ hu0.symm hbv.symm (hpack _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
      · have hbz : List.length ($bsProj x) = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hbne ((ofNat64_ne_zero_iff (by omega)).mpr h)
        ir_enter; rw [hbz]; exact hjoin 0 0 _ hu0.symm (by simp [bytesProto3FieldLen, hbz]) (hpack _ (by rw [hbz]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
    · have hinz : $idxProj x ≠ 0#32 := fun h => by simp [h] at hi0
      have huv : u32Proto3FieldLen ($idxProj x) = 1 + varintLen (BitVec.zeroExtend 64 ($idxProj x)) := by simp [u32Proto3FieldLen, hinz]
      ir_enter; ir_steps; rw [mod64_6, hw_varint_plus_one]; constructor <;> intro hb0
      · have hbz := (ofNat64_eq_zero_iff (by omega)).mp hb0; rw [hbz]; exact hjoin _ 0 _ huv.symm (by simp [bytesProto3FieldLen, hbz]) (hpack _ (by rw [hbz]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
      · have hbnz : List.length ($bsProj x) ≠ 0 := fun hz => Bool.eq_false_iff.mp hb0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
        have hbv : bytesProto3FieldLen (List.length ($bsProj x)) = 1 + varintLen (BitVec.ofNat 64 (List.length ($bsProj x))) + List.length ($bsProj x) := by simp [bytesProto3FieldLen, hbnz]
        ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]; exact hjoin _ _ _ huv.symm hbv.symm (hpack _ (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)) })

-- Step a repeated-message `Vec` loop field (`Chain.messageKeys`, `SessionStructure.receiverChains`).
set_option hygiene false in
local macro "ir_vec_loop_field" xs:term:max capVar:ident bufVar:ident sliceOwn:ident listLenFn:ident sumEqThm:ident loopCall:term:max next:ident : tactic => `(tactic| {
  intro acc hacc; dsimp only [R, P0]; ir_enter; ir_steps; constructor <;> intro hlen0
  · have hz := (ofNat64_eq_zero_iff (by omega)).mp hlen0
    have hnil : $xs = [] := List.eq_nil_of_length_eq_zero hz
    have hl0 : $listLenFn $xs = 0 := by simp [hnil, $listLenFn:ident]
    ir_enter; rw [hz, cc_zero_add]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
    ir_enter; rw [BitVec.zero_add, cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    exact IRReaches.conseq (by dsimp only [P0]; rw [hz]; simp only [show BitVec.ofNat 64 (104 * 0) = 0#64 from rfl, BitVec.add_zero]; sep_perm) ($next acc (by omega))
  · have hnz : List.length $xs ≠ 0 := fun hz => Bool.eq_false_iff.mp hlen0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    have hcapNz : $capVar ≠ 0 := by omega
    cases hxs : $xs with
    | nil => simp [hxs] at hnz
    | cons hd tl =>
      have hsumEq := $sumEqThm (hd :: tl)
      simp only [hcapNz, ↓reduceIte]; ir_enter; ir_steps
      refine IRReaches.conseq (P' := $sliceOwn block $bufVar dq (hd :: tl) ∗ _) (by sep_frame; exact Entails.rfl)
        ($loopCall (BitVec.ofNat 64 (hd :: tl).length) (BitVec.ofNat 64 acc) tl hd $bufVar 0 _
          (by rw [← hxs] at hsumEq ⊢; omega) (by rw [← hxs]; omega) ?_)
      ir_enter; rw [Nat.zero_add, cs_add_ofNat (by rw [← hxs] at hsumEq ⊢; omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [bv_ofNat_add (by rw [← hxs] at hsumEq ⊢; omega), hsumEq]
      ir_enter; rw [cs_add_ofNat (by rw [← hxs]; omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [bv_ofNat_add (by rw [← hxs]; omega)]
      exact IRReaches.conseq (by dsimp only [P0]; simp only [hcapNz, ↓reduceIte, hxs]; sep_perm) ($next _ (by rw [← hxs]; omega)) })

-- Step one loop iteration (`call encoded_len -> varint -> add -> add`) shared by `chain_mk_loop_ir` and `ss_chain_loop_ir`.
set_option hygiene false in
local macro "ir_loop_step" elemSpec:ident elemLen:ident bodySum:ident sliceOwn:ident elem:ident rem:term:max : tactic => `(tactic| (
  have hBnd : $elemLen $elem + varintLen (BitVec.ofNat 64 ($elemLen $elem)) < 2 ^ 64 := by simp only [$bodySum:ident] at hsum; omega
  ir_enter; refine wpOps_call1 (spec := abiCallSpec 1 1 ($elemSpec block curPtr dq $elem)) (R := $rem ∗ F) ⟨curPtr, $elem, rfl⟩
    (by ir_abi_simp; dsimp only [$elemSpec:ident, $sliceOwn:ident]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ (sepPure_intro ⟨rfl, by omega⟩ Entails.rfl))) (fun rv => ?_)
  ir_abi_simp; dsimp only [$elemSpec:ident]; ir_pure_left hrv; subst hrv; ir_steps
  rw [mod64_6, hw_varint_raw, bv_ofNat_add hBnd, cs_add_ofNat hBnd]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
  ir_enter; rw [cs_add_ofNat (by simp only [$bodySum:ident] at hsum; omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
  rw [bv_ofNat_add (by simp only [$bodySum:ident] at hsum; omega)] ))

@[expose] def chainEncodedLenSpec (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) : AbiSpec where
  stackNeed := 80
  pre := fun rb => ⌜rb.x0 = ptr ∧ protoChainEncodedLen ch < 2 ^ 64⌝ ∗ ProtoChainOwn block ptr dq ch
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (protoChainEncodedLen ch)⌝ ∗ ProtoChainOwn block ptr dq ch
theorem chainEncodedLenSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) :
    (chainEncodedLenSpec block ptr dq ch).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem chainEncodedLenSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) :
    (chainEncodedLenSpec block ptr dq ch).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def chainCallees (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : CalleeEnv :=
  calleeEnvOfList pl chainEncodedLenMachCFG.symSigs [fun s => ∃ p mk, s = abiCallSpec 1 1 (messageKeyEncodedLenSpec block p dq mk)]

private theorem chain_mk_loop_ir (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (ab : Nat → BitVec 64) (post : List VDec.IR.Val → SepProp) (totalLen preAcc : BitVec 64)
    (mks : List ProtoMessageKeyData) (mk : ProtoMessageKeyData) (curPtr : BitVec 64) (acc : Nat) (F : SepProp)
    (hsum : acc + protoMessageKeyBodySum (mk :: mks) < 2 ^ 64) (hlen : (mk :: mks).length < 2 ^ 63)
    (hcont : IRReaches chainEncodedLenIR (chainCallees pl block dq) ab post 17
      [.i64 (BitVec.ofNat 64 (acc + protoMessageKeyBodySum (mk :: mks))), .i64 totalLen, .i64 preAcc]
      (ProtoMessageKeySliceOwn block curPtr dq (mk :: mks) ∗ F)) :
    IRReaches chainEncodedLenIR (chainCallees pl block dq) ab post 14
      [.i64 curPtr, .i64 (BitVec.ofNat 64 acc), .i64 (BitVec.ofNat 64 (mk :: mks).length), .i64 totalLen, .i64 preAcc]
      (ProtoMessageKeySliceOwn block curPtr dq (mk :: mks) ∗ F) := by
  induction mks generalizing mk curPtr acc F with
  | nil =>
    ir_loop_step messageKeyEncodedLenSpec protoMessageKeyEncodedLen protoMessageKeyBodySum ProtoMessageKeySliceOwn mk emp
    ir_enter; simp only [List.length_singleton]; rw [show ConditionHolds .NE (subPState (BitVec.ofNat 64 1) 1#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    exact IRReaches.conseq (P' := ProtoMessageKeySliceOwn block curPtr dq [mk] ∗ F) (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) (by simpa [protoMessageKeyBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)
  | cons mk2 rest ih =>
    ir_loop_step messageKeyEncodedLenSpec protoMessageKeyEncodedLen protoMessageKeyBodySum ProtoMessageKeySliceOwn mk (ProtoMessageKeySliceOwn block (curPtr + 104#64) dq (mk2 :: rest))
    ir_enter; rw [List.length_cons, ne_sub_ofNat (by simp only [List.length_cons] at hlen ⊢; omega), decide_eq_true (List.length_pos_of_ne_nil (List.cons_ne_nil mk2 rest)).ne', sub_ofNat_succ]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    refine IRReaches.conseq (by sep_perm) (ih mk2 (curPtr + 104#64) (protoMessageKeyEncodedLen mk + varintLen (BitVec.ofNat 64 (protoMessageKeyEncodedLen mk)) + acc)
      (ProtoMessageKeyOwn block curPtr dq mk ∗ F) (by simp only [protoMessageKeyBodySum] at hsum ⊢; omega) (by simp only [List.length_cons] at hlen ⊢; omega) ?_)
    exact IRReaches.conseq (P' := ProtoMessageKeySliceOwn block curPtr dq (mk :: mk2 :: rest) ∗ F) (by dsimp only [ProtoMessageKeySliceOwn]; sep_perm) (by simpa only [protoMessageKeyBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)

theorem chain_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl) (hmkCode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx (chainEncodedLenSpec block ptr dq ch) := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack encLenChainAtom chainEncodedLenMachCFG chainEncodedLenHints chainEncodedLenIR
    (chainCallees pl block dq) (chainEncodedLenSpec block ptr dq ch) 1 1 16 hcode chainEncodedLen_decompiled chainEncodedLen_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_1 (calleeEntryOk_abi_atom rfl (fun _ _ _ _ => hpl.no_veneers _ _) fun _ ⟨p, mk, h⟩ =>
      ⟨messageKeyEncodedLenSpec block p dq mk, h, {}, Nat.le_refl _, message_key_encoded_len_atom_ok block p dq mk hmkCode⟩))
    (irFnOk_abi1 fun ab a0 => irReaches_noAllocas rfl ?_)
  refine IRReaches.conseq (P' := ⌜a0 = ptr ∧ protoChainEncodedLen ch < 2 ^ 64⌝ ∗ ProtoChainOwn block ptr dq ch) (by dsimp only [chainEncodedLenSpec]; exact Entails.rfl) ?_
  refine IRReaches.pure_left fun ⟨ha0, htot⟩ => ?_; subst a0
  refine IRReaches.conseq (P' := _) (by dsimp only [ProtoChainOwn]; exact Entails.rfl) (IRReaches.pure_left fun hptrBnd => ?_)
  have hdef := htot; dsimp only [protoChainEncodedLen] at hdef
  refine ir_open_vec block ptr dq ch.senderRatchetKey fun c0 b0 _ hc0 hRep0 => ?_
  refine IRReaches.conseq (P' := RustVecU8Own block (ptr + 24#64) dq ch.senderRatchetKeyPrivate ∗ _) (by sep_frame; exact Entails.rfl) (ir_open_vec block (ptr + 24#64) dq ch.senderRatchetKeyPrivate fun c1 b1 _ hc1 hRep1 => ?_)
  refine IRReaches.conseq (P' := VecProtoMessageKeyOwn block (ptr + 48#64) dq ch.messageKeys ∗ _) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [VecProtoMessageKeyOwn]; refine ir_pull_ex fun mCap => ir_pull_ex fun mBuf => ir_pull_pure fun hm => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep0 hRep1 ⊢
  let P0 : SepProp := (ptsToU64 ptr dq (BitVec.ofNat 64 c0) ∗ ptsToU64 (ptr + 8#64) dq b0 ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length) ∗ VecBufRest block b0 dq c0 ch.senderRatchetKey) ∗
      (ptsToU64 (ptr + 24#64) dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (ptr + 32#64) dq b1 ∗ ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 ch.senderRatchetKeyPrivate.length) ∗ VecBufRest block b1 dq c1 ch.senderRatchetKeyPrivate) ∗
      (ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 mCap) ∗ ptsToU64 (ptr + 56#64) dq mBuf ∗ ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 ch.messageKeys.length) ∗ (if mCap = 0 then emp else ProtoMessageKeySliceOwn block mBuf dq ch.messageKeys ∗ if dq = .full then ptsToUninit (mBuf + BitVec.ofNat 64 (104 * ch.messageKeys.length)) (104 * (mCap - ch.messageKeys.length)) ∗ block mBuf (104 * mCap) else emp)) ∗
      OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey
  refine IRReaches.conseq (P' := P0) (by dsimp only [P0]; sep_perm) ?_
  have hpackAll : P0 ⊢ ProtoChainOwn block ptr dq ch := by
    dsimp only [P0]; refine pure_sepConj_intro_left hptrBnd (sepConj_mono hRep0 (sepConj_mono hRep1 (sepConj_mono ?_ Entails.rfl)))
    dsimp only [VecProtoMessageKeyOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ mCap); refine Entails.trans ?_ (sepExists_intro _ mBuf); exact pure_sepConj_intro_left hm Entails.rfl
  let post := fun rv => abiCallPost (chainEncodedLenSpec block ptr dq ch) [.i64 ptr] 1 rv
  let R bid args := IRReaches chainEncodedLenIR (chainCallees pl block dq) ab post bid args P0
  have hret : ∀ acc, acc = protoChainEncodedLen ch → R 19 [.i64 (BitVec.ofNat 64 acc)] := by
    intro acc hacc; ir_enter; dsimp only [post]; ir_abi_simp; dsimp only [chainEncodedLenSpec]; exact sepPure_intro (by simp [hacc]) hpackAll
  have h12 : ∀ acc, acc + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch → R 12 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_vec_loop_field ch.messageKeys mCap mBuf ProtoMessageKeySliceOwn protoMessageKeyListEncodedLen protoMessageKeyBodySum_add_length (chain_mk_loop_ir pl block dq ab post) hret
  have h5 : ∀ acc, acc + optChainKeyFieldLen ch.chainKey + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch → R 5 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_opt_u32_bytes chainEncodedLenIR (chainCallees pl block dq) 9 (ptr + 72#64) (OptProtoChainKeyOwn block (ptr + 72#64) dq ch.chainKey) (ch.chainKey) ProtoChainKeyData.index ProtoChainKeyData.key protoChainKeyEncodedLen optChainKeyFieldLen h12
  have h2 : ∀ acc, acc + bytesProto3FieldLen ch.senderRatchetKeyPrivate.length + optChainKeyFieldLen ch.chainKey + protoMessageKeyListEncodedLen ch.messageKeys = protoChainEncodedLen ch → R 2 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_bytes_field (ptr + 40#64) ch.senderRatchetKeyPrivate.length h5
  refine ir_name_frame (A := ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 ch.senderRatchetKey.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  ir_enter; ir_steps; constructor <;> intro h0
  · have hz := (ofNat64_eq_zero_iff (by omega)).mp h0
    have hs0 : bytesProto3FieldLen ch.senderRatchetKey.length = 0 := by simp [bytesProto3FieldLen, hz]
    rw [hz]; exact IRReaches.conseq (by rw [← hz]; exact hFP0) (h2 0 (by simp [protoChainEncodedLen, hs0]))
  · have hnz : ch.senderRatchetKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp h0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
    have hv : bytesProto3FieldLen ch.senderRatchetKey.length = 1 + varintLen (BitVec.ofNat 64 ch.senderRatchetKey.length) + ch.senderRatchetKey.length := by simp [bytesProto3FieldLen, hnz]
    ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]
    exact IRReaches.conseq hFP0 (h2 _ (by simp [protoChainEncodedLen, hv]))

theorem chain_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx (chainEncodedLenSpec block ptr dq ch) :=
  chain_encoded_len_atom_ok block ptr dq ch hpl (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)) (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel))
theorem chain_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenChainAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (ch : ProtoChainData) (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (chainEncodedLenSpec block ptr dq ch) := hsym ▸ chain_encoded_len_ctx_ok block ptr dq ch hpl hctx

/-! ## 3. `SessionStructure::encoded_len` (`encLenSessionStructureAtom`) -/

@[expose] def sessionStructureEncodedLenSpec (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : AbiSpec where
  stackNeed := 144
  pre := fun rb => ⌜rb.x0 = ptr ∧ sessionStructureEncodedLen sd < 2 ^ 64⌝ ∗ SessionStructureOwn block ptr dq sd
  post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 (sessionStructureEncodedLen sd)⌝ ∗ SessionStructureOwn block ptr dq sd
theorem sessionStructureEncodedLenSpec_frameX16 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : (sessionStructureEncodedLenSpec block ptr dq sd).FrameX16 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem sessionStructureEncodedLenSpec_frameX30 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : (sessionStructureEncodedLenSpec block ptr dq sd).FrameX30 := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

private def ssCallees (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac) : CalleeEnv :=
  calleeEnvOfList pl sessionStructEncodedLenMachCFG.symSigs [fun s => ∃ p ch, s = abiCallSpec 1 1 (chainEncodedLenSpec block p dq ch)]

private theorem ss_chain_loop_ir (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (ab : Nat → BitVec 64) (post : List VDec.IR.Val → SepProp) (ptr totalLen preAcc : BitVec 64)
    (chs : List ProtoChainData) (ch : ProtoChainData) (curPtr : BitVec 64) (acc : Nat) (F : SepProp)
    (hsum : acc + protoChainBodySum (ch :: chs) < 2 ^ 64) (hlen : (ch :: chs).length < 2 ^ 63)
    (hcont : IRReaches sessionStructEncodedLenIR (ssCallees pl block dq) ab post 25
      [.i64 (BitVec.ofNat 64 (acc + protoChainBodySum (ch :: chs))), .i64 totalLen, .i64 preAcc, .i64 ptr]
      (ProtoChainSliceOwn block curPtr dq (ch :: chs) ∗ F)) :
    IRReaches sessionStructEncodedLenIR (ssCallees pl block dq) ab post 22
      [.i64 curPtr, .i64 (BitVec.ofNat 64 acc), .i64 (BitVec.ofNat 64 (ch :: chs).length), .i64 totalLen, .i64 preAcc, .i64 ptr]
      (ProtoChainSliceOwn block curPtr dq (ch :: chs) ∗ F) := by
  induction chs generalizing ch curPtr acc F with
  | nil =>
    ir_loop_step chainEncodedLenSpec protoChainEncodedLen protoChainBodySum ProtoChainSliceOwn ch emp
    ir_enter; simp only [List.length_singleton]; rw [show ConditionHolds .NE (subPState (BitVec.ofNat 64 1) 1#64) = false by decide]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    exact IRReaches.conseq (P' := ProtoChainSliceOwn block curPtr dq [ch] ∗ F) (by dsimp only [ProtoChainSliceOwn]; sep_perm) (by simpa [protoChainBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)
  | cons ch2 rest ih =>
    ir_loop_step chainEncodedLenSpec protoChainEncodedLen protoChainBodySum ProtoChainSliceOwn ch (ProtoChainSliceOwn block (curPtr + 104#64) dq (ch2 :: rest))
    ir_enter; rw [List.length_cons, ne_sub_ofNat (by simp only [List.length_cons] at hlen ⊢; omega), decide_eq_true (List.length_pos_of_ne_nil (List.cons_ne_nil ch2 rest)).ne', sub_ofNat_succ]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    refine IRReaches.conseq (by sep_perm) (ih ch2 (curPtr + 104#64) (protoChainEncodedLen ch + varintLen (BitVec.ofNat 64 (protoChainEncodedLen ch)) + acc)
      (ProtoChainOwn block curPtr dq ch ∗ F) (by simp only [protoChainBodySum] at hsum ⊢; omega) (by simp only [List.length_cons] at hlen ⊢; omega) ?_)
    exact IRReaches.conseq (P' := ProtoChainSliceOwn block curPtr dq (ch :: ch2 :: rest) ∗ F) (by dsimp only [ProtoChainSliceOwn]; sep_perm) (by simpa only [protoChainBodySum, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hcont)

theorem session_structure_encoded_len_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded encLenSessionStructureAtom pl) (hchCode : ctx ⊢ CodeAtomLoaded encLenChainAtom pl)
    (hmkCode : ctx ⊢ CodeAtomLoaded encLenMessageKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr encLenSessionStructureAtom.id) ctx (sessionStructureEncodedLenSpec block ptr dq sd) := by
  refine liftFnAtom_abi_sound_withMaxCalleeStack encLenSessionStructureAtom sessionStructEncodedLenMachCFG sessionStructEncodedLenHints sessionStructEncodedLenIR
    (ssCallees pl block dq) (sessionStructureEncodedLenSpec block ptr dq sd) 1 1 80 hcode sessionStructEncodedLen_decompiled sessionStructEncodedLen_all64 rfl rfl rfl rfl {}
    (calleeAbiEnv_1 (calleeEntryOk_abi_atom rfl (fun _ _ _ _ => hpl.no_veneers _ _) fun _ ⟨p, ch, h⟩ =>
      ⟨chainEncodedLenSpec block p dq ch, h, {}, Nat.le_refl _, chain_encoded_len_atom_ok block p dq ch hpl hchCode hmkCode⟩))
    (irFnOk_abi1 fun ab a0 => irReaches_noAllocas rfl ?_)
  refine IRReaches.conseq (P' := ⌜a0 = ptr ∧ sessionStructureEncodedLen sd < 2 ^ 64⌝ ∗ SessionStructureOwn block ptr dq sd) (by dsimp only [sessionStructureEncodedLenSpec]; exact Entails.rfl) ?_
  refine IRReaches.pure_left fun ⟨ha0, htot⟩ => ?_; subst a0
  refine IRReaches.conseq (P' := _) (by dsimp only [SessionStructureOwn]; exact Entails.rfl) (IRReaches.pure_left fun hptrBnd => ?_)
  have hdef := htot; dsimp only [sessionStructureEncodedLen] at hdef
  refine ir_open_vec block ptr dq sd.localIdentityPublic fun c0 b0 _ hc0 hRep0 => ?_
  refine IRReaches.conseq (P' := RustVecU8Own block (ptr + 0x18#64) dq sd.remoteIdentityPublic ∗ _) (by sep_frame; exact Entails.rfl) (ir_open_vec block (ptr + 0x18#64) dq sd.remoteIdentityPublic fun c1 b1 _ hc1 hRep1 => ?_)
  refine IRReaches.conseq (P' := RustVecU8Own block (ptr + 0x30#64) dq sd.rootKey ∗ _) (by sep_frame; exact Entails.rfl) (ir_open_vec block (ptr + 0x30#64) dq sd.rootKey fun c2 b2 _ hc2 hRep2 => ?_)
  refine IRReaches.conseq (P' := RustVecU8Own block (ptr + 0x60#64) dq sd.aliceBaseKey ∗ _) (by sep_frame; exact Entails.rfl) (ir_open_vec block (ptr + 0x60#64) dq sd.aliceBaseKey fun c3 b3 _ hc3 hRep3 => ?_)
  refine IRReaches.conseq (P' := RustVecU8Own block (ptr + 0x78#64) dq sd.pqRatchetState ∗ _) (by sep_frame; exact Entails.rfl) (ir_open_vec block (ptr + 0x78#64) dq sd.pqRatchetState fun c4 b4 _ hc4 hRep4 => ?_)
  refine IRReaches.conseq (P' := VecProtoChainOwn block (ptr + 0x48#64) dq sd.receiverChains ∗ _) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [VecProtoChainOwn]; refine ir_pull_ex fun rCap => ir_pull_ex fun rBuf => ir_pull_pure fun hr => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hRep0 hRep1 hRep2 hRep3 hRep4 ⊢
  let P0 : SepProp := (ptsToU64 ptr dq (BitVec.ofNat 64 c0) ∗ ptsToU64 (ptr + 8#64) dq b0 ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length) ∗ VecBufRest block b0 dq c0 sd.localIdentityPublic) ∗
      (ptsToU64 (ptr + 24#64) dq (BitVec.ofNat 64 c1) ∗ ptsToU64 (ptr + 32#64) dq b1 ∗ ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length) ∗ VecBufRest block b1 dq c1 sd.remoteIdentityPublic) ∗
      (ptsToU64 (ptr + 48#64) dq (BitVec.ofNat 64 c2) ∗ ptsToU64 (ptr + 56#64) dq b2 ∗ ptsToU64 (ptr + 64#64) dq (BitVec.ofNat 64 sd.rootKey.length) ∗ VecBufRest block b2 dq c2 sd.rootKey) ∗
      (ptsToU64 (ptr + 72#64) dq (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ptr + 80#64) dq rBuf ∗ ptsToU64 (ptr + 88#64) dq (BitVec.ofNat 64 sd.receiverChains.length) ∗ (if rCap = 0 then emp else ProtoChainSliceOwn block rBuf dq sd.receiverChains ∗ if dq = .full then ptsToUninit (rBuf + BitVec.ofNat 64 (104 * sd.receiverChains.length)) (104 * (rCap - sd.receiverChains.length)) ∗ block rBuf (104 * rCap) else emp)) ∗
      (ptsToU64 (ptr + 96#64) dq (BitVec.ofNat 64 c3) ∗ ptsToU64 (ptr + 104#64) dq b3 ∗ ptsToU64 (ptr + 112#64) dq (BitVec.ofNat 64 sd.aliceBaseKey.length) ∗ VecBufRest block b3 dq c3 sd.aliceBaseKey) ∗
      (ptsToU64 (ptr + 120#64) dq (BitVec.ofNat 64 c4) ∗ ptsToU64 (ptr + 128#64) dq b4 ∗ ptsToU64 (ptr + 136#64) dq (BitVec.ofNat 64 sd.pqRatchetState.length) ∗ VecBufRest block b4 dq c4 sd.pqRatchetState) ∗
      OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain ∗ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey ∗ OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey ∗
      ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU32 (ptr + 0x14c#64) dq sd.previousCounter ∗ ptsToU32 (ptr + 0x150#64) dq sd.remoteRegistrationId ∗ ptsToU32 (ptr + 0x154#64) dq sd.localRegistrationId
  refine IRReaches.conseq (P' := P0) (by dsimp only [P0]; sep_perm) ?_
  have hpackAll : P0 ⊢ SessionStructureOwn block ptr dq sd := by
    dsimp only [P0]; refine pure_sepConj_intro_left hptrBnd (sepConj_mono hRep0 (sepConj_mono hRep1 (sepConj_mono hRep2 (sepConj_mono ?_ (sepConj_mono hRep3 (sepConj_mono hRep4 Entails.rfl))))))
    dsimp only [VecProtoChainOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ rCap); refine Entails.trans ?_ (sepExists_intro _ rBuf); exact pure_sepConj_intro_left hr Entails.rfl
  let post := fun rv => abiCallPost (sessionStructureEncodedLenSpec block ptr dq sd) [.i64 ptr] 1 rv
  let R bid args := IRReaches sessionStructEncodedLenIR (ssCallees pl block dq) ab post bid args P0
  have hret : ∀ acc, acc = sessionStructureEncodedLen sd → R 62 [.i64 (BitVec.ofNat 64 acc)] := by
    intro acc hacc; ir_enter; dsimp only [post]; ir_abi_simp; dsimp only [sessionStructureEncodedLenSpec]; exact sepPure_intro (by simp [hacc]) hpackAll
  have h59 : ∀ acc, acc + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 59 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_bytes_field (ptr + 136#64) sd.pqRatchetState.length hret
  have h52 : ∀ acc, acc + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 52 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_opt_u32_bytes sessionStructEncodedLenIR (ssCallees pl block dq) 56 (ptr + 0x128#64) (OptPendingKyberOwn block (ptr + 0x128#64) dq sd.pendingKyberPreKey) (sd.pendingKyberPreKey) ProtoPendingKyberData.preKeyId ProtoPendingKyberData.ciphertext protoPendingKyberEncodedLen optPendingKyberFieldLen h59
  have h49 : ∀ acc, acc + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 49 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_bytes_field (ptr + 112#64) sd.aliceBaseKey.length h52
  have h45 : ∀ acc, acc + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 45 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_u32_field (ptr + 0x154#64) sd.localRegistrationId h49
  have h41 : ∀ acc, acc + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 41 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_u32_field (ptr + 0x150#64) sd.remoteRegistrationId h45
  have h27 : ∀ acc, acc + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 27 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    intro acc hacc
    refine ir_name_frame (A := OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    cases hppk : sd.pendingPreKey with
    | none =>
      have h0 : optPendingPreKeyFieldLen sd.pendingPreKey = 0 := by simp [hppk, optPendingPreKeyFieldLen]
      dsimp only [OptPendingPreKeyOwn]; refine ir_pull_ex fun tail => ir_pull_pure fun hp => ?_
      ir_enter; ir_steps; rw [eq_niche_add1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; ir_enter; rw [cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [BitVec.zero_add]; refine IRReaches.conseq ?_ (h41 acc (by omega))
      have hre : (ptsToU64 (ptr + 0xf8#64) dq vecNoneNicheWord ∗ ptsTo (ptr + 0xf8#64 + 8#64) dq tail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
        rw [hppk]; dsimp only [OptPendingPreKeyOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
      exact Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _).symm) (Entails.trans (sepConj_mono_left F hre) hFP0)
    | some p =>
      have hoptEq : optPendingPreKeyFieldLen sd.pendingPreKey = nestedMsgFieldLen (protoPendingPreKeyEncodedLen p) := by simp [hppk, optPendingPreKeyFieldLen]
      have hinnerBnd : 1 + varintLen (BitVec.ofNat 64 (protoPendingPreKeyEncodedLen p)) + protoPendingPreKeyEncodedLen p < 2 ^ 64 := by simp only [hoptEq, nestedMsgFieldLen] at hacc; omega
      have hdefP : protoPendingPreKeyEncodedLen p = optU32FieldLen p.preKeyId + bytesProto3FieldLen p.baseKey.length + i32Proto3FieldLen p.signedPreKeyId + u64Proto3FieldLen p.timestamp := rfl
      dsimp only [OptPendingPreKeyOwn]; refine ir_pull_ex fun pad => ir_pull_pure fun hp => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (ir_open_vec block (ptr + 0xf8#64) dq p.baseKey fun bkCap bkBuf hbkLen hbkCap63 hbkRep => ?_)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbkRep ⊢
      let bkCells := ptsToU64 (ptr + 0xf8#64) dq (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (ptr + 0x100#64) dq bkBuf ∗ ptsToU64 (ptr + 0x108#64) dq (BitVec.ofNat 64 p.baseKey.length) ∗ VecBufRest block bkBuf dq bkCap p.baseKey
      let ppkTail := ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsTo (ptr + 0x124#64) dq pad
      have h39 : ∀ (bkF pkF spkF tsF : Nat) (Rppk : SepProp), bkF = bytesProto3FieldLen p.baseKey.length → pkF = optU32FieldLen p.preKeyId → spkF = i32Proto3FieldLen p.signedPreKeyId → tsF = u64Proto3FieldLen p.timestamp → (Rppk ⊢ P0) →
          IRReaches sessionStructEncodedLenIR (ssCallees pl block dq) ab post 39 [.i64 (BitVec.ofNat 64 bkF), .i64 (BitVec.ofNat 64 pkF), .i64 (BitVec.ofNat 64 spkF), .i64 (BitVec.ofNat 64 tsF), .i64 (BitVec.ofNat 64 acc), .i64 ptr] Rppk := by
        intro bkF pkF spkF tsF Rppk h1 h2 h3 h4 hR
        ir_enter; rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega), show (bkF + pkF) + (spkF + tsF) = protoPendingPreKeyEncodedLen p by omega, mod64_6, hw_bytes_field_len hinnerBnd]
        ir_enter; rw [cs_add_ofNat (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        rw [bv_ofNat_add (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega)]; exact IRReaches.conseq hR (h41 _ (by simp [nestedMsgFieldLen] at hoptEq ⊢; omega))
      have h36 : ∀ (bkF pkF : Nat) (Rppk RestP : SepProp), bkF = bytesProto3FieldLen p.baseKey.length → pkF = optU32FieldLen p.preKeyId →
          (Rppk ⊢ ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ RestP) → (ptsToU32 (ptr + 0x120#64) dq p.signedPreKeyId ∗ ptsToU64 (ptr + 0x118#64) dq p.timestamp ∗ RestP ⊢ P0) →
          IRReaches sessionStructEncodedLenIR (ssCallees pl block dq) ab post 36 [.i64 ptr, .i64 (BitVec.ofNat 64 bkF), .i64 (BitVec.ofNat 64 pkF), .i64 (BitVec.ofNat 64 acc)] Rppk := by
        intro bkF pkF Rppk RestP h1 h2 hcells hpack; refine IRReaches.conseq hcells ?_
        ir_enter; ir_steps; rw [signExtend_truncate_32]; constructor <;> intro hspk0
        · have hspkz : p.signedPreKeyId = 0#32 := by simpa [beq_iff_eq] using hspk0
          have hspkv : i32Proto3FieldLen p.signedPreKeyId = 0 := by simp [i32Proto3FieldLen, hspkz]
          ir_enter; ir_steps; constructor <;> intro htsne
          · have htsnz : p.timestamp ≠ 0#64 := by simpa [bne_iff_ne] using htsne
            have htsv : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsnz]
            ir_enter; rw [mod64_6, hw_varint_plus_one]; exact h39 bkF pkF 0 _ _ h1 h2 hspkv.symm htsv.symm (Entails.trans (by sep_perm) hpack)
          · have htsz : p.timestamp = 0#64 := by simpa [bne_iff_ne] using htsne
            ir_enter; rw [htsz]; exact h39 bkF pkF 0 0 _ h1 h2 hspkv.symm (by simp [u64Proto3FieldLen, htsz]) (Entails.trans (by rw [htsz]; sep_perm) hpack)
        · have hspknz : p.signedPreKeyId ≠ 0#32 := fun h => by simp [h] at hspk0
          have hspkv : i32Proto3FieldLen p.signedPreKeyId = 1 + varintLen (p.signedPreKeyId.signExtend 64) := by simp [i32Proto3FieldLen, hspknz]
          ir_enter; ir_steps; rw [mod64_6, hw_varint_plus_one]; constructor <;> intro hts0
          · have htsz : p.timestamp = 0#64 := by simpa [beq_iff_eq] using hts0
            rw [htsz]; exact h39 bkF pkF _ 0 _ h1 h2 hspkv.symm (by simp [u64Proto3FieldLen, htsz]) (Entails.trans (by rw [htsz]; sep_perm) hpack)
          · have htsnz : p.timestamp ≠ 0#64 := fun h => by simp [h] at hts0
            have htsv : u64Proto3FieldLen p.timestamp = 1 + varintLen p.timestamp := by simp [u64Proto3FieldLen, htsnz]
            ir_enter; rw [mod64_6, hw_varint_plus_one]; exact h39 bkF pkF _ _ _ h1 h2 hspkv.symm htsv.symm (Entails.trans (by sep_perm) hpack)
      ir_enter; ir_steps; rw [eq_cap_add1 hbkCap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      cases hid : p.preKeyId with
      | none =>
        dsimp only; refine IRReaches.conseq (P' := (∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗ ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ _) (by sep_frame; exact Entails.rfl) ?_
        refine ir_pull_ex fun padId => ir_pull_pure fun hpid => ?_
        have hpk0 : optU32FieldLen p.preKeyId = 0 := by simp [hid, optU32FieldLen]
        have hreN : (bkCells ∗ (ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ ppkTail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
          rw [hppk]; dsimp only [OptPendingPreKeyOwn, bkCells, ppkTail]; simp only [hid, BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ pad); refine pure_sepConj_intro_left hp (sepConj_mono hbkRep (sepConj_mono ?_ Entails.rfl))
          refine Entails.trans ?_ (sepExists_intro _ padId); exact pure_sepConj_intro_left hpid Entails.rfl
        have hpackN : ∀ S, (S ⊢ (bkCells ∗ (ptsToU32 (ptr + 0x110#64) dq 0#32 ∗ ptsTo (ptr + 0x114#64) dq padId) ∗ ppkTail) ∗ F) → S ⊢ P0 :=
          fun _ hS => Entails.trans hS (Entails.trans (sepConj_mono_left F hreN) hFP0)
        ir_enter; ir_steps; rw [show ConditionHolds .NE (subPState 0#32 1#32) = true by decide]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
        ir_enter; ir_steps; constructor <;> intro hbk0
        · have hbkz := (ofNat64_eq_zero_iff (by omega)).mp hbk0; rw [hbkz]
          exact h36 0 0 _ _ (by simp [bytesProto3FieldLen, hbkz]) hpk0.symm (by sep_perm) (hpackN _ (by dsimp only [bkCells, ppkTail]; rw [hbkz]; sep_perm))
        · have hbknz : p.baseKey.length ≠ 0 := fun hz => Bool.eq_false_iff.mp hbk0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
          have hbkv : bytesProto3FieldLen p.baseKey.length = 1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length := by simp [bytesProto3FieldLen, hbknz]
          ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]
          exact h36 _ 0 _ _ hbkv.symm hpk0.symm (by sep_perm) (hpackN _ (by dsimp only [bkCells, ppkTail]; sep_perm))
      | some id =>
        have hpkv : optU32FieldLen p.preKeyId = 1 + varintLen (id.zeroExtend 64) := by simp [hid, optU32FieldLen]
        have hreS : (bkCells ∗ ptsToU32 (ptr + 0x110#64) dq 1#32 ∗ ptsToU32 (ptr + 0x114#64) dq id ∗ ppkTail) ⊢ OptPendingPreKeyOwn block (ptr + 0xf8#64) dq sd.pendingPreKey := by
          rw [hppk]; dsimp only [OptPendingPreKeyOwn, bkCells, ppkTail]; simp only [hid, BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ pad); exact pure_sepConj_intro_left hp (sepConj_mono hbkRep (by sep_perm))
        have hpackS : ∀ S, (S ⊢ (bkCells ∗ ptsToU32 (ptr + 0x110#64) dq 1#32 ∗ ptsToU32 (ptr + 0x114#64) dq id ∗ ppkTail) ∗ F) → S ⊢ P0 :=
          fun _ hS => Entails.trans hS (Entails.trans (sepConj_mono_left F hreS) hFP0)
        ir_enter; ir_steps; rw [show ConditionHolds .NE (subPState 1#32 1#32) = false by decide]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
        ir_enter; ir_steps; rw [mod64_6, hw_varint_plus_one]; constructor <;> intro hbkne
        · have hbknz := (ofNat64_ne_zero_iff (by omega)).mp hbkne
          have hbkv : bytesProto3FieldLen p.baseKey.length = 1 + varintLen (BitVec.ofNat 64 p.baseKey.length) + p.baseKey.length := by simp [bytesProto3FieldLen, hbknz]
          ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]
          exact h36 _ _ _ _ hbkv.symm hpkv.symm (by sep_perm) (hpackS _ (by dsimp only [bkCells, ppkTail]; sep_perm))
        · have hbkz : p.baseKey.length = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hbkne ((ofNat64_ne_zero_iff (by omega)).mpr h)
          ir_enter; rw [hbkz]
          exact h36 0 _ _ _ (by simp [bytesProto3FieldLen, hbkz]) hpkv.symm (by sep_perm) (hpackS _ (by dsimp only [bkCells, ppkTail]; rw [hbkz]; sep_perm))
  have h20 : ∀ acc, acc + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 20 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_vec_loop_field sd.receiverChains rCap rBuf ProtoChainSliceOwn protoChainListEncodedLen protoChainBodySum_add_length (ss_chain_loop_ir pl block dq ab post ptr) h27
  have h15 : ∀ acc, acc + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 15 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    intro acc hacc
    refine ir_name_frame (A := OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    cases hsc : sd.senderChain with
    | none =>
      have h0 : optChainFieldLen sd.senderChain = 0 := by simp [hsc, optChainFieldLen]
      dsimp only [OptProtoChainOwn]; refine ir_pull_ex fun tail => ir_pull_pure fun hp => ?_
      ir_enter; ir_steps; rw [eq_niche_add1]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      ir_enter; rw [cs_zero_add]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      rw [BitVec.zero_add]; refine IRReaches.conseq ?_ (h20 acc (by omega))
      have hre : (ptsToU64 (ptr + 0x90#64) dq vecNoneNicheWord ∗ ptsTo (ptr + 0x90#64 + 8#64) dq tail) ⊢ OptProtoChainOwn block (ptr + 0x90#64) dq sd.senderChain := by
        rw [hsc]; dsimp only [OptProtoChainOwn]; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hp Entails.rfl
      exact Entails.trans (Entails.of_eq (Carbon.sepConj_assoc _ _ _).symm) (Entails.trans (sepConj_mono_left F hre) hFP0)
    | some sc =>
      have hscEq : optChainFieldLen sd.senderChain = nestedMsgFieldLen (protoChainEncodedLen sc) := by simp [hsc, optChainFieldLen]
      have hscBnd : 1 + varintLen (BitVec.ofNat 64 (protoChainEncodedLen sc)) + protoChainEncodedLen sc < 2 ^ 64 := by simp only [hscEq, nestedMsgFieldLen] at hacc; omega
      have hvb := varintLen_bounds (BitVec.ofNat 64 (protoChainEncodedLen sc))
      dsimp only [OptProtoChainOwn, ProtoChainOwn]; refine ir_pull_pure fun hscPtr => ?_
      refine IRReaches.conseq (Entails.of_eq (Carbon.sepConj_assoc _ _ _)) (ir_open_vec block (ptr + 0x90#64) dq sc.senderRatchetKey fun scCap scBuf _ hscCap63 hscRep => ?_)
      ir_enter; ir_steps; rw [eq_cap_add1 hscCap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; refine wpOps_call1 (spec := abiCallSpec 1 1 (chainEncodedLenSpec block (ptr + 0x90#64) dq sc)) (R := F) ⟨ptr + 0x90#64, sc, rfl⟩
        (by ir_abi_simp; dsimp only [chainEncodedLenSpec]; refine Entails.trans (by sep_perm) (sepConj_mono_left F (sepPure_intro ⟨rfl, by omega⟩ (pure_sepConj_intro_left hscPtr (sepConj_mono hscRep Entails.rfl))))) (fun rv => ?_)
      ir_abi_simp; dsimp only [chainEncodedLenSpec]; ir_pure_left hrv; subst hrv; ir_steps
      rw [mod64_6, hw_varint_raw, bv_ofNat_add (by omega), bv_ofNat_add (by omega),
        show protoChainEncodedLen sc + varintLen (BitVec.ofNat 64 (protoChainEncodedLen sc)) + 1 = nestedMsgFieldLen (protoChainEncodedLen sc) by simp [nestedMsgFieldLen]; omega,
        ls_sub_ofNat (by simp [nestedMsgFieldLen]; omega) (by simp [nestedMsgFieldLen]; omega)]
      refine ⟨Bool.noConfusion, fun _ => ?_⟩
      ir_enter; rw [cc_add_ofNat (by omega)]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
      rw [bv_ofNat_add (by omega)]
      exact IRReaches.conseq (Entails.trans (by rw [hsc]; dsimp only [OptProtoChainOwn]; exact Entails.rfl) hFP0) (h20 _ (by omega))
  have h8 : ∀ acc, acc + u32Proto3FieldLen sd.previousCounter + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 8 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_u32_field (ptr + 0x14c#64) sd.previousCounter h15
  have h5 : ∀ acc, acc + bytesProto3FieldLen sd.rootKey.length + u32Proto3FieldLen sd.previousCounter + optChainFieldLen sd.senderChain + protoChainListEncodedLen sd.receiverChains + optPendingPreKeyFieldLen sd.pendingPreKey + u32Proto3FieldLen sd.remoteRegistrationId + u32Proto3FieldLen sd.localRegistrationId + bytesProto3FieldLen sd.aliceBaseKey.length + optPendingKyberFieldLen sd.pendingKyberPreKey + bytesProto3FieldLen sd.pqRatchetState.length = sessionStructureEncodedLen sd → R 5 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    ir_bytes_field (ptr + 64#64) sd.rootKey.length h8
  have h4 : ∀ riF acc, riF = bytesProto3FieldLen sd.remoteIdentityPublic.length → acc = u32Proto3FieldLen sd.sessionVersion + bytesProto3FieldLen sd.localIdentityPublic.length →
      R 4 [.i64 (BitVec.ofNat 64 riF), .i64 (BitVec.ofNat 64 acc), .i64 ptr] := by
    intro riF acc hri hacc; ir_enter; rw [cs_add_ofNat (by omega)]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [bv_ofNat_add (by omega)]; exact h5 _ (by simp [sessionStructureEncodedLen]; omega)
  have h3 : ∀ acc, sd.remoteIdentityPublic.length ≠ 0 → acc = u32Proto3FieldLen sd.sessionVersion + bytesProto3FieldLen sd.localIdentityPublic.length →
      R 3 [.i64 (BitVec.ofNat 64 sd.remoteIdentityPublic.length), .i64 (BitVec.ofNat 64 acc), .i64 ptr] := by
    intro acc hnz hacc; ir_enter; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega))]
    exact h4 _ acc (by simp [bytesProto3FieldLen, hnz]) hacc
  have h12_ri : ∀ acc, acc = u32Proto3FieldLen sd.sessionVersion → sd.localIdentityPublic.length = 0 → R 12 [.i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    intro acc hacc hliz; have hli0 : bytesProto3FieldLen sd.localIdentityPublic.length = 0 := by simp [bytesProto3FieldLen, hliz]
    refine ir_name_frame (A := ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    ir_enter; ir_steps; rw [BitVec.zero_add]; constructor <;> intro hrine
    · exact IRReaches.conseq hFP0 (h3 acc ((ofNat64_ne_zero_iff (by omega)).mp hrine) (by omega))
    · have hriz : sd.remoteIdentityPublic.length = 0 := Classical.byContradiction fun h => Bool.eq_false_iff.mp hrine ((ofNat64_ne_zero_iff (by omega)).mpr h)
      ir_enter; rw [hriz]; exact IRReaches.conseq (by rw [← hriz]; exact hFP0) (h4 0 acc (by simp [bytesProto3FieldLen, hriz]) (by omega))
  have h2_li : ∀ acc, sd.localIdentityPublic.length ≠ 0 → acc = u32Proto3FieldLen sd.sessionVersion →
      R 2 [.i64 (BitVec.ofNat 64 sd.localIdentityPublic.length), .i64 ptr, .i64 (BitVec.ofNat 64 acc)] := by
    intro acc hlinz hacc
    have hliv : bytesProto3FieldLen sd.localIdentityPublic.length = 1 + varintLen (BitVec.ofNat 64 sd.localIdentityPublic.length) + sd.localIdentityPublic.length := by simp [bytesProto3FieldLen, hlinz]
    refine ir_name_frame (A := ptsToU64 (ptr + 40#64) dq (BitVec.ofNat 64 sd.remoteIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
    ir_enter; ir_steps; rw [mod64_6, hw_bytes_field_len (bytesProto3FieldLen_pos_lt (by omega)), bv_ofNat_add (by omega)]
    constructor <;> intro hri0
    · have hriz := (ofNat64_eq_zero_iff (by omega)).mp hri0; rw [hriz]; exact IRReaches.conseq (by rw [← hriz]; exact hFP0) (h4 0 _ (by simp [bytesProto3FieldLen, hriz]) (by omega))
    · exact IRReaches.conseq hFP0 (h3 _ (fun hz => Bool.eq_false_iff.mp hri0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)) (by omega))
  refine ir_name_frame (A := ptsToU32 (ptr + 0x148#64) dq sd.sessionVersion ∗ ptsToU64 (ptr + 16#64) dq (BitVec.ofNat 64 sd.localIdentityPublic.length)) (by dsimp only [P0]; sep_frame; exact Entails.rfl) (by dsimp only [P0]; sep_perm) fun F hFP0 => ?_
  ir_enter; ir_steps; constructor <;> intro hsv0
  · have hsvz : sd.sessionVersion = 0#32 := by simpa [beq_iff_eq] using hsv0
    have hsvv : u32Proto3FieldLen sd.sessionVersion = 0 := by simp [u32Proto3FieldLen, hsvz]
    ir_enter; ir_steps; constructor <;> intro hline
    · exact IRReaches.conseq (Entails.trans (by sep_perm) hFP0) (h2_li 0 ((ofNat64_ne_zero_iff (by omega)).mp hline) hsvv.symm)
    · exact IRReaches.conseq (Entails.trans (by sep_perm) hFP0) (h12_ri 0 hsvv.symm (Classical.byContradiction fun h => Bool.eq_false_iff.mp hline ((ofNat64_ne_zero_iff (by omega)).mpr h)))
  · have hsvnz : sd.sessionVersion ≠ 0#32 := fun h => by simp [h] at hsv0
    have hsvv : u32Proto3FieldLen sd.sessionVersion = 1 + varintLen (sd.sessionVersion.zeroExtend 64) := by simp [u32Proto3FieldLen, hsvnz]
    ir_enter; ir_steps; rw [mod64_6, hw_varint_plus_one]; constructor <;> intro hli0
    · exact IRReaches.conseq (Entails.trans (by sep_perm) hFP0) (h12_ri _ hsvv.symm ((ofNat64_eq_zero_iff (by omega)).mp hli0))
    · exact IRReaches.conseq (Entails.trans (by sep_perm) hFP0) (h2_li _ (fun hz => Bool.eq_false_iff.mp hli0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)) hsvv.symm)

theorem session_structure_encoded_len_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.atomAddr encLenSessionStructureAtom.id) ctx (sessionStructureEncodedLenSpec block ptr dq sd) :=
  session_structure_encoded_len_atom_ok block ptr dq sd hpl (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel))
    (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel)) (Entails.trans hctx (by unfold ProtocolSessionCtx; sep_cancel))
theorem session_structure_encoded_len_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr encLenSessionStructureAtom.id) (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData)
    (hpl : ProtocolPlacementCore pl) (hctx : ctx ⊢ ProtocolSessionCtx pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (sessionStructureEncodedLenSpec block ptr dq sd) :=
  hsym ▸ session_structure_encoded_len_ctx_ok block ptr dq sd hpl hctx

end LibsignalBinary.Proofs.Protocol.CodecsEncodedLen
