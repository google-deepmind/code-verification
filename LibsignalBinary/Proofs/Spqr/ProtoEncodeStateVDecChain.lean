/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.High.Fuse
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` VDec V2 `Chain` & `V1State` Outer (`ProtoEncodeStateVDecChain`)

Verifies `B58..B86` of `pqEncIR` (`ProofLib.VDec.V2`):
- `b84_v1_ok`: `Option<PqRatchetState::Inner>` outer header + dispatch to `B88` (`b88_v1_switch_ok`) / `B87`,
- `b69_epoch_loop_ok`: repeated `ChainEpochPB` loop (`B68..B73`),
- `b58_chain_ok`: `Option<ChainPB>` encoding (`B58..B83`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit addPState subPState
  ptsTo_append sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeInt32Field encodeUint64Field encodeBytesField
  encodeMessage encodeOptMessage encodeRepeatedMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (varintLen)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
  EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn ChainEpochPBSliceOwn
  OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  pqRatchetEncodeToVecJtAtom SpqrByteVecCapOwn uninit_split_at encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  VecCapFacts spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte
  spqrByteVecCapOwn_close_slice bv64_len_toNat bv64_dst_bound
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase (encodeMessage_len_ge_two)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase (
  PqEncWP PqEncDeps pq_conseq
  pq_call_encLen pq_call_varint pq_call_memcpy pq_call_msgDyn1 pq_call_chainParams
  pack_ex_pure pack_byteVec
  encodeVarint_length_eq encodeKey_1_varint encodeKey_2_varint encodeKey_5_varint
  encodeKey_2_lenDelim encodeKey_3_lenDelim encodeKey_4_lenDelim
  encodeInt32Field_zero encodeInt32Field_ne_zero
  encodeUint64Field_zero encodeUint64Field_ne_zero
  encodeBytesField_zero encodeBytesField_ne_zero sext32_trunc32
  eq_cap_add1 sub_hi_false sub_eq_false_of_lt
  wp_pull_ex wp_pull_pure wp_peek_byteVec V1Word0Spec
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecV1C (b88_v1_switch_ok)
open VDec.IR (Val)
open VDec.High (fuse_sub_EQ)

/-! ## 1. Local Bitvector & V2 Peek Helpers -/

theorem ptsToU32_pair_eq_u64 (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) = ptsToU64 addr dq (hi ++ lo) := by
  change (ptsTo addr dq (leBytes32 lo) ∗ ptsTo (addr + 4#64) dq (leBytes32 hi)) =
    ptsTo addr dq (leBytes64 (hi ++ lo))
  have h1 : (hi ++ lo).extractLsb' 0 32 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have h2 : (hi ++ lo).extractLsb' 32 32 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    simp only [BitVec.getLsbD_extractLsb', hi32, decide_true, Bool.true_and, BitVec.getLsbD_append]
    have hge : ¬ (32 + i < 32) := by omega
    simp [hge]
  rw [AtomSep.leBytes64_eq_append32 (hi ++ lo), h1, h2]
  have hl1 : (leBytes32 lo).length = 4 := rfl
  have hl2 : (leBytes32 hi).length = 4 := rfl
  exact (ptsTo_append (by omega : (leBytes32 lo).length + (leBytes32 hi).length ≤ 2 ^ 64)).symm

theorem append32_trunc32 (hi lo : BitVec 32) :
    (hi ++ lo).truncate 32 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and, BitVec.getLsbD_append, ↓reduceIte]

theorem append32_lsr32_trunc32 (hi lo : BitVec 32) :
    ((hi ++ lo) >>> (32 % 64)).truncate 32 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi32
  simp only [BitVec.getLsbD_setWidth, hi32, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append]
  have hge : ¬ (32 % 64 + i < 32) := by omega
  have hsub : 32 % 64 + i - 32 = i := by omega
  simp [hge, hsub]

private theorem bv64_mul_112_shl {n : Nat} (h : n * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 n <<< (7 % 64)) - (BitVec.ofNat 64 n <<< (4 % 64)) =
      BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h128 : n * 128 < 2 ^ 64 := by omega
  have h7 : (BitVec.ofNat 64 n <<< (7 % 64)).toNat = n * 128 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (7 % 64 : Nat) = 7 by decide,
      Nat.shiftLeft_eq, show 2 ^ 7 = 128 by decide, Nat.mod_eq_of_lt h128]
  have h4 : (BitVec.ofNat 64 n <<< (4 % 64)).toNat = n * 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (4 % 64 : Nat) = 4 by decide,
      Nat.shiftLeft_eq, show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h7, h4]; omega), h7, h4, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_sub_112 {k : Nat} (h : (k + 1) * 112 < 2 ^ 63) :
    BitVec.ofNat 64 ((k + 1) * 112) - 0x70#64 = BitVec.ofNat 64 (k * 112) := by
  apply BitVec.eq_of_toNat_eq
  have hlt1 : (k + 1) * 112 < 2 ^ 64 := by omega
  have hlt2 : k * 112 < 2 ^ 64 := by omega
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]; omega)]
  rw [h112, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega

private theorem sub_112_eq_false {k : Nat} (hk : 0 < k) (h : (k + 1) * 112 < 2 ^ 63) :
    ConditionHolds .EQ (subPState (BitVec.ofNat 64 ((k + 1) * 112)) 0x70#64) = false := by
  rw [fuse_sub_EQ, beq_eq_false_iff_ne]
  intro heq
  have ht := congrArg BitVec.toNat heq
  have hlt1 : (k + 1) * 112 < 2 ^ 64 := by omega
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, h112] at ht; omega

private theorem encodeRepeatedMessage_cons {M : Type} (enc : M → List (BitVec 8)) (tag : BitVec 32)
    (e : M) (es : List M) :
    encodeRepeatedMessage enc tag (e :: es) = encodeMessage enc tag e ++ encodeRepeatedMessage enc tag es := rfl

private theorem wp_peek_optEpochDir {Q : SepProp} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB)
    (hperm : P ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ConditionHolds .EQ (addPState w 1#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptEpochDirectionPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide)
        (by dsimp only [OptEpochDirectionPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some ed =>
    dsimp only [EpochDirectionPBOwn]
    refine wp_pull_ex fun pad => wp_pull_pure fun hp => ?_
    refine wp_peek_byteVec p dq ed.next (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
    let rest := vrest ∗ SpqrByteVecOwn block (p + 0x18#64) dq ed.prev ∗
      ptsToU32 (p + 0x30#64) dq ed.ctr ∗ ptsTo (p + 0x34#64) dq pad
    refine pq_conseq (by dsimp only [rest]; sep_perm)
      (hk (BitVec.ofNat 64 cap) rest (eq_cap_add1 hcap) ?_)
    dsimp only [OptEpochDirectionPBOwn, EpochDirectionPBOwn, rest]
    exact pack_ex_pure pad hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _)
        (sepConj_mono_left _ hvrep))

/-! ## 2. `B84..B86`: `Option<PqRatchetState::Inner>` Outer Header & Dispatch -/

theorem b84_v1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optInner : Option PqRatchetState.Inner) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hwInner : match optInner with
      | none => wInner = nicheMinus3Word
      | some (.v1 v) => V1Word0Spec v wInner)
    (hfit : curBs.length + (match optInner with
      | none => []
      | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 87 [.i64 outVecPtr]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ match optInner with
            | none => []
            | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
      [.i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64), .i64 selfPtr]
      (OptPqRatchetInnerPBOwn m.Block (selfPtr + 0x80#64) dq optInner ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗
        ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes ∗
        Frame) tailPost := by
  pq_enter
  cases optInner with
  | none =>
    rw [hwInner]; rw [show ConditionHolds .EQ (addPState nicheMinus3Word 3#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [List.append_nil] at hk
    refine pq_conseq (by sep_perm : _ ⊢ _ ∗
      ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
      (pq_conseq (sepConj_elim_left _ _) hk)
  | some inner =>
    cases inner with | v1 v =>
    dsimp only at hwInner hfit hk
    dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
    rw [hwInner.1]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
    have hge2 := encodeMessage_len_ge_two V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    have hmlen := encodeMessage_length V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    close_vec_byte curBs, 0x1a#8, hvf
    pq_call_enc (deps.fnSpec_encLen_18 (selfPtr + 0x80#64) v)
    · pq_steps
      pq_call_var deps, (BitVec.ofNat 64 (V1State.encodedLen v)), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
      · pq_steps
        have henc_v : encodeMessage V1State.encodeRaw 3#32 v =
            [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen v)) ++ V1State.encodeRaw v := by
          unfold encodeMessage; rw [encodeKey_3_lenDelim]; rfl
        cases hv : v with | mk is =>
        cases is with
        | none =>
          rw [hv] at hwInner
          have hw2 : wInner = nicheMinus2Word := hwInner.2
          rw [hw2, show ConditionHolds .NE (addPState nicheMinus2Word 2#64) = false by decide]
          refine ⟨Bool.noConfusion, fun _ => ?_⟩
          have hraw0 : V1State.encodeRaw ⟨none⟩ = [] := rfl
          have hbs : (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨none⟩)) =
              curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨none⟩ := by
            rw [hv] at henc_v; rw [henc_v, hraw0, List.append_nil, List.append_assoc]
          rw [hv] at hk; rw [hbs]
          refine pq_conseq (by sep_perm : _ ⊢ _ ∗
            ptsTo (pl.atomAddr pqRatchetEncodeToVecJtAtom.id) .discarded pqRatchetEncodeToVecJtAtom.bytes)
            (pq_conseq (sepConj_elim_left _ _) hk)
        | some s =>
          rw [hv] at hwInner
          have hne2 : ConditionHolds .NE (addPState wInner 2#64) = true := by
            cases s with
            | ct1Sampled c => exact hwInner.2.1
            | _ => rw [hwInner.2]; decide
          rw [hne2]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          have hraw_s : V1State.encodeRaw ⟨some s⟩ = V1State.InnerState.encode s := rfl
          rw [hv] at hk hfit henc_v hmlen
          have hfit_s : ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))).length +
              (V1State.InnerState.encode s).length ≤ cap := by
            simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
            change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw ⟨some s⟩).length) +
              (V1State.encodeRaw ⟨some s⟩).length ≤ cap
            omega
          refine pq_conseq (by sep_perm) (b88_v1_switch_ok deps s hvf hwInner hfit_s ?_)
          have hbs : ((curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen ⟨some s⟩))) ++
              V1State.InnerState.encode s = curBs ++ encodeMessage V1State.encodeRaw 3#32 ⟨some s⟩ := by
            rw [henc_v, hraw_s]; simp only [List.append_assoc]
          rw [hbs]; exact pq_conseq (by sep_perm) hk
      · exact ⟨rfl, rfl, by
          simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (V1State.encodeRaw v).length) ≤ cap
          omega⟩
    · exact ⟨rfl, by change (V1State.encodeRaw v).length < 2 ^ 63; omega⟩

/-! ## 3. `B68..B73`: Repeated `ChainEpochPB` Encoding Loop -/

private theorem b69_one_epoch_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner epPtr : BitVec 64} {cap rem : Nat}
    {curBs : List (BitVec 8)} (e : ChainEpochPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hfit_e : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 68
      [.i64 (BitVec.ofNat 64 rem), .i64 epPtr, .i64 selfPtr,
        .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
      [.i64 epPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 rem),
        .i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
      (ChainEpochPBOwn m.Block epPtr dq e ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have he_ge2 := encodeMessage_len_ge_two ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  open_vec_push bufPtr cap hvf curBs
  pq_enter; pq_steps
  rw [show (BitVec.zeroExtend 64 0x1a#32).truncate 32 = 0x1a#32 by decide]
  close_vec_byte curBs, 0x1a#8, hvf
  pq_call_enc (deps.fnSpec_encLen_14 epPtr e)
  · pq_steps
    pq_call_var deps, (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x1a#8])
    · set cur1 := (curBs ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
      have he_msg : curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e =
          cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
            encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv := by
        have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := encodeKey_3_lenDelim
        unfold encodeMessage; rw [hk3]
        change curBs ++ ([0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e)) ++
          (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
            encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv)) = _
        simp only [cur1, List.append_assoc]
      dsimp only [ChainEpochPBOwn]; pq_pure_left hep_p
      have hpack_ep : (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
          OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv) ⊢
          ChainEpochPBOwn m.Block epPtr dq e := by
        dsimp only [ChainEpochPBOwn]; exact pure_sepConj_intro_left hep_p Entails.rfl
      have hb72 : ∀ (curS : List (BitVec 8)),
          curS = cur1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send →
          PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 72
            [.i64 epPtr, .i64 (BitVec.ofNat 64 rem), .i64 selfPtr,
              .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
            (OptEpochDirectionPBOwn m.Block epPtr dq e.send ∗
              OptEpochDirectionPBOwn m.Block (epPtr + 0x38#64) dq e.recv ∗
              SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curS ∗ Frame) tailPost := by
        intro curS hcurS
        refine wp_peek_optEpochDir (epPtr + 0x38#64) dq e.recv (by sep_frame; exact Entails.rfl) fun wR rRest heqR hrRep => ?_
        pq_enter; pq_steps
        cases hrecv : e.recv with
        | none =>
          rw [hrecv] at heqR; dsimp only [Option.isNone] at heqR
          rw [heqR]; refine ⟨fun _ => ?_, Bool.noConfusion⟩
          rw [hrecv] at hrRep; pq_sep_rw [hrRep]; rw [hrecv] at hpack_ep; pq_sep_rw [hpack_ep]
          rw [he_msg, ← hcurS, hrecv] at hk; simp only [encodeOptMessage, List.append_nil] at hk
          exact pq_conseq (by sep_perm) hk
        | some rd =>
          rw [hrecv] at heqR; dsimp only [Option.isNone] at heqR
          rw [heqR]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
          rw [hrecv] at hrRep; pq_sep_rw [hrRep]; dsimp only [OptEpochDirectionPBOwn]
          pq_enter
          pq_call_dyn1 (deps.fnSpec_epochDir 2#32 (epPtr + 0x38#64) (ab 0 + 12#64) bufPtr rd cap curS)
          · pq_steps
            rw [hrecv] at hpack_ep; dsimp only [OptEpochDirectionPBOwn] at hpack_ep
            pq_sep_rw [hpack_ep]
            rw [he_msg, ← hcurS, hrecv] at hk; dsimp only [encodeOptMessage] at hk
            exact pq_conseq (by sep_perm) hk
          · exact ⟨by decide, rfl, rfl, by decide, by decide, by
              have hfit' : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap := by
                rw [List.length_append]; exact hfit_e
              rw [he_msg, ← hcurS, hrecv] at hfit'; dsimp only [encodeOptMessage] at hfit'
              rw [List.length_append] at hfit'; exact hfit'⟩
      cases hsend : e.send with
      | none =>
        have hsd : OptEpochDirectionPBOwn m.Block epPtr dq none =
            (∃ₛ tail : List (BitVec 8), ⌜epPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
              ptsToU64 epPtr dq vecNoneNicheWord ∗ ptsTo (epPtr + 8#64) dq tail) := rfl
        rw [hsd]
        pq_exists sTail; pq_pure_left hsP
        pq_steps
        rw [show ConditionHolds .EQ (addPState vecNoneNicheWord 1#64) = true by decide]
        refine ⟨fun _ => ?_, Bool.noConfusion⟩
        have hrepS : (ptsToU64 epPtr dq vecNoneNicheWord ∗ ptsTo (epPtr + 8#64) dq sTail) ⊢
            OptEpochDirectionPBOwn m.Block epPtr dq none := by
          dsimp only [OptEpochDirectionPBOwn]; exact pack_ex_pure sTail hsP Entails.rfl
        pq_sep_rw [hrepS]
        have hnext := hb72 cur1 (by rw [hsend]; simp [encodeOptMessage])
        rw [hsend] at hnext
        exact pq_conseq (by sep_perm) hnext
      | some sd =>
        have hsd : OptEpochDirectionPBOwn m.Block epPtr dq (some sd) =
            (∃ₛ pad : List (BitVec 8), ⌜epPtr.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
              SpqrByteVecOwn m.Block epPtr dq sd.next ∗
              SpqrByteVecOwn m.Block (epPtr + 0x18#64) dq sd.prev ∗
              ptsToU32 (epPtr + 0x30#64) dq sd.ctr ∗ ptsTo (epPtr + 0x34#64) dq pad) := rfl
        rw [hsd]
        pq_exists sPad; pq_pure_left hsP
        have hvn : SpqrByteVecOwn m.Block epPtr dq sd.next =
            (∃ₛ c, ∃ₛ p, ⌜epPtr.toNat + 24 ≤ 2 ^ 64 ∧ sd.next.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
              ptsToU64 epPtr dq (BitVec.ofNat 64 c) ∗ ptsToU64 (epPtr + 8#64) dq p ∗
              ptsToU64 (epPtr + 16#64) dq (BitVec.ofNat 64 sd.next.length) ∗
              (if c = 0 then emp else ptsTo p dq sd.next ∗
                if dq = .full then ptsToUninit (p + BitVec.ofNat 64 sd.next.length) (c - sd.next.length) ∗ m.Block p c else emp)) := rfl
        rw [hvn]
        pq_exists sCap; pq_exists sBuf; pq_pure_left hsvP
        pq_steps
        rw [eq_cap_add1 hsvP.2.2.1]
        refine ⟨Bool.noConfusion, fun _ => ?_⟩
        have hrepV := pack_byteVec (block := m.Block) (dq := dq) hsvP
        pq_sep_rw [hrepV]
        have hrepEd : (SpqrByteVecOwn m.Block epPtr dq sd.next ∗
            SpqrByteVecOwn m.Block (epPtr + 0x18#64) dq sd.prev ∗
            ptsToU32 (epPtr + 0x30#64) dq sd.ctr ∗ ptsTo (epPtr + 0x34#64) dq sPad) ⊢
            EpochDirectionPBOwn m.Block epPtr dq sd := by
          dsimp only [EpochDirectionPBOwn]; exact pack_ex_pure sPad hsP Entails.rfl
        pq_sep_rw [hrepEd]
        pq_enter
        pq_call_dyn1 (deps.fnSpec_epochDir 1#32 epPtr (ab 0 + 12#64) bufPtr sd cap cur1)
        · pq_steps
          have hnext := hb72 (cur1 ++ encodeMessage EpochDirectionPB.encodeRaw 1#32 sd) (by rw [hsend]; rfl)
          rw [hsend] at hnext
          have hopt_sd : OptEpochDirectionPBOwn m.Block epPtr dq (some sd) = EpochDirectionPBOwn m.Block epPtr dq sd := rfl
          rw [hopt_sd] at hnext
          exact pq_conseq (by sep_perm) hnext
        · exact ⟨by decide, rfl, rfl, by decide, by decide, by
            have hfit' : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap := by
              rw [List.length_append]; exact hfit_e
            rw [he_msg, hsend] at hfit'; dsimp only [encodeOptMessage] at hfit'
            simp only [List.length_append] at hfit'; omega⟩
    · exact ⟨rfl, rfl, by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
        change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainEpochPB.encodeRaw e).length) ≤ cap
        omega⟩
  · exact ⟨rfl, by change (ChainEpochPB.encodeRaw e).length < 2 ^ 63; omega⟩

private theorem b69_epoch_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wInner : BitVec 64} {cap : Nat}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap) :
    ∀ (rest : List ChainEpochPB) (e : ChainEpochPB) (epPtr : BitVec 64)
      (curBs : List (BitVec 8)) (Frame : SepProp),
      (rest.length + 1) * 112 < 2 ^ 63 →
      curBs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)).length ≤ cap →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
        [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
        (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
            (curBs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest)) ∗ Frame)
        tailPost →
      PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 69
        [.i64 epPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 ((rest.length + 1) * 112)),
          .i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
        (ChainEpochPBOwn m.Block epPtr dq e ∗ ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq rest ∗
          SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  intro rest
  induction rest with
  | nil =>
    intro e epPtr curBs Frame _ hfit hk
    have hrep_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 [e] =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
      unfold encodeRepeatedMessage; simp
    refine pq_conseq (by sep_perm)
      (b69_one_epoch_ok deps (curBs := curBs) (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq [] ∗ Frame)
        e hvf (by rw [hrep_eq] at hfit; exact hfit) ?_)
    pq_enter
    rw [show ConditionHolds .EQ (subPState (BitVec.ofNat 64 (([].length + 1) * 112)) 0x70#64) = true by decide]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    rw [hrep_eq] at hk; exact pq_conseq (by sep_perm) hk
  | cons e' rest' ih =>
    intro e epPtr curBs Frame hrem hfit hk
    have hrep_eq := encodeRepeatedMessage_cons ChainEpochPB.encodeRaw 3#32 e (e' :: rest')
    refine pq_conseq (by sep_perm)
      (b69_one_epoch_ok deps (curBs := curBs) (Frame := ChainEpochPBSliceOwn m.Block (epPtr + 0x70#64) dq (e' :: rest') ∗ Frame)
        e hvf (by rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    pq_enter
    rw [sub_112_eq_false (by simp) hrem]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    rw [bv64_sub_112 hrem]
    have hlen' : (e' :: rest').length = rest'.length + 1 := rfl
    rw [hlen']
    dsimp only [ChainEpochPBSliceOwn]
    refine pq_conseq (by sep_perm) (ih e' (epPtr + 0x70#64)
      (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e)
      (ChainEpochPBOwn m.Block epPtr dq e ∗ Frame)
      (by omega)
      (by rw [List.length_append]; rw [hrep_eq, List.length_append] at hfit; omega) ?_)
    rw [List.append_assoc, ← hrep_eq]
    dsimp only [ChainEpochPBSliceOwn] at hk
    exact pq_conseq (by sep_perm) hk

/-! ## 4. `B58..B83`: `Option<ChainPB>` Encoding -/

theorem b58_chain_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ctx : SepProp} [SepPersistent ctx]
    {dq : Dfrac} {pa sa aSN : Nat} (deps : PqEncDeps m ctx dq pa sa aSN)
    {ab : Nat → BitVec 64} {post tailPost : List Val → SepProp}
    {selfPtr outVecPtr bufPtr wChain wInner : BitVec 64} {cap : Nat} {curBs : List (BitVec 8)}
    (optChain : Option ChainPB) {Frame : SepProp}
    (hvf : VecCapFacts (ab 0 + 12#64) bufPtr cap)
    (hwChain : ConditionHolds .EQ (addPState wChain 1#64) = optChain.isNone)
    (hfit : curBs.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ cap)
    (hk : PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 84
      [.i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64), .i64 selfPtr]
      (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap
          (curBs ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗ Frame)
      tailPost) :
    PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 58
      [.i64 wChain, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x30#64),
        .i64 selfPtr, .i64 (selfPtr + 0x80#64)]
      (OptChainPBOwn m.Block (selfPtr + 0x30#64) dq optChain ∗
        SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curBs ∗ Frame) tailPost := by
  pq_enter
  cases optChain with
  | none =>
    dsimp only [Option.isNone] at hwChain; rw [hwChain]
    refine ⟨fun _ => ?_, Bool.noConfusion⟩
    simp only [encodeOptMessage, List.append_nil] at hk
    exact pq_conseq (by sep_perm) hk
  | some ch =>
    dsimp only [Option.isNone] at hwChain; rw [hwChain]
    refine ⟨Bool.noConfusion, fun _ => ?_⟩
    dsimp only [OptChainPBOwn, encodeOptMessage] at hfit hk ⊢
    have hch_len := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hch_ge2 := encodeMessage_len_ge_two ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
    have hcap63 := hvf.2.1
    open_vec_push bufPtr cap hvf curBs
    pq_enter; pq_steps
    close_vec_byte curBs, 0x12#8, hvf
    pq_call_enc (deps.fnSpec_encLen_19 (selfPtr + 0x30#64) ch)
    · pq_steps
      pq_call_var deps, (BitVec.ofNat 64 (ChainPB.encodedLen ch)), (ab 0 + 12#64), bufPtr, cap, (curBs ++ [0x12#8])
      · set cur1 := (curBs ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
        have hch_msg : curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch =
            cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
              encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params := by
          have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := encodeKey_2_lenDelim
          unfold encodeMessage; rw [hk2]
          change curBs ++ ([0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch)) ++
            (encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch ++
              encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)) = _
          simp only [cur1, List.append_assoc]
        have hch_fit : (curBs ++ encodeMessage ChainPB.encodeRaw 2#32 ch).length ≤ cap := by
          rw [List.length_append]; exact hfit
        dsimp only [ChainPBOwn]
        pq_exists lCap; pq_exists lBuf; pq_pure_left hlP
        have ha38 : (selfPtr + 0x30#64) + 8#64 = selfPtr + 0x38#64 := by rw [BitVec.add_assoc]; rfl
        have ha40 : (selfPtr + 0x30#64) + 0x10#64 = selfPtr + 0x40#64 := by rw [BitVec.add_assoc]; rfl
        have ha48 : (selfPtr + 0x30#64) + 0x18#64 = selfPtr + 0x48#64 := by rw [BitVec.add_assoc]; rfl
        have ha60 : (selfPtr + 0x30#64) + 0x30#64 = selfPtr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
        have ha68 : (selfPtr + 0x30#64) + 0x38#64 = selfPtr + 0x68#64 := by rw [BitVec.add_assoc]; rfl
        have ha70 : (selfPtr + 0x30#64) + 0x40#64 = selfPtr + 0x70#64 := by rw [BitVec.add_assoc]; rfl
        have ha7c : (selfPtr + 0x30#64) + 0x4c#64 = selfPtr + 0x7c#64 := by rw [BitVec.add_assoc]; rfl
        rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
        let linksMem : SepProp :=
          if lCap = 0 then emp
          else ChainEpochPBSliceOwn m.Block lBuf dq ch.links ∗
            (if dq = .full then
              ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
              m.Block lBuf (lCap * 112)
             else emp)
        have hpack_ch :
            (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
              ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
              ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
              linksMem ∗
              SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
              ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
              ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
              OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
              ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) ⊢
            ChainPBOwn m.Block (selfPtr + 0x30#64) dq ch := by
          dsimp only [ChainPBOwn, linksMem]
          rw [ha38, ha40, ha48, ha60, ha68, ha70, ha7c]
          refine Entails.trans (pure_sepConj_intro_left hlP Entails.rfl) ?_
          refine Entails.trans (sepExists_intro (fun b =>
            ⌜(selfPtr + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ lCap ∧ lCap * 112 < 2 ^ 63 ∧
              b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + lCap * 112 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
            ptsToU64 (selfPtr + 0x38#64) dq b ∗
            ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
            (if lCap = 0 then emp else ChainEpochPBSliceOwn m.Block b dq ch.links ∗
              if dq = .full then ptsToUninit (b + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗ m.Block b (lCap * 112) else emp) ∗
            SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
            ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
            OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
            ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) lBuf) ?_
          exact sepExists_intro (fun c => ∃ₛ b,
            ⌜(selfPtr + 0x30#64).toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ c ∧ c * 112 < 2 ^ 63 ∧
              b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + c * 112 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 c) ∗
            ptsToU64 (selfPtr + 0x38#64) dq b ∗
            ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
            (if c = 0 then emp else ChainEpochPBSliceOwn m.Block b dq ch.links ∗
              if dq = .full then ptsToUninit (b + BitVec.ofNat 64 (ch.links.length * 112)) ((c - ch.links.length) * 112) ∗ m.Block b (c * 112) else emp) ∗
            SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
            ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
            ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
            OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
            ptsToU32 (selfPtr + 0x7c#64) dq ch.direction) lCap
        -- B82: ch.params (field 6)
        have hb82 : ∀ (curP : List (BitVec 8)),
            curP = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
              encodeBytesField 4#32 ch.nextRoot ++ encodeUint64Field 5#32 ch.sendEpoch →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 82
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksMem ∗
                SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curP ∗ Frame) tailPost := by
          intro curP hcurP
          cases hpar : ch.params with
          | none =>
            dsimp only [OptChainParamsPBOwn]; pq_exists tail; pq_pure_left htp
            pq_enter; pq_steps
            rw [show ConditionHolds .NE (subPState 0#32 1#32) = true by decide]
            refine ⟨fun _ => ?_, Bool.noConfusion⟩
            have hpack_par : (ptsToU32 (selfPtr + 0x70#64) dq 0#32 ∗ ptsTo ((selfPtr + 0x70#64) + 4#64) dq tail) ⊢
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq none := by
              dsimp only [OptChainParamsPBOwn]; exact pack_ex_pure tail htp Entails.rfl
            pq_sep_rw [hpack_par]; rw [hpar] at hpack_ch; pq_sep_rw [hpack_ch]
            rw [hch_msg, ← hcurP, hpar] at hk; simp only [encodeOptMessage, List.append_nil] at hk
            exact pq_conseq (by sep_perm) hk
          | some p =>
            dsimp only [OptChainParamsPBOwn]; pq_pure_left htp
            have ha74 : (selfPtr + 0x70#64) + 4#64 = selfPtr + 0x74#64 := by rw [BitVec.add_assoc]; rfl
            have ha78 : (selfPtr + 0x70#64) + 8#64 = selfPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha74, ha78]
            pq_enter; pq_steps
            rw [show ConditionHolds .NE (subPState 1#32 1#32) = false by decide]
            refine ⟨Bool.noConfusion, fun _ => ?_⟩
            have hpair := ptsToU32_pair_eq_u64 (selfPtr + 0x74#64) dq p.maxJump p.maxOooKeys
            have ha78' : (selfPtr + 0x74#64) + 4#64 = selfPtr + 0x78#64 := by rw [BitVec.add_assoc]; rfl
            rw [ha78'] at hpair
            pq_sep_rw [Entails.of_eq hpair]
            pq_enter; pq_steps
            pq_call_cp deps, 6#32, p, (ab 0 + 12#64), bufPtr, cap, curP
            · pq_steps
              pq_sep_rw [Entails.of_eq hpair.symm]
              have hpack_par : (ptsToU32 (selfPtr + 0x70#64) dq 1#32 ∗
                  ptsToU32 (selfPtr + 0x74#64) dq p.maxJump ∗ ptsToU32 (selfPtr + 0x78#64) dq p.maxOooKeys) ⊢
                  OptChainParamsPBOwn (selfPtr + 0x70#64) dq (some p) := by
                dsimp only [OptChainParamsPBOwn]; rw [ha74, ha78]
                exact pure_sepConj_intro_left htp Entails.rfl
              pq_sep_rw [hpack_par]; rw [hpar] at hpack_ch; pq_sep_rw [hpack_ch]
              rw [hch_msg, ← hcurP, hpar] at hk; dsimp only [encodeOptMessage] at hk
              exact pq_conseq (by sep_perm) hk
            · exact ⟨by decide, by simpa using append32_trunc32 p.maxOooKeys p.maxJump,
                by simpa using append32_lsr32_trunc32 p.maxOooKeys p.maxJump,
                rfl, by decide, by decide, by
                  rw [hch_msg, ← hcurP, hpar] at hch_fit; dsimp only [encodeOptMessage] at hch_fit
                  rw [List.length_append] at hch_fit; exact hch_fit⟩
        -- B79: ch.sendEpoch (field 5, 0x28)
        have hb79 : ∀ (curSE : List (BitVec 8)),
            curSE = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++ encodeBytesField 4#32 ch.nextRoot →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 79
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksMem ∗
                SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curSE ∗ Frame) tailPost := by
          intro curSE hcurSE
          pq_enter; pq_steps; pq_branch_bv hse0
          · have hz : ch.sendEpoch = 0#64 := beq_iff_eq.mp hse0
            exact pq_conseq (by sep_perm)
              (hb82 curSE (by rw [hcurSE, hz, encodeUint64Field_zero, List.append_nil]))
          · have hne : ch.sendEpoch ≠ 0#64 := fun h => by rw [h] at hse0; simp at hse0
            have hse_eq : encodeUint64Field 5#32 ch.sendEpoch = [0x28#8] ++ encodeVarint ch.sendEpoch := by
              rw [encodeUint64Field_ne_zero 5#32 ch.sendEpoch hne, encodeKey_5_varint]
            have hse_fit : curSE.length + 1 + (encodeVarint ch.sendEpoch).length ≤ cap := by
              rw [hch_msg, ← hcurSE, hse_eq] at hch_fit
              simp only [List.length_append, List.length_singleton] at hch_fit; omega
            open_vec_push bufPtr cap hvf curSE
            pq_enter; pq_steps
            close_vec_byte curSE, 0x28#8, hvf
            pq_call_var deps, ch.sendEpoch, (ab 0 + 12#64), bufPtr, cap, (curSE ++ [0x28#8])
            · pq_steps
              exact pq_conseq (by sep_perm)
                (hb82 ((curSE ++ [0x28#8]) ++ encodeVarint ch.sendEpoch)
                  (by rw [hcurSE, hse_eq, List.append_assoc]))
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
        -- B75: ch.nextRoot (field 4, 0x22)
        have hb75 : ∀ (curNR : List (BitVec 8)),
            curNR = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 75
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksMem ∗
                SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curNR ∗ Frame) tailPost := by
          intro curNR hcurNR
          have ha50 : (selfPtr + 0x48#64) + 8#64 = selfPtr + 0x50#64 := by rw [BitVec.add_assoc]; rfl
          have ha58 : (selfPtr + 0x48#64) + 16#64 = selfPtr + 0x58#64 := by rw [BitVec.add_assoc]; rfl
          have hsplit_nr : SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot =
              (∃ₛ c, ∃ₛ p, ⌜(selfPtr + 0x48#64).toNat + 24 ≤ 2 ^ 64 ∧ ch.nextRoot.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
                ptsToU64 (selfPtr + 0x48#64) dq (BitVec.ofNat 64 c) ∗
                ptsToU64 (selfPtr + 0x50#64) dq p ∗
                ptsToU64 (selfPtr + 0x58#64) dq (BitVec.ofNat 64 ch.nextRoot.length) ∗
                (if c = 0 then emp else ptsTo p dq ch.nextRoot ∗
                  if dq = .full then ptsToUninit (p + BitVec.ofNat 64 ch.nextRoot.length) (c - ch.nextRoot.length) ∗ m.Block p c else emp)) := by
            unfold SpqrByteVecOwn; rw [ha50, ha58]
          rw [hsplit_nr]; pq_exists dC; pq_exists dP; pq_pure_left hdP
          have hrep_nr : (ptsToU64 (selfPtr + 0x48#64) dq (BitVec.ofNat 64 dC) ∗
              ptsToU64 (selfPtr + 0x50#64) dq dP ∗
              ptsToU64 (selfPtr + 0x58#64) dq (BitVec.ofNat 64 ch.nextRoot.length) ∗
              (if dC = 0 then emp else ptsTo dP dq ch.nextRoot ∗
                if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ch.nextRoot.length) (dC - ch.nextRoot.length) ∗ m.Block dP dC else emp)) ⊢
              SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot := by
            rw [← ha50, ← ha58]; exact pack_byteVec (block := m.Block) (dq := dq) hdP
          pq_enter; pq_steps; pq_branch_bv hnr0
          · have hlen0 : ch.nextRoot.length = 0 := by
              have ht := congrArg BitVec.toNat (beq_iff_eq.mp hnr0)
              simp only [BitVec.toNat_ofNat] at ht; omega
            have hnil : ch.nextRoot = [] := List.eq_nil_of_length_eq_zero hlen0
            pq_sep_rw [hrep_nr]
            exact pq_conseq (by sep_perm)
              (hb79 curNR (by rw [hcurNR, hnil, encodeBytesField_zero, List.append_nil]))
          · have hlen_nz : ch.nextRoot.length ≠ 0 := fun h => by rw [h] at hnr0; simp at hnr0
            have hbf := encodeBytesField_ne_zero 4#32 ch.nextRoot hlen_nz
            rw [encodeKey_4_lenDelim] at hbf
            have hbf_fit : curNR.length + 1 + (encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length + ch.nextRoot.length ≤ cap := by
              rw [hch_msg, ← hcurNR, hbf] at hch_fit
              simp only [List.length_append, List.length_singleton] at hch_fit; omega
            have hdC_nz : dC ≠ 0 := by omega
            have hite_v : (if dC = 0 then emp else ptsTo dP dq ch.nextRoot ∗
                if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ch.nextRoot.length) (dC - ch.nextRoot.length) ∗ m.Block dP dC else emp) =
                (ptsTo dP dq ch.nextRoot ∗
                  if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ch.nextRoot.length) (dC - ch.nextRoot.length) ∗ m.Block dP dC else emp) :=
              ite_eq_right (fun h => absurd h hdC_nz)
            rw [hite_v]
            open_vec_push bufPtr cap hvf curNR
            pq_enter; pq_steps
            close_vec_byte curNR, 0x22#8, hvf
            pq_call_var deps, (BitVec.ofNat 64 ch.nextRoot.length), (ab 0 + 12#64), bufPtr, cap, (curNR ++ [0x22#8])
            · set curNext := (curNR ++ [0x22#8]) ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)
              have hcurNext_len : curNext.length = curNR.length + 1 + (encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length := by
                simp only [curNext, List.length_append, List.length_singleton]
              pq_sep_rw [spqrByteVecCapOwn_drop_pure cap curNext (by omega)]
              pq_sep_rw [uninit_split_at bufPtr curNext.length ch.nextRoot.length cap (by omega) hvf.2.2.2]
              pq_steps
              rw [sub_hi_false (by omega) hcap63]; refine ⟨Bool.noConfusion, fun _ => ?_⟩
              have hlen_bv : (BitVec.ofNat 64 ch.nextRoot.length).toNat = ch.nextRoot.length :=
                bv64_len_toNat hdP.2.1 hdP.2.2.1
              pq_sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 curNext.length) ch.nextRoot.length ⊢
                ptsToUninit (bufPtr + BitVec.ofNat 64 curNext.length) (BitVec.ofNat 64 ch.nextRoot.length).toNat
                from by rw [hlen_bv]; exact Entails.rfl]
              pq_enter; pq_steps
              pq_call_cpy deps, ch.nextRoot
              · pq_steps
                pq_sep_rw [spqrByteVecCapOwn_close_slice curNext ch.nextRoot (by omega) hvf (by omega)]
                have hrep_nr' : (ptsToU64 (selfPtr + 0x48#64) dq (BitVec.ofNat 64 dC) ∗
                    ptsToU64 (selfPtr + 0x50#64) dq dP ∗
                    ptsToU64 (selfPtr + 0x58#64) dq (BitVec.ofNat 64 ch.nextRoot.length) ∗
                    (ptsTo dP dq ch.nextRoot ∗
                      if dq = .full then ptsToUninit (dP + BitVec.ofNat 64 ch.nextRoot.length) (dC - ch.nextRoot.length) ∗ m.Block dP dC else emp)) ⊢
                    SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot := by
                  rw [← hite_v]; exact hrep_nr
                pq_sep_rw [hrep_nr']
                exact pq_conseq (by sep_perm)
                  (hb79 (curNext ++ ch.nextRoot) (by simp only [curNext, hcurNR, hbf, List.append_assoc]))
              · exact ⟨hlen_bv.symm, bv64_dst_bound (Nat.pos_of_ne_zero hlen_nz) (by omega) hcap63 hvf.2.2.2,
                  by rw [hlen_bv]; omega⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
        -- B66: ch.links (field 3, 0x1a)
        have hb66 : ∀ (curL : List (BitVec 8)),
            curL = cur1 ++ encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 66
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksMem ∗
                SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curL ∗ Frame) tailPost := by
          intro curL hcurL
          pq_enter; pq_steps; pq_branch_bv hln0
          · have hlen0 : ch.links.length = 0 := by
              have ht := congrArg BitVec.toNat (beq_iff_eq.mp hln0)
              simp only [BitVec.toNat_ofNat] at ht; omega
            have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero hlen0
            exact pq_conseq (by sep_perm)
              (hb75 curL (by rw [hcurL, hnil]; simp [encodeRepeatedMessage]))
          · have hlen_nz : ch.links.length ≠ 0 := fun h => by rw [h] at hln0; simp at hln0
            cases hls : ch.links with
            | nil => exact absurd (by simp [hls]) hlen_nz
            | cons e rest =>
              have hlCap_nz : lCap ≠ 0 := by rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
              have hrem : (rest.length + 1) * 112 < 2 ^ 63 := by
                rw [hls] at hlP; simp only [List.length_cons] at hlP; omega
              have hlinks_eq : linksMem =
                  (ChainEpochPBOwn m.Block lBuf dq e ∗
                    ChainEpochPBSliceOwn m.Block (lBuf + 0x70#64) dq rest ∗
                    (if dq = .full then
                      ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
                      m.Block lBuf (lCap * 112)
                     else emp)) := by
                dsimp only [linksMem]; rw [ite_eq_right (fun h => absurd h hlCap_nz), hls]
                dsimp only [ChainEpochPBSliceOwn]; rw [sepConj_assoc]
              rw [hlinks_eq]
              pq_enter; pq_steps
              rw [show (e :: rest).length = rest.length + 1 by rfl]
              rw [bv64_mul_112_shl hrem]
              refine pq_conseq (by sep_perm)
                (b69_epoch_loop_ok deps (selfPtr := selfPtr) (outVecPtr := outVecPtr) (wInner := wInner)
                  hvf rest e lBuf curL
                  (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                    ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                    ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 (e :: rest).length) ∗
                    (if dq = .full then
                      ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
                      m.Block lBuf (lCap * 112)
                     else emp) ∗
                    SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                    ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                    ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                    OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                    ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗ Frame)
                  hrem
                  (by rw [hch_msg, ← hcurL, hls] at hch_fit; simp only [List.length_append] at hch_fit; omega) ?_)
              have hnext := hb75 (curL ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: rest))
                (by rw [hcurL, hls])
              rw [hlinks_eq, hls] at hnext
              rw [hls]
              exact pq_conseq (by sep_perm) hnext
        -- B63: ch.currentEpoch (field 2, 0x10)
        have hb63 : ∀ (curCE : List (BitVec 8)),
            curCE = cur1 ++ encodeInt32Field 1#32 ch.direction →
            PqEncWP (onExit := onExit) (pl := pl) ctx aSN ab post 63
              [.i64 selfPtr, .i64 wInner, .i64 outVecPtr, .i64 (selfPtr + 0x80#64)]
              (ptsToU64 (selfPtr + 0x30#64) dq (BitVec.ofNat 64 lCap) ∗
                ptsToU64 (selfPtr + 0x38#64) dq lBuf ∗
                ptsToU64 (selfPtr + 0x40#64) dq (BitVec.ofNat 64 ch.links.length) ∗
                linksMem ∗
                SpqrByteVecOwn m.Block (selfPtr + 0x48#64) dq ch.nextRoot ∗
                ptsToU64 (selfPtr + 0x60#64) dq ch.currentEpoch ∗
                ptsToU64 (selfPtr + 0x68#64) dq ch.sendEpoch ∗
                OptChainParamsPBOwn (selfPtr + 0x70#64) dq ch.params ∗
                ptsToU32 (selfPtr + 0x7c#64) dq ch.direction ∗
                SpqrByteVecCapOwn (ab 0 + 12#64) bufPtr cap curCE ∗ Frame) tailPost := by
          intro curCE hcurCE
          pq_enter; pq_steps; pq_branch_bv hce0
          · have hz : ch.currentEpoch = 0#64 := beq_iff_eq.mp hce0
            exact pq_conseq (by sep_perm)
              (hb66 curCE (by rw [hcurCE, hz, encodeUint64Field_zero, List.append_nil]))
          · have hne : ch.currentEpoch ≠ 0#64 := fun h => by rw [h] at hce0; simp at hce0
            have hce_eq : encodeUint64Field 2#32 ch.currentEpoch = [0x10#8] ++ encodeVarint ch.currentEpoch := by
              rw [encodeUint64Field_ne_zero 2#32 ch.currentEpoch hne, encodeKey_2_varint]
            have hce_fit : curCE.length + 1 + (encodeVarint ch.currentEpoch).length ≤ cap := by
              rw [hch_msg, ← hcurCE, hce_eq] at hch_fit
              simp only [List.length_append, List.length_singleton] at hch_fit; omega
            open_vec_push bufPtr cap hvf curCE
            pq_enter; pq_steps
            close_vec_byte curCE, 0x10#8, hvf
            pq_call_var deps, ch.currentEpoch, (ab 0 + 12#64), bufPtr, cap, (curCE ++ [0x10#8])
            · pq_steps
              exact pq_conseq (by sep_perm)
                (hb66 ((curCE ++ [0x10#8]) ++ encodeVarint ch.currentEpoch)
                  (by rw [hcurCE, hce_eq, List.append_assoc]))
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
        -- B60 epilogue: ch.direction (field 1, 0x08)
        pq_steps; rw [sext32_trunc32]; pq_branch_bv hdir0
        · have hz : ch.direction = 0#32 := beq_iff_eq.mp hdir0
          exact pq_conseq (by sep_perm)
            (hb63 cur1 (by rw [hz, encodeInt32Field_zero, List.append_nil]))
        · have hne : ch.direction ≠ 0#32 := fun h => by rw [h] at hdir0; simp at hdir0
          have hdir_eq : encodeInt32Field 1#32 ch.direction = [0x08#8] ++ encodeVarint (ch.direction.signExtend 64) := by
            rw [encodeInt32Field_ne_zero 1#32 ch.direction hne, encodeKey_1_varint]
          have hdir_fit : cur1.length + 1 + (encodeVarint (ch.direction.signExtend 64)).length ≤ cap := by
            rw [hch_msg, hdir_eq] at hch_fit
            simp only [List.length_append, List.length_singleton] at hch_fit; omega
          open_vec_push bufPtr cap hvf cur1
          pq_enter; pq_steps
          close_vec_byte cur1, 0x08#8, hvf
          pq_call_var deps, (ch.direction.signExtend 64), (ab 0 + 12#64), bufPtr, cap, (cur1 ++ [0x08#8])
          · pq_steps
            exact pq_conseq (by sep_perm)
              (hb63 ((cur1 ++ [0x08#8]) ++ encodeVarint (ch.direction.signExtend 64))
                (by rw [hdir_eq, List.append_assoc]))
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
      · exact ⟨rfl, rfl, by
          simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
          change curBs.length + 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodeRaw ch).length) ≤ cap
          omega⟩
    · exact ⟨rfl, by change (ChainPB.encodeRaw ch).length < 2 ^ 63; omega⟩

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecChain
