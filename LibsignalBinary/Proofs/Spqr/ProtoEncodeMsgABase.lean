/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarint

/-!
# SPQR v1.6.0 `prost::encoding::message::encode` Leaf A Base (`LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase`)

Shared hardware `CLZ` / wire-encoding / `SpqrByteVecCapOwn` helpers and 64-byte frame
invariants for `ProtoEncodeMsgA` and `Cli.SpqrSendMsgEncode*` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeBytesUncond encodeBytesField
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen bytesFieldEncodedLen
  varintLen_bounds hwVarintLen_eq_ofNat_varintLen
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn reaches_pull_pure_4)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom msgEncChainParamsAtom msgEncAuthenticatorAtom msgEncEpochDirectionAtom
  ProtoVarintCodeCtx ProtoEncodeCodeCtx reaches_pull_exists_4 SpqrByteVecCapOwn ptsTo_append_at
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (encodeVarint_len_pos bv64_ofNat_add_one)

/-! ## 1. Hardware `CLZ`, `Proto` Wire Identities, & Ownership Helpers -/

theorem ubfm_eq_true : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

private theorem countLeadingZeros_loop_eq_clzAuxRec (bv : BitVec 64) (n : Nat) (hn : n < 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros.loop bv (n + 1)) = bv.clzAuxRec n := by
  induction n with
  | zero =>
    unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_zero]; split <;> rfl
  | succ m ih =>
    unfold Arm64.countLeadingZeros.loop; rw [BitVec.clzAuxRec_succ]
    rw [show 64 - 1 - (m + 1) = 63 - (m + 1) by omega]
    split
    · rfl
    · exact ih (by omega)

theorem countLeadingZeros64_bitvec_eq_clz (bv : BitVec 64) :
    BitVec.ofNat 64 (Arm64.countLeadingZeros bv) = bv.clz := by
  rw [BitVec.clz_eq_clzAuxRec]; exact countLeadingZeros_loop_eq_clzAuxRec bv 63 (by decide)

private theorem zext32_or_one (v : BitVec 32) :
    BitVec.zeroExtend 64 (v ||| 1#32) = v.zeroExtend 64 ||| 1#64 := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_setWidth, BitVec.getElem_one,
    BitVec.getLsbD_or, BitVec.getLsbD_one]
  rfl

private theorem mov_w_eq (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 v)) =
      v.zeroExtend 64 := by
  congr 1; ext i hi; simp

private theorem bit_4294967297 : ∀ j : Fin 32, (4294967297#64)[j.val] = (1#32)[j.val] := by decide

private theorem orr_w_one_eq (v : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v ||| 4294967297#64)) =
      v.zeroExtend 64 ||| 1#64 := by
  rw [← zext32_or_one]; congr 1; ext i hi
  have h64 : i < 64 := by omega
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      decide_eq_true h64, Bool.true_and, BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_eq_getElem h64, bit_4294967297 ⟨i, hi⟩, BitVec.getElem_or]

private theorem bit_2_64 :
    ∀ j : Fin 32, (2#64)[j.val] = (WireType.lengthDelimited.toU32)[j.val] := by decide

theorem orr_tag_w_eq (tag : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) ||| BitVec.zeroExtend 64 (tag <<< 3))) =
      ((tag <<< 3) ||| WireType.lengthDelimited.toU32).zeroExtend 64 := by
  congr 1; ext i hi
  have h64 : i < 64 := by omega
  rw [BitVec.getElem_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true h64, decide_eq_true hi,
      Bool.true_and, Bool.true_and, Bool.true_and, BitVec.getLsbD_eq_getElem h64,
      BitVec.getLsbD_eq_getElem hi, bit_2_64 ⟨i, hi⟩, BitVec.getElem_or, Bool.or_comm]

theorem hw_u32_field_len_64 {v : BitVec 32} (hv : v ≠ 0#32) :
    ((((((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64) +
        (((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [hwVarintLen_eq_ofNat_varintLen]
  have hb := varintLen_bounds (v.zeroExtend 64)
  rw [bv64_ofNat_add_one (by omega)]; unfold u32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

theorem bv64_ofNat_add {a b : Nat} (_hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega
  simp only [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat]; omega

theorem hw_bytes_field_len {fbs : List (BitVec 8)} (hne : fbs ≠ [])
    (hlen : fbs.length < 2 ^ 63) :
    BitVec.ofNat 64 fbs.length +
      (((((BitVec.ofNat 64 fbs.length ||| 1#64).clz ^^^ 0x3f#64) +
         (((BitVec.ofNat 64 fbs.length ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) +
      1#64 = BitVec.ofNat 64 (bytesFieldEncodedLen fbs) := by
  rw [hwVarintLen_eq_ofNat_varintLen]
  have hb := varintLen_bounds (BitVec.ofNat 64 fbs.length)
  rw [bv64_ofNat_add (by omega), bv64_ofNat_add_one (by omega)]
  unfold bytesFieldEncodedLen
  simp only [List.isEmpty_eq_false_iff.mpr hne, Bool.false_eq_true, ↓reduceIte]; congr 1; omega

private theorem bv64_ofNat_eq_zero_iff {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = true ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht

theorem list_nil_of_bv64_len_eq_zero {l : List (BitVec 8)} (hl : l.length < 2 ^ 64)
    (h : (BitVec.ofNat 64 l.length == 0#64) = true) : l = [] :=
  List.eq_nil_iff_length_eq_zero.mpr ((bv64_ofNat_eq_zero_iff hl).mp h)

theorem list_ne_nil_of_bv64_len_ne_zero {l : List (BitVec 8)} (hl : l.length < 2 ^ 64)
    (h : (BitVec.ofNat 64 l.length == 0#64) = false) : l ≠ [] :=
  mt List.eq_nil_iff_length_eq_zero.mp (mt (bv64_ofNat_eq_zero_iff hl).mpr (by rw [h]; decide))

theorem bv64_rem_lt_false {cap used n : Nat} (hle : used + n ≤ cap) (hcap : cap < 2 ^ 63)
    (hlt : (BitVec.ofNat 64 cap - BitVec.ofNat 64 used) < BitVec.ofNat 64 n) : False := by
  rw [bv64_ofNat_sub (by omega) (by omega), BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hlt
  omega

private theorem bv64_toNat_add_lt {a b : Nat} (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat < 2 ^ 64 := by
  simp only [BitVec.toNat_ofNat]; omega

theorem adds_hs_false {a b : Nat} (hab : a + b < 2 ^ 64)
    (hhs : 2 ^ 64 ≤ (BitVec.ofNat 64 a).toNat + (BitVec.ofNat 64 b).toNat) : False := by
  have := bv64_toNat_add_lt hab; omega

theorem adds_lo_false {b : Nat} (hb : b < 2 ^ 64)
    (hlo : ¬ (0#64 : BitVec 64).toNat + (BitVec.ofNat 64 b).toNat < 2 ^ 64) : False :=
  hlo (bv64_toNat_add_lt (a := 0) (b := b) (by omega))

theorem bv64_dst_bound {bufPtr : BitVec 64} {used n cap : Nat}
    (hpos : 0 < n) (hle : used + n ≤ cap) (hcap : cap < 2 ^ 63) (hbd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (bufPtr + BitVec.ofNat 64 used).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
  have hu : used < 2 ^ 64 := by omega
  have hn : n < 2 ^ 64 := by omega
  have hbu : bufPtr.toNat + used < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hbu]
  omega

theorem bv64_len_toNat {fbs : List (BitVec 8)} {c : Nat} (hle : fbs.length ≤ c) (hc : c < 2 ^ 63) :
    (BitVec.ofNat 64 fbs.length).toNat = fbs.length := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem encodeKey_1_varint : encodeKey 1#32 .varint = [0x08#8] := by decide
theorem encodeKey_2_varint : encodeKey 2#32 .varint = [0x10#8] := by decide
theorem encodeKey_1_lenDelim : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
theorem encodeKey_2_lenDelim : encodeKey 2#32 .lengthDelimited = [0x12#8] := by decide
theorem encodeKey_3_lenDelim : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide

theorem encodeUint32Field_zero (tag : BitVec 32) : encodeUint32Field tag 0#32 = [] := rfl
theorem encodeUint32Field_ne_zero (tag v : BitVec 32) (hv : v ≠ 0#32) :
    encodeUint32Field tag v = encodeKey tag .varint ++ encodeVarint (v.zeroExtend 64) := by
  unfold encodeUint32Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem encodeBytesField_nil (tag : BitVec 32) : encodeBytesField tag [] = [] := rfl
theorem encodeBytesField_ne_nil (tag : BitVec 32) (v : List (BitVec 8)) (hv : v ≠ []) :
    encodeBytesField tag v =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 v.length) ++ v := by
  unfold encodeBytesField encodeBytesUncond; simp [List.isEmpty_eq_false_iff.mpr hv]

theorem bytesField_split {tag : BitVec 32} {fbs curBs : List (BitVec 8)} {k : BitVec 8} {rem cap : Nat}
    (hkey : encodeKey tag .lengthDelimited = [k]) (hne : fbs ≠ [])
    (hfit : curBs.length + (encodeBytesField tag fbs).length + rem ≤ cap) :
    0 < fbs.length ∧
    encodeBytesField tag fbs = [k] ++ encodeVarint (BitVec.ofNat 64 fbs.length) ++ fbs ∧
    curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 fbs.length)).length + fbs.length + rem ≤ cap := by
  have hpos := List.length_pos_iff.mpr hne
  have henc : encodeBytesField tag fbs = [k] ++ encodeVarint (BitVec.ofNat 64 fbs.length) ++ fbs := by
    rw [encodeBytesField_ne_nil tag fbs hne, hkey]
  have _ := encodeVarint_len_pos (BitVec.ofNat 64 fbs.length)
  refine ⟨hpos, henc, ?_⟩
  rw [henc, List.length_append, List.length_append, List.length_singleton] at hfit; omega

theorem ctx_encode_varint {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl := by
  refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx ProtoVarintCodeCtx; sep_cancel
theorem ctx_msg_enc_cp {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) : ctx ⊢ CodeAtomLoaded msgEncChainParamsAtom pl := by
  refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx; sep_cancel
theorem ctx_msg_enc_auth {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) : ctx ⊢ CodeAtomLoaded msgEncAuthenticatorAtom pl := by
  refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx; sep_cancel
theorem ctx_msg_enc_dir {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ ProtoEncodeCodeCtx pl) : ctx ⊢ CodeAtomLoaded msgEncEpochDirectionAtom pl := by
  refine Entails.trans hctx ?_; unfold ProtoEncodeCodeCtx; sep_cancel

abbrev VecCapFacts (vecPtr bufPtr : BitVec 64) (cap : Nat) : Prop :=
  vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

abbrev VecHdrFacts (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : Prop :=
  hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64

theorem reaches_pull_pure_4_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C X rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ (X ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((⌜P⌝ ∗ X) ∗ rest)) post :=
  Reaches.mono_pre (by sep_perm) (reaches_pull_pure_4 hk)

theorem reaches_extract_vecCapFacts {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {vecPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hk : VecCapFacts vecPtr bufPtr cap →
      Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs) post := by
  conv => arg 3; arg 2; arg 2; arg 2; unfold SpqrByteVecCapOwn
  refine reaches_pull_pure_4 fun ⟨hv24, hle, hc63, hbne, hbbd⟩ => ?_
  have hpack :
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap bs :=
    pure_sepConj_intro_left ⟨hv24, hle, hc63, hbne, hbbd⟩ Entails.rfl
  sep_rw [hpack]; exact Reaches.mono_pre (by sep_perm) (hk ⟨hv24, hc63, hbne, hbbd⟩)

theorem spqrByteVecCapOwn_drop_pure (cap : Nat) (curBs : List (BitVec 8)) (hpos : 0 < cap)
    {vecPtr bufPtr : BitVec 64} :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗
      ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) (cap - curBs.length) := by
  have hne : cap ≠ 0 := by omega
  unfold SpqrByteVecCapOwn; simp only [hne, ↓reduceIte]; apply pure_sepConj_elim_left; intro _; sep_perm

theorem spqrByteVecCapOwn_close_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (b : BitVec 8)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + 1#64) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full [b] ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ [b]) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩; have hne : cap ≠ 0 := by omega
  have hm := ptsTo_append_at bufPtr curBs [b] (by simp; omega)
  have hlen : (curBs ++ [b]).length = curBs.length + 1 := by simp
  rw [bv64_ofNat_add_one (by omega : curBs.length + 1 < 2 ^ 64), ← hlen]
  unfold SpqrByteVecCapOwn; simp only [hne, ↓reduceIte, hlen]
  refine pure_sepConj_intro_left ⟨hv24, hle, hc63, hbne, hbbd⟩ ?_; rw [← hm]; sep_perm

theorem spqrByteVecCapOwn_close_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs fbs : List (BitVec 8)) (hpos : 0 < cap)
    (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + fbs.length ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length + BitVec.ofNat 64 fbs.length) ∗
      ptsTo bufPtr .full curBs ∗ ptsTo (bufPtr + BitVec.ofNat 64 curBs.length) .full fbs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + fbs.length))
        (cap - (curBs.length + fbs.length))) ⊢
      SpqrByteVecCapOwn vecPtr bufPtr cap (curBs ++ fbs) := by
  rcases hvf with ⟨hv24, hc63, hbne, hbbd⟩; have hne : cap ≠ 0 := by omega
  have hm := ptsTo_append_at bufPtr curBs fbs (by omega)
  have hlen : (curBs ++ fbs).length = curBs.length + fbs.length := List.length_append
  rw [bv64_ofNat_add (by omega : curBs.length + fbs.length < 2 ^ 64), ← hlen]
  unfold SpqrByteVecCapOwn; simp only [hne, ↓reduceIte, hlen]
  refine pure_sepConj_intro_left ⟨hv24, hle, hc63, hbne, hbbd⟩ ?_; rw [← hm]; sep_perm

abbrev VecBody (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo bufPtr dq bs ∗
    (if dq = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
     else emp)

theorem vecBody_of_pos (block : BitVec 64 → Nat → SepProp) (bPtr : BitVec 64)
    (dq : Dfrac) (c : Nat) (fbs : List (BitVec 8)) (hpos : 0 < fbs.length) (hle : fbs.length ≤ c) :
    VecBody block bPtr dq c fbs =
      (ptsTo bPtr dq fbs ∗ (if dq = .full then
         ptsToUninit (bPtr + BitVec.ofNat 64 fbs.length) (c - fbs.length) ∗ block bPtr c
       else emp)) := by
  have hc : c ≠ 0 := by omega
  simp [VecBody, hc]

theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hpure : VecHdrFacts hdrPtr bufPtr cap bs) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      VecBody block bufPtr dq cap bs) ⊢ SpqrByteVecOwn block hdrPtr dq bs := by
  unfold SpqrByteVecOwn VecBody
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left hpure Entails.rfl

abbrev TwoVecFrame (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8)) : SepProp :=
  ptsToU64 msgPtr dq (BitVec.ofNat 64 cap1) ∗ ptsToU64 (msgPtr + 8#64) dq bufPtr1 ∗
  ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 v1.length) ∗ VecBody block bufPtr1 dq cap1 v1 ∗
  ptsToU64 (msgPtr + 24#64) dq (BitVec.ofNat 64 cap2) ∗ ptsToU64 (msgPtr + 32#64) dq bufPtr2 ∗
  ptsToU64 (msgPtr + 40#64) dq (BitVec.ofNat 64 v2.length) ∗ VecBody block bufPtr2 dq cap2 v2

theorem twoVec_pack (block : BitVec 64 → Nat → SepProp)
    (msgPtr bufPtr1 bufPtr2 : BitVec 64) (dq : Dfrac)
    (cap1 cap2 : Nat) (v1 v2 : List (BitVec 8))
    (hp1 : VecHdrFacts msgPtr bufPtr1 cap1 v1)
    (hp2 : VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 v2) :
    TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 ⊢
      SpqrByteVecOwn block msgPtr dq v1 ∗ SpqrByteVecOwn block (msgPtr + 24#64) dq v2 := by
  unfold TwoVecFrame
  rw [show msgPtr + 32#64 = msgPtr + 24#64 + 8#64 by rw [BitVec.add_assoc]; rfl,
      show msgPtr + 40#64 = msgPtr + 24#64 + 16#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [spqrByteVecOwn_pack block msgPtr bufPtr1 dq cap1 v1 hp1]
  sep_rw [spqrByteVecOwn_pack block (msgPtr + 24#64) bufPtr2 dq cap2 v2 hp2]
  sep_perm

theorem reaches_unpack_twoVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C extra : SepProp} {block : BitVec 64 → Nat → SepProp}
    {msgPtr vecPtr bufPtr : BitVec 64} {dq : Dfrac} {v1 v2 bs : List (BitVec 8)} {cap : Nat}
    {post : BitVec 64 → SepProp}
    (hk : ∀ cap1 bufPtr1 cap2 bufPtr2,
      VecHdrFacts msgPtr bufPtr1 cap1 v1 → VecHdrFacts (msgPtr + 24#64) bufPtr2 cap2 v2 →
      Reaches onExit pc
        (A ∗ B ∗ (C ∗ TwoVecFrame block msgPtr bufPtr1 bufPtr2 dq cap1 cap2 v1 v2 ∗ extra) ∗
          SpqrByteVecCapOwn vecPtr bufPtr cap bs) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ (SpqrByteVecOwn block msgPtr dq v1 ∗
        SpqrByteVecOwn block (msgPtr + 24#64) dq v2 ∗ extra ∗
        SpqrByteVecCapOwn vecPtr bufPtr cap bs)) post := by
  conv => arg 3; arg 2; arg 2; arg 2; arg 1; unfold SpqrByteVecOwn
  refine reaches_pull_exists_4 fun cap1 => reaches_pull_exists_4 fun bufPtr1 => ?_
  refine reaches_pull_pure_4_left fun hp1 => ?_
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    A ∗ B ∗ C ∗ (SpqrByteVecOwn block (msgPtr + 24#64) dq v2 ∗
      (ptsToU64 msgPtr dq (BitVec.ofNat 64 cap1) ∗ ptsToU64 (msgPtr + 8#64) dq bufPtr1 ∗
        ptsToU64 (msgPtr + 16#64) dq (BitVec.ofNat 64 v1.length) ∗
        VecBody block bufPtr1 dq cap1 v1 ∗ extra ∗ SpqrByteVecCapOwn vecPtr bufPtr cap bs))) ?_
  conv => arg 3; arg 2; arg 2; arg 2; arg 1; unfold SpqrByteVecOwn
  refine reaches_pull_exists_4 fun cap2 => reaches_pull_exists_4 fun bufPtr2 => ?_
  refine reaches_pull_pure_4_left fun hp2 => ?_
  rw [show msgPtr + 24#64 + 8#64 = msgPtr + 32#64 by rw [BitVec.add_assoc]; rfl,
      show msgPtr + 24#64 + 16#64 = msgPtr + 40#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by dsimp only [TwoVecFrame, VecBody]; sep_perm)
    (hk cap1 bufPtr1 cap2 bufPtr2 hp1 hp2)

/-! ## 2. Shared 64-Byte Frame Invariants (`StackFrame64`, `SavedRegs64`, `MsgPost112`) -/

abbrev StackFrame64 (rb : MachineRegs) : SepProp :=
  StackBelow (rb.sp - 64#64) 48 ∗
  ptsTo (rb.sp - 64#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 64#64 + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 64#64 + 32#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 64#64 + 48#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

abbrev SavedRegs64 (rb rCur : MachineRegs) : Prop :=
  rCur.sp = rb.sp - 64#64 ∧ CalleeSavedPreserved
    { rb with sp := rb.sp - 64#64, x19 := rCur.x19, x20 := rCur.x20,
              x21 := rCur.x21, x22 := rCur.x22, x23 := rCur.x23,
              x24 := rCur.x24, x29 := rCur.x29 } rCur

theorem savedRegs64_step {rb rCur rNext : MachineRegs} (hs : SavedRegs64 rb rCur)
    (hsp : rNext.sp = rb.sp - 64#64 := by rfl)
    (hnext : CalleeSavedPreserved
      { rCur with sp := rNext.sp, x19 := rNext.x19, x20 := rNext.x20,
                  x21 := rNext.x21, x22 := rNext.x22, x23 := rNext.x23,
                  x24 := rNext.x24, x29 := rNext.x29 } rNext := by exact {}) :
    SavedRegs64 rb rNext :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
    x29_eq := rfl, sp_eq := hsp,
    x25_eq := hnext.x25_eq.trans hs.2.x25_eq, x26_eq := hnext.x26_eq.trans hs.2.x26_eq,
    x27_eq := hnext.x27_eq.trans hs.2.x27_eq, x28_eq := hnext.x28_eq.trans hs.2.x28_eq,
    d8_eq := hnext.d8_eq.trans hs.2.d8_eq, d9_eq := hnext.d9_eq.trans hs.2.d9_eq,
    d10_eq := hnext.d10_eq.trans hs.2.d10_eq, d11_eq := hnext.d11_eq.trans hs.2.d11_eq,
    d12_eq := hnext.d12_eq.trans hs.2.d12_eq, d13_eq := hnext.d13_eq.trans hs.2.d13_eq,
    d14_eq := hnext.d14_eq.trans hs.2.d14_eq, d15_eq := hnext.d15_eq.trans hs.2.d15_eq }⟩

theorem savedRegs64_norm {rb rPrev rMid rRet rNorm : MachineRegs}
    (hs : SavedRegs64 rb rPrev) (hcall : CalleeSavedPreserved rMid rRet)
    (hmid : CalleeSavedPreserved
      { rPrev with sp := rMid.sp, x19 := rMid.x19, x20 := rMid.x20,
                   x21 := rMid.x21, x22 := rMid.x22, x23 := rMid.x23,
                   x24 := rMid.x24, x29 := rMid.x29 } rMid := by exact {})
    (hsp : rNorm.sp = rb.sp - 64#64 := by rfl)
    (hx25 : rNorm.x25 = rMid.x25 := by rfl) (hx26 : rNorm.x26 = rMid.x26 := by rfl)
    (hx27 : rNorm.x27 = rMid.x27 := by rfl) (hx28 : rNorm.x28 = rMid.x28 := by rfl)
    (hd8 : rNorm.simd.v8 = rRet.simd.v8 := by rfl) (hd9 : rNorm.simd.v9 = rRet.simd.v9 := by rfl)
    (hd10 : rNorm.simd.v10 = rRet.simd.v10 := by rfl) (hd11 : rNorm.simd.v11 = rRet.simd.v11 := by rfl)
    (hd12 : rNorm.simd.v12 = rRet.simd.v12 := by rfl) (hd13 : rNorm.simd.v13 = rRet.simd.v13 := by rfl)
    (hd14 : rNorm.simd.v14 = rRet.simd.v14 := by rfl) (hd15 : rNorm.simd.v15 = rRet.simd.v15 := by rfl) :
    SavedRegs64 rb rNorm :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
    x29_eq := rfl, sp_eq := hsp,
    x25_eq := hx25.trans (hmid.x25_eq.trans hs.2.x25_eq),
    x26_eq := hx26.trans (hmid.x26_eq.trans hs.2.x26_eq),
    x27_eq := hx27.trans (hmid.x27_eq.trans hs.2.x27_eq),
    x28_eq := hx28.trans (hmid.x28_eq.trans hs.2.x28_eq),
    d8_eq := (congrArg (BitVec.truncate 64) hd8).trans (hcall.d8_eq.trans (hmid.d8_eq.trans hs.2.d8_eq)),
    d9_eq := (congrArg (BitVec.truncate 64) hd9).trans (hcall.d9_eq.trans (hmid.d9_eq.trans hs.2.d9_eq)),
    d10_eq := (congrArg (BitVec.truncate 64) hd10).trans (hcall.d10_eq.trans (hmid.d10_eq.trans hs.2.d10_eq)),
    d11_eq := (congrArg (BitVec.truncate 64) hd11).trans (hcall.d11_eq.trans (hmid.d11_eq.trans hs.2.d11_eq)),
    d12_eq := (congrArg (BitVec.truncate 64) hd12).trans (hcall.d12_eq.trans (hmid.d12_eq.trans hs.2.d12_eq)),
    d13_eq := (congrArg (BitVec.truncate 64) hd13).trans (hcall.d13_eq.trans (hmid.d13_eq.trans hs.2.d13_eq)),
    d14_eq := (congrArg (BitVec.truncate 64) hd14).trans (hcall.d14_eq.trans (hmid.d14_eq.trans hs.2.d14_eq)),
    d15_eq := (congrArg (BitVec.truncate 64) hd15).trans (hcall.d15_eq.trans (hmid.d15_eq.trans hs.2.d15_eq)) }⟩

abbrev MsgPost112 (ownPred : SepProp) (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (outFull : List (BitVec 8)) (rb : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
    ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 112 ∗
    (ownPred ∗ SpqrByteVecCapOwn vecPtr bufPtr cap outFull)

end LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
