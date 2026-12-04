/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom

/-! # SPQR State Encoding Part 2: `VersionNegotiation` & `Chain` (`Cli.SpqrSendStateEncode2`)
Proves `step_vn_encode_1388_to_15e8_ok` and `step_chain_encode_15e8_to_1800_ok` in `spqrSendCoinsAtom` for
[LibsignalBinary](../../../README.md). -/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open Carbon (MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_uninit_of_full StackBelow regsOwn Reaches bupd_frame_r emp_sepConj sepConj_elim_left sepConj_mono_left
  sepConj_mono_right sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left)
open CryptoVerification.LibsignalSpqrV1 (ChainPB ChainEpochPB EpochDirectionPB ChainParamsPB VersionNegotiationPB)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeKey encodeUint64Field encodeInt32Field encodeBytesField
  encodeMessage encodeOptMessage encodeRepeatedMessage)
open CryptoVerification.SpqrV1.ProtoRepr (bytesFieldEncodedLen i32VarintFieldEncodedLen u32VarintFieldEncodedLen
  optChainParamsPBFieldEncodedLen optChainParamsPBFieldEncodedLen_some chainParamsPBEncodedLen
  versionNegotiationPBEncodedLen versionNegotiationPBEncodedLen_eq_proto)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (CliSpqrSendPlacement CliSpqrSendLoadedCtx spqrSendCoinsAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn EpochDirectionPBOwn OptEpochDirectionPBOwn ChainEpochPBOwn
  ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  reaches_pull_pure_4 reaches_perm_from_2nd)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (ptsToUninit_split2)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (bupd_rest)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30
  encodeMessage_length chainPB_encodedLen_eq_encode_length)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (u32_field_nonzero u32_maxjump_nonzero i32_field_zero i32_field_nonzero
  bytes_field_nonzero ofNat_add_eq cmn_one_ofNat_false reaches_peek_byteVec)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  bv64_cap_ne_len encodeVarint_len_pos uninit_split_at ratchet_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (VecElemTail ctx_memcpy_uninit_ok bv64_ofNat_eq_zero_iff
  bv64_ofNat_ne_zero_iff bv64_sub_lt_iff unpack_vec_elem vecElemTail_pos pack_vec_elem)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (VecCapFacts prostMsgEncodeChainParamsCapSpec_frameX16
  prostMsgEncodeChainParamsCapSpec_frameX30 prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30
  spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice encodeBytesField_nil msg_enc_chain_params_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeAuthDir (msg_enc_epoch_direction_cap_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeUc (encodeUint64Field_zero encodeUint64Field_nonzero encodeBytesField_pos)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
  liftSymOk liftAtomOk reaches_with_subAtom exit_subAtom encSub1388Atom encSub1388Atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase (SpqrSendEncodeMidLenDeps EncodeSavedRegs encodeSavedRegs_step ctx_spqr_send_code)

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000
attribute [local simp] prostEncodedLenSpec_frameX16 prostEncodedLenSpec_frameX30 prostEncodeVarintCapSpec_frameX16
  prostEncodeVarintCapSpec_frameX30 prostMsgEncodeChainParamsCapSpec_frameX16 prostMsgEncodeChainParamsCapSpec_frameX30
  prostMsgEncodeDynTagCapSpec_frameX16 prostMsgEncodeDynTagCapSpec_frameX30

/-! ## 1. Reusable Post-Call Register, Wire-Format, & Peek Helpers -/

@[expose] def SimdLowEq (a b : MachineRegs) : Prop :=
  a.simd.v8 = b.simd.v8 ∧ a.simd.v9 = b.simd.v9 ∧ a.simd.v10 = b.simd.v10 ∧ a.simd.v11 = b.simd.v11 ∧
  a.simd.v12 = b.simd.v12 ∧ a.simd.v13 = b.simd.v13 ∧ a.simd.v14 = b.simd.v14 ∧ a.simd.v15 = b.simd.v15
theorem simdCalleeSaved_of_lowEq {rb0 r1 r2 : MachineRegs} (h0 : SimdCalleeSaved rb0 r1) (h : SimdLowEq r2 r1) : SimdCalleeSaved rb0 r2 := by
  rcases h0 with ⟨d8, d9, d10, d11, d12, d13, d14, d15⟩; rcases h with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact ⟨s8 ▸ d8, s9 ▸ d9, s10 ▸ d10, s11 ▸ d11, s12 ▸ d12, s13 ▸ d13, s14 ▸ d14, s15 ▸ d15⟩
theorem encodeSavedRegs_post_call {rb0 rbEntry rBase rPre rRet r2 : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry rBase sretPtr) (hcs : CalleeSavedPreserved rPre rRet)
    (hsp : r2.sp = rb0.sp - 0x1f80#64 := by rfl) (hx19 : r2.x19 = rBase.x19 := by rfl) (hx21 : r2.x21 = rBase.x21 := by rfl)
    (hx23 : r2.x23 = rBase.x23 := by rfl) (hx28 : r2.x28 = rBase.x28 := by rfl) (hx29 : r2.x29 = rBase.x29 := by rfl)
    (hp : SimdLowEq rPre rBase := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hr : SimdLowEq r2 rRet := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : EncodeSavedRegs rb0 rbEntry r2 sretPtr :=
  ⟨hsp, hx19.trans hs.2.1, hx21.trans hs.2.2.1, hx23.trans hs.2.2.2.1, hx28.trans hs.2.2.2.2.1, hx29.trans hs.2.2.2.2.2.1,
    simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 hp) hcs) hr⟩
theorem encodeSavedRegs_post_call2 {rb0 rbEntry rBase rP1 rR1 rP2 rR2 r2 : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry rBase sretPtr) (hcs1 : CalleeSavedPreserved rP1 rR1) (hcs2 : CalleeSavedPreserved rP2 rR2)
    (hsp : r2.sp = rb0.sp - 0x1f80#64 := by rfl) (hx19 : r2.x19 = rBase.x19 := by rfl) (hx21 : r2.x21 = rBase.x21 := by rfl)
    (hx23 : r2.x23 = rBase.x23 := by rfl) (hx28 : r2.x28 = rBase.x28 := by rfl) (hx29 : r2.x29 = rBase.x29 := by rfl)
    (hp1 : SimdLowEq rP1 rBase := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp2 : SimdLowEq rP2 rR1 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hr2 : SimdLowEq r2 rR2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : EncodeSavedRegs rb0 rbEntry r2 sretPtr :=
  ⟨hsp, hx19.trans hs.2.1, hx21.trans hs.2.2.1, hx23.trans hs.2.2.2.1, hx28.trans hs.2.2.2.2.1, hx29.trans hs.2.2.2.2.2.1,
    simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq
      (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 hp1) hcs1) hp2) hcs2) hr2⟩
theorem encodeSavedRegs_post_call3 {rb0 rbEntry rBase rP1 rR1 rP2 rR2 rP3 rR3 r2 : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry rBase sretPtr) (hcs1 : CalleeSavedPreserved rP1 rR1) (hcs2 : CalleeSavedPreserved rP2 rR2)
    (hcs3 : CalleeSavedPreserved rP3 rR3) (hsp : r2.sp = rb0.sp - 0x1f80#64 := by rfl) (hx19 : r2.x19 = rBase.x19 := by rfl)
    (hx21 : r2.x21 = rBase.x21 := by rfl) (hx23 : r2.x23 = rBase.x23 := by rfl)
    (hx28 : r2.x28 = rBase.x28 := by rfl) (hx29 : r2.x29 = rBase.x29 := by rfl)
    (hp1 : SimdLowEq rP1 rBase := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp2 : SimdLowEq rP2 rR1 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hp3 : SimdLowEq rP3 rR2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hr3 : SimdLowEq r2 rR3 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) : EncodeSavedRegs rb0 rbEntry r2 sretPtr :=
  ⟨hsp, hx19.trans hs.2.1, hx21.trans hs.2.2.1, hx23.trans hs.2.2.2.1, hx28.trans hs.2.2.2.2.1, hx29.trans hs.2.2.2.2.2.1,
    simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq
      (simdCalleeSaved_of_call (simdCalleeSaved_of_lowEq hs.2.2.2.2.2.2 hp1) hcs1) hp2) hcs2) hp3) hcs3) hr3⟩
theorem mov_strb_byte (w : BitVec 64) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 w)) = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem memcpy_bounds {bufPtr ptr : BitVec 64} {midLen n cap : Nat}
    (hfit : midLen + n ≤ cap) (hcap63 : cap < 2 ^ 63) (hn_pos : 1 ≤ n) (hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64) (hptrBd : ptr.toNat + n ≤ 2 ^ 64) :
    n = (BitVec.ofNat 64 n).toNat ∧ (bufPtr + BitVec.ofNat 64 midLen).toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 ∧
      ptr.toNat + (BitVec.ofNat 64 n).toNat ≤ 2 ^ 64 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : midLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bufPtr.toNat + midLen < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact ⟨rfl, by omega, by omega⟩
private theorem spqrByteVecCapOwn_close_first_byte {vecPtr bufPtr : BitVec 64} {cap : Nat} (b : BitVec 8) (hvf : VecCapFacts vecPtr bufPtr cap) (hpos : 1 ≤ cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 1#64 ∗ ptsTo bufPtr .full [b] ∗ ptsToUninit (bufPtr + 1#64) (cap - 1)) ⊢ SpqrByteVecCapOwn vecPtr bufPtr cap [b] := by
  have hc := spqrByteVecCapOwn_close_byte [] b hvf (by simp; exact hpos)
  simp only [List.length_nil, Nat.zero_add, ptsTo_nil, emp_sepConj, List.nil_append] at hc
  rwa [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.zero_add, BitVec.add_zero] at hc
private theorem repack_optChainParams_none (p : BitVec 64) (tail : List (BitVec 8)) (hbd : p.toNat + 0x0c ≤ 2 ^ 64 ∧ tail.length = 8) :
    (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) ⊢ OptChainParamsPBOwn p .full none := by
  unfold OptChainParamsPBOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)
private theorem repack_optChainParams_some (p : BitVec 64) (cp : ChainParamsPB) (hbd : p.toNat + 0x0c ≤ 2 ^ 64) :
    (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full cp.maxJump ∗ ptsToU32 (p + 8#64) .full cp.maxOooKeys) ⊢ OptChainParamsPBOwn p .full (some cp) := by
  unfold OptChainParamsPBOwn; dsimp only; exact pure_sepConj_intro_left hbd (by sep_perm)
theorem i32_sext_trunc (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem encodeInt32Field_zero {tag v : BitVec 32} (h : v = 0#32) : encodeInt32Field tag v = [] := by simp [encodeInt32Field, h]
theorem encodeInt32Field_ne (tag v : BitVec 32) (kb : BitVec 8) (hk : encodeKey tag .varint = [kb]) (h : v ≠ 0#32) :
    encodeInt32Field tag v = [kb] ++ encodeVarint (v.signExtend 64) := by simp [encodeInt32Field, h, hk]
theorem encodeUint64Field_ne (tag : BitVec 32) (v : BitVec 64) (kb : BitVec 8) (hk : encodeKey tag .varint = [kb]) (h : v ≠ 0#64) :
    encodeUint64Field tag v = [kb] ++ encodeVarint v := by rw [encodeUint64Field_nonzero h, hk]
theorem encodeMessage_pos {M : Type} (f : M → List (BitVec 8)) (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    1 ≤ (encodeMessage f tag m).length := by
  rw [encodeMessage_length f tag m htag]; have := encodeVarint_len_pos (BitVec.ofNat 64 (f m).length); omega

private theorem stride112_init {n : Nat} (hn : n * 112 < 2 ^ 63) : (BitVec.ofNat 64 n <<< 7) - (BitVec.ofNat 64 n <<< 4) = BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n * 2 ^ 4 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n * 2 ^ 7 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n * 112 < 2 ^ 64),
    show 2 ^ 64 - n * 2 ^ 4 + n * 2 ^ 7 = 2 ^ 64 + n * 112 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n * 112 < 2 ^ 64)]

private theorem stride112_step {n : Nat} (hn : (n + 1) * 112 < 2 ^ 63) : BitVec.ofNat 64 ((n + 1) * 112) - 112#64 = BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (n + 1) * 112 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n * 112 < 2 ^ 64),
    show 2 ^ 64 - 112 % 2 ^ 64 + (n + 1) * 112 = 2 ^ 64 + n * 112 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n * 112 < 2 ^ 64)]
private theorem stride112_ne_112 {n : Nat} (hn : (n + 2) * 112 < 2 ^ 63) : BitVec.ofNat 64 ((n + 2) * 112) ≠ 112#64 := by
  intro h; have hnat := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (n + 2) * 112 < 2 ^ 64)] at hnat; change (n + 2) * 112 = 112 at hnat; omega
private theorem ptr_step112_bound {ptr : BitVec 64} {n : Nat} (h : ptr.toNat + (n + 2) * 112 ≤ 2 ^ 64) :
    (ptr + 0x70#64).toNat + (n + 1) * 112 ≤ 2 ^ 64 := by
  have := ptr.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 112 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + 112 < 2 ^ 64)]; omega

theorem reaches_peek_optEpochDir_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB) {post : BitVec 64 → SepProp} (hperm : P ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; cases opt with
  | none =>
    unfold OptEpochDirectionPBOwn; dsimp only; rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun tail => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗ (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => hk vecNoneNicheWord _ (by simp [vecNoneNicheWord])
        (by unfold OptEpochDirectionPBOwn; dsimp only; refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hbd (by sep_perm)))
  | some ed =>
    unfold OptEpochDirectionPBOwn; dsimp only [EpochDirectionPBOwn]; rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun pad => Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗ (SpqrByteVecOwn block p dq ed.next ∗
        (SpqrByteVecOwn block (p + 0x18#64) dq ed.prev ∗ ptsToU32 (p + 0x30#64) dq ed.ctr ∗ ptsTo (p + 0x34#64) dq pad) ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => reaches_peek_byteVec p dq ed.next (by sep_frame; exact Entails.rfl)
        fun cap restVec hcap63 hrepackVec => Reaches.mono_pre (by sep_perm) (hk (BitVec.ofNat 64 cap)
          (restVec ∗ SpqrByteVecOwn block (p + 0x18#64) dq ed.prev ∗ ptsToU32 (p + 0x30#64) dq ed.ctr ∗ ptsTo (p + 0x34#64) dq pad)
          (by simp only [reduceCtorEq, iff_false]; exact cmn_one_ofNat_false hcap63) ?_))
    unfold OptEpochDirectionPBOwn; dsimp only [EpochDirectionPBOwn]; refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left hbd ?_; sep_rw [hrepackVec]; sep_perm

set_option hygiene false in
local macro "step_varint_1388" eqOff:num "," callOff:num "," curBs:term "," tagByte:term "," valExpr:term "," hfitV:term : tactic => `(tactic| (
  have _hv := hno_ven encSub1388Atom.id $callOff; have _hv_pos := encodeVarint_len_pos $valExpr
  have _hfit_call : ($curBs).length + 1 + (encodeVarint $valExpr).length ≤ cap := $hfitV
  have _hbs_lt : ($curBs).length < cap := by omega
  sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to $eqOff; sym_branch hbeq_v
  { exact False.elim (bv64_cap_ne_len _hbs_lt hcap63 hbeq_v) }
  rw [uninit_split_at bufPtr ($curBs).length 1 cap (by omega) hbufBd]; sym_steps to $callOff
  rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte hvf (by omega)]
  sym_call (liftAtomOk encSub1388Atom 0x1388
    (ratchet_encode_varint_cap_atom_ok $valExpr (sp + 0x590#64) bufPtr cap ($curBs ++ [$tagByte]) hctx))))

set_option hygiene false in
local macro "step_memcpy_1388" hiOff:num "," mcOff:num "," endOff:num ","
    midBs:term "," elemBs:term "," ptrE:term "," capE:term "," hfitM:term : tactic => `(tactic| (
  have _hvm := hno_ven encSub1388Atom.id $mcOff
  sym_open_inv SpqrByteVecCapOwn as ⟨_, _hmid_le, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to $hiOff; sym_branch _hhi
  { exact False.elim ((by omega : ¬ cap < ($midBs).length + ($elemBs).length)
      ((bv64_sub_lt_iff (vlen := ($elemBs).length) _hmid_le hcap63 (by omega)).mp (by simpa using _hhi))) }
  rw [vecElemTail_pos block $ptrE .full $capE $elemBs (by omega),
    uninit_split_at bufPtr ($midBs).length ($elemBs).length cap $hfitM hbufBd]; sym_steps to $mcOff
  have _hpure_m := memcpy_bounds $hfitM hcap63 (by omega) hbufBd (by omega : ($ptrE).toNat + ($elemBs).length ≤ 2 ^ 64)
  sym_call (liftSymOk encSub1388Atom 0x1388 (ctx_memcpy_uninit_ok .full $elemBs hpl hctx))
  sym_open_inv as ⟨_⟩; sym_steps to $endOff))

/-! ## 2. `VersionNegotiationPB` Encoding (`0x1388..0x15e8` = `encSub1388Atom` `0x000..0x260`) -/

set_option maxHeartbeats 400000 in
theorem step_vn_encode_1388_to_15e8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (vn : VersionNegotiationPB) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
    (hx0 : rCur.x0 = bufPtr) (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 96 ≤ calleeStack) (hpos_cap : 1 ≤ cap) (hcap31 : cap < 2 ^ 31)
    (hfit : (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn)).length ≤ cap)
    (hk : ∀ rNext : MachineRegs, EncodeSavedRegs rb0 rb rNext sretPtr → rNext.x20 = rCur.x20 → rNext.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x15e8#64)
        (ctx ∗ regsOwn rNext ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn)) ∗
          OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full (some vn) ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1388#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap [] ∗ OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full (some vn) ∗ frame) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have _hsp_al : sp.toNat % 16 = 0 := by omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  have hvn_eq : encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn) = [10#8] ++
      (encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) ++ (encodeBytesField 1#32 vn.authKey ++
        (encodeInt32Field 2#32 vn.direction ++ (encodeInt32Field 3#32 vn.minVersion ++ encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams)))) := by
    have hk1 : encodeKey 1#32 .lengthDelimited = [10#8] := rfl
    simp only [encodeOptMessage, encodeMessage, VersionNegotiationPB.encodeRaw, hk1, List.append_assoc]
  have hraw_eq := (versionNegotiationPBEncodedLen_eq_proto vn).symm
  refine reaches_with_subAtom encSub1388Atom 0x1388 0 hcode encSub1388Atom_ok rfl ?_
  intro plSub ctxSub _hsub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have hr_sp : rCur.sp = sp := hs.1
  have hr0 : rCur = { rCur with sp := sp, x0 := bufPtr } := by cases rCur; subst hr_sp hx0; rfl
  (conv in regsOwn rCur => rw [hr0]); dsimp only [OptVersionNegotiationPBOwn]
  sym_open_inv VersionNegotiationPBOwn as ⟨padVn, hvn48, hpad4⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [unpack_vec_elem block (sp + 0x1260#64) .full vn.authKey]; sym_open_inv as ⟨capAk, ptrAk, hak24, hak_le, hcapAk63, ptrAkNe, ptrAkBd⟩
  have hak63 : vn.authKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hak_le hcapAk63
  sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
  have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
  simp only [hc0, ↓reduceIte, List.length_nil]; rw [uninit_split_at bufPtr 0 1 cap (by omega) hbufBd]
  simp only [Nat.zero_add, ptsTo_nil, emp_sepConj]; rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  sym_steps to 0x018; rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_first_byte 10#8 hvf hpos_cap]
  let akLen := bytesFieldEncodedLen vn.authKey; let dirLen := i32VarintFieldEncodedLen vn.direction; let mvLen := i32VarintFieldEncodedLen vn.minVersion
  let vnBase (r : MachineRegs) : Prop := EncodeSavedRegs rb0 rb r sretPtr ∧ r.x20 = rCur.x20 ∧ r.x26 = BitVec.ofNat 64 vn.authKey.length
  sym_frame_keep as fAk
  suffices h088 : ∀ r1, vnBase r1 → r1.x8 = BitVec.ofNat 64 akLen → Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x088#64) (ctxSub ∗ regsOwn r1 ∗ fAk) post by
    sym_branch hbr_ak <;> sym_steps to 0x088
    · have hnil := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (n := vn.authKey.length) (by omega)).mp (by simpa using hbr_ak))
      exact h088 _ ⟨encodeSavedRegs_step hs (hsp := hr_sp.symm), rfl, rfl⟩ (by simp [akLen, hnil, bytesFieldEncodedLen])
    · exact h088 _ ⟨encodeSavedRegs_step hs (hsp := hr_sp.symm), rfl, rfl⟩ (bytes_field_nonzero hbr_ak)
  rintro r1 ⟨hs1, hx20_1, hx26_1⟩ hx8_1; dsimp only [fAk]; have hsp1 : r1.sp = sp := hs1.1
  have hr1 : r1 = { r1 with sp := sp, x8 := BitVec.ofNat 64 akLen, x20 := rCur.x20, x26 := BitVec.ofNat 64 vn.authKey.length } := by
    cases r1; subst hsp1 hx8_1 hx20_1 hx26_1; rfl
  (conv in regsOwn r1 => rw [hr1]); sym_steps to 0x08c; sym_frame_keep as fDir
  suffices h0b4 : ∀ r2, vnBase r2 → r2.x25 = vn.direction.signExtend 64 → r2.x8 = BitVec.ofNat 64 akLen →
      r2.x9 = BitVec.ofNat 64 dirLen → Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x0b4#64) (ctxSub ∗ regsOwn r2 ∗ fDir) post by
    sym_branch hbr_dir <;> sym_steps to 0x0b4
    · exact h0b4 _ ⟨encodeSavedRegs_step hs1 (hsp := hsp1.symm), rfl, rfl⟩ rfl rfl (i32_field_zero hbr_dir).symm
    · exact h0b4 _ ⟨encodeSavedRegs_step hs1 (hsp := hsp1.symm), rfl, rfl⟩ rfl rfl (i32_field_nonzero hbr_dir)
  rintro r2 ⟨hs2, hx20_2, hx26_2⟩ hx25_2 hx8_2 hx9_2; dsimp only [fDir]; have hsp2 : r2.sp = sp := hs2.1
  have hr2 : r2 = { r2 with
      sp := sp, x8 := BitVec.ofNat 64 akLen, x9 := BitVec.ofNat 64 dirLen, x20 := rCur.x20,
      x25 := vn.direction.signExtend 64, x26 := BitVec.ofNat 64 vn.authKey.length } := by cases r2; subst hsp2 hx8_2 hx9_2 hx20_2 hx25_2 hx26_2; rfl
  (conv in regsOwn r2 => rw [hr2]); sym_steps to 0x0b8; sym_frame_keep as fMv
  suffices h0e0 : ∀ r3, vnBase r3 → r3.x24 = vn.minVersion.signExtend 64 → r3.x25 = vn.direction.signExtend 64 →
      r3.x8 = BitVec.ofNat 64 akLen → r3.x9 = BitVec.ofNat 64 dirLen → r3.x10 = BitVec.ofNat 64 mvLen →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x0e0#64) (ctxSub ∗ regsOwn r3 ∗ fMv) post by
    sym_branch hbr_mv <;> sym_steps to 0x0e0
    · exact h0e0 _ ⟨encodeSavedRegs_step hs2 (hsp := hsp2.symm), rfl, rfl⟩ rfl rfl rfl rfl (i32_field_zero hbr_mv).symm
    · exact h0e0 _ ⟨encodeSavedRegs_step hs2 (hsp := hsp2.symm), rfl, rfl⟩ rfl rfl rfl rfl (i32_field_nonzero hbr_mv)
  rintro r3 ⟨hs3, hx20_3, hx26_3⟩ hx24_3 hx25_3 hx8_3 hx9_3 hx10_3; dsimp only [fMv]; have hsp3 : r3.sp = sp := hs3.1
  have hr3 : r3 = { r3 with
      sp := sp, x8 := BitVec.ofNat 64 akLen, x9 := BitVec.ofNat 64 dirLen, x10 := BitVec.ofNat 64 mvLen, x20 := rCur.x20,
      x24 := vn.minVersion.signExtend 64, x25 := vn.direction.signExtend 64, x26 := BitVec.ofNat 64 vn.authKey.length } := by
    cases r3; subst hsp3 hx8_3 hx9_3 hx10_3 hx20_3 hx24_3 hx25_3 hx26_3; rfl
  (conv in regsOwn r3 => rw [hr3]); let cpTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  let vnTail : SepProp := OptChainParamsPBOwn (sp + 0x1278#64) .full vn.chainParams ∗
    ptsToU32 (sp + 0x1284#64) .full vn.direction ∗ ptsToU32 (sp + 0x1288#64) .full vn.minVersion ∗ ptsTo (sp + 0x128c#64) .full padVn ∗ frame
  suffices h150 : ∀ r4, vnBase r4 → r4.x22 = cpTag.zeroExtend 64 → r4.x24 = vn.minVersion.signExtend 64 →
      r4.x25 = vn.direction.signExtend 64 → r4.x8 = BitVec.ofNat 64 akLen → r4.x9 = BitVec.ofNat 64 dirLen →
      r4.x10 = BitVec.ofNat 64 mvLen → r4.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x150#64)
        (ctxSub ∗ regsOwn r4 ∗ StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap [10#8] ∗ ptsToU64 (sp + 0x1260#64) .full (BitVec.ofNat 64 capAk) ∗
          ptsToU64 (sp + 0x1268#64) .full ptrAk ∗ ptsToU64 (sp + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
          VecElemTail block ptrAk .full capAk vn.authKey ∗ vnTail) post by
    cases hcp : vn.chainParams with
    | none =>
      unfold OptChainParamsPBOwn; dsimp only; sym_open_inv as ⟨tailCp, hcp12, hcp8⟩; sym_steps to 0x150
      have hrepack := repack_optChainParams_none (sp + 0x1278#64) tailCp ⟨hcp12, hcp8⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack ⊢
      refine reaches_perm_from_2nd (h150 _ ⟨encodeSavedRegs_step hs3 (hsp := hsp3.symm), rfl, rfl⟩
        (by simp [cpTag, hcp]) rfl rfl rfl rfl rfl (by simp [hcp, optChainParamsPBFieldEncodedLen])) ?_
      dsimp only [vnTail]; rw [hcp]; sep_rw [hrepack]; sep_perm
    | some cp =>
      unfold OptChainParamsPBOwn; dsimp only; sym_open_inv as ⟨hcp12⟩; sym_steps to 0x0f4; sym_frame_keep as fCp1
      suffices h124 : ∀ r3b, vnBase r3b → r3b.x22 = (1#32 : BitVec 32).zeroExtend 64 →
          r3b.x24 = vn.minVersion.signExtend 64 → r3b.x25 = vn.direction.signExtend 64 →
          r3b.x8 = BitVec.ofNat 64 akLen → r3b.x9 = BitVec.ofNat 64 dirLen → r3b.x10 = BitVec.ofNat 64 mvLen →
          r3b.x11 = BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen cp.maxJump) → r3b.x12 = cp.maxOooKeys.zeroExtend 64 →
          Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x124#64) (ctxSub ∗ regsOwn r3b ∗ fCp1) post by
        sym_branch hbr_mj <;> sym_steps to 0x124
        · exact h124 _ ⟨encodeSavedRegs_step hs3 (hsp := hsp3.symm), rfl, rfl⟩ rfl rfl rfl rfl rfl rfl
            (by simp [(by simpa using hbr_mj : cp.maxJump = 0#32), u32VarintFieldEncodedLen]) rfl
        · exact h124 _ ⟨encodeSavedRegs_step hs3 (hsp := hsp3.symm), rfl, rfl⟩ rfl rfl rfl rfl rfl rfl (u32_maxjump_nonzero (by simpa using hbr_mj)) rfl
      rintro r3b ⟨hs3b, hx20_b, hx26_b⟩ hx22_b hx24_b hx25_b hx8_b hx9_b hx10_b hx11_b hx12_b; dsimp only [fCp1]; have hsp3b : r3b.sp = sp := hs3b.1
      have hr3b : r3b = { r3b with
          sp := sp, x8 := BitVec.ofNat 64 akLen, x9 := BitVec.ofNat 64 dirLen, x10 := BitVec.ofNat 64 mvLen,
          x11 := BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen cp.maxJump), x12 := cp.maxOooKeys.zeroExtend 64, x20 := rCur.x20,
          x22 := (1#32 : BitVec 32).zeroExtend 64, x24 := vn.minVersion.signExtend 64, x25 := vn.direction.signExtend 64,
          x26 := BitVec.ofNat 64 vn.authKey.length } := by cases r3b; subst hsp3b hx8_b hx9_b hx10_b hx11_b hx12_b hx20_b hx22_b hx24_b hx25_b hx26_b; rfl
      (conv in regsOwn r3b => rw [hr3b]); sym_steps to 0x124
      have hrepackCp := repack_optChainParams_some (sp + 0x1278#64) cp hcp12; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackCp
      sym_branch hbr_mo <;> sym_steps to 0x150
      · refine reaches_perm_from_2nd (h150 _ ⟨encodeSavedRegs_step hs3b (hsp := hsp3b.symm), rfl, rfl⟩ (by simp [cpTag, hcp]) rfl rfl rfl rfl rfl
          (by dsimp only; simp [hcp, optChainParamsPBFieldEncodedLen_some, chainParamsPBEncodedLen, (by simpa using hbr_mo : cp.maxOooKeys = 0#32), u32VarintFieldEncodedLen])) ?_
        dsimp only [vnTail]; rw [hcp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hrepackCp]; sep_perm
      · refine reaches_perm_from_2nd (h150 _ ⟨encodeSavedRegs_step hs3b (hsp := hsp3b.symm), rfl, rfl⟩ (by simp [cpTag, hcp]) rfl rfl rfl rfl rfl ?_) ?_
        · dsimp only; have hu := u32_field_nonzero (by simpa using hbr_mo); have hc : cp.maxOooKeys ≠ 0#32 := fun h0 => by simp [h0] at hbr_mo
          rw [show BitVec.ofNat 64 (1 + (2 + u32VarintFieldEncodedLen cp.maxJump)) = 1#64 + BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen cp.maxJump) by rw [← ofNat_add_eq],
            ← BitVec.add_assoc, hu, ofNat_add_eq, hcp, optChainParamsPBFieldEncodedLen_some, chainParamsPBEncodedLen]; congr 1; omega
        · dsimp only [vnTail]; rw [hcp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hrepackCp]; sep_perm
  rintro r4 ⟨hs4, hx20_4, hx26_4⟩ hx22_4 hx24_4 hx25_4 hx8_4 hx9_4 hx10_4 hx11_4; have hsp4 : r4.sp = sp := hs4.1
  have hr4 : r4 = { r4 with
      sp := sp, x8 := BitVec.ofNat 64 akLen, x9 := BitVec.ofNat 64 dirLen, x10 := BitVec.ofNat 64 mvLen,
      x11 := BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams), x20 := rCur.x20, x22 := cpTag.zeroExtend 64,
      x24 := vn.minVersion.signExtend 64, x25 := vn.direction.signExtend 64, x26 := BitVec.ofNat 64 vn.authKey.length } := by
    cases r4; subst hsp4 hx8_4 hx9_4 hx10_4 hx11_4 hx20_4 hx22_4 hx24_4 hx25_4 hx26_4; rfl
  (conv in regsOwn r4 => rw [hr4]); have _hv160 := hno_ven encSub1388Atom.id 0x160; sym_steps to 0x160
  have hx0_vnlen : (BitVec.ofNat 64 dirLen + BitVec.ofNat 64 akLen) + (BitVec.ofNat 64 mvLen + BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams)) =
      BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
    simp only [ofNat_add_eq]; change _ = BitVec.ofNat 64 vn.encodedLen; rw [← hraw_eq]; unfold versionNegotiationPBEncodedLen; congr 1; omega
  (conv in regsOwn _ => rw [hx0_vnlen])
  have _hfit_hdr : ([10#8] : List (BitVec 8)).length + (encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)).length ≤ cap := by
    rw [hvn_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
  sym_call (liftAtomOk encSub1388Atom 0x1388 (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) (sp + 0x590#64) bufPtr cap [10#8] hctx))
  have hcs_v0 := hcs; generalize hbs0_def : [10#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length) = bsHdr
  let vnPre (cur : List (BitVec 8)) : SepProp := StackBelow sp calleeStack ∗ ptsToUninit sp 0x08 ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
    SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap cur ∗ SpqrByteVecOwn block (sp + 0x1260#64) .full vn.authKey ∗ vnTail
  suffices h1dc : ∀ r5, EncodeSavedRegs rb0 rb r5 sretPtr → r5.x20 = rCur.x20 → r5.x22 = cpTag.zeroExtend 64 →
      r5.x24 = vn.minVersion.signExtend 64 → r5.x25 = vn.direction.signExtend 64 →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x1dc#64) (ctxSub ∗ regsOwn r5 ∗ vnPre (bsHdr ++ encodeBytesField 1#32 vn.authKey)) post by
    have hpackAk := pack_vec_elem block (sp + 0x1260#64) ptrAk .full capAk vn.authKey hak24 hak_le hcapAk63 ptrAkNe ptrAkBd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackAk; sym_branch hcbz_ak
    · have hnil := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (n := vn.authKey.length) (by omega)).mp (by simpa using hcbz_ak))
      refine reaches_perm_from_2nd (h1dc _ (encodeSavedRegs_post_call hs4 hcs_v0) rfl rfl rfl rfl) ?_
      dsimp only [vnPre]; sep_rw [hpackAk]; simp only [hnil, encodeBytesField_nil, List.append_nil]; sep_perm
    · have hak_pos : 1 ≤ vn.authKey.length := (bv64_ofNat_ne_zero_iff (n := vn.authKey.length) (by omega)).mp (by simpa using hcbz_ak)
      have he1 : encodeBytesField 1#32 vn.authKey = [10#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length) ++ vn.authKey := by rw [encodeBytesField_pos hak_pos]; rfl
      rw [ptsToUninit_split2 sp 4 4 (by decide)]
      step_varint_1388 0x17c, 0x19c, bsHdr, 10#8, (BitVec.ofNat 64 vn.authKey.length),
        (by rw [← hbs0_def]; rw [hvn_eq, he1] at hfit; simp [List.length_append] at hfit ⊢; omega)
      have hcs_akv := hcs; generalize hmidAk_def : (bsHdr ++ [10#8]) ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length) = midAk
      have hmidAk_fit : midAk.length + vn.authKey.length ≤ cap := by
        rw [← hmidAk_def, ← hbs0_def]; rw [hvn_eq, he1] at hfit; simp [List.length_append] at hfit ⊢; omega
      step_memcpy_1388 0x1b0, 0x1c4, 0x1dc, midAk, vn.authKey, ptrAk, capAk, hmidAk_fit
      have hsp4_free : ptsToU32 (sp + 4#64) .full (BitVec.truncate 32 (cpTag.zeroExtend 64)) ⊢ |==> ptsToUninit (sp + 4#64) 4 := by
        simpa [ptsToU32] using ptsTo_uninit_of_full (sp + 4#64) (leBytes32 (BitVec.truncate 32 (cpTag.zeroExtend 64)))
      refine bupd_rest _ (hbupd := Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU32 (sp + 4#64) .full (BitVec.truncate 32 (cpTag.zeroExtend 64)) ∗ _)
        (Entails.trans (sepConj_mono_left _ hsp4_free) (bupd_frame_r _ _))) ?_
      have hcloseAk := spqrByteVecCapOwn_close_slice midAk vn.authKey hpos_cap hvf hmidAk_fit
      have htail_back := (vecElemTail_pos block ptrAk .full capAk vn.authKey (by omega)).symm
      have hmid_eq : midAk ++ vn.authKey = bsHdr ++ encodeBytesField 1#32 vn.authKey := by simp [← hmidAk_def, he1, List.append_assoc]
      refine reaches_perm_from_2nd (h1dc _ (encodeSavedRegs_post_call3 hs4 hcs_v0 hcs_akv hcs
        (hx28 := hs4.2.2.2.2.1.symm)) rfl rfl rfl rfl) ?_
      dsimp only [vnPre, ptsToU64]; rw [← hmid_eq, ptsToUninit_split2 sp 4 4 (by decide)]; sep_rw [hcloseAk, Entails.of_eq htail_back, hpackAk]; sep_perm
  intro r5 hs5 hx20_5 hx22_5 hx24_5 hx25_5; dsimp only [vnPre]; generalize hbs1_def : bsHdr ++ encodeBytesField 1#32 vn.authKey = bs1; have hsp5 : r5.sp = sp := hs5.1
  have hr5 : r5 = { r5 with sp := sp, x20 := rCur.x20, x22 := cpTag.zeroExtend 64, x24 := vn.minVersion.signExtend 64, x25 := vn.direction.signExtend 64 } := by
    cases r5; subst hsp5 hx20_5 hx22_5 hx24_5 hx25_5; rfl
  (conv in regsOwn r5 => rw [hr5])
  suffices h214 : ∀ r6, EncodeSavedRegs rb0 rb r6 sretPtr → r6.x20 = rCur.x20 → r6.x22 = cpTag.zeroExtend 64 → r6.x24 = vn.minVersion.signExtend 64 →
      r6.x25 = rb.x25 → Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x214#64) (ctxSub ∗ regsOwn r6 ∗ vnPre (bs1 ++ encodeInt32Field 2#32 vn.direction)) post by
    sym_steps to 0x1dc; sym_branch hcbz_dir <;> rw [i32_sext_trunc] at hcbz_dir
    · sym_steps to 0x214; exact reaches_perm_from_2nd (h214 _ (encodeSavedRegs_step hs5 (hsp := hsp5.symm)) rfl rfl rfl rfl)
        (by dsimp only [vnPre]; simp only [encodeInt32Field_zero (eq_of_beq hcbz_dir), List.append_nil]; sep_perm)
    · have he2 := encodeInt32Field_ne 2#32 vn.direction 16#8 rfl (fun h0 => by rw [h0] at hcbz_dir; simp at hcbz_dir)
      step_varint_1388 0x1ec, 0x20c, bs1, 16#8, (vn.direction.signExtend 64), (by rw [← hbs1_def, ← hbs0_def]; rw [hvn_eq, he2] at hfit; simp [List.length_append] at hfit ⊢; omega)
      sym_steps to 0x214; exact reaches_perm_from_2nd (h214 _ (encodeSavedRegs_post_call hs5 hcs) rfl rfl rfl rfl) (by dsimp only [vnPre]; simp only [he2, List.append_assoc]; sep_perm)
  intro r6 hs6 hx20_6 hx22_6 hx24_6 hx25_6; dsimp only [vnPre]; generalize hbs2_def : bs1 ++ encodeInt32Field 2#32 vn.direction = bs2; have hsp6 : r6.sp = sp := hs6.1
  have hr6 : r6 = { r6 with sp := sp, x20 := rCur.x20, x22 := cpTag.zeroExtend 64, x24 := vn.minVersion.signExtend 64, x25 := rb.x25 } := by
    cases r6; subst hsp6 hx20_6 hx22_6 hx24_6 hx25_6; rfl
  (conv in regsOwn r6 => rw [hr6])
  suffices h248 : ∀ r7, EncodeSavedRegs rb0 rb r7 sretPtr → r7.x20 = rCur.x20 → r7.x22 = cpTag.zeroExtend 64 → r7.x25 = rb.x25 →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x248#64) (ctxSub ∗ regsOwn r7 ∗ vnPre (bs2 ++ encodeInt32Field 3#32 vn.minVersion)) post by
    sym_steps to 0x214; sym_branch hcbz_mv <;> rw [i32_sext_trunc] at hcbz_mv
    · exact reaches_perm_from_2nd (h248 _ (encodeSavedRegs_step hs6 (hsp := hsp6.symm)) rfl rfl rfl)
        (by dsimp only [vnPre]; simp only [encodeInt32Field_zero (eq_of_beq hcbz_mv), List.append_nil]; sep_perm)
    · have he3 := encodeInt32Field_ne 3#32 vn.minVersion 24#8 rfl (fun h0 => by rw [h0] at hcbz_mv; simp at hcbz_mv)
      step_varint_1388 0x224, 0x244, bs2, 24#8, (vn.minVersion.signExtend 64), (by rw [← hbs2_def, ← hbs1_def, ← hbs0_def]; rw [hvn_eq, he3] at hfit; simp [List.length_append] at hfit ⊢; omega)
      exact reaches_perm_from_2nd (h248 _ (encodeSavedRegs_post_call hs6 hcs) rfl rfl rfl) (by dsimp only [vnPre]; simp only [he3, List.append_assoc]; sep_perm)
  intro r7 hs7 hx20_7 hx22_7 hx25_7; dsimp only [vnPre, vnTail]; generalize hbs3_def : bs2 ++ encodeInt32Field 3#32 vn.minVersion = bs3; have hsp7 : r7.sp = sp := hs7.1
  have hr7 : r7 = { r7 with sp := sp, x20 := rCur.x20, x22 := cpTag.zeroExtend 64, x25 := rb.x25 } := by cases r7; subst hsp7 hx20_7 hx22_7 hx25_7; rfl
  (conv in regsOwn r7 => rw [hr7])
  have hcloseVn : (SpqrByteVecOwn block (sp + 0x1260#64) .full vn.authKey ∗ OptChainParamsPBOwn (sp + 0x1278#64) .full vn.chainParams ∗
      ptsToU32 (sp + 0x1284#64) .full vn.direction ∗ ptsToU32 (sp + 0x1288#64) .full vn.minVersion ∗ ptsTo (sp + 0x128c#64) .full padVn) ⊢
      OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full (some vn) := by
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ padVn); exact pure_sepConj_intro_left ⟨hvn48, hpad4⟩ (by sep_perm)
  cases hcp : vn.chainParams with
  | none =>
    sym_steps to 0x248; sym_branch hcbz_cp
    · refine exit_subAtom 0x15e8#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl) ?_
      have hbs_fin : bs3 = encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn) := by
        rw [← hbs3_def, ← hbs2_def, ← hbs1_def, ← hbs0_def, hvn_eq, hcp]; simp [encodeOptMessage, List.append_assoc]
      rw [hcp] at hcloseVn; refine reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hs7 (hsp := hsp7.symm)) rfl rfl) (by rw [hbs_fin]; sep_rw [hcloseVn]; sep_perm)
    · exfalso; simp [cpTag, hcp] at hcbz_cp
  | some cp =>
    unfold OptChainParamsPBOwn; dsimp only; sym_open_inv as ⟨hcp12⟩; sym_steps to 0x248; sym_branch hcbz_cp
    · exfalso; simp [cpTag, hcp] at hcbz_cp
    · have _hv25c := hno_ven encSub1388Atom.id 0x25c; sym_steps to 0x25c
      have _hfit_cp : bs3.length + (encodeMessage ChainParamsPB.encodeRaw 4#32 cp).length ≤ cap := by
        rw [← hbs3_def, ← hbs2_def, ← hbs1_def, ← hbs0_def]; rw [hvn_eq, hcp] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
      sym_call (liftAtomOk encSub1388Atom 0x1388 (msg_enc_chain_params_cap_atom_ok 4#32 cp (sp + 0x590#64) bufPtr cap bs3 hpl hctx))
      refine exit_subAtom 0x15e8#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl) ?_
      have hrepackCp := repack_optChainParams_some (sp + 0x1278#64) cp hcp12; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackCp; rw [hcp] at hcloseVn
      have hbs_fin : bs3 ++ encodeMessage ChainParamsPB.encodeRaw 4#32 cp = encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some vn) := by
        rw [← hbs3_def, ← hbs2_def, ← hbs1_def, ← hbs0_def, hvn_eq, hcp]; simp [encodeOptMessage, List.append_assoc]
      refine reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call hs7 hcs) rfl rfl) ?_
      rw [hbs_fin]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hrepackCp, hcloseVn]; sep_perm

/-! ## 3. `Option ChainPB` Encoding (`0x15e8..0x1800` = `encSub1388Atom` `0x260..0x478`) -/

private theorem reaches_peek_optEpochDir_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C Regs R Frame : SepProp}
    {block : BitVec 64 → Nat → SepProp} (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB) {post : BitVec 64 → SepProp}
    (hperm : R ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ w rest, ((w + 1#64 == 0#64) = true ↔ opt = none) → ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      Reaches onExit pc (C ∗ Regs ∗ ptsToU64 p dq w ∗ rest ∗ Frame) post) : Reaches onExit pc (C ∗ Regs ∗ R) post :=
  reaches_peek_optEpochDir_word0 (Frame := C ∗ Regs ∗ Frame) p dq opt (Entails.trans (sepConj_mono_right C (sepConj_mono_right Regs hperm)) (by sep_perm))
    fun w rest hiff hrep => Reaches.mono_pre (by sep_perm) (hk w rest hiff hrep)

set_option hygiene false in
local macro "step_opt_epoch_dir" brOff:num "," callOff:num "," tagExpr:term "," dirPtr:term ","
    optDir:term "," curBs:term "," hsNone:term "," hfitOpt:term "," hkCont:term "," noneClose:tactic "," finishSome:tactic : tactic => `(tactic| (
  refine reaches_peek_optEpochDir_in_ctx $dirPtr .full $optDir (by sep_frame; exact Entails.rfl) fun _wD _restD _hwD_iff _hrepD => ?_
  sym_steps to $brOff; sym_branch _hbr_d
  · have _hd_none := _hwD_iff.mp _hbr_d; refine reaches_perm_from_2nd ($hkCont _ $hsNone rfl rfl rfl rfl) ?_; $noneClose
  · cases _hd_opt : $optDir with
    | none => exact False.elim (Bool.eq_false_iff.mp _hbr_d (_hwD_iff.mpr _hd_opt))
    | some _ed =>
      have _hvd := hno_ven encSub1388Atom.id $callOff; sym_steps to $callOff; rw [_hd_opt] at _hrepD
      refine Reaches.mono_pre (sepConj_mono_right ctxSub (sepConj_mono_right _
        (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ (ptsToU64 $dirPtr .full _wD ∗ _restD) ∗ _) (sepConj_mono_left _ _hrepD)))) ?_
      dsimp only [OptEpochDirectionPBOwn]
      have _hfit_d : ($curBs).length + (encodeMessage EpochDirectionPB.encodeRaw $tagExpr _ed).length ≤ cap := by
        have _hf := $hfitOpt; rw [_hd_opt] at _hf; simp [encodeOptMessage, List.length_append] at _hf ⊢; omega
      sym_call (liftAtomOk encSub1388Atom 0x1388 (msg_enc_epoch_direction_cap_atom_ok block $tagExpr $dirPtr (sp + 0x590#64) bufPtr .full _ed cap $curBs hpl hctx))
      $finishSome))

set_option maxHeartbeats 400000 in
private theorem chain_epoch_step_334_to_328 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rL : MachineRegs} {sretPtr bufPtr ptr remBytes v1W0 : BitVec 64} {cap calleeStack : Nat}
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hstack : 112 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hvf : VecCapFacts ((rb0.sp - 0x1f80#64) + 0x590#64) bufPtr cap) (e : ChainEpochPB) (curBs : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hsL : EncodeSavedRegs rb0 rb rL sretPtr) (hx20L : rL.x20 = v1W0) (hx22L : rL.x22 = remBytes) (hx24L : rL.x24 = ptr) (hx25L : rL.x25 = 26#64)
    (hfitE : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap) :
    let sp := rb0.sp - 0x1f80#64; let plSub := shiftAtomPl pl spqrSendCoinsAtom.id encSub1388Atom.id 0x1388
    let ctxSub := CodeAtomLoaded encSub1388Atom plSub ∗ ctx
    (∀ rR, EncodeSavedRegs rb0 rb rR sretPtr → rR.x20 = v1W0 → rR.x22 = remBytes → rR.x24 = ptr → rR.x25 = 26#64 →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x328#64) (ctxSub ∗ regsOwn rR ∗ StackBelow sp calleeStack ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗
        ChainEpochPBOwn block ptr .full e ∗ frame) post) →
    Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x334#64) (ctxSub ∗ regsOwn rL ∗ StackBelow sp calleeStack ∗
      SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap curBs ∗ ChainEpochPBOwn block ptr .full e ∗ frame) post := by
  intro sp plSub ctxSub hkStep
  have _ : SepPersistent ctxSub := inferInstance
  have hsub : ctxSub ⊢ CodeAtomLoaded encSub1388Atom plSub := sepConj_elim_left _ _
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have _hep_pos := encodeMessage_pos ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have hcap63 : cap < 2 ^ 63 := by omega
  have hc0 : cap ≠ 0 := by omega
  have hcur_lt : curBs.length < cap := by omega
  have hbufBd : bufPtr.toNat + cap ≤ 2 ^ 64 := hvf.2.2.2
  have he_len_eq := encodeMessage_length ChainEpochPB.encodeRaw 3#32 e ⟨by decide, by decide⟩
  have he_lt63 : e.encodedLen < 2 ^ 63 := by change (ChainEpochPB.encodeRaw e).length < 2 ^ 63; rw [he_len_eq] at hfitE; omega
  have he_eq : encodeMessage ChainEpochPB.encodeRaw 3#32 e = [26#8] ++ (encodeVarint (BitVec.ofNat 64 e.encodedLen) ++
      (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++ encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv)) := by
    have hk3 : encodeKey 3#32 .lengthDelimited = [26#8] := rfl
    simp only [encodeMessage, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw, hk3, List.append_assoc]
  have hspL : rL.sp = sp := hsL.1
  have hrL : rL = { rL with sp := sp, x20 := v1W0, x22 := remBytes, x24 := ptr, x25 := 26#64 } := by cases rL; subst hspL hx20L hx22L hx24L hx25L; rfl
  (conv in regsOwn rL => rw [hrL]); have _hv358 := hno_ven encSub1388Atom.id 0x358; have _hv360 := hno_ven encSub1388Atom.id 0x360
  sym_open_inv SpqrByteVecCapOwn as ⟨_, _, _, _, _⟩; simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x340; sym_branch hbeq_e
  · exact False.elim (bv64_cap_ne_len hcur_lt hcap63 hbeq_e)
  · rw [uninit_split_at bufPtr curBs.length 1 cap (by omega) hbufBd]; sym_steps to 0x358; sep_rw [spqrByteVecCapOwn_close_byte curBs 26#8 hvf (by omega)]
    sym_call (liftAtomOk encSub1388Atom 0x1388 (hlen_deps.enc_epoch ptr .full e)); refine reaches_pull_pure_4 fun hx0_ep => ?_
    have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_ep]); sym_steps to 0x360
    have _hfit_ev : curBs.length + 1 + (encodeVarint (BitVec.ofNat 64 e.encodedLen)).length ≤ cap := by rw [he_eq] at hfitE; simp [List.length_append] at hfitE ⊢; omega
    sym_call (liftAtomOk encSub1388Atom 0x1388 (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 e.encodedLen) (sp + 0x590#64) bufPtr cap (curBs ++ [26#8]) hctx))
    have hcs2 := hcs; generalize hbsE0_def : (curBs ++ [26#8]) ++ encodeVarint (BitVec.ofNat 64 e.encodedLen) = bsE0
    dsimp only [ChainEpochPBOwn]; sym_open_inv as ⟨hptr70⟩
    suffices h380 : ∀ rS, EncodeSavedRegs rb0 rb rS sretPtr → rS.x20 = v1W0 → rS.x22 = remBytes → rS.x24 = ptr → rS.x25 = 26#64 →
        Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x380#64) (ctxSub ∗ regsOwn rS ∗ StackBelow sp calleeStack ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bsE0 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) ∗
          OptEpochDirectionPBOwn block ptr .full e.send ∗ OptEpochDirectionPBOwn block (ptr + 0x38#64) .full e.recv ∗ frame) post by
      have hfS : bsE0.length + (encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send).length ≤ cap := by
        rw [← hbsE0_def]; rw [he_eq] at hfitE; simp [List.length_append] at hfitE ⊢; omega
      step_opt_epoch_dir 0x36c, 0x37c, 1#32, ptr, e.send, bsE0, (encodeSavedRegs_post_call2 hsL hcs1 hcs2), hfS, h380,
        (simp only [_hd_none, encodeOptMessage, List.append_nil]; rw [_hd_none] at _hrepD; sep_rw [_hrepD]; sep_perm),
        (refine reaches_perm_from_2nd (h380 _ (encodeSavedRegs_post_call3 hsL hcs1 hcs2 hcs) rfl rfl rfl rfl) ?_;
         rw [_hd_opt]; dsimp only [OptEpochDirectionPBOwn, encodeOptMessage]; sep_perm)
    intro rS hsS hx20S hx22S hx24S hx25S; generalize hbsE1_def : bsE0 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send = bsE1; have hspS : rS.sp = sp := hsS.1
    have hrS : rS = { rS with sp := sp, x20 := v1W0, x22 := remBytes, x24 := ptr, x25 := 26#64 } := by cases rS; subst hspS hx20S hx22S hx24S hx25S; rfl
    (conv in regsOwn rS => rw [hrS])
    have hbsE2_eq : bsE1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv = curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
      simp [← hbsE1_def, ← hbsE0_def, he_eq, List.append_assoc]
    have hpackEp : (OptEpochDirectionPBOwn block ptr .full e.send ∗ OptEpochDirectionPBOwn block (ptr + 0x38#64) .full e.recv) ⊢ ChainEpochPBOwn block ptr .full e :=
      pure_sepConj_intro_left hptr70 (by sep_perm)
    have hfR : bsE1.length + (encodeOptMessage EpochDirectionPB.encodeRaw 2#32 e.recv).length ≤ cap := by
      have hl := congrArg List.length hbsE2_eq; simp only [List.length_append] at hl; omega
    step_opt_epoch_dir 0x38c, 0x398, 2#32, (ptr + 0x38#64), e.recv, bsE1, (encodeSavedRegs_step hsS (hsp := hspS.symm)), hfR, hkStep,
      (rw [← hbsE2_eq, _hd_none]; simp only [encodeOptMessage, List.append_nil]; rw [_hd_none] at _hrepD hpackEp; sep_rw [_hrepD, hpackEp]; sep_perm),
      (sym_steps to 0x328; refine reaches_perm_from_2nd (hkStep _ (encodeSavedRegs_post_call hsS hcs) rfl rfl rfl rfl) ?_;
       rw [← hbsE2_eq, _hd_opt]; rw [_hd_opt] at hpackEp; dsimp only [OptEpochDirectionPBOwn] at hpackEp; dsimp only [encodeOptMessage]; sep_rw [hpackEp]; sep_perm)

set_option maxHeartbeats 400000 in
private theorem chain_links_encode_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block) (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hsp_al : (rb0.sp - 0x1f80#64).toNat % 16 = 0) (hstack : 112 ≤ calleeStack) (hcap31 : cap < 2 ^ 31)
    (hvf : VecCapFacts ((rb0.sp - 0x1f80#64) + 0x590#64) bufPtr cap) (es : List ChainEpochPB) :
    let sp := rb0.sp - 0x1f80#64; let plSub := shiftAtomPl pl spqrSendCoinsAtom.id encSub1388Atom.id 0x1388
    let ctxSub := CodeAtomLoaded encSub1388Atom plSub ∗ ctx
    ∀ (e : ChainEpochPB) (ptr : BitVec 64) (curBs : List (BitVec 8)) (rL : MachineRegs) (v1W0 : BitVec 64) (frame : SepProp) {post : BitVec 64 → SepProp},
      EncodeSavedRegs rb0 rb rL sretPtr → rL.x20 = v1W0 → rL.x22 = BitVec.ofNat 64 (((e :: es).length) * 112) → rL.x24 = ptr → rL.x25 = 26#64 →
      ((e :: es).length) * 112 < 2 ^ 63 → ptr.toNat + ((e :: es).length) * 112 ≤ 2 ^ 64 →
      curBs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: es)).length ≤ cap →
      (∀ rDone, EncodeSavedRegs rb0 rb rDone sretPtr → rDone.x20 = v1W0 →
        Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x3b4#64) (ctxSub ∗ regsOwn rDone ∗ StackBelow sp calleeStack ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (curBs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: es)) ∗
          ChainEpochPBSliceOwn block ptr .full (e :: es) ∗ frame) post) →
      Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x334#64) (ctxSub ∗ regsOwn rL ∗ StackBelow sp calleeStack ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap curBs ∗ ChainEpochPBSliceOwn block ptr .full (e :: es) ∗ frame) post := by
  intro sp plSub ctxSub; have _ : SepPersistent ctxSub := inferInstance
  have hsub : ctxSub ⊢ CodeAtomLoaded encSub1388Atom plSub := sepConj_elim_left _ _
  induction es with
  | nil =>
    intro e ptr curBs rL v1W0 frame post hsL hx20L hx22L hx24L hx25L _ _ hfitL hkDone
    have hnil_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 [e] = encodeMessage ChainEpochPB.encodeRaw 3#32 e := by simp [encodeRepeatedMessage]
    dsimp only [ChainEpochPBSliceOwn]
    refine reaches_perm_from_2nd (chain_epoch_step_334_to_328 hlen_deps hpl hctx hsp_al hstack hcap31 hvf
      e curBs (emp ∗ frame) hsL hx20L hx22L hx24L hx25L (by rwa [hnil_eq] at hfitL) ?_) (by sep_perm)
    intro rR hsR hx20R hx22R hx24R hx25R; have hspR : rR.sp = sp := hsR.1
    have hrR : rR = { rR with sp := sp, x20 := v1W0, x22 := 112#64, x24 := ptr, x25 := 26#64 } := by cases rR; dsimp at hx22R; subst hspR hx20R hx22R hx24R hx25R; rfl
    (conv in regsOwn rR => rw [hrR]); change Reaches onExit _ (ctxSub ∗ _) post; sym_steps to 0x330; sym_branch hbr_done
    exact reaches_perm_from_2nd (hkDone _ (encodeSavedRegs_step hsR (hsp := hspR.symm)) rfl) (by rw [← hnil_eq]; dsimp only [ChainEpochPBSliceOwn]; sep_perm)
  | cons e' es' ih =>
    intro e ptr curBs rL v1W0 frame post hsL hx20L hx22L hx24L hx25L hsz63 hptrBd hfitL hkDone
    have hcons_eq : encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: e' :: es') =
        encodeMessage ChainEpochPB.encodeRaw 3#32 e ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e' :: es') := rfl
    have hfit_head : curBs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ cap :=
      Nat.le_trans (Nat.add_le_add_left (by rw [hcons_eq, List.length_append]; exact Nat.le_add_right _ _) _) hfitL
    rw [show ChainEpochPBSliceOwn block ptr .full (e :: e' :: es') = ChainEpochPBOwn block ptr .full e ∗ ChainEpochPBSliceOwn block (ptr + 0x70#64) .full (e' :: es') from rfl]
    refine reaches_perm_from_2nd (chain_epoch_step_334_to_328 hlen_deps hpl hctx hsp_al hstack hcap31 hvf
      e curBs (ChainEpochPBSliceOwn block (ptr + 0x70#64) .full (e' :: es') ∗ frame) hsL hx20L hx22L hx24L hx25L hfit_head ?_) (by sep_perm)
    intro rR hsR hx20R hx22R hx24R hx25R; have hspR : rR.sp = sp := hsR.1
    have hrR : rR = { rR with sp := sp, x20 := v1W0, x22 := BitVec.ofNat 64 (((e :: e' :: es').length) * 112), x24 := ptr, x25 := 26#64 } := by
      cases rR; subst hspR hx20R hx22R hx24R hx25R; rfl
    (conv in regsOwn rR => rw [hrR]); change Reaches onExit _ (ctxSub ∗ _) post
    have hsub_eq : BitVec.ofNat 64 (((e :: e' :: es').length) * 112) - 112#64 = BitVec.ofNat 64 (((e' :: es').length) * 112) := stride112_step hsz63
    have hsz_next : ((e' :: es').length) * 112 < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 112 (Nat.le_succ _)) hsz63
    have hptr_next : (ptr + 0x70#64).toNat + ((e' :: es').length) * 112 ≤ 2 ^ 64 := ptr_step112_bound hptrBd
    have hfit_next : (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e' :: es')).length ≤ cap := by
      rw [List.length_append, Nat.add_assoc, ← List.length_append, ← hcons_eq]; exact hfitL
    sym_steps to 0x330; sym_branch hbr_done
    · exact False.elim (stride112_ne_112 hsz63 (by simpa using hbr_done))
    · refine reaches_perm_from_2nd (ih e' (ptr + 0x70#64) (curBs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) _ v1W0
        (ChainEpochPBOwn block ptr .full e ∗ frame) (encodeSavedRegs_step hsR (hsp := hspR.symm)) rfl
        (by dsimp only; exact hsub_eq) rfl rfl hsz_next hptr_next hfit_next
        fun rDone hsD hx20D => reaches_perm_from_2nd (hkDone rDone hsD hx20D)
          (by rw [hcons_eq, ← List.append_assoc, show ChainEpochPBSliceOwn block ptr .full (e :: e' :: es') =
              ChainEpochPBOwn block ptr .full e ∗ ChainEpochPBSliceOwn block (ptr + 0x70#64) .full (e' :: es') from rfl]; sep_perm)) (by sep_perm)

set_option maxHeartbeats 400000 in
theorem step_chain_encode_15e8_to_1800_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {block : BitVec 64 → Nat → SepProp}
    {rb0 rb rCur : MachineRegs} {sretPtr bufPtr : BitVec 64} {cap calleeStack : Nat}
    (hlen_deps : SpqrSendEncodeMidLenDeps onExit pl ctx block) (optChain : Option ChainPB) (bs0 : List (BitVec 8)) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) (hs : EncodeSavedRegs rb0 rb rCur sretPtr)
    (hx25 : rCur.x25 = rb.x25) (hx25_iff : rb.x25 = vecNoneNicheWord ↔ optChain = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : 0x1f80 + calleeStack ≤ rb0.sp.toNat)
    (hstack : 112 ≤ calleeStack) (hpos_cap : 1 ≤ cap) (hcap31 : cap < 2 ^ 31)
    (hfit : bs0.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ cap)
    (hk : ∀ rNext : MachineRegs, EncodeSavedRegs rb0 rb rNext sretPtr → rNext.x20 = rCur.x20 → rNext.x25 = rb.x25 →
      let sp := rb0.sp - 0x1f80#64
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x1800#64)
        (ctx ∗ regsOwn rNext ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
          SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap (bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗
          OptChainPBOwn block (sp + 0x1290#64) .full optChain ∗ frame) post) :
    let sp := rb0.sp - 0x1f80#64
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x15e8#64)
      (ctx ∗ regsOwn rCur ∗ StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗
        SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap bs0 ∗ OptChainPBOwn block (sp + 0x1290#64) .full optChain ∗ frame) post := by
  intro sp; have hcode := ctx_spqr_send_code hctx
  have hsp_toNat : sp.toNat = rb0.sp.toNat - 0x1f80 := by
    dsimp only [sp]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hc0 : cap ≠ 0 := by omega
  have hcap63 : cap < 2 ^ 63 := by omega
  refine reaches_with_subAtom encSub1388Atom 0x1388 0x260 hcode encSub1388Atom_ok rfl ?_
  intro plSub ctxSub _hsub; have _ : SepPersistent ctxSub := inferInstance
  have hno_ven : ∀ id off, plSub.veneerAt id off = none := shiftAtomPl_no_veneers hpl.no_veneers
  have hr_sp : rCur.sp = sp := hs.1; have hr0 : rCur = { rCur with sp := sp, x25 := rb.x25 } := by cases rCur; subst hr_sp hx25; rfl
  (conv in regsOwn rCur => rw [hr0]); sym_steps to 0x264; sym_branch hbr_none
  · have hnone : optChain = none := hx25_iff.mp (by
      have h := congrArg (· - 1#64) (eq_of_beq (by simpa using hbr_none) : rb.x25 + 1#64 = 0#64); rwa [BitVec.add_sub_cancel] at h)
    refine exit_subAtom 0x1800#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl) ?_
    exact reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hs (hsp := hr_sp.symm)) rfl rfl) (by simp only [hnone, encodeOptMessage, List.append_nil]; sep_perm)
  · cases hch : optChain with
    | none => exfalso; simp [hx25_iff.mpr hch, vecNoneNicheWord] at hbr_none
    | some ch =>
      rw [hch] at hfit; dsimp only [OptChainPBOwn]
      have hch_eq : encodeOptMessage ChainPB.encodeRaw 2#32 (some ch) = [18#8] ++ (encodeVarint (BitVec.ofNat 64 ch.encodedLen) ++
          (encodeInt32Field 1#32 ch.direction ++ (encodeUint64Field 2#32 ch.currentEpoch ++ (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links ++
            (encodeBytesField 4#32 ch.nextRoot ++ (encodeUint64Field 5#32 ch.sendEpoch ++ encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params)))))) := by
        have hk2 : encodeKey 2#32 .lengthDelimited = [18#8] := rfl
        simp only [encodeOptMessage, encodeMessage, (chainPB_encodedLen_eq_encode_length ch).2.2, ChainPB.encodeRaw, hk2, List.append_assoc]
      have hch_len_eq := encodeMessage_length ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
      have hbs0_lt : bs0.length < cap := by dsimp only [encodeOptMessage] at hfit; rw [hch_len_eq] at hfit; omega
      have hch_lt63 : ch.encodedLen < 2 ^ 63 := by change (ChainPB.encodeRaw ch).length < 2 ^ 63; dsimp only [encodeOptMessage] at hfit; rw [hch_len_eq] at hfit; omega
      have _hv298 := hno_ven encSub1388Atom.id 0x298; have _hv2a0 := hno_ven encSub1388Atom.id 0x2a0
      sym_open_inv SpqrByteVecCapOwn as ⟨hv24, _, _, hbufNe, hbufBd⟩
      have hvf : VecCapFacts (sp + 0x590#64) bufPtr cap := ⟨hv24, hcap63, hbufNe, hbufBd⟩
      simp only [hc0, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x274; sym_branch hbeq_ch
      · exact False.elim (bv64_cap_ne_len hbs0_lt hcap63 hbeq_ch)
      · rw [uninit_split_at bufPtr bs0.length 1 cap (by omega) hbufBd]; sym_steps to 0x298
        rw [mov_strb_byte]; dsimp only [BitVec.truncate]; sep_rw [spqrByteVecCapOwn_close_byte bs0 18#8 hvf (by omega)]
        sym_call (liftAtomOk encSub1388Atom 0x1388 (hlen_deps.enc_chain (sp + 0x1290#64) .full ch))
        refine reaches_pull_pure_4 fun hx0_ch => ?_; have hcs1 := hcs; (conv in regsOwn _ => rw [hx0_ch]); sym_steps to 0x2a0
        have _hfit_cv : bs0.length + 1 + (encodeVarint (BitVec.ofNat 64 ch.encodedLen)).length ≤ cap := by rw [hch_eq] at hfit; simp [List.length_append] at hfit ⊢; omega
        sym_call (liftAtomOk encSub1388Atom 0x1388 (ratchet_encode_varint_cap_atom_ok (BitVec.ofNat 64 ch.encodedLen) (sp + 0x590#64) bufPtr cap (bs0 ++ [18#8]) hctx))
        have hcs2 := hcs; generalize hbsC0_def : (bs0 ++ [18#8]) ++ encodeVarint (BitVec.ofNat 64 ch.encodedLen) = bsC0
        dsimp only [ChainPBOwn]; sym_open_inv as ⟨chCap, chBufPtr, hch50, hlinks_le, hcap112_63, hchBufNe, hchBufAl, hchBufBd⟩
        let chLinksBody : SepProp := if chCap = 0 then emp else ChainEpochPBSliceOwn block chBufPtr .full ch.links ∗
          (ptsToUninit (chBufPtr + BitVec.ofNat 64 (ch.links.length * 112)) ((chCap - ch.links.length) * 112) ∗ block chBufPtr (chCap * 112))
        let chHdr : SepProp := ptsToU64 (sp + 0x1290#64) .full (BitVec.ofNat 64 chCap) ∗
          ptsToU64 (sp + 0x1298#64) .full chBufPtr ∗ ptsToU64 (sp + 0x12a0#64) .full (BitVec.ofNat 64 ch.links.length)
        let chPre (cur : List (BitVec 8)) : SepProp := StackBelow sp calleeStack ∗ ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ SpqrByteVecCapOwn (sp + 0x590#64) bufPtr cap cur ∗
          chHdr ∗ chLinksBody ∗ SpqrByteVecOwn block (sp + 0x12a8#64) .full ch.nextRoot ∗ ptsToU64 (sp + 0x12c0#64) .full ch.currentEpoch ∗
          ptsToU64 (sp + 0x12c8#64) .full ch.sendEpoch ∗ OptChainParamsPBOwn (sp + 0x12d0#64) .full ch.params ∗ ptsToU32 (sp + 0x12dc#64) .full ch.direction ∗ frame
        suffices h2d8 : ∀ r1, EncodeSavedRegs rb0 rb r1 sretPtr → r1.x20 = rCur.x20 →
            Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x2d8#64) (ctxSub ∗ regsOwn r1 ∗ chPre (bsC0 ++ encodeInt32Field 1#32 ch.direction)) post by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x2a8; sym_branch hcbz_d <;> rw [i32_sext_trunc] at hcbz_d
          · exact reaches_perm_from_2nd (h2d8 _ (encodeSavedRegs_post_call2 hs hcs1 hcs2) rfl)
              (by dsimp only [chPre, chHdr, chLinksBody]; simp only [encodeInt32Field_zero (eq_of_beq hcbz_d), List.append_nil]; sep_perm)
          · have he1 := encodeInt32Field_ne 1#32 ch.direction 8#8 rfl (fun h0 => by rw [h0] at hcbz_d; simp at hcbz_d)
            step_varint_1388 0x2b8, 0x2d4, bsC0, 8#8, (ch.direction.signExtend 64), (by rw [← hbsC0_def]; rw [hch_eq, he1] at hfit; simp [List.length_append] at hfit ⊢; omega)
            exact reaches_perm_from_2nd (h2d8 _ (encodeSavedRegs_post_call3 hs hcs1 hcs2 hcs) rfl) (by dsimp only [chPre, chHdr, chLinksBody]; simp only [he1, List.append_assoc]; sep_perm)
        intro r1 hs1 hx20_1; dsimp only [chPre]; generalize hbsC1_def : bsC0 ++ encodeInt32Field 1#32 ch.direction = bsC1; have hsp1 : r1.sp = sp := hs1.1
        have hr1 : r1 = { r1 with sp := sp, x20 := rCur.x20 } := by cases r1; subst hsp1 hx20_1; rfl
        (conv in regsOwn r1 => rw [hr1])
        suffices h30c : ∀ r2, EncodeSavedRegs rb0 rb r2 sretPtr → r2.x20 = rCur.x20 →
            Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x30c#64) (ctxSub ∗ regsOwn r2 ∗ chPre (bsC1 ++ encodeUint64Field 2#32 ch.currentEpoch)) post by
          sym_steps to 0x2dc; sym_branch hcbz_ce
          · exact reaches_perm_from_2nd (h30c _ (encodeSavedRegs_step hs1 (hsp := hsp1.symm)) rfl)
              (by dsimp only [chPre]; simp only [eq_of_beq hcbz_ce, encodeUint64Field_zero, List.append_nil]; sep_perm)
          · have he2 := encodeUint64Field_ne 2#32 ch.currentEpoch 16#8 rfl (fun h0 => by rw [h0] at hcbz_ce; simp at hcbz_ce)
            step_varint_1388 0x2ec, 0x308, bsC1, 16#8, ch.currentEpoch, (by rw [← hbsC1_def, ← hbsC0_def]; rw [hch_eq, he2] at hfit; simp [List.length_append] at hfit ⊢; omega)
            exact reaches_perm_from_2nd (h30c _ (encodeSavedRegs_post_call hs1 hcs) rfl) (by dsimp only [chPre]; simp only [he2, List.append_assoc]; sep_perm)
        intro r2 hs2 hx20_2; dsimp only [chPre]; generalize hbsC2_def : bsC1 ++ encodeUint64Field 2#32 ch.currentEpoch = bsC2; have hsp2 : r2.sp = sp := hs2.1
        have hr2 : r2 = { r2 with sp := sp, x20 := rCur.x20 } := by cases r2; subst hsp2 hx20_2; rfl
        (conv in regsOwn r2 => rw [hr2])
        suffices h3b4 : ∀ r3, EncodeSavedRegs rb0 rb r3 sretPtr → r3.x20 = rCur.x20 →
            Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x3b4#64) (ctxSub ∗ regsOwn r3 ∗ chPre (bsC2 ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links)) post by
          dsimp only [chHdr]; sym_steps to 0x310; sym_branch hcbz_l
          · have hlnil := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (n := ch.links.length) (by omega)).mp (by simpa using hcbz_l))
            refine reaches_perm_from_2nd (h3b4 _ (encodeSavedRegs_step hs2 (hsp := hsp2.symm)) rfl) ?_
            dsimp only [chPre, chHdr]; rw [hlnil]; dsimp only [encodeRepeatedMessage, List.foldr]; rw [List.append_nil]; sep_perm
          · cases hlinks : ch.links with
            | nil => exfalso; simp [hlinks] at hcbz_l
            | cons e es =>
              have hchCap_ne : chCap ≠ 0 := by rw [hlinks] at hlinks_le; simp at hlinks_le; omega
              dsimp only [chLinksBody]; simp only [hchCap_ne, ↓reduceIte, hlinks]; sym_steps to 0x334
              have hx22_init := stride112_init (n := (e :: es).length) (by rw [← hlinks]; omega)
              have hfit_links : bsC2.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e :: es)).length ≤ cap := by
                rw [← hbsC2_def, ← hbsC1_def, ← hbsC0_def]; rw [hch_eq, hlinks] at hfit; simp [List.length_append] at hfit ⊢; omega
              refine reaches_perm_from_2nd (chain_links_encode_loop hlen_deps hpl hctx hsp_al hstack hcap31 hvf es e chBufPtr bsC2 _ rCur.x20
                (ptsToU64 (sp + 0x10#64) .full rb.x25 ∗ chHdr ∗ (ptsToUninit (chBufPtr + BitVec.ofNat 64 (((e :: es).length) * 112)) ((chCap - (e :: es).length) * 112) ∗
                  block chBufPtr (chCap * 112)) ∗ SpqrByteVecOwn block (sp + 0x12a8#64) .full ch.nextRoot ∗ ptsToU64 (sp + 0x12c0#64) .full ch.currentEpoch ∗
                  ptsToU64 (sp + 0x12c8#64) .full ch.sendEpoch ∗ OptChainParamsPBOwn (sp + 0x12d0#64) .full ch.params ∗ ptsToU32 (sp + 0x12dc#64) .full ch.direction ∗ frame)
                (encodeSavedRegs_step hs2 (hsp := hsp2.symm)) rfl hx22_init rfl rfl (by rw [← hlinks]; omega) (by rw [← hlinks]; omega) hfit_links
                fun rDone hsD hx20D => reaches_perm_from_2nd (h3b4 rDone hsD hx20D)
                  (by dsimp only [chPre, chHdr, chLinksBody]; simp only [hchCap_ne, ↓reduceIte, hlinks]; sep_perm))
                (by dsimp only [chHdr]; rw [hlinks]; sep_perm)
        intro r3 hs3 hx20_3; dsimp only [chPre]; generalize hbsC3_def : bsC2 ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links = bsC3; have hsp3 : r3.sp = sp := hs3.1
        have hr3 : r3 = { r3 with sp := sp, x20 := rCur.x20 } := by cases r3; subst hsp3 hx20_3; rfl
        (conv in regsOwn r3 => rw [hr3])
        suffices h420 : ∀ r4, EncodeSavedRegs rb0 rb r4 sretPtr → r4.x20 = rCur.x20 →
            Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x420#64) (ctxSub ∗ regsOwn r4 ∗ chPre (bsC3 ++ encodeBytesField 4#32 ch.nextRoot)) post by
          rw [unpack_vec_elem block (sp + 0x12a8#64) .full ch.nextRoot]; sym_open_inv as ⟨capNr, ptrNr, hnr24, hnr_le, hcapNr63, ptrNrNe, ptrNrBd⟩
          have hpackNr := pack_vec_elem block (sp + 0x12a8#64) ptrNr .full capNr ch.nextRoot hnr24 hnr_le hcapNr63 ptrNrNe ptrNrBd
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpackNr ⊢; sym_steps to 0x3b8; sym_branch hcbz_nr
          · have hnil := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (n := ch.nextRoot.length) (by omega)).mp (by simpa using hcbz_nr))
            refine reaches_perm_from_2nd (h420 _ (encodeSavedRegs_step hs3 (hsp := hsp3.symm)) rfl) ?_
            dsimp only [chPre]; sep_rw [hpackNr]; simp only [hnil, encodeBytesField_nil, List.append_nil]; sep_perm
          · have hnr_pos : 1 ≤ ch.nextRoot.length := (bv64_ofNat_ne_zero_iff (n := ch.nextRoot.length) (by omega)).mp (by simpa using hcbz_nr)
            have he4 : encodeBytesField 4#32 ch.nextRoot = [34#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length) ++ ch.nextRoot := by rw [encodeBytesField_pos hnr_pos]; rfl
            step_varint_1388 0x3cc, 0x3ec, bsC3, 34#8, (BitVec.ofNat 64 ch.nextRoot.length),
              (by rw [← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def]; rw [hch_eq, he4] at hfit; simp [List.length_append] at hfit ⊢; omega)
            have hcs_nrv := hcs; generalize hmidNr_def : (bsC3 ++ [34#8]) ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length) = midNr
            have hmidNr_fit : midNr.length + ch.nextRoot.length ≤ cap := by
              rw [← hmidNr_def, ← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def]; rw [hch_eq, he4] at hfit; simp [List.length_append] at hfit ⊢; omega
            step_memcpy_1388 0x400, 0x414, 0x420, midNr, ch.nextRoot, ptrNr, capNr, hmidNr_fit
            have hcloseNr := spqrByteVecCapOwn_close_slice midNr ch.nextRoot hpos_cap hvf hmidNr_fit
            have htail_back := (vecElemTail_pos block ptrNr .full capNr ch.nextRoot (by omega)).symm
            have hmid_eq : midNr ++ ch.nextRoot = bsC3 ++ encodeBytesField 4#32 ch.nextRoot := by simp [← hmidNr_def, he4, List.append_assoc]
            refine reaches_perm_from_2nd (h420 _ (encodeSavedRegs_post_call2 hs3 hcs_nrv hcs) rfl) ?_
            dsimp only [chPre, ptsToU64]; rw [← hmid_eq]; sep_rw [hcloseNr, Entails.of_eq htail_back, hpackNr]; sep_perm
        intro r4 hs4 hx20_4; dsimp only [chPre]; generalize hbsC4_def : bsC3 ++ encodeBytesField 4#32 ch.nextRoot = bsC4; have hsp4 : r4.sp = sp := hs4.1
        have hr4 : r4 = { r4 with sp := sp, x20 := rCur.x20 } := by cases r4; subst hsp4 hx20_4; rfl
        (conv in regsOwn r4 => rw [hr4])
        suffices h458 : ∀ r5, EncodeSavedRegs rb0 rb r5 sretPtr → r5.x20 = rCur.x20 → r5.x25 = rb.x25 →
            Reaches onExit (plSub.atomAddr encSub1388Atom.id + 0x458#64) (ctxSub ∗ regsOwn r5 ∗ chPre (bsC4 ++ encodeUint64Field 5#32 ch.sendEpoch)) post by
          sym_steps to 0x428; sym_branch hcbz_se
          · exact reaches_perm_from_2nd (h458 _ (encodeSavedRegs_step hs4 (hsp := hsp4.symm)) rfl rfl)
              (by dsimp only [chPre]; simp only [eq_of_beq hcbz_se, encodeUint64Field_zero, List.append_nil]; sep_perm)
          · have he5 := encodeUint64Field_ne 5#32 ch.sendEpoch 40#8 rfl (fun h0 => by rw [h0] at hcbz_se; simp at hcbz_se)
            step_varint_1388 0x438, 0x454, bsC4, 40#8, ch.sendEpoch,
              (by rw [← hbsC4_def, ← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def]; rw [hch_eq, he5] at hfit; simp [List.length_append] at hfit ⊢; omega)
            exact reaches_perm_from_2nd (h458 _ (encodeSavedRegs_post_call hs4 hcs) rfl rfl) (by dsimp only [chPre]; simp only [he5, List.append_assoc]; sep_perm)
        intro r5 hs5 hx20_5 hx25_5; dsimp only [chPre]; generalize hbsC5_def : bsC4 ++ encodeUint64Field 5#32 ch.sendEpoch = bsC5; have hsp5 : r5.sp = sp := hs5.1
        have hr5 : r5 = { r5 with sp := sp, x20 := rCur.x20, x25 := rb.x25 } := by cases r5; subst hsp5 hx20_5 hx25_5; rfl
        (conv in regsOwn r5 => rw [hr5])
        have hcloseCh : (chHdr ∗ chLinksBody ∗ SpqrByteVecOwn block (sp + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (sp + 0x12c0#64) .full ch.currentEpoch ∗ ptsToU64 (sp + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (sp + 0x12d0#64) .full ch.params ∗ ptsToU32 (sp + 0x12dc#64) .full ch.direction) ⊢ OptChainPBOwn block (sp + 0x1290#64) .full (some ch) := by
          dsimp only [OptChainPBOwn, ChainPBOwn, chHdr, chLinksBody]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
          refine Entails.trans ?_ (sepExists_intro _ chCap); refine Entails.trans ?_ (sepExists_intro _ chBufPtr)
          simp only [↓reduceIte]; exact pure_sepConj_intro_left ⟨hch50, hlinks_le, hcap112_63, hchBufNe, hchBufAl, hchBufBd⟩ (by sep_perm)
        cases hcp : ch.params with
        | none =>
          unfold OptChainParamsPBOwn; dsimp only; sym_open_inv as ⟨tailCp, hcp12, hcp8⟩; sym_steps to 0x478
          refine exit_subAtom 0x1800#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl) ?_
          have hrepackCp := repack_optChainParams_none (sp + 0x12d0#64) tailCp ⟨hcp12, hcp8⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackCp; rw [hcp] at hcloseCh
          have hbs_fin : bsC5 = bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 (some ch) := by
            rw [← hbsC5_def, ← hbsC4_def, ← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def, hch_eq, hcp]; simp [encodeOptMessage, List.append_assoc]
          refine reaches_perm_from_2nd (hk _ (encodeSavedRegs_step hs5 (hsp := hsp5.symm)) rfl rfl) (by rw [hch, hbs_fin]; sep_rw [hrepackCp, hcloseCh]; sep_perm)
        | some cp =>
          unfold OptChainParamsPBOwn; dsimp only; sym_open_inv as ⟨hcp12⟩; have _hv474 := hno_ven encSub1388Atom.id 0x474; sym_steps to 0x474
          have _hfit_cp : bsC5.length + (encodeMessage ChainParamsPB.encodeRaw 6#32 cp).length ≤ cap := by
            rw [← hbsC5_def, ← hbsC4_def, ← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def]; rw [hch_eq, hcp] at hfit; simp [encodeOptMessage, List.length_append] at hfit ⊢; omega
          sym_call (liftAtomOk encSub1388Atom 0x1388 (msg_enc_chain_params_cap_atom_ok 6#32 cp (sp + 0x590#64) bufPtr cap bsC5 hpl hctx))
          refine exit_subAtom 0x1800#64 (by dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl) ?_
          have hrepackCp := repack_optChainParams_some (sp + 0x12d0#64) cp hcp12; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepackCp; rw [hcp] at hcloseCh
          have hbs_fin : bsC5 ++ encodeMessage ChainParamsPB.encodeRaw 6#32 cp = bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 (some ch) := by
            rw [← hbsC5_def, ← hbsC4_def, ← hbsC3_def, ← hbsC2_def, ← hbsC1_def, ← hbsC0_def, hch_eq, hcp]; simp [encodeOptMessage, List.append_assoc]
          refine reaches_perm_from_2nd (hk _ (encodeSavedRegs_post_call hs5 hcs) rfl rfl) ?_
          rw [hch, hbs_fin]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [hrepackCp, hcloseCh]; sep_perm

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncode2
