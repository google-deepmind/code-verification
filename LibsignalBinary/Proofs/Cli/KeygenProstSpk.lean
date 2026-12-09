/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytes
import LibsignalBinary.Proofs.Cli.SpqrSendOwn
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec
import LibsignalBinary.Proofs.Common.AtomSepHoareBase

/-!
# `SignedPreKeyRecordStructure::encode_to_vec` (`C001`) & `<KyberPreKeyRecord as GenericSignedPreKey>::new` (`Cli.KeygenProstSpk`)

Proves `cli_spk_encode_to_vec_deser_atom_ok` (`308` insns) and
`cli_kyber_pre_key_new_deser_atom_ok` (`51` insns) plus `0-sorry` symbol wrappers (`C08`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenProstSpk

open Arm64 (USER_VA_LIMIT leBytes32 leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails MachineRegs CalleeSavedPreserved
  AbiCallOk Reaches StackBelow regsOwn CodeAtomLoaded emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  bupd_intro pure_sepConj_intro_left sepExists_intro sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustNoAllocShimSpec rustAllocSym
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoVerification.RecordCodecs (
  SignedPreKeyRecordStructure le64Bytes
  encodeProto3Uint32Field encodeProto3BytesField encodeProto3Fixed64Field
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen bytesFieldEncodedLen
  protoEncodedLenVarint_eq_varintLen varintLen_bounds
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (
  ubfm_lsr6 hw_clz_lsr6_eq_varintLen u32_field_zero_eq u32_field_nonzero
  bytes_field_zero bytes_field_nonzero ofNat_add_comm_eq ofNat_add_eq
  ofNat_pos_eq_zero_false adds_xzr_hs_false adds_ofNat_hs_false adds_ofNat_lo_false
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn RustVecU8Own KemKeyPairOwn)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  ProtocolKeygenContracts kemKeySerdeDeserSpec_frameX16 kemKeySerdeDeserSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys spqrEncodeVarint_eq_codec)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (SignedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (SpqrByteVecCapOwn spqrByteVecCapOwn_to_byteVecOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  uninit_split_at ptsTo_append_at bv64_cap_ne_len bv64_ofNat_add_one encodeVarint_len_pos
)
open LibsignalBinary.Proofs.Cli.SpqrSendVarintBytes (
  bv64_ofNat_eq_zero_iff bv64_ofNat_ne_zero_iff bv64_sub_lt_iff bv64_add_ofNat
  unpack_vec_elem vecElemTail_pos pack_vec_elem pack_byteVecCapOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytes (reaches_stack_bound)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodePolyDec (store_byte_cap_close)
open LibsignalBinary.Proofs.Cli.KeygenPlacement (
  CliKeygenPlacement CliKeygenLoadedCtx
  cliEncodeVarintAtom cliSpkEncodeToVecAtom cliKyberPreKeyNewAtom
  cliSpkEncodeToVecSym cliKyberPreKeyNewSym
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (KeygenPoolContracts)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (
  spkEncodeToVecPoolPhys spkEncodeToVecPoolSlots6400
  kyberPreKeyNewPoolPhys kyberPreKeyNewPoolSlots6400
  cliSpkEncodeToVecDeserSpec cliKyberPreKeyNewDeserSpec
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
  kemKeySerdeDeserSpec_frameX16 kemKeySerdeDeserSpec_frameX30

/-! ## 1. Common Spatial, Byte-Layout, & Saved-Register Helpers -/

private theorem reaches_pull_pure_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem reaches_stack_bound_3 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {n : Nat} {A B rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : n ≤ sp.toNat → Reaches onExit pc (A ∗ B ∗ StackBelow sp n ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ StackBelow sp n ∗ rest) post :=
  reaches_stack_bound (sp := sp) (n := n) (F := A ∗ B ∗ rest) (by sep_perm) fun h =>
    Reaches.mono_pre (by sep_perm) (hk h)

private theorem reaches_mat_uninit_4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len → Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : rest ⊢ target) :
    Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hperm)) hk

private theorem reaches_perm_after_1 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : A ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hperm))) hk

private theorem reaches_perm_after_2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : A ∗ B ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hperm))) hk

private theorem reaches_perm_after_3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C ctx : SepProp} {r : MachineRegs} {rest target : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn r ∗ target) post) (hperm : A ∗ B ∗ C ∗ rest ⊢ target) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ctx ∗ regsOwn r ∗ rest) post :=
  Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ hperm))) hk

private theorem exists_eq_of_ne {α : Type} {a b : α} (_ : a ≠ b) : ∃ x, a = x := ⟨a, rfl⟩

private theorem ptsTo_pair64 (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) :=
  ptsTo_append (by simp [leBytes64])

private theorem ptsTo_quad64 (addr a b c d : BitVec 64) :
    ptsTo addr .full ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗
       ptsToU64 (addr + 16#64) .full c ∗ ptsToU64 (addr + 24#64) .full d) := by
  rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 a ++ leBytes64 b).length = 16 from rfl,
      ptsTo_pair64, ptsTo_pair64, show (addr + 16#64) + 8#64 = addr + 24#64 by bv_omega]; sep_perm

private theorem unpack_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (dq : Dfrac) (v : List (BitVec 8)) :
    RustVecU8Own block p dq v =
      (∃ₛ vCap : Nat, ∃ₛ vPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ v.length ≤ vCap ∧ vCap < 2 ^ 63 ∧ vPtr ≠ 0#64 ∧ vPtr.toNat + vCap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ SpqrSendVarintBytes.VecElemTail block vPtr dq vCap v) := rfl

private theorem pack_rustVecU8Own (block : BitVec 64 → Nat → SepProp)
    (p vPtr : BitVec 64) (dq : Dfrac) (vCap : Nat) (v : List (BitVec 8))
    (hp24 : p.toNat + 24 ≤ 2 ^ 64) (hv_le : v.length ≤ vCap) (hv63 : vCap < 2 ^ 63)
    (hvNe : vPtr ≠ 0#64) (hvBd : vPtr.toNat + vCap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 vCap) ∗ ptsToU64 (p + 8#64) dq vPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 v.length) ∗ SpqrSendVarintBytes.VecElemTail block vPtr dq vCap v) ⊢
    RustVecU8Own block p dq v :=
  pack_vec_elem block p vPtr dq vCap v hp24 hv_le hv63 hvNe hvBd

@[local simp] private theorem word64OfBytesLE_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by
  simpa [word64OfBytesLE, Arm64.word32OfBytesLE, leBytes64] using AtomSep.Pure.word64OfBytesLE_leBytes64 a

@[local simp] private theorem word64OfBytesLE_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by
  simpa [word64OfBytesLE, Arm64.word32OfBytesLE, leBytes64] using AtomSep.Pure.word64OfBytesLE_leBytes64 b

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice, leBytes64]

@[local simp] private theorem leBytes128_w128_pair64 (a b : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0) = leBytes64 a ++ leBytes64 b := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [leBytes64])]; exact readSlice_leBytes64_pair a b

@[local simp] private theorem readSlice_quad64_0 (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice, leBytes64]

@[local simp] private theorem readSlice_quad64_16 (a b c d : BitVec 64) :
    AtomSep.Pure.readSlice ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 16 16 = leBytes64 c ++ leBytes64 d := by
  simp [AtomSep.Pure.readSlice, leBytes64]

@[local simp] private theorem word128OfBytesLE_quad64_0 (a b c d : BitVec 64) :
    word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 0 =
      word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0 := by
  simp [word128OfBytesLE, word64OfBytesLE, Arm64.word32OfBytesLE, leBytes64]

@[local simp] private theorem word128OfBytesLE_quad64_16 (a b c d : BitVec 64) :
    word128OfBytesLE ((leBytes64 a ++ leBytes64 b) ++ (leBytes64 c ++ leBytes64 d)) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simp [word128OfBytesLE, word64OfBytesLE, Arm64.word32OfBytesLE, leBytes64]

@[local simp] private theorem word128OfBytesLE_quad64_r_16 (a b c d : BitVec 64) :
    word128OfBytesLE (leBytes64 a ++ (leBytes64 b ++ (leBytes64 c ++ leBytes64 d))) 16 =
      word128OfBytesLE (leBytes64 c ++ leBytes64 d) 0 := by
  simp [word128OfBytesLE, word64OfBytesLE, Arm64.word32OfBytesLE, leBytes64]

private theorem ctx_memcpy_uninit_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (dq : Dfrac) (srcBs : List (BitVec 8))
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  AbiCallOk.mono_ctx (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)) (memcpy_uninit_sym_ok dq srcBs hplR.sym_memcpy)

private theorem trunc32_movw (x : BitVec 64) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x)))).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem sp_sub_add_bound {sp : BitVec 64} {frame off sz : Nat}
    (hfr : frame ≤ sp.toNat) (hoff : off + sz ≤ frame) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := sp.isLt; bv_omega

private def KyberNewSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 160#64 ∧
  CalleeSavedPreserved { rb with sp := rb.sp - 160#64, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22, x23 := r.x23, x29 := r.x29 } r

private theorem kyberNewSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : KyberNewSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet) (hsp : rMid.sp = rb.sp - 160#64 := by rfl)
    (hmid : CalleeSavedPreserved { rCur with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22, x23 := rMid.x23, x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    KyberNewSavedRegs rb { rbRet with x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22, x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26, x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x29_eq := rfl, sp_eq := hsp,
    x24_eq := hmid.x24_eq.trans hs.2.x24_eq, x25_eq := hmid.x25_eq.trans hs.2.x25_eq, x26_eq := hmid.x26_eq.trans hs.2.x26_eq,
    x27_eq := hmid.x27_eq.trans hs.2.x27_eq, x28_eq := hmid.x28_eq.trans hs.2.x28_eq,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hs.2.d8_eq), d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hs.2.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hs.2.d10_eq), d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hs.2.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hs.2.d12_eq), d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hs.2.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hs.2.d14_eq), d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hs.2.d15_eq) }⟩

private theorem kyberNewSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : KyberNewSavedRegs rb rCur) (hsp : rNext.sp = rb.sp - 160#64 := by rfl)
    (hnext : CalleeSavedPreserved { rCur with x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21, x22 := rNext.x22, x23 := rNext.x23, x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    KyberNewSavedRegs rb rNext :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x29_eq := rfl, sp_eq := hsp,
    x24_eq := hnext.x24_eq.trans hs.2.x24_eq, x25_eq := hnext.x25_eq.trans hs.2.x25_eq, x26_eq := hnext.x26_eq.trans hs.2.x26_eq,
    x27_eq := hnext.x27_eq.trans hs.2.x27_eq, x28_eq := hnext.x28_eq.trans hs.2.x28_eq,
    d8_eq := hnext.d8_eq.trans hs.2.d8_eq, d9_eq := hnext.d9_eq.trans hs.2.d9_eq, d10_eq := hnext.d10_eq.trans hs.2.d10_eq,
    d11_eq := hnext.d11_eq.trans hs.2.d11_eq, d12_eq := hnext.d12_eq.trans hs.2.d12_eq, d13_eq := hnext.d13_eq.trans hs.2.d13_eq,
    d14_eq := hnext.d14_eq.trans hs.2.d14_eq, d15_eq := hnext.d15_eq.trans hs.2.d15_eq }⟩

private def KyberNewFrameSaved (rb : MachineRegs) : SepProp :=
  ptsToUninit (rb.sp - 160#64 + 0x30#64) 0x30 ∗
  ptsTo (rb.sp - 160#64 + 0x60#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (rb.sp - 160#64 + 0x70#64) .full rb.x23 ∗ ptsToUninit (rb.sp - 160#64 + 0x78#64) 8 ∗
  ptsTo (rb.sp - 160#64 + 0x80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 160#64 + 0x90#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem kyber_new_join_at_74
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    {rb r : MachineRegs} (hcode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyNewAtom pl)
    (sretPtr kpPtr sigPtr sigBufPtr : BitVec 64) (dqKp dqSig : Dfrac) (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bd : 160 + (80 + 4880) ≤ rb.sp.toNat) (hsret_bd : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hsig_lt : sig.length < 2 ^ 63) (hsig_ne : sigBufPtr ≠ 0#64) (hsig_bd : sigBufPtr.toNat + sig.length ≤ 2 ^ 64)
    (hs : KyberNewSavedRegs rb r) (hr_x19 : r.x19 = BitVec.ofNat 64 sig.length)
    (hr_x20 : r.x20.truncate 32 = id) (hr_x21 : r.x21 = sretPtr) (hr_x22 : r.x22 = sigBufPtr) :
    Reaches onExit (pl.atomAddr cliKyberPreKeyNewAtom.id + 0x74#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 160#64) (80 + 4880) ∗
        RustVecU8Own (MallocngBlock γ) (rb.sp - 160#64) .full (8#8 :: ek) ∗
        RustVecU8Own (MallocngBlock γ) (rb.sp - 160#64 + 0x18#64) .full (8#8 :: dk) ∗
        KyberNewFrameSaved rb ∗ ptsToUninit sretPtr 88 ∗
        (if sig.length = 0 then emp else ptsTo sigBufPtr .full sig ∗ MallocngBlock γ sigBufPtr sig.length) ∗
        KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗ ptsTo sigPtr dqSig sig ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
          (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (240 + 4880) ∗
        (SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
          { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk, signature := sig, timestamp := 0#64 } ∗
         KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk ∗ ptsTo sigPtr dqSig sig ∗
         DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
           (remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
           (remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length))) := by
  set spF := rb.sp - 160#64; have hr_sp := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := BitVec.ofNat 64 sig.length, x21 := sretPtr, x22 := sigBufPtr } by
    cases r; dsimp [spF] at hr_sp hr_x19 hr_x21 hr_x22; subst hr_sp hr_x19 hr_x21 hr_x22; rfl]
  dsimp only [KyberNewFrameSaved]
  rw [unpack_rustVecU8Own (MallocngBlock γ) spF .full (8#8 :: ek)]
  sym_open_inv as ⟨pkCap, pkPtr, _, hpk_le, hpk63, hpk_ne, hpk_bd⟩
  rw [unpack_rustVecU8Own (MallocngBlock γ) (spF + 0x18#64) .full (8#8 :: dk)]
  sym_open_inv as ⟨skCap, skPtr, _, hsk_le, hsk63, hsk_ne, hsk_bd⟩
  have ha20 : (spF + 0x18#64) + 8#64 = spF + 0x20#64 := by bv_omega
  have ha28 : (spF + 0x18#64) + 16#64 = spF + 0x28#64 := by bv_omega
  rw [ha20, ha28]
  sep_rw [Entails.of_eq (ptsTo_pair64 spF (BitVec.ofNat 64 pkCap) pkPtr).symm]
  sep_rw [Entails.of_eq (by rw [← ha20]; exact (ptsTo_pair64 (spF + 0x18#64) (BitVec.ofNat 64 skCap) skPtr).symm :
    (ptsToU64 (spF + 0x18#64) .full (BitVec.ofNat 64 skCap) ∗ ptsToU64 (spF + 0x20#64) .full skPtr) =
      ptsTo (spF + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 skCap) ++ leBytes64 skPtr))]
  rw [ptsToUninit_add (addr := sretPtr) (m := 84) (n := 4) (by decide)]
  refine reaches_mat_uninit_4 (sretPtr + 84#64) 4 (by sep_perm) fun pad4 hpad4 => ?_
  dsimp only [spF]; sym_steps
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.Pure.leBytes128_append]
  sep_rw [Entails.of_eq (by
    rw [ptsTo_quad64, ptsTo_pair64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm :
    (ptsTo (rb.sp - 160#64 + 64#64) .full (leBytes64 (BitVec.ofNat 64 (ek.length + 1))) ∗
     ptsTo (rb.sp - 160#64 + 72#64) .full (leBytes64 (BitVec.ofNat 64 skCap) ++ leBytes64 skPtr) ∗
     ptsTo (rb.sp - 160#64 + 88#64) .full (leBytes64 (BitVec.ofNat 64 (dk.length + 1)))) =
    ptsTo (rb.sp - 160#64 + 64#64) .full
      ((leBytes64 (BitVec.ofNat 64 (ek.length + 1)) ++ leBytes64 (BitVec.ofNat 64 skCap)) ++
       (leBytes64 skPtr ++ leBytes64 (BitVec.ofNat 64 (dk.length + 1)))))]
  sym_steps; have hcs_fields := hs.2; cases hcs_fields; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  simp only [word128OfBytesLE_quad64_r_16, leBytes128_w128_pair64, AtomSep.Pure.leBytes128_append]
  rw [ptsTo_quad64, ptsTo_pair64, ptsTo_pair64, ptsTo_pair64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hr_x20]
  have hpack_pk := pack_rustVecU8Own (MallocngBlock γ) sretPtr pkPtr .full pkCap (8#8 :: ek) (by omega) hpk_le hpk63 hpk_ne hpk_bd
  have hpack_sk := pack_rustVecU8Own (MallocngBlock γ) (sretPtr + 24#64) skPtr .full skCap (8#8 :: dk) (by bv_omega) hsk_le hsk63 hsk_ne hsk_bd
  simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_cons] at hpack_pk hpack_sk
  have hpack_sig : (ptsToU64 (sretPtr + 48#64) .full (BitVec.ofNat 64 sig.length) ∗ ptsToU64 (sretPtr + 56#64) .full sigBufPtr ∗
      ptsToU64 (sretPtr + 64#64) .full (BitVec.ofNat 64 sig.length) ∗
      (if sig.length = 0 then emp else ptsTo sigBufPtr .full sig ∗ MallocngBlock γ sigBufPtr sig.length)) ⊢
      RustVecU8Own (MallocngBlock γ) (sretPtr + 48#64) .full sig := by
    unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ sig.length); refine Entails.trans ?_ (sepExists_intro _ sigBufPtr)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.sub_self, ptsToUninit_zero]
    refine pure_sepConj_intro_left ⟨by bv_omega, Nat.le_refl _, hsig_lt, hsig_ne, hsig_bd⟩ ?_; simp only [↓reduceIte]; split <;> sep_perm
  have hpack_rec : (RustVecU8Own (MallocngBlock γ) sretPtr .full (8#8 :: ek) ∗
      RustVecU8Own (MallocngBlock γ) (sretPtr + 24#64) .full (8#8 :: dk) ∗ RustVecU8Own (MallocngBlock γ) (sretPtr + 48#64) .full sig ∗
      ptsToU64 (sretPtr + 72#64) .full 0#64 ∗ ptsToU32 (sretPtr + 80#64) .full id ∗ ptsTo (sretPtr + 84#64) .full pad4) ⊢
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) sretPtr .full
        { id := id, publicKey := 8#8 :: ek, privateKey := 8#8 :: dk, signature := sig, timestamp := 0#64 } := by
    unfold SignedPreKeyRecordStructureOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
    exact pure_sepConj_intro_left ⟨hsret_bd, hpad4⟩ (by sep_perm)
  sep_rw [hpack_pk]; sep_rw [hpack_sk]; sep_rw [hpack_sig]; sep_rw [hpack_rec]; sep_frame

/-! ## 2. Pure Proto3 Helpers & `C001` (`SignedPreKeyRecordStructure::encode_to_vec`) -/

private theorem spk_field1_ne {v : BitVec 32} (h : v ≠ 0#32) :
    encodeProto3Uint32Field 1 v = [8#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (v.zeroExtend 64) := by
  have h0 : v ≠ 0 := h; unfold encodeProto3Uint32Field
  simp only [h0, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeUint32Field, spqrEncodeVarint_eq_codec]; rfl

private theorem spk_field1_len (v : BitVec 32) : (encodeProto3Uint32Field 1 v).length = u32VarintFieldEncodedLen v := by
  by_cases h : v = 0#32
  · subst h; rfl
  · rw [spk_field1_ne h, List.length_append, List.length_singleton]
    have hv := protoEncodedLenVarint_eq_varintLen (v.zeroExtend 64)
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint at hv; unfold u32VarintFieldEncodedLen; simp only [h, ↓reduceIte, hv]

private theorem spk_bytes_field_ne {tag : Nat} {kb : BitVec 8}
    (hkey : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [kb])
    {bs : List (BitVec 8)} (h : bs ≠ []) :
    encodeProto3BytesField tag bs = [kb] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  unfold encodeProto3BytesField; simp only [h, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField, hkey, spqrEncodeVarint_eq_codec]

private theorem spk_bytes_field_len {tag : Nat} {kb : BitVec 8}
    (hkey : CryptoVerification.LibsignalProtoCodec.encodeKey tag .lengthDelimited = [kb]) (bs : List (BitVec 8)) :
    (encodeProto3BytesField tag bs).length = bytesFieldEncodedLen bs := by
  cases bs with
  | nil => rfl
  | cons b tl =>
    rw [spk_bytes_field_ne hkey (List.cons_ne_nil b tl), List.length_append, List.length_append, List.length_singleton]
    have hv := protoEncodedLenVarint_eq_varintLen (BitVec.ofNat 64 (b :: tl).length)
    unfold CryptoVerification.LibsignalSpqrV1.Proto.encodedLenVarint at hv; unfold bytesFieldEncodedLen
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hv]

private theorem spk_field5_ne {v : BitVec 64} (h : v ≠ 0#64) : encodeProto3Fixed64Field 5 v = [41#8] ++ leBytes64 v := by
  have h0 : v ≠ 0 := h; unfold encodeProto3Fixed64Field; simp only [h0, ↓reduceIte]; rfl

private theorem spk_field5_len (v : BitVec 64) : (encodeProto3Fixed64Field 5 v).length = if v = 0#64 then 0 else 9 := by
  by_cases h : v = 0#64
  · subst h; rfl
  · rw [spk_field5_ne h]; simp [h, leBytes64]

private theorem spk_encode_len (rec : SignedPreKeyRecordStructure) :
    (SignedPreKeyRecordStructure.encode rec).length =
      u32VarintFieldEncodedLen rec.id + bytesFieldEncodedLen rec.publicKey +
      bytesFieldEncodedLen rec.privateKey + bytesFieldEncodedLen rec.signature + (if rec.timestamp = 0#64 then 0 else 9) := by
  unfold SignedPreKeyRecordStructure.encode
  simp only [List.length_append, spk_field1_len rec.id, spk_field5_len rec.timestamp,
    spk_bytes_field_len (tag := 2) (kb := 0x12#8) rfl, spk_bytes_field_len (tag := 3) (kb := 0x1a#8) rfl,
    spk_bytes_field_len (tag := 4) (kb := 0x22#8) rfl]

private theorem bytesFieldEncodedLen_eq_zero {bs : List (BitVec 8)} (h : bytesFieldEncodedLen bs = 0) : bs = [] := by
  cases bs with
  | nil => rfl
  | cons _ _ => unfold bytesFieldEncodedLen at h; simp at h

private theorem spk_encode_len_zero (rec : SignedPreKeyRecordStructure)
    (h0 : (SignedPreKeyRecordStructure.encode rec).length = 0) :
    rec.id = 0#32 ∧ rec.publicKey = [] ∧ rec.privateKey = [] ∧ rec.signature = [] ∧ rec.timestamp = 0#64 ∧
      SignedPreKeyRecordStructure.encode rec = [] := by
  have hlen := spk_encode_len rec; rw [h0] at hlen
  refine ⟨by by_contra hne; unfold u32VarintFieldEncodedLen at hlen; simp only [hne, ↓reduceIte] at hlen; omega,
    bytesFieldEncodedLen_eq_zero (by omega), bytesFieldEncodedLen_eq_zero (by omega), bytesFieldEncodedLen_eq_zero (by omega),
    by by_contra hne; simp only [hne, ↓reduceIte] at hlen; omega, List.eq_nil_of_length_eq_zero h0⟩

private theorem bytes_field_nonzero_add {bs : List (BitVec 8)} (acc : Nat)
    (h : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    BitVec.ofNat 64 bs.length +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 bs.length ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 +
      BitVec.ofNat 64 (1 + acc) = BitVec.ofNat 64 (acc + bytesFieldEncodedLen bs) := by
  rw [show BitVec.ofNat 64 (1 + acc) = 1#64 + BitVec.ofNat 64 acc by rw [BitVec.ofNat_add],
      ← BitVec.add_assoc, bytes_field_nonzero h, ofNat_add_comm_eq]

private def SpkEncSavedRegs (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 128#64 ∧
  CalleeSavedPreserved { rb with
    sp := rb.sp - 128#64, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
    x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27, x29 := r.x29 } r

private theorem spkEncSavedRegs_after_call {rb rCur rMid rbRet : MachineRegs}
    (hs : SpkEncSavedRegs rb rCur) (hcall : CalleeSavedPreserved rMid rbRet) (hsp : rMid.sp = rb.sp - 128#64 := by rfl)
    (hmid : CalleeSavedPreserved { rCur with
      x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22,
      x23 := rMid.x23, x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26, x27 := rMid.x27, x29 := rMid.x29, sp := rMid.sp } rMid := by exact {}) :
    SpkEncSavedRegs rb { rbRet with
      x19 := rMid.x19, x20 := rMid.x20, x21 := rMid.x21, x22 := rMid.x22, x23 := rMid.x23,
      x24 := rMid.x24, x25 := rMid.x25, x26 := rMid.x26, x27 := rMid.x27, x28 := rMid.x28, x29 := rMid.x29, sp := rMid.sp } :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl,
    x26_eq := rfl, x27_eq := rfl, x28_eq := hmid.x28_eq.trans hs.2.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hcall.d8_eq.trans (hmid.d8_eq.trans hs.2.d8_eq), d9_eq := hcall.d9_eq.trans (hmid.d9_eq.trans hs.2.d9_eq),
    d10_eq := hcall.d10_eq.trans (hmid.d10_eq.trans hs.2.d10_eq), d11_eq := hcall.d11_eq.trans (hmid.d11_eq.trans hs.2.d11_eq),
    d12_eq := hcall.d12_eq.trans (hmid.d12_eq.trans hs.2.d12_eq), d13_eq := hcall.d13_eq.trans (hmid.d13_eq.trans hs.2.d13_eq),
    d14_eq := hcall.d14_eq.trans (hmid.d14_eq.trans hs.2.d14_eq), d15_eq := hcall.d15_eq.trans (hmid.d15_eq.trans hs.2.d15_eq) }⟩

private theorem spkEncSavedRegs_step {rb rCur rNext : MachineRegs}
    (hs : SpkEncSavedRegs rb rCur) (hsp : rNext.sp = rb.sp - 128#64 := by rfl)
    (hnext : CalleeSavedPreserved { rCur with
      x19 := rNext.x19, x20 := rNext.x20, x21 := rNext.x21, x22 := rNext.x22,
      x23 := rNext.x23, x24 := rNext.x24, x25 := rNext.x25, x26 := rNext.x26, x27 := rNext.x27, x29 := rNext.x29, sp := rNext.sp } rNext := by exact {}) :
    SpkEncSavedRegs rb rNext :=
  ⟨hsp, {
    x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl,
    x26_eq := rfl, x27_eq := rfl, x28_eq := hnext.x28_eq.trans hs.2.x28_eq, x29_eq := rfl, sp_eq := hsp,
    d8_eq := hnext.d8_eq.trans hs.2.d8_eq, d9_eq := hnext.d9_eq.trans hs.2.d9_eq, d10_eq := hnext.d10_eq.trans hs.2.d10_eq,
    d11_eq := hnext.d11_eq.trans hs.2.d11_eq, d12_eq := hnext.d12_eq.trans hs.2.d12_eq, d13_eq := hnext.d13_eq.trans hs.2.d13_eq,
    d14_eq := hnext.d14_eq.trans hs.2.d14_eq, d15_eq := hnext.d15_eq.trans hs.2.d15_eq }⟩

private def SpkEncFrameSaved (spF : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit spF 8 ∗ ptsTo (spF + 0x20#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsToU64 (spF + 0x30#64) .full rb.x27 ∗ ptsToUninit (spF + 0x38#64) 8 ∗
  ptsTo (spF + 0x40#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (spF + 0x50#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (spF + 0x60#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (spF + 0x70#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private def SpkRecUnpacked (γ : GName) (recPtr : BitVec 64) (dqRec : Dfrac)
    (rec : SignedPreKeyRecordStructure) (pkCap skCap sigCap : Nat) (pkPtr skPtr sigPtr : BitVec 64) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr dqRec (BitVec.ofNat 64 pkCap) ∗ ptsToU64 (recPtr + 8#64) dqRec pkPtr ∗
  ptsToU64 (recPtr + 16#64) dqRec (BitVec.ofNat 64 rec.publicKey.length) ∗
  SpqrSendVarintBytes.VecElemTail (MallocngBlock γ) pkPtr dqRec pkCap rec.publicKey ∗
  ptsToU64 (recPtr + 24#64) dqRec (BitVec.ofNat 64 skCap) ∗ ptsToU64 (recPtr + 0x20#64) dqRec skPtr ∗
  ptsToU64 (recPtr + 0x28#64) dqRec (BitVec.ofNat 64 rec.privateKey.length) ∗
  SpqrSendVarintBytes.VecElemTail (MallocngBlock γ) skPtr dqRec skCap rec.privateKey ∗
  ptsToU64 (recPtr + 48#64) dqRec (BitVec.ofNat 64 sigCap) ∗ ptsToU64 (recPtr + 0x38#64) dqRec sigPtr ∗
  ptsToU64 (recPtr + 0x40#64) dqRec (BitVec.ofNat 64 rec.signature.length) ∗
  SpqrSendVarintBytes.VecElemTail (MallocngBlock γ) sigPtr dqRec sigCap rec.signature ∗
  ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗ ptsToU32 (recPtr + 80#64) dqRec rec.id ∗ ptsTo (recPtr + 84#64) dqRec pad4

private def SpkEncPost (γ : GName) (pl : LinkPlacement) (rb : MachineRegs)
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
    (RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
      SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - spkEncodeToVecPoolPhys rec) (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))

private def SpkLenReach {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (γ : GName) (rb : MachineRegs) (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap : Nat) (pkPtr skPtr sigPtr : BitVec 64) (pad4 : List (BitVec 8))
    (off : BitVec 64) (r : MachineRegs) : Prop :=
  Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + off)
    (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
      ptsToUninit (rb.sp - 128#64 + 8#64) 24 ∗ SpkRecUnpacked γ recPtr dqRec rec pkCap skCap sigCap pkPtr skPtr sigPtr pad4 ∗
      ptsToUninit sretPtr 24 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    (SpkEncPost γ pl rb sretPtr recPtr dqRec rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)

private theorem spk_post_mono {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {P A B : SepProp} (h : Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗ A))
    (hab : A ⊢ B) :
    Reaches onExit pc P (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗ B) :=
  Reaches.mono_post (fun _ => sepConj_mono_right _ (AtomSep.sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hab)))) h

local macro "spk_enc_bytes_field_ne" g:ident "," dq:ident "," tagNum:num "," keyByte:term ","
    bsPrev:ident "," fld:ident "," fldPtr:ident "," fldCap:ident ","
    hf24:ident "," hfLe:ident "," hf63:ident "," hfNe:ident "," hfBd:ident "," hf64:ident ","
    fldAddr:term "," bufPtr:ident "," finalBs:ident "," rb:ident ","
    hfinal:ident "," hvarint:ident "," hs:ident "," hplR:ident "," hrt:ident ","
    midBs:ident "," hmidDef:ident "," hsM:ident "," hc0:ident "," hflEq:ident : tactic =>
  `(tactic| (
    have hpos_f : 1 ≤ ($fld).length := (bv64_ofNat_ne_zero_iff $hf64).mp (by simpa using ‹(BitVec.ofNat 64 ($fld).length == 0#64) = false›)
    have hne_f : $fld ≠ [] := fun h0 => by subst h0; simp at hpos_f
    have $hflEq:ident : encodeProto3BytesField $tagNum $fld =
        [$keyByte] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ($fld).length) ++ $fld :=
      spk_bytes_field_ne (tag := $tagNum) (kb := $keyByte) rfl hne_f
    have hfl_ge : ($bsPrev).length + 1 +
        (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ($fld).length)).length + ($fld).length ≤ ($finalBs).length := by
      rw [← $hfinal:term, $hflEq:term]; simp [List.length_append]; omega
    have hpos : 0 < ($finalBs).length := by omega
    have $hc0:ident : ($finalBs).length ≠ 0 := by omega
    sym_open_inv SpqrByteVecCapOwn as ⟨hvec24, _, hcap63, hbuf_ne, hbuf_bd⟩
    simp only [$hc0:term, ↓reduceIte]
    have ha10 : ((($rb).sp - 128#64) + 8#64) + 8#64 = (($rb).sp - 128#64) + 0x10#64 := by bv_omega
    have ha18 : ((($rb).sp - 128#64) + 8#64) + 16#64 = (($rb).sp - 128#64) + 0x18#64 := by bv_omega
    rw [ha10, ha18]; sym_steps; sym_branch hbeq
    · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hbeq
    rw [uninit_split_at $bufPtr ($bsPrev).length 1 ($finalBs).length (by omega) hbuf_bd]; sym_steps
    rw [bv64_ofNat_add_one (by omega : ($bsPrev).length + 1 < 2 ^ 64), ← ha10, ← ha18]
    sep_rw [store_byte_cap_close (($rb).sp - 128#64 + 8#64) $bufPtr ($finalBs).length $bsPrev $keyByte hvec24 (by omega) hcap63 hbuf_ne hbuf_bd]
    have hcall_v := $hvarint (BitVec.ofNat 64 ($fld).length) (($rb).sp - 128#64 + 8#64) $bufPtr ($finalBs).length ($bsPrev ++ [$keyByte])
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt $hf64]; omega)
    have hfit_v : ($bsPrev ++ [$keyByte]).length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ($fld).length)).length ≤ ($finalBs).length := by
      rw [List.length_append, List.length_singleton]; omega
    sym_call hcall_v
    have hs_v := spkEncSavedRegs_after_call $hs ‹CalleeSavedPreserved _ _›
    generalize $hmidDef:ident : ($bsPrev ++ [$keyByte]) ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (BitVec.ofNat 64 ($fld).length) = $midBs:ident
    have hmid_fit : ($midBs).length + ($fld).length ≤ ($finalBs).length := by
      rw [← $hmidDef:term, List.length_append, List.length_append, List.length_singleton]; omega
    sym_open_inv SpqrByteVecCapOwn as ⟨_, hmid_le, _, _, _⟩
    simp only [$hc0:term, ↓reduceIte]; rw [ha10, ha18]; sym_steps; sym_branch hhi
    · exfalso; have hlt := (bv64_sub_lt_iff hmid_le hcap63 (by omega : ($fld).length < 2 ^ 63)).mp (by simpa using hhi); omega
    rw [vecElemTail_pos (MallocngBlock $g) $fldPtr $dq $fldCap $fld (by omega)]
    rw [uninit_split_at $bufPtr ($midBs).length ($fld).length ($finalBs).length hmid_fit hbuf_bd]; sym_steps
    have hmc := ctx_memcpy_uninit_ok (onExit := ‹ProcessOutcome → Prop›) $dq $fld $hplR $hrt
    have hf_nat : (BitVec.ofNat 64 ($fld).length).toNat = ($fld).length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt $hf64]
    have hmc_pure : ($fld).length = (BitVec.ofNat 64 ($fld).length).toNat ∧
        ($bufPtr + BitVec.ofNat 64 ($midBs).length).toNat + (BitVec.ofNat 64 ($fld).length).toNat ≤ 2 ^ 64 ∧
        ($fldPtr).toNat + (BitVec.ofNat 64 ($fld).length).toNat ≤ 2 ^ 64 := by
      rw [hf_nat]; exact ⟨rfl, by bv_omega, by omega⟩
    rw [show ptsToUninit ($bufPtr + BitVec.ofNat 64 ($midBs).length) ($fld).length =
      ptsToUninit ($bufPtr + BitVec.ofNat 64 ($midBs).length) (BitVec.ofNat 64 ($fld).length).toNat by rw [hf_nat]]
    sym_call hmc
    have $hsM:ident := spkEncSavedRegs_after_call hs_v ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨_⟩; sym_steps
    sep_rw [Entails.of_eq (ptsTo_append_at $bufPtr $midBs $fld (by omega))]
    rw [bv64_add_ofNat ($midBs).length ($fld).length, ← ha10, ← ha18]
    have hlen_m : ($midBs ++ $fld).length = ($midBs).length + ($fld).length := List.length_append ..
    rw [← hlen_m]
    sep_rw [Entails.of_eq (vecElemTail_pos (MallocngBlock $g) $fldPtr $dq $fldCap $fld (by omega)).symm]
    try (rw [← ‹(_ + 8#64) = _›, ← ‹(_ + 16#64) = _›])
    sep_rw [pack_rustVecU8Own (MallocngBlock $g) $fldAddr $fldPtr $dq $fldCap $fld $hf24 $hfLe $hf63 $hfNe $hfBd]
    sep_rw [pack_byteVecCapOwn (($rb).sp - 128#64 + 8#64) $bufPtr ($finalBs).length ($midBs ++ $fld)
      hpos hvec24 (by rw [hlen_m]; exact hmid_fit) hcap63 hbuf_ne hbuf_bd]))

section SpkEnc

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {γ : GName}
variable {rb : MachineRegs} (hcode : ctx ⊢ CodeAtomLoaded cliSpkEncodeToVecAtom pl)
variable (sretPtr : BitVec 64) (hsp : rb.sp.toNat % 16 = 0) (hsp_bd : 128 + (64 + 4960) ≤ rb.sp.toNat) (hsret_bd : sretPtr.toNat + 24 ≤ 2 ^ 64)
include hcode hsp hsp_bd hsret_bd

private theorem spk_enc_epilogue_at_2fc {r : MachineRegs} (bufPtr : BitVec 64) (finalBs : List (BitVec 8)) (rest : SepProp)
    (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length finalBs ∗
        (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length) ∗ ptsToUninit sretPtr 24 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ rest)) := by
  set spF := rb.sp - 128#64; have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := sretPtr } by cases r; dsimp [spF] at hsp_r hx19; subst hsp_r hx19; rfl]
  dsimp only [SpkEncFrameSaved]; sym_open_inv SpqrByteVecCapOwn as ⟨_, _, hcap63, hbuf_ne, hbuf_bd⟩
  have ha10 : (spF + 8#64) + 8#64 = spF + 0x10#64 := by bv_omega
  have ha18 : (spF + 8#64) + 16#64 = spF + 0x18#64 := by bv_omega
  rw [ha10, ha18]
  sep_rw [Entails.of_eq (by rw [← ha10]; exact (ptsTo_pair64 (spF + 8#64) (BitVec.ofNat 64 finalBs.length) bufPtr).symm :
    (ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 finalBs.length) ∗ ptsToU64 (spF + 0x10#64) .full bufPtr) =
      ptsTo (spF + 8#64) .full (leBytes64 (BitVec.ofNat 64 finalBs.length) ++ leBytes64 bufPtr))]
  dsimp only [spF]; sym_steps; have hcs_fields := hs.2; cases hcs_fields; sym_stack_free; sym_ret
  refine Entails.trans ?_ (bupd_intro _); simp only [AtomSep.Pure.leBytes128_append]; rw [ptsTo_pair64]
  sep_rw [(by unfold RustVecU8Own; refine Entails.trans ?_ (sepExists_intro _ finalBs.length); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
              refine pure_sepConj_intro_left ⟨hsret_bd, Nat.le_refl _, hcap63, hbuf_ne, hbuf_bd⟩ ?_; simp only [↓reduceIte]; split <;> sep_perm :
    (ptsToU64 sretPtr .full (BitVec.ofNat 64 finalBs.length) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗ ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 finalBs.length) ∗
      (if finalBs.length = 0 then emp else ptsTo bufPtr .full finalBs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 finalBs.length) (finalBs.length - finalBs.length)) ∗
      (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length)) ⊢ RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs)]
  sep_frame

private theorem spk_enc_field5_at_2bc {r : MachineRegs} (bufPtr ts : BitVec 64) (bs4 finalBs : List (BitVec 8)) (rest : SepProp)
    (hfinal : bs4 ++ encodeProto3Fixed64Field 5 ts = finalBs) (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) (hx27 : r.x27 = ts) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x2bc#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length bs4 ∗
        (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length) ∗ ptsToUninit sretPtr 24 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ rest)) := by
  set spF := rb.sp - 128#64; have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := sretPtr, x27 := ts } by cases r; dsimp [spF] at hsp_r hx19 hx27; subst hsp_r hx19 hx27; rfl]
  dsimp only [spF]; sym_branch hcbz_ts
  · have hts0 : ts = 0#64 := by simpa using hcbz_ts
    rw [show bs4 = finalBs by rw [← hfinal, hts0]; exact (List.append_nil _).symm]
    exact spk_enc_epilogue_at_2fc hcode sretPtr hsp hsp_bd hsret_bd bufPtr finalBs rest (spkEncSavedRegs_step hs) rfl
  · have hf5 : encodeProto3Fixed64Field 5 ts = [41#8] ++ leBytes64 ts := spk_field5_ne (by simpa using hcbz_ts)
    have hfl_eq : finalBs.length = bs4.length + 9 := by rw [← hfinal, hf5, List.length_append, List.length_append, List.length_singleton]; have : (leBytes64 ts).length = 8 := rfl; omega
    have hpos : 0 < finalBs.length := by omega
    have hc0 : finalBs.length ≠ 0 := by omega
    sym_open_inv SpqrByteVecCapOwn as ⟨hvec24, _, hcap63, hbuf_ne, hbuf_bd⟩
    simp only [hc0, ↓reduceIte]
    have ha10 : ((rb.sp - 128#64) + 8#64) + 8#64 = (rb.sp - 128#64) + 0x10#64 := by bv_omega
    have ha18 : ((rb.sp - 128#64) + 8#64) + 16#64 = (rb.sp - 128#64) + 0x18#64 := by bv_omega
    rw [ha10, ha18]; sym_steps; sym_branch hbeq
    · exfalso; exact bv64_cap_ne_len (by omega) hcap63 hbeq
    rw [uninit_split_at bufPtr bs4.length 1 finalBs.length (by omega) hbuf_bd]; sym_steps; sym_branch hls
    · exfalso; rw [show BitVec.ofNat 64 finalBs.length - (BitVec.ofNat 64 bs4.length + 1#64) = 8#64 by bv_omega] at hls; exact absurd hls (by decide)
    rw [bv64_ofNat_add_one (by omega : bs4.length + 1 < 2 ^ 64), uninit_split_at bufPtr (bs4.length + 1) 8 finalBs.length (by omega) hbuf_bd]
    sym_step; sym_step; sym_step
    rw [show BitVec.ofNat 64 (bs4.length + 1) + 8#64 = BitVec.ofNat 64 finalBs.length by bv_omega]
    have hpts1 : ptsTo bufPtr .full bs4 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs4.length) .full [41#8] = ptsTo bufPtr .full (bs4 ++ [41#8]) :=
      ptsTo_append_at bufPtr bs4 [41#8] (by simp; omega)
    have hpts2 : ptsTo bufPtr .full (bs4 ++ [41#8]) ∗ ptsTo (bufPtr + BitVec.ofNat 64 (bs4.length + 1)) .full (leBytes64 ts) = ptsTo bufPtr .full finalBs := by
      rw [show bs4.length + 1 = (bs4 ++ [41#8]).length by simp, show finalBs = (bs4 ++ [41#8]) ++ leBytes64 ts by rw [← hfinal, hf5, List.append_assoc]]
      exact ptsTo_append_at bufPtr _ _ (by simp [leBytes64]; omega)
    sep_rw [(by refine Entails.trans (by sep_perm) (Entails.of_eq (by rw [← AtomSep.sepConj_assoc, hpts1, hpts2])) :
      (ptsTo bufPtr .full bs4 ∗ ptsTo (bufPtr + BitVec.ofNat 64 bs4.length) .full [41#8] ∗ ptsTo (bufPtr + BitVec.ofNat 64 (bs4.length + 1)) .full (leBytes64 ts)) ⊢ ptsTo bufPtr .full finalBs)]
    sep_rw [(by rw [← ha10, ← ha18, show bs4.length + 1 + 8 = finalBs.length by omega]
                exact pack_byteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length finalBs hpos hvec24 (Nat.le_refl _) hcap63 hbuf_ne hbuf_bd :
      (ptsToU64 (rb.sp - 128#64 + 8#64) .full (BitVec.ofNat 64 finalBs.length) ∗ ptsToU64 (rb.sp - 128#64 + 0x10#64) .full bufPtr ∗
       ptsToU64 (rb.sp - 128#64 + 0x18#64) .full (BitVec.ofNat 64 finalBs.length) ∗ ptsTo bufPtr .full finalBs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 (bs4.length + 1 + 8)) (finalBs.length - (bs4.length + 1 + 8))) ⊢
      SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length finalBs)]
    refine reaches_perm_after_1 (spk_enc_epilogue_at_2fc hcode sretPtr hsp hsp_bd hsret_bd bufPtr finalBs rest (spkEncSavedRegs_step hs) rfl) ?_
    simp only [hc0, ↓reduceIte]; sep_perm

variable (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
variable (hvarint : ∀ val vecPtr bufPtr cap bs, val.toNat < 2 ^ 63 →
  AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
include hplR hplK hrt hvarint

private theorem spk_enc_field4_at_254 {r : MachineRegs} (recPtr bufPtr : BitVec 64) (dqRec : Dfrac)
    (sig : List (BitVec 8)) (ts : BitVec 64) (bs3 finalBs : List (BitVec 8)) (rest : SepProp)
    (hfinal : bs3 ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts = finalBs)
    (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) (hx20 : r.x20 = BitVec.ofNat 64 sig.length) (hx21 : r.x21 = recPtr) (hx27 : r.x27 = ts) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x254#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length bs3 ∗
        (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length) ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ ptsToUninit sretPtr 24 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ rest)) := by
  set spF := rb.sp - 128#64; have hv288 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x288; have hv2b0 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x2b0
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 sig.length, x21 := recPtr, x27 := ts } by
    cases r; dsimp [spF] at hsp_r hx19 hx20 hx21 hx27; subst hsp_r hx19 hx20 hx21 hx27; rfl]
  conv => arg 3; rw [unpack_rustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig]
  sym_open_inv as ⟨sigCap, sigPtr, hsig24, hsig_le, hsig63, hsig_ne, hsig_bd⟩
  have hsig64 : sig.length < 2 ^ 64 := by omega
  have ha38 : (recPtr + 48#64) + 8#64 = recPtr + 0x38#64 := by bv_omega
  have ha40 : (recPtr + 48#64) + 16#64 = recPtr + 0x40#64 := by bv_omega
  rw [ha38, ha40]; dsimp only [spF]; sym_branch hcbz_sig
  · have hnil : sig = [] := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff hsig64).mp (by simpa using hcbz_sig))
    rw [← ha38, ← ha40]; sep_rw [pack_rustVecU8Own (MallocngBlock γ) (recPtr + 48#64) sigPtr dqRec sigCap sig hsig24 hsig_le hsig63 hsig_ne hsig_bd]
    refine reaches_perm_after_1 (spk_enc_field5_at_2bc hcode sretPtr hsp hsp_bd hsret_bd bufPtr ts bs3 finalBs
      (RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ rest) (by rw [← hfinal, hnil]; exact congrArg (· ++ _) (List.append_nil _).symm)
      (spkEncSavedRegs_step hs) rfl rfl) (by sep_perm)
  · spk_enc_bytes_field_ne γ, dqRec, 4, 0x22#8, bs3, sig, sigPtr, sigCap, hsig24, hsig_le, hsig63, hsig_ne, hsig_bd, hsig64,
      (recPtr + 48#64), bufPtr, finalBs, rb, hfinal, hvarint, hs, hplR, hrt, midBs, hmid_def, hs_m, hc0, hf4
    refine reaches_perm_after_2 (spk_enc_field5_at_2bc hcode sretPtr hsp hsp_bd hsret_bd bufPtr ts (midBs ++ sig) finalBs
      (RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ rest)
      (by rw [← hmid_def, ← hfinal, hf4]; simp only [List.append_assoc]) (spkEncSavedRegs_step hs_m) rfl rfl)
      (by simp only [hc0, ↓reduceIte]; sep_perm)

private theorem spk_enc_field3_at_1ec {r : MachineRegs} (recPtr bufPtr : BitVec 64) (dqRec : Dfrac)
    (sk sig : List (BitVec 8)) (ts : BitVec 64) (bs2 finalBs : List (BitVec 8)) (rest : SepProp)
    (hfinal : bs2 ++ encodeProto3BytesField 3 sk ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts = finalBs)
    (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) (hx20 : r.x20 = BitVec.ofNat 64 sig.length)
    (hx21 : r.x21 = recPtr) (hx22 : r.x22 = BitVec.ofNat 64 sk.length) (hx27 : r.x27 = ts) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x1ec#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length bs2 ∗
        (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length) ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗
        ptsToUninit sretPtr 24 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗
          RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ rest)) := by
  set spF := rb.sp - 128#64; have hv220 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x220; have hv248 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x248
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 sig.length, x21 := recPtr, x22 := BitVec.ofNat 64 sk.length, x27 := ts } by
    cases r; dsimp [spF] at hsp_r hx19 hx20 hx21 hx22 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx27; rfl]
  conv => arg 3; rw [unpack_rustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk]
  sym_open_inv as ⟨skCap, skPtr, hsk24, hsk_le, hsk63, hsk_ne, hsk_bd⟩
  have hsk64 : sk.length < 2 ^ 64 := by omega
  have ha20 : (recPtr + 24#64) + 8#64 = recPtr + 0x20#64 := by bv_omega
  have ha28 : (recPtr + 24#64) + 16#64 = recPtr + 0x28#64 := by bv_omega
  rw [ha20, ha28]; dsimp only [spF]; sym_branch hcbz_sk
  · have hnil : sk = [] := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff hsk64).mp (by simpa using hcbz_sk))
    rw [← ha20, ← ha28]; sep_rw [pack_rustVecU8Own (MallocngBlock γ) (recPtr + 24#64) skPtr dqRec skCap sk hsk24 hsk_le hsk63 hsk_ne hsk_bd]
    refine spk_post_mono (reaches_perm_after_1 (spk_enc_field4_at_254 (γ := γ) hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec sig ts bs2 finalBs
      (RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗ rest)
      (by rw [← hfinal, hnil]; simp only [encodeProto3BytesField, ↓reduceIte, List.append_nil]) (spkEncSavedRegs_step hs) rfl rfl rfl rfl) (by sep_perm)) (by sep_perm)
  · spk_enc_bytes_field_ne γ, dqRec, 3, 0x1a#8, bs2, sk, skPtr, skCap, hsk24, hsk_le, hsk63, hsk_ne, hsk_bd, hsk64,
      (recPtr + 24#64), bufPtr, finalBs, rb, hfinal, hvarint, hs, hplR, hrt, midBs, hmid_def, hs_m, hc0, hf3
    refine spk_post_mono (reaches_perm_after_2 (spk_enc_field4_at_254 (γ := γ) hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec sig ts (midBs ++ sk) finalBs
      (RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗ rest)
      (by rw [← hmid_def, ← hfinal, hf3]; simp only [List.append_assoc]) (spkEncSavedRegs_step hs_m) rfl rfl rfl rfl)
      (by simp only [hc0, ↓reduceIte]; sep_perm)) (by sep_perm)

private theorem spk_enc_field2_at_184 {r : MachineRegs} (recPtr bufPtr : BitVec 64) (dqRec : Dfrac)
    (pk sk sig : List (BitVec 8)) (ts : BitVec 64) (bs1 finalBs : List (BitVec 8)) (rest : SepProp)
    (hfinal : bs1 ++ encodeProto3BytesField 2 pk ++ encodeProto3BytesField 3 sk ++ encodeProto3BytesField 4 sig ++ encodeProto3Fixed64Field 5 ts = finalBs)
    (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) (hx20 : r.x20 = BitVec.ofNat 64 sig.length)
    (hx21 : r.x21 = recPtr) (hx22 : r.x22 = BitVec.ofNat 64 sk.length) (hx23 : r.x23 = BitVec.ofNat 64 pk.length) (hx27 : r.x27 = ts) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x184#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr finalBs.length bs1 ∗
        (if finalBs.length = 0 then emp else MallocngBlock γ bufPtr finalBs.length) ∗
        RustVecU8Own (MallocngBlock γ) recPtr dqRec pk ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ ptsToUninit sretPtr 24 ∗ rest)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full finalBs ∗ RustVecU8Own (MallocngBlock γ) recPtr dqRec pk ∗
          RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec sk ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec sig ∗ rest)) := by
  set spF := rb.sp - 128#64; have hv1b8 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x1b8; have hv1e0 := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x1e0
  have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 sig.length, x21 := recPtr, x22 := BitVec.ofNat 64 sk.length, x23 := BitVec.ofNat 64 pk.length, x27 := ts } by
    cases r; dsimp [spF] at hsp_r hx19 hx20 hx21 hx22 hx23 hx27; subst hsp_r hx19 hx20 hx21 hx22 hx23 hx27; rfl]
  conv => arg 3; rw [unpack_rustVecU8Own (MallocngBlock γ) recPtr dqRec pk]
  sym_open_inv as ⟨pkCap, pkPtr, hpk24, hpk_le, hpk63, hpk_ne, hpk_bd⟩
  have hpk64 : pk.length < 2 ^ 64 := by omega
  dsimp only [spF]; sym_branch hcbz_pk
  · have hnil : pk = [] := List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff hpk64).mp (by simpa using hcbz_pk))
    sep_rw [pack_rustVecU8Own (MallocngBlock γ) recPtr pkPtr dqRec pkCap pk hpk24 hpk_le hpk63 hpk_ne hpk_bd]
    refine spk_post_mono (reaches_perm_after_1 (spk_enc_field3_at_1ec (γ := γ) hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec sk sig ts bs1 finalBs
      (RustVecU8Own (MallocngBlock γ) recPtr dqRec pk ∗ rest)
      (by rw [← hfinal, hnil]; simp only [encodeProto3BytesField, ↓reduceIte, List.append_nil]) (spkEncSavedRegs_step hs) rfl rfl rfl rfl rfl) (by sep_perm)) (by sep_perm)
  · spk_enc_bytes_field_ne γ, dqRec, 2, 0x12#8, bs1, pk, pkPtr, pkCap, hpk24, hpk_le, hpk63, hpk_ne, hpk_bd, hpk64,
      recPtr, bufPtr, finalBs, rb, hfinal, hvarint, hs, hplR, hrt, midBs, hmid_def, hs_m, hc0, hf2
    refine spk_post_mono (reaches_perm_after_2 (spk_enc_field3_at_1ec (γ := γ) hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec sk sig ts (midBs ++ pk) finalBs
      (RustVecU8Own (MallocngBlock γ) recPtr dqRec pk ∗ rest)
      (by rw [← hmid_def, ← hfinal, hf2]; simp only [List.append_assoc]) (spkEncSavedRegs_step hs_m) rfl rfl rfl rfl rfl)
      (by simp only [hc0, ↓reduceIte]; sep_perm)) (by sep_perm)

private theorem spk_enc_alloc_field1_at_128 {r : MachineRegs} (pool : KeygenPoolContracts onExit pl ctx γ)
    (recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (recTail : SepProp)
    (hout_le : (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30)
    (hphys : spkEncodeToVecPoolPhys rec ≤ remPhys) (hslots : spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400)
    (hs : SpkEncSavedRegs rb r) (hx19 : r.x19 = sretPtr) (hx20 : r.x20 = BitVec.ofNat 64 rec.signature.length)
    (hx21 : r.x21 = recPtr) (hx22 : r.x22 = BitVec.ofNat 64 rec.privateKey.length)
    (hx23 : r.x23 = BitVec.ofNat 64 rec.publicKey.length) (hx24 : r.x24 = rec.id.zeroExtend 64)
    (hx25 : r.x25 = BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length) (hx27 : r.x27 = rec.timestamp) :
    Reaches onExit (pl.atomAddr cliSpkEncodeToVecAtom.id + 0x128#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 128#64) (64 + 4960) ∗ SpkEncFrameSaved (rb.sp - 128#64) rb ∗
        ptsToUninit (rb.sp - 128#64 + 8#64) 24 ∗ RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey ∗
        RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature ∗
        ptsToUninit sretPtr 24 ∗ recTail ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp (192 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) sretPtr .full (SignedPreKeyRecordStructure.encode rec) ∗
          RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey ∗
          RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey ∗
          RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature ∗ recTail ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - spkEncodeToVecPoolPhys rec) (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))) := by
  set spF := rb.sp - 128#64; set outBs := SignedPreKeyRecordStructure.encode rec
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hv12c := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x12c; have hv13c := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x13c
  have hv16c := hplK.no_veneers cliSpkEncodeToVecAtom.id 0x16c
  have hsp_r := hs.1
  have hvec24 : (rb.sp - 128#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := sp_sub_add_bound (frame := 128) (off := 8) (sz := 24) (by omega) (by omega)
  have hout63 : outBs.length < 2 ^ 63 := by omega
  have hout64 : outBs.length < 2 ^ 64 := by omega
  have ha18 : ((rb.sp - 128#64) + 8#64) + 16#64 = (rb.sp - 128#64) + 0x18#64 := by bv_omega
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      sp := spF, x19 := sretPtr, x20 := BitVec.ofNat 64 rec.signature.length, x21 := recPtr,
      x22 := BitVec.ofNat 64 rec.privateKey.length, x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64,
      x25 := BitVec.ofNat 64 outBs.length, x27 := rec.timestamp } by
    cases r; dsimp [spF, outBs] at hsp_r hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27
    subst hsp_r hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx27; rfl]
  dsimp only [spF]; sym_branch hcbz_len
  · have hlen0 : outBs.length = 0 := (bv64_ofNat_eq_zero_iff hout64).mp (by simpa using hcbz_len)
    obtain ⟨hid0, _, _, _, _, _⟩ := spk_encode_len_zero rec hlen0
    sym_steps; sym_branch hcbnz_id
    · exfalso; rw [hid0] at hcbnz_id; exact absurd hcbnz_id (by decide)
    sep_rw [deserHeap0_mono γ pl (remPhys := remPhys) (remPhys' := remPhys - spkEncodeToVecPoolPhys rec)
      (remSlots6400 := remSlots6400) (remSlots6400' := remSlots6400 - spkEncodeToVecPoolSlots6400 rec) (Nat.sub_le _ _) (Nat.sub_le _ _)]
    rw [ptsTo_pair64, ← ha18, show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl]
    sep_rw [(by rw [hlen0]; unfold SpqrByteVecCapOwn; refine pure_sepConj_intro_left ⟨hvec24, by decide, by decide, by decide, by decide⟩ ?_; simp only [↓reduceIte]; sep_perm :
      (ptsToU64 (rb.sp - 128#64 + 8#64) .full 0#64 ∗ ptsToU64 ((rb.sp - 128#64 + 8#64) + 8#64) .full 1#64 ∗ ptsToU64 ((rb.sp - 128#64 + 8#64) + 16#64) .full 0#64) ⊢
        SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) 1#64 outBs.length [])]
    refine reaches_perm_after_2 (spk_enc_field2_at_184 hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr 1#64 dqRec
      rec.publicKey rec.privateKey rec.signature rec.timestamp [] outBs
      (recTail ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - spkEncodeToVecPoolPhys rec) (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
      (by dsimp only [outBs]; unfold SignedPreKeyRecordStructure.encode; rw [hid0]; rfl)
      (spkEncSavedRegs_step hs) rfl rfl rfl rfl rfl rfl) (by simp only [hlen0, ↓reduceIte]; sep_perm)
  · have hout_pos : 1 ≤ outBs.length := (bv64_ofNat_ne_zero_iff hout64).mp (by simpa using hcbz_len)
    have hc0 : outBs.length ≠ 0 := by omega
    sym_call hshim; have hs1 := spkEncSavedRegs_after_call hs ‹CalleeSavedPreserved _ _›; sym_steps
    have hrem_p : poolAllocPhys outBs.length ≤ remPhys := by unfold spkEncodeToVecPoolPhys at hphys; dsimp only [outBs] at hphys ⊢; omega
    have hrem_s : poolAllocSlots6400 outBs.length ≤ remSlots6400 := by unfold spkEncodeToVecPoolSlots6400 at hslots; dsimp only [outBs] at hslots ⊢; omega
    have hout_nat : (BitVec.ofNat 64 outBs.length).toNat = outBs.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64]
    have hpure_a : (BitVec.ofNat 64 outBs.length).toNat = outBs.length ∧ 1 ≤ outBs.length ∧ outBs.length ≤ 2 ^ 30 ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ outBs.length ∧ poolAllocPhys outBs.length ≤ remPhys ∧ poolAllocSlots6400 outBs.length ≤ remSlots6400 := by
      rw [hout_nat]; exact ⟨rfl, hout_pos, hout_le, by decide, by change 1 ≤ _; omega, hrem_p, hrem_s⟩
    sym_call (pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor outBs.length remPhys remSlots6400)
    have hs2 := spkEncSavedRegs_after_call hs1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bd⟩
    obtain ⟨bufPtr, hbuf_eq⟩ := exists_eq_of_ne hbuf_ne; rw [hbuf_eq] at hbuf_ne hbuf_bd ⊢
    sym_branch hoom
    · exfalso; simp [hbuf_ne] at hoom
    sep_rw [deserHeap0_mono γ pl (remPhys := remPhys - poolAllocPhys outBs.length) (remPhys' := remPhys - spkEncodeToVecPoolPhys rec)
      (remSlots6400 := remSlots6400 - poolAllocSlots6400 outBs.length) (remSlots6400' := remSlots6400 - spkEncodeToVecPoolSlots6400 rec)
      (by unfold spkEncodeToVecPoolPhys at hphys ⊢; dsimp only [outBs] at hphys ⊢; omega)
      (by unfold spkEncodeToVecPoolSlots6400 at hslots ⊢; dsimp only [outBs] at hslots ⊢; omega)]
    have htr32 : BitVec.truncate 32 (rec.id.zeroExtend 64) = rec.id := by bv_omega
    sym_steps; sym_branch hcbz_id
    · have hid0 : rec.id = 0#32 := by simpa [htr32] using hcbz_id
      rw [ptsTo_pair64]
      sep_rw [(by unfold SpqrByteVecCapOwn; refine pure_sepConj_intro_left ⟨hvec24, by simp, hout63, hbuf_ne, hbuf_bd⟩ ?_
                  simp only [hc0, ↓reduceIte, List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]; sep_perm :
        (ptsToU64 (rb.sp - 128#64 + 8#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsToU64 ((rb.sp - 128#64 + 8#64) + 8#64) .full bufPtr ∗
         ptsToU64 ((rb.sp - 128#64 + 8#64) + 16#64) .full 0#64 ∗ ptsToUninit bufPtr outBs.length) ⊢
          SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr outBs.length [])]
      refine reaches_perm_after_1 (spk_enc_field2_at_184 hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec
        rec.publicKey rec.privateKey rec.signature rec.timestamp [] outBs
        (recTail ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - spkEncodeToVecPoolPhys rec) (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
        (by dsimp only [outBs]; unfold SignedPreKeyRecordStructure.encode; rw [hid0]; rfl)
        (spkEncSavedRegs_step hs2) rfl rfl rfl rfl rfl rfl) (by simp only [hc0, ↓reduceIte]; sep_perm)
    · have hf1 := spk_field1_ne (by simpa [htr32] using hcbz_id)
      have hfit1 : [8#8].length + (CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (rec.id.zeroExtend 64)).length ≤ outBs.length := by
        have h1 := congrArg List.length hf1; rw [List.length_append] at h1
        have h2 : outBs.length = (encodeProto3Uint32Field 1 rec.id).length + (encodeProto3BytesField 2 rec.publicKey).length +
            (encodeProto3BytesField 3 rec.privateKey).length + (encodeProto3BytesField 4 rec.signature).length + (encodeProto3Fixed64Field 5 rec.timestamp).length := by
          dsimp only [outBs]; unfold SignedPreKeyRecordStructure.encode; simp only [List.length_append]
        omega
      rw [show ptsToUninit bufPtr outBs.length = (ptsToUninit bufPtr 1 ∗ ptsToUninit (bufPtr + 1#64) (outBs.length - 1)) by
        rw [← ptsToUninit_add (addr := bufPtr) (m := 1) (n := outBs.length - 1) (by omega), show 1 + (outBs.length - 1) = outBs.length by omega]]
      sym_steps; rw [ptsTo_pair64]
      sep_rw [(by unfold SpqrByteVecCapOwn; refine pure_sepConj_intro_left ⟨hvec24, by simp; omega, hout63, hbuf_ne, hbuf_bd⟩ ?_
                  simp only [hc0, ↓reduceIte, List.length_singleton]; sep_perm :
        (ptsToU64 (rb.sp - 128#64 + 8#64) .full (BitVec.ofNat 64 outBs.length) ∗ ptsToU64 ((rb.sp - 128#64 + 8#64) + 8#64) .full bufPtr ∗
         ptsToU64 ((rb.sp - 128#64 + 8#64) + 16#64) .full 1#64 ∗ ptsTo bufPtr .full [8#8] ∗ ptsToUninit (bufPtr + 1#64) (outBs.length - 1)) ⊢
          SpqrByteVecCapOwn (rb.sp - 128#64 + 8#64) bufPtr outBs.length [8#8])]
      sym_call (hvarint (rec.id.zeroExtend 64) (rb.sp - 128#64 + 8#64) bufPtr outBs.length [8#8]
        (by rw [BitVec.toNat_setWidth_of_le (by decide)]; have := rec.id.isLt; omega))
      have hs3 := spkEncSavedRegs_after_call hs2 ‹CalleeSavedPreserved _ _›; sym_steps
      refine reaches_perm_from_2nd (spk_enc_field2_at_184 hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint recPtr bufPtr dqRec
        rec.publicKey rec.privateKey rec.signature rec.timestamp ([8#8] ++ CryptoVerification.LibsignalSpqrV1.Proto.encodeVarint (rec.id.zeroExtend 64)) outBs
        (recTail ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - spkEncodeToVecPoolPhys rec) (remSlots6400 - spkEncodeToVecPoolSlots6400 rec))
        (by dsimp only [outBs]; unfold SignedPreKeyRecordStructure.encode; rw [hf1])
        (spkEncSavedRegs_step hs3) rfl rfl rfl rfl rfl rfl) (by simp only [hc0, ↓reduceIte]; sep_perm)

private theorem spk_enc_len_at_c4 {r : MachineRegs} (pool : KeygenPoolContracts onExit pl ctx γ)
    (recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap : Nat) (pkPtr skPtr sigPtr : BitVec 64) (pad4 : List (BitVec 8))
    (hrec_bd : recPtr.toNat + 88 ≤ 2 ^ 64) (hpad4 : pad4.length = 4)
    (hpk24 : recPtr.toNat + 24 ≤ 2 ^ 64) (hpk_le : rec.publicKey.length ≤ pkCap) (hpk63 : pkCap < 2 ^ 63) (hpk_ne : pkPtr ≠ 0#64) (hpk_bd : pkPtr.toNat + pkCap ≤ 2 ^ 64)
    (hsk24 : (recPtr + 24#64).toNat + 24 ≤ 2 ^ 64) (hsk_le : rec.privateKey.length ≤ skCap) (hsk63 : skCap < 2 ^ 63) (hsk_ne : skPtr ≠ 0#64) (hsk_bd : skPtr.toNat + skCap ≤ 2 ^ 64)
    (hsig24 : (recPtr + 48#64).toNat + 24 ≤ 2 ^ 64) (hsig_le : rec.signature.length ≤ sigCap) (hsig63 : sigCap < 2 ^ 63) (hsig_ne : sigPtr ≠ 0#64) (hsig_bd : sigPtr.toNat + sigCap ≤ 2 ^ 64)
    (hout_le : (SignedPreKeyRecordStructure.encode rec).length ≤ 2 ^ 30) (hphys : spkEncodeToVecPoolPhys rec ≤ remPhys) (hslots : spkEncodeToVecPoolSlots6400 rec ≤ remSlots6400)
    (hs : SpkEncSavedRegs rb r) (hx8 : r.x8 = BitVec.ofNat 64 (u32VarintFieldEncodedLen rec.id + bytesFieldEncodedLen rec.publicKey + bytesFieldEncodedLen rec.privateKey))
    (hx19 : r.x19 = sretPtr) (hx21 : r.x21 = recPtr) (hx22 : r.x22 = BitVec.ofNat 64 rec.privateKey.length)
    (hx23 : r.x23 = BitVec.ofNat 64 rec.publicKey.length) (hx24 : r.x24 = rec.id.zeroExtend 64) :
    SpkLenReach (onExit := onExit) pl ctx γ rb sretPtr recPtr dqRec rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap pkPtr skPtr sigPtr pad4 0x0c4#64 r := by
  unfold SpkLenReach; set spF := rb.sp - 128#64
  let l123 := u32VarintFieldEncodedLen rec.id + bytesFieldEncodedLen rec.publicKey + bytesFieldEncodedLen rec.privateKey
  let l4 := bytesFieldEncodedLen rec.signature; let l5 := if rec.timestamp = 0#64 then 0 else 9
  have hlen_tot := spk_encode_len rec; have hsp_r := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with
      sp := spF, x8 := BitVec.ofNat 64 l123, x19 := sretPtr, x21 := recPtr,
      x22 := BitVec.ofNat 64 rec.privateKey.length, x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
    cases r; dsimp [spF, l123] at hsp_r hx8 hx19 hx21 hx22 hx23 hx24; subst hsp_r hx8 hx19 hx21 hx22 hx23 hx24; rfl]
  have hfinish_fc : ∀ r_fc : MachineRegs, SpkEncSavedRegs rb r_fc → r_fc.x8 = BitVec.ofNat 64 (l123 + l4) →
      r_fc.x19 = sretPtr → r_fc.x20 = BitVec.ofNat 64 rec.signature.length → r_fc.x21 = recPtr →
      r_fc.x22 = BitVec.ofNat 64 rec.privateKey.length → r_fc.x23 = BitVec.ofNat 64 rec.publicKey.length → r_fc.x24 = rec.id.zeroExtend 64 →
      SpkLenReach (onExit := onExit) pl ctx γ rb sretPtr recPtr dqRec rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap pkPtr skPtr sigPtr pad4 0x0fc#64 r_fc := by
    intro r_fc hs_fc hx8_fc hx19_fc hx20_fc hx21_fc hx22_fc hx23_fc hx24_fc; unfold SpkLenReach; have hsp_fc := hs_fc.1
    conv => arg 3; arg 2; arg 1; rw [show r_fc = { r_fc with
        sp := rb.sp - 128#64, x8 := BitVec.ofNat 64 (l123 + l4), x19 := sretPtr,
        x20 := BitVec.ofNat 64 rec.signature.length, x21 := recPtr, x22 := BitVec.ofNat 64 rec.privateKey.length,
        x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
      cases r_fc; dsimp at hsp_fc hx8_fc hx19_fc hx20_fc hx21_fc hx22_fc hx23_fc hx24_fc
      subst hsp_fc hx8_fc hx19_fc hx20_fc hx21_fc hx22_fc hx23_fc hx24_fc; rfl]
    dsimp only [SpkRecUnpacked]; sym_steps
    rw [show (if (rec.timestamp == 0#64) = true then 0#64 else BitVec.zeroExtend 64 (BitVec.truncate 32 9#64)) = BitVec.ofNat 64 l5 by
      by_cases hts : rec.timestamp = 0#64 <;> simp [l5, hts]]
    sym_branch hhs5
    · exfalso; exact adds_ofNat_hs_false (a := l5) (b := l123 + l4) (by omega) hhs5
    rw [ofNat_add_comm_eq (l123 + l4) l5, show l123 + l4 + l5 = (SignedPreKeyRecordStructure.encode rec).length by omega]
    sym_branch htbz
    · have hrepack_pk := pack_rustVecU8Own (MallocngBlock γ) recPtr pkPtr dqRec pkCap rec.publicKey hpk24 hpk_le hpk63 hpk_ne hpk_bd
      have hrepack_sk := pack_rustVecU8Own (MallocngBlock γ) (recPtr + 24#64) skPtr dqRec skCap rec.privateKey hsk24 hsk_le hsk63 hsk_ne hsk_bd
      have hrepack_sig := pack_rustVecU8Own (MallocngBlock γ) (recPtr + 48#64) sigPtr dqRec sigCap rec.signature hsig24 hsig_le hsig63 hsig_ne hsig_bd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_sk hrepack_sig
      sep_rw [hrepack_pk]; sep_rw [hrepack_sk]; sep_rw [hrepack_sig]
      refine spk_post_mono (reaches_perm_after_3 (spk_enc_alloc_field1_at_128 hcode sretPtr hsp hsp_bd hsret_bd hplR hplK hrt hvarint pool recPtr dqRec rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
        (ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗ ptsToU32 (recPtr + 80#64) dqRec rec.id ∗ ptsTo (recPtr + 84#64) dqRec pad4)
        hout_le hphys hslots (spkEncSavedRegs_step hs_fc) rfl rfl rfl rfl rfl rfl rfl rfl) (by sep_perm)) ?_
      have hclose_rec : (RustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey ∗ RustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey ∗
          RustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature ∗ ptsToU64 (recPtr + 72#64) dqRec rec.timestamp ∗
          ptsToU32 (recPtr + 80#64) dqRec rec.id ∗ ptsTo (recPtr + 84#64) dqRec pad4) ⊢ SignedPreKeyRecordStructureOwn (MallocngBlock γ) recPtr dqRec rec := by
        unfold SignedPreKeyRecordStructureOwn; refine Entails.trans ?_ (sepExists_intro _ pad4)
        exact pure_sepConj_intro_left ⟨hrec_bd, hpad4⟩ (by sep_perm)
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hclose_rec))
    · exfalso; have hb63 : (BitVec.ofNat 64 (SignedPreKeyRecordStructure.encode rec).length).getLsbD 63 = false := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow (by omega : (SignedPreKeyRecordStructure.encode rec).length < 2 ^ 63)]
      simp only [hb63] at htbz; exact Bool.noConfusion htbz
  dsimp only [spF, SpkRecUnpacked]; sym_steps; sym_branch hcbz_sig
  · have hl4_0 : l4 = 0 := by rw [show l4 = bytesFieldEncodedLen rec.signature from rfl, List.eq_nil_of_length_eq_zero ((bv64_ofNat_eq_zero_iff (by omega)).mp hcbz_sig)]; rfl
    sym_steps; sym_branch hhs4
    · exfalso; exact adds_xzr_hs_false hhs4
    exact reaches_perm_from_2nd (hfinish_fc _ (spkEncSavedRegs_step hs) (by simp only [hl4_0, Nat.add_zero]) rfl rfl rfl rfl rfl rfl) (by dsimp only [SpkRecUnpacked]; sep_perm)
  · sym_steps; rw [bytes_field_nonzero hcbz_sig]; sym_branch hlo4
    · exact reaches_perm_from_2nd (hfinish_fc _ (spkEncSavedRegs_step hs) (bytes_field_nonzero_add l123 hcbz_sig) rfl rfl rfl rfl rfl rfl) (by dsimp only [SpkRecUnpacked]; sep_perm)
    · exfalso; exact adds_ofNat_lo_false (a := l4) (b := l123) (by omega) hlo4

end SpkEnc

/-! ## 3. Public Entrypoints (`cli_spk_encode_to_vec_deser_*`, `cli_kyber_pre_key_new_deser_*`) -/

/-- Pooled `<SignedPreKeyRecordStructure as prost::Message>::encode_to_vec` (`C001`) atom contract (`C08`). -/
theorem cli_spk_encode_to_vec_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs, val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSpkEncodeToVecAtom.id) ctx
      (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSpkEncodeToVecAtom pl := Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliSpkEncodeToVecDeserSpec]
  refine reaches_stack_bound_3 fun hsp_bd => reaches_pull_pure_4 fun ⟨hx0, hx1, hsret_bd, hout_le, hphys, hslots⟩ => ?_
  sym_open_inv SignedPreKeyRecordStructureOwn as ⟨pad4, hrec_bd, hpad4⟩
  rw [unpack_rustVecU8Own (MallocngBlock γ) recPtr dqRec rec.publicKey]; sym_open_inv as ⟨pkCap, pkPtr, hpk24, hpk_le, hpk63, hpk_ne, hpk_bd⟩
  rw [unpack_rustVecU8Own (MallocngBlock γ) (recPtr + 24#64) dqRec rec.privateKey]; sym_open_inv as ⟨skCap, skPtr, hsk24, hsk_le, hsk63, hsk_ne, hsk_bd⟩
  rw [unpack_rustVecU8Own (MallocngBlock γ) (recPtr + 48#64) dqRec rec.signature]; sym_open_inv as ⟨sigCap, sigPtr, hsig24, hsig_le, hsig63, hsig_ne, hsig_bd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_stack_alloc 128; set spF := rb.sp - 128#64
  rw [show ptsToUninit spF 128 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 24 ∗ ptsToUninit (spF + 0x20#64) 0x60) by
        have h := ptsToUninit_eq_segments [8, 24, 0x60] spF (by decide)
        simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using h,
      congrArg regsOwn (show rb = { rb with x0 := sretPtr, x1 := recPtr } by cases rb; dsimp at hx0 hx1; subst hx0 hx1; rfl)]
  dsimp only [spF]; sym_steps
  let l1 := u32VarintFieldEncodedLen rec.id; let l2 := bytesFieldEncodedLen rec.publicKey; let l3 := bytesFieldEncodedLen rec.privateKey
  have hlen_tot := spk_encode_len rec; have hs0 : SpkEncSavedRegs rb { rb with sp := rb.sp - 128#64 } := ⟨rfl, {}⟩
  let Goal := SpkLenReach (onExit := onExit) pl ctx γ rb sretPtr recPtr dqRec rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap pkPtr skPtr sigPtr pad4
  have hcall_c4 := fun {r} hs_r hx8 hx19 hx21 hx22 hx23 hx24 =>
    spk_enc_len_at_c4 (r := r) hcode sretPtr hsp (by omega) hsret_bd hplR hplK hrt hvarint pool recPtr dqRec rec
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 pkCap skCap sigCap pkPtr skPtr sigPtr pad4
      hrec_bd hpad4 hpk24 hpk_le hpk63 hpk_ne hpk_bd hsk24 hsk_le hsk63 hsk_ne hsk_bd hsig24 hsig_le hsig63 hsig_ne hsig_bd
      hout_le hphys hslots hs_r hx8 hx19 hx21 hx22 hx23 hx24
  have hjoin_bc : ∀ r_bc : MachineRegs, SpkEncSavedRegs rb r_bc → r_bc.x8 = BitVec.ofNat 64 (l1 + l2) →
      r_bc.x19 = sretPtr → r_bc.x21 = recPtr → r_bc.x22 = BitVec.ofNat 64 rec.privateKey.length →
      r_bc.x23 = BitVec.ofNat 64 rec.publicKey.length → r_bc.x24 = rec.id.zeroExtend 64 → rec.privateKey.length = 0 → Goal 0x0bc#64 r_bc := by
    intro r_bc hs_bc hx8_bc hx19_bc hx21_bc hx22_bc hx23_bc hx24_bc hsk0; dsimp only [Goal, SpkLenReach]
    have hl3_0 : l3 = 0 := by dsimp [l3]; rw [List.eq_nil_of_length_eq_zero hsk0]; rfl
    have hsp_bc := hs_bc.1
    conv => arg 3; arg 2; arg 1; rw [show r_bc = { r_bc with
        sp := rb.sp - 128#64, x8 := BitVec.ofNat 64 (l1 + l2), x19 := sretPtr, x21 := recPtr,
        x22 := BitVec.ofNat 64 rec.privateKey.length, x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
      cases r_bc; dsimp at hsp_bc hx8_bc hx19_bc hx21_bc hx22_bc hx23_bc hx24_bc; subst hsp_bc hx8_bc hx19_bc hx21_bc hx22_bc hx23_bc hx24_bc; rfl]
    sym_steps; sym_branch hhs3; · exfalso; exact adds_xzr_hs_false hhs3
    exact reaches_perm_from_2nd (hcall_c4 (spkEncSavedRegs_step hs_bc) (by simp only [l1, l2, show bytesFieldEncodedLen rec.privateKey = 0 from hl3_0, Nat.add_zero]) rfl rfl rfl rfl rfl) (by sep_perm)
  have hjoin_7c : ∀ r_7c : MachineRegs, SpkEncSavedRegs rb r_7c → r_7c.x8 = BitVec.ofNat 64 (l1 + l2) →
      r_7c.x19 = sretPtr → r_7c.x21 = recPtr → r_7c.x22 = BitVec.ofNat 64 rec.privateKey.length →
      r_7c.x23 = BitVec.ofNat 64 rec.publicKey.length → r_7c.x24 = rec.id.zeroExtend 64 →
      (BitVec.ofNat 64 rec.privateKey.length == 0#64) = false → Goal 0x07c#64 r_7c := by
    intro r_7c hs_7c hx8_7c hx19_7c hx21_7c hx22_7c hx23_7c hx24_7c hsk_nz; dsimp only [Goal, SpkLenReach]; have hsp_7c := hs_7c.1
    conv => arg 3; arg 2; arg 1; rw [show r_7c = { r_7c with
        sp := rb.sp - 128#64, x8 := BitVec.ofNat 64 (l1 + l2), x19 := sretPtr, x21 := recPtr,
        x22 := BitVec.ofNat 64 rec.privateKey.length, x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
      cases r_7c; dsimp at hsp_7c hx8_7c hx19_7c hx21_7c hx22_7c hx23_7c hx24_7c; subst hsp_7c hx8_7c hx19_7c hx21_7c hx22_7c hx23_7c hx24_7c; rfl]
    sym_steps; rw [bytes_field_nonzero hsk_nz]; sym_branch hlo3
    · exact reaches_perm_from_2nd (hcall_c4 (spkEncSavedRegs_step hs_7c) (bytes_field_nonzero_add (l1 + l2) hsk_nz) rfl rfl rfl rfl rfl) (by sep_perm)
    · exfalso; exact adds_ofNat_lo_false (a := l3) (b := l1 + l2) (by omega) hlo3
  have hjoin_b0 : ∀ r_b0 : MachineRegs, SpkEncSavedRegs rb r_b0 → r_b0.x8 = BitVec.ofNat 64 l1 →
      r_b0.x19 = sretPtr → r_b0.x21 = recPtr → r_b0.x23 = BitVec.ofNat 64 rec.publicKey.length →
      r_b0.x24 = rec.id.zeroExtend 64 → rec.publicKey.length = 0 → Goal 0x0b0#64 r_b0 := by
    intro r_b0 hs_b0 hx8_b0 hx19_b0 hx21_b0 hx23_b0 hx24_b0 hpk0; dsimp only [Goal, SpkLenReach]
    have hl2_0 : l2 = 0 := by dsimp [l2]; rw [List.eq_nil_of_length_eq_zero hpk0]; rfl
    have hsp_b0 := hs_b0.1
    conv => arg 3; arg 2; arg 1; rw [show r_b0 = { r_b0 with
        sp := rb.sp - 128#64, x8 := BitVec.ofNat 64 l1, x19 := sretPtr, x21 := recPtr,
        x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
      cases r_b0; dsimp at hsp_b0 hx8_b0 hx19_b0 hx21_b0 hx23_b0 hx24_b0; subst hsp_b0 hx8_b0 hx19_b0 hx21_b0 hx23_b0 hx24_b0; rfl]
    dsimp only [SpkRecUnpacked]; sym_steps; sym_branch hcbnz_sk
    · exact reaches_perm_from_2nd (hjoin_7c _ (spkEncSavedRegs_step hs_b0) (by simp only [hl2_0, Nat.add_zero]) rfl rfl rfl rfl rfl (Bool.eq_false_iff.mpr (by simpa using hcbnz_sk))) (by dsimp only [SpkRecUnpacked]; sep_perm)
    · exact reaches_perm_from_2nd (hjoin_bc _ (spkEncSavedRegs_step hs_b0) (by simp only [hl2_0, Nat.add_zero]) rfl rfl rfl rfl rfl ((bv64_ofNat_eq_zero_iff (by omega)).mp (by simpa using hcbnz_sk))) (by dsimp only [SpkRecUnpacked]; sep_perm)
  have hjoin_54 : ∀ r_54 : MachineRegs, SpkEncSavedRegs rb r_54 → r_54.x8 = BitVec.ofNat 64 l1 →
      r_54.x19 = sretPtr → r_54.x21 = recPtr → r_54.x23 = BitVec.ofNat 64 rec.publicKey.length →
      r_54.x24 = rec.id.zeroExtend 64 → (BitVec.ofNat 64 rec.publicKey.length == 0#64) = false → Goal 0x054#64 r_54 := by
    intro r_54 hs_54 hx8_54 hx19_54 hx21_54 hx23_54 hx24_54 hpk_nz; dsimp only [Goal, SpkLenReach]; have hsp_54 := hs_54.1
    conv => arg 3; arg 2; arg 1; rw [show r_54 = { r_54 with
        sp := rb.sp - 128#64, x8 := BitVec.ofNat 64 l1, x19 := sretPtr, x21 := recPtr,
        x23 := BitVec.ofNat 64 rec.publicKey.length, x24 := rec.id.zeroExtend 64 } by
      cases r_54; dsimp at hsp_54 hx8_54 hx19_54 hx21_54 hx23_54 hx24_54; subst hsp_54 hx8_54 hx19_54 hx21_54 hx23_54 hx24_54; rfl]
    dsimp only [SpkRecUnpacked]; sym_steps; rw [bytes_field_nonzero_add l1 hpk_nz]; sym_branch hcbz_sk
    · exact reaches_perm_from_2nd (hjoin_bc _ (spkEncSavedRegs_step hs_54) rfl rfl rfl rfl rfl rfl ((bv64_ofNat_eq_zero_iff (by omega)).mp (by simpa using hcbz_sk))) (by dsimp only [SpkRecUnpacked]; sep_perm)
    · exact reaches_perm_from_2nd (hjoin_7c _ (spkEncSavedRegs_step hs_54) rfl rfl rfl rfl rfl rfl hcbz_sk) (by dsimp only [SpkRecUnpacked]; sep_perm)
  sym_branch hcbz_id
  · have hl1_0 : BitVec.ofNat 64 l1 = 0#64 := u32_field_zero_eq hcbz_id
    sym_steps; sym_branch hcbnz_pk
    · exact reaches_perm_from_2nd (hjoin_54 _ (spkEncSavedRegs_step hs0) hl1_0.symm rfl rfl rfl rfl (Bool.eq_false_iff.mpr (by simpa using hcbnz_pk))) (by dsimp only [SpkEncFrameSaved, SpkRecUnpacked]; sep_perm)
    · exact reaches_perm_from_2nd (hjoin_b0 _ (spkEncSavedRegs_step hs0) hl1_0.symm rfl rfl rfl rfl ((bv64_ofNat_eq_zero_iff (by omega)).mp (by simpa using hcbnz_pk))) (by dsimp only [SpkEncFrameSaved, SpkRecUnpacked]; sep_perm)
  · sym_steps; rw [ubfm_lsr6, u32_field_nonzero hcbz_id]; sym_branch hcbz_pk
    · exact reaches_perm_from_2nd (hjoin_b0 _ (spkEncSavedRegs_step hs0) rfl rfl rfl rfl rfl ((bv64_ofNat_eq_zero_iff (by omega)).mp (by simpa using hcbz_pk))) (by dsimp only [SpkEncFrameSaved, SpkRecUnpacked]; sep_perm)
    · exact reaches_perm_from_2nd (hjoin_54 _ (spkEncSavedRegs_step hs0) rfl rfl rfl rfl rfl hcbz_pk) (by dsimp only [SpkEncFrameSaved, SpkRecUnpacked]; sep_perm)

/-- Symbol-addressed `C001` contract (`0-sorry` wrapper). -/
theorem cli_spk_encode_to_vec_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (hvarint : ∀ val vecPtr bufPtr cap bs, val.toNat < 2 ^ 63 →
      AbiCallOk onExit (pl.atomAddr cliEncodeVarintAtom.id) ctx
        (prostEncodeVarintCapSpec val vecPtr bufPtr cap bs))
    (sretPtr recPtr : BitVec 64) (dqRec : Dfrac) (rec : SignedPreKeyRecordStructure)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliSpkEncodeToVecSym) ctx
      (cliSpkEncodeToVecDeserSpec γ pl sretPtr recPtr dqRec rec
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_spk_encode_to_vec]
  exact cli_spk_encode_to_vec_deser_atom_ok hplR hplK hctxK hrt pool hvarint sretPtr recPtr dqRec rec gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `<KyberPreKeyRecord as GenericSignedPreKey>::new` atom contract (`C08`). -/
theorem cli_kyber_pre_key_new_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr kpPtr sigPtr : BitVec 64) (dqKp dqSig : Dfrac)
    (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKyberPreKeyNewAtom.id) ctx
      (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliKyberPreKeyNewAtom pl := Entails.trans hctxK (by unfold CliKeygenLoadedCtx; sep_cancel)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
  have hv34 := hplK.no_veneers cliKyberPreKeyNewAtom.id 0x34; have hv40 := hplK.no_veneers cliKyberPreKeyNewAtom.id 0x40
  have hv48 := hplK.no_veneers cliKyberPreKeyNewAtom.id 0x48; have hv54 := hplK.no_veneers cliKyberPreKeyNewAtom.id 0x54
  have hv68 := hplK.no_veneers cliKyberPreKeyNewAtom.id 0x68
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [cliKyberPreKeyNewDeserSpec]
  refine reaches_stack_bound_3 fun hsp_bd => reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, hx4, hsret_bd, hsig_bd, hsig_le, hphys, hslots⟩ => ?_
  sym_open_inv KemKeyPairOwn as ⟨hkp_bd, hek_len, hdk_len⟩
  have hsp0_24 : (rb.sp - 160#64).toNat + 24 ≤ 2 ^ 64 := by
    simpa using sp_sub_add_bound (sp := rb.sp) (frame := 160) (off := 0) (sz := 24) (by omega) (by omega)
  have hsp18_24 : (rb.sp - 160#64 + 0x18#64).toNat + 24 ≤ 2 ^ 64 := sp_sub_add_bound (frame := 160) (off := 24) (sz := 24) (by omega) (by omega)
  have hphys_ek : 2 * poolAllocPhys (1 + ek.length) ≤ remPhys := by unfold kyberPreKeyNewPoolPhys at hphys; omega
  have hslots_ek : 2 * poolAllocSlots6400 (1 + ek.length) ≤ remSlots6400 := by unfold kyberPreKeyNewPoolSlots6400 at hslots; omega
  have hphys_dk : 2 * poolAllocPhys (1 + dk.length) ≤ remPhys - 2 * poolAllocPhys (1 + ek.length) := by unfold kyberPreKeyNewPoolPhys at hphys; omega
  have hslots_dk : 2 * poolAllocSlots6400 (1 + dk.length) ≤ remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) := by unfold kyberPreKeyNewPoolSlots6400 at hslots; omega
  sym_stack_alloc 160
  rw [show ptsToUninit (rb.sp - 160#64) 160 = (ptsToUninit (rb.sp - 160#64) 24 ∗ ptsToUninit (rb.sp - 160#64 + 0x18#64) 24 ∗
        ptsToUninit (rb.sp - 160#64 + 0x30#64) 0x30 ∗ ptsToUninit (rb.sp - 160#64 + 0x60#64) 0x40) by
    have h := ptsToUninit_eq_segments [24, 24, 0x30, 0x40] (rb.sp - 160#64) (by decide)
    simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using h]
  sym_steps; have hs0 : KyberNewSavedRegs rb { rb with sp := rb.sp - 160#64 } := ⟨rfl, {}⟩
  have hpure1 : rb.sp - 160#64 = rb.sp - 160#64 ∧ rb.x2 = kpPtr ∧ (rb.sp - 160#64).toNat + 24 ≤ 2 ^ 64 ∧ 1 + ek.length ≤ 2 ^ 30 ∧
      2 * poolAllocPhys (1 + ek.length) ≤ remPhys ∧ 2 * poolAllocSlots6400 (1 + ek.length) ≤ remSlots6400 :=
    ⟨rfl, hx2, hsp0_24, by omega, hphys_ek, hslots_ek⟩
  sym_call (proto.kem_pub_key_serde_ok (rb.sp - 160#64) kpPtr dqKp ek gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  have hs1 := kyberNewSavedRegs_after_call hs0 ‹CalleeSavedPreserved _ _›; sym_steps
  have hpure2 : rb.sp - 160#64 + 0x18#64 = rb.sp - 160#64 + 0x18#64 ∧ rb.x2 + 16#64 = kpPtr + 16#64 ∧
      (rb.sp - 160#64 + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ 1 + dk.length ≤ 2 ^ 30 ∧
      2 * poolAllocPhys (1 + dk.length) ≤ remPhys - 2 * poolAllocPhys (1 + ek.length) ∧
      2 * poolAllocSlots6400 (1 + dk.length) ≤ remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) :=
    ⟨rfl, by rw [hx2], hsp18_24, by omega, hphys_dk, hslots_dk⟩
  sym_call (proto.kem_secret_key_serde_ok (rb.sp - 160#64 + 0x18#64) (kpPtr + 16#64) dqKp dk gid0 ma0 m0 paFloor saFloor
    (remPhys - 2 * poolAllocPhys (1 + ek.length)) (remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length)))
  have hs2 := kyberNewSavedRegs_after_call hs1 ‹CalleeSavedPreserved _ _›
  sep_rw [(by unfold KemKeyPairOwn; exact pure_sepConj_intro_left ⟨hkp_bd, hek_len, hdk_len⟩ Entails.rfl :
    (RustBoxSliceOwn (MallocngBlock γ) kpPtr dqKp ek ∗ RustBoxSliceOwn (MallocngBlock γ) (kpPtr + 16#64) dqKp dk) ⊢
      KemKeyPairOwn (MallocngBlock γ) kpPtr dqKp ek dk)]
  have hsig63 : sig.length < 2 ^ 63 := by omega
  have hsig64 : sig.length < 2 ^ 64 := by omega
  sym_branch hcbz_sig
  · have hlen0 : sig.length = 0 := (bv64_ofNat_eq_zero_iff hsig64).mp (by simpa [hx4] using hcbz_sig)
    sym_steps
    sep_rw [deserHeap0_mono γ pl (remPhys := remPhys - 2 * poolAllocPhys (1 + ek.length) - 2 * poolAllocPhys (1 + dk.length))
      (remPhys' := remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
      (remSlots6400 := remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) - 2 * poolAllocSlots6400 (1 + dk.length))
      (remSlots6400' := remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length)
      (by unfold kyberPreKeyNewPoolPhys at hphys ⊢; omega) (by unfold kyberPreKeyNewPoolSlots6400 at hslots ⊢; omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_perm_after_1 (kyber_new_join_at_74 hcode sretPtr kpPtr sigPtr 1#64 dqKp dqSig id ek dk sig
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hsp (by omega) hsret_bd hsig63 (by decide) (by rw [hlen0]; decide)
      (kyberNewSavedRegs_step hs2) hx4 ((trunc32_movw rb.x1).trans hx1) hx0 rfl) ?_
    dsimp only [KyberNewFrameSaved]; simp only [hlen0, ↓reduceIte]; sep_perm
  · have hsig_pos : 1 ≤ sig.length := (bv64_ofNat_ne_zero_iff hsig64).mp (by simpa [hx4] using hcbz_sig)
    sym_call hshim; have hs3 := kyberNewSavedRegs_after_call hs2 ‹CalleeSavedPreserved _ _›; sym_steps
    have hrem_p : poolAllocPhys sig.length ≤ remPhys - 2 * poolAllocPhys (1 + ek.length) - 2 * poolAllocPhys (1 + dk.length) := by unfold kyberPreKeyNewPoolPhys at hphys; omega
    have hrem_s : poolAllocSlots6400 sig.length ≤ remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) - 2 * poolAllocSlots6400 (1 + dk.length) := by unfold kyberPreKeyNewPoolSlots6400 at hslots; omega
    have hsig_nat : (BitVec.ofNat 64 sig.length).toNat = sig.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsig64]
    have hpure_a : (BitVec.ofNat 64 sig.length).toNat = sig.length ∧ 1 ≤ sig.length ∧ sig.length ≤ 2 ^ 30 ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ sig.length ∧
        poolAllocPhys sig.length ≤ remPhys - 2 * poolAllocPhys (1 + ek.length) - 2 * poolAllocPhys (1 + dk.length) ∧
        poolAllocSlots6400 sig.length ≤ remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) - 2 * poolAllocSlots6400 (1 + dk.length) := by
      rw [hsig_nat]; exact ⟨rfl, hsig_pos, hsig_le, by decide, by change 1 ≤ _; omega, hrem_p, hrem_s⟩
    rw [hx4]
    sym_call (pool.rust_alloc_ok gid0 ma0 m0 paFloor saFloor sig.length
      (remPhys - 2 * poolAllocPhys (1 + ek.length) - 2 * poolAllocPhys (1 + dk.length))
      (remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) - 2 * poolAllocSlots6400 (1 + dk.length)))
    have hs4 := kyberNewSavedRegs_after_call hs3 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hbuf_ne, _, _, hbuf_bd⟩
    obtain ⟨sigBufPtr, hbuf_eq⟩ := exists_eq_of_ne hbuf_ne; rw [hbuf_eq] at hbuf_ne hbuf_bd ⊢
    sym_branch hoom
    · exfalso; simp [hbuf_ne] at hoom
    sym_steps
    have hmc_pure : sig.length = (BitVec.ofNat 64 sig.length).toNat ∧
        sigBufPtr.toNat + (BitVec.ofNat 64 sig.length).toNat ≤ 2 ^ 64 ∧ sigPtr.toNat + (BitVec.ofNat 64 sig.length).toNat ≤ 2 ^ 64 := by
      rw [hsig_nat]; exact ⟨rfl, hbuf_bd, hsig_bd⟩
    rw [hx3, show ptsToUninit sigBufPtr sig.length = ptsToUninit sigBufPtr (BitVec.ofNat 64 sig.length).toNat by rw [hsig_nat]]
    sym_call (ctx_memcpy_uninit_ok (onExit := onExit) dqSig sig hplR hrt)
    have hs5 := kyberNewSavedRegs_after_call hs4 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨_⟩; sym_steps
    sep_rw [deserHeap0_mono γ pl (remPhys := remPhys - 2 * poolAllocPhys (1 + ek.length) - 2 * poolAllocPhys (1 + dk.length) - poolAllocPhys sig.length)
      (remPhys' := remPhys - kyberPreKeyNewPoolPhys ek.length dk.length sig.length)
      (remSlots6400 := remSlots6400 - 2 * poolAllocSlots6400 (1 + ek.length) - 2 * poolAllocSlots6400 (1 + dk.length) - poolAllocSlots6400 sig.length)
      (remSlots6400' := remSlots6400 - kyberPreKeyNewPoolSlots6400 ek.length dk.length sig.length)
      (by unfold kyberPreKeyNewPoolPhys at hphys ⊢; omega) (by unfold kyberPreKeyNewPoolSlots6400 at hslots ⊢; omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_perm_after_1 (kyber_new_join_at_74 hcode sretPtr kpPtr sigPtr sigBufPtr dqKp dqSig id ek dk sig
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hsp (by omega) hsret_bd hsig63 hbuf_ne hbuf_bd
      (kyberNewSavedRegs_step hs5) rfl ((trunc32_movw rb.x1).trans hx1) hx0 rfl) ?_
    dsimp only [KyberNewFrameSaved]; simp only [show sig.length ≠ 0 by omega, ↓reduceIte]; sep_perm

/-- Symbol-addressed `<KyberPreKeyRecord as GenericSignedPreKey>::new` contract (`0-sorry` wrapper). -/
theorem cli_kyber_pre_key_new_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplR : RuntimePlacement pl) (hplK : CliKeygenPlacement pl)
    (hctxK : ctx ⊢ CliKeygenLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (pool : KeygenPoolContracts onExit pl ctx γ)
    (proto : ProtocolKeygenContracts onExit pl ctx γ)
    (sretPtr kpPtr sigPtr : BitVec 64) (dqKp dqSig : Dfrac)
    (id : BitVec 32) (ek dk sig : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr cliKyberPreKeyNewSym) ctx
      (cliKyberPreKeyNewDeserSpec γ pl sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_kyber_pre_key_new]
  exact cli_kyber_pre_key_new_deser_atom_ok hplR hplK hctxK hrt pool proto sretPtr kpPtr sigPtr dqKp dqSig id ek dk sig gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Cli.KeygenProstSpk
