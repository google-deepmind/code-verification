/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5CryptoHmacSha256Decomp

/-!
# `Hmac<Sha256>` Machine Proofs (`Protocol.CryptoHmac`)

Re-exports `Protocol.CryptoHmacInit` and `Protocol.CryptoHmacKeyInit` (`HmacSha256Own`,
`hmac_new_from_slice_atom_ok`, `hmac_finalize_fixed_atom_ok`) and proves
`libsignal_protocol::crypto::hmac_sha256` over an abstract compression function `F : ShaCompress` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHmac

export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacNewFromSliceAtom hmacFinalizeFixedAtom hmacKeyPadded hmacIpadBlock hmacOpadBlock)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  shaStateBytes_length sha256With_length hmacWith_length hmacKeyPadded_length hmacIpadBlock_length)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacOpadBlock_length hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacBytes_split chunk48_hmacBytes_eq hmacNewFromSliceSpec hmacNewFromSliceSpec_frameX16 hmacNewFromSliceSpec_frameX30)
export LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacFinalizeFixedSpec hmacFinalizeFixedSpec_frameX16 hmacFinalizeFixedSpec_frameX30 hmac_finalize_fixed_atom_ok)
export LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  bytes40_chunks bytes48_chunks3 tail40_word128_eq ptsTo_split_64mul)
export LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (
  pos_zx64_eq pos_tr8_eq hmac_new_from_slice_atom_ok)

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  CalleeSavedPreserved CodeAtomLoaded StackBelow bupd_mono regsOwn ptsTo ptsToU8 ptsToU64
  ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_mono)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (toBEBytes_8_length chunks64_of_length_lt chunks64_exact_one
  sha256FinalizeState hmacFinalize_eq_hmacWith
  leBytes64_rev64_eq_toBEBytes_8 bitlen_orr_eq eor63_of_lt64 bv_lsr6_eq bv_and_mod64_eq
  bv_and_align64_eq drop_step16 bytes32_chunks2 bytes64_chunks4 bytes144_chunks9
  shaStateBytes_rev32_pair_eq simdRev32Word simdRev32_128 simdRev32Word_fold simdRev32Word_quad_eq
  ptsTo_demote_eq ptsTo_merge_at demote_63_plus_zero1 split_byte48_zero8 merge_outerBlk_64)
open LibsignalBinary.Proofs.Protocol.CryptoHmacKeyInit (demote_pad1_at merge_rem_pad80_at reasm_prefix96_at)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.ProtoV5CryptoHmacSha256Decomp (cryptoHmacSha256_cc cryptoHmacSha256_ccTable
  cryptoHmacSha256_hints cryptoHmacSha256_l1 cryptoHmacSha256_atom_ok cryptoHmacSha256_no_tpidr)
open scoped LibsignalBinary.Proofs.Protocol.CryptoHmacInit

attribute [local simp] shaStateBytes_length sha256With_length hmacWith_length
  hmacKeyPadded_length hmacIpadBlock_length hmacOpadBlock_length toBEBytes_8_length

abbrev hmacSha256Atom := rNvNtCsaH01afIOROt_18libsignal_protocol6crypto11hmac_sha256Atom

/-! ## 1. `hmac_sha256` Specification & Streaming Helpers -/

/-- `AbiSpec` for `libsignal_protocol::crypto::hmac_sha256(sretPtr, keyPtr, keyLen, dataPtr, dataLen)`. -/
@[expose] def hmacSha256Spec (F : ShaCompress) (shaInv : SepProp)
    (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8)) : AbiSpec where
  stackNeed := 5120
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = keyPtr ∧ rb.x2 = BitVec.ofNat 64 key.length ∧
      rb.x3 = dataPtr ∧ rb.x4 = BitVec.ofNat 64 data.length ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ data.length < 2 ^ 59⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv
  post := fun _ _ => ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv

#derive_abi_frames hmacSha256Spec

theorem hmacBytes_split_nil (F : ShaCompress) (ptr : BitVec 64) (dq : Dfrac) (key bufPad : List (BitVec 8))
    (h144 : ptr.toNat + 144 ≤ 2 ^ 64) (hpad : bufPad.length = 63) :
    ptsTo ptr dq (hmacSha256Bytes F key [] bufPad) = (ptsTo ptr dq bufPad ∗ ptsToU8 (ptr + 63#64) dq 0#8 ∗
       ptsTo (ptr + 64#64) dq (shaStateBytes (F sha256IV (hmacIpadBlock F key))) ∗ ptsToU64 (ptr + 96#64) dq 1#64 ∗
       ptsTo (ptr + 104#64) dq (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗ ptsToU64 (ptr + 136#64) dq 1#64) := by
  rw [hmacBytes_split F ptr dq key [] bufPad h144 hpad]; simp [chunks64_of_length_lt, ptsTo_nil, AtomSep.emp_sepConj]

theorem hmacSha256Bytes_stream0_lt64 (F : ShaCompress) (key data bufPad0 : List (BitVec 8))
    (_hpad0 : bufPad0.length = 63) (hlt : data.length < 64) :
    data ++ bufPad0.drop data.length ++ [BitVec.ofNat 8 data.length] ++
      shaStateBytes (F sha256IV (hmacIpadBlock F key)) ++ leBytes64 1#64 ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data (bufPad0.drop data.length) := by
  unfold hmacSha256Bytes; simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, chunks64_of_length_lt, List.append_assoc]

theorem hmacSha256Bytes_stream0_ge64 (F : ShaCompress) (key data remPad : List (BitVec 8)) :
    data.drop (64 * (data.length / 64)) ++ remPad ++ [BitVec.ofNat 8 (data.length % 64)] ++
      shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 (1#64 + BitVec.ofNat 64 (data.length / 64)) ++ shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data remPad := by
  unfold hmacSha256Bytes; dsimp only
  rw [show (1#64 + BitVec.ofNat 64 (data.length / 64)) = BitVec.ofNat 64 (1 + data.length / 64) by rw [← BitVec.ofNat_add]]

theorem merge_hmac_parts7 (base a1 a2 a3 a4 a5 a6 : BitVec 64)
    (b1 b2 : List (BitVec 8)) (posB : BitVec 8) (stIn : ShaState) (nblkW : BitVec 64)
    (stOut : ShaState) (target : List (BitVec 8))
    (ha1 : a1 = base + BitVec.ofNat 64 b1.length) (hb12 : b1.length + b2.length = 63)
    (ha2 : a2 = base + 63#64) (ha3 : a3 = base + 64#64) (ha4 : a4 = base + 96#64)
    (ha5 : a5 = base + 104#64) (ha6 : a6 = base + 136#64) (_hnw : base.toNat + 144 ≤ 2 ^ 64)
    (ht : b1 ++ b2 ++ [posB] ++ shaStateBytes stIn ++ leBytes64 nblkW ++ shaStateBytes stOut ++ leBytes64 1#64 = target) :
    (ptsTo base .full b1 ∗ ptsTo a1 .full b2 ∗ ptsToU8 a2 .full posB ∗
      ptsTo a3 .full (shaStateBytes stIn) ∗ ptsToU64 a4 .full nblkW ∗
      ptsTo a5 .full (shaStateBytes stOut) ∗ ptsToU64 a6 .full 1#64) = ptsTo base .full target := by
  unfold ptsToU8 ptsToU64
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ← sepConj_assoc, ptsTo_merge_at base .full b1 b2 b1.length rfl (by omega),
      ← sepConj_assoc, ptsTo_merge_at base .full _ [posB] 63 (by simp [hb12]) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 64 (by simp; omega) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp; omega) (by simp [AtomSep.Pure.leBytes64_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 104 (by simp [AtomSep.Pure.leBytes64_length]; omega) (by simp),
      ptsTo_merge_at base .full _ _ 136 (by simp [AtomSep.Pure.leBytes64_length]; omega) (by simp [AtomSep.Pure.leBytes64_length]), ht]

theorem merge_bytes144_at (base a1 a2 a3 a4 : BitVec 64) (bs : List (BitVec 8))
    (ha1 : a1 = base + 32#64) (ha2 : a2 = base + 64#64) (ha3 : a3 = base + 96#64) (ha4 : a4 = base + 128#64)
    (hlen : bs.length = 144) (_hnw : base.toNat + 144 ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo a1 .full (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo a2 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo a3 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo a4 .full (leBytes128 (word128OfBytesLE bs 128))) = ptsTo base .full bs := by
  rw [ha1, ha2, ha3, ha4,
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 64 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length]),
      ptsTo_merge_at base .full _ _ 128 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])]
  congr 1; simp only [List.append_assoc]; exact (bytes144_chunks9 bs hlen).symm

theorem demote_take_at (ptr : BitVec 64) (buf : List (BitVec 8)) (k : Nat) (hk : k ≤ buf.length) (hb : buf.length ≤ 2 ^ 64) :
    ptsTo ptr .full buf ⊢ |==> (ptsToUninit ptr k ∗ ptsTo (ptr + BitVec.ofNat 64 k) .full (buf.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k buf, ptsTo_append (by rw [List.length_take_of_le hk, List.length_drop]; omega), List.length_take_of_le hk]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq ptr _ (List.length_take_of_le hk)) Entails.rfl) (AtomSep.bupd_frame_r _ _)

private theorem split_hmac_tail48_at (F : ShaCompress) (p240 p248 p272 p280 : BitVec 64)
    (key data pad1 : List (BitVec 8))
    (hp248 : p248 = p240 + 8#64) (hp272 : p272 = p240 + 32#64) (hp280 : p280 = p240 + 40#64)
    (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo p240 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo p272 .full (leBytes128 (word128OfBytesLE bs 128))) = (ptsToU64 p240 .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo p248 .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗ ptsToU64 p280 .full 1#64) := by
  dsimp only; unfold ptsToU64; set bs := hmacSha256Bytes F key data pad1
  have h144 : bs.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [hp272, ptsTo_merge_at p240 .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length]) (by simp [AtomSep.Pure.leBytes128_length])]
  have hd96 : (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ++
      leBytes128 (word128OfBytesLE bs 128) = bs.drop 96 := by
    symm; conv_lhs => rw [drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
    simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 144), List.append_assoc]
  set h96 := data.drop (64 * (data.length / 64)) ++ pad1 ++ [BitVec.ofNat 8 (data.length % 64)] ++
    shaStateBytes ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))
  have hh96 : h96.length = 96 := by simp [h96, List.length_drop, hpad1]; omega
  have hbs_eq : bs = h96 ++ (leBytes64 (BitVec.ofNat 64 (1 + data.length / 64)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64) := by
    unfold bs hmacSha256Bytes; simp [h96, List.append_assoc]
  rw [hd96, hbs_eq, List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append,
      List.append_assoc, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), shaStateBytes_length,
      AtomSep.atomAddr_add_off_add p240 8 32, ← hp248, ← hp280]

theorem sp_alloc_facts {sp0 : BitVec 64} {frameSz : Nat} (hsp : sp0.toNat % 16 = 0)
    (hf16 : frameSz % 16 = 0) (hfLt : frameSz < 2 ^ 64) (hle : frameSz ≤ sp0.toNat) :
    let sp := sp0 - BitVec.ofNat 64 frameSz
    sp.toNat = sp0.toNat - frameSz ∧ sp.toNat % 16 = 0 ∧
      ∀ k, k ≤ frameSz → (sp + BitVec.ofNat 64 k).toNat = sp0.toNat - frameSz + k ∧
        (k % 4 = 0 → (sp + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  have hlt := sp0.isLt
  have hsp_eq : (sp0 - BitVec.ofNat 64 frameSz).toNat = sp0.toNat - frameSz := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfLt]
  refine ⟨hsp_eq, by omega, fun k hk => ?_⟩
  have hadd : ((sp0 - BitVec.ofNat 64 frameSz) + BitVec.ofNat 64 k).toNat = sp0.toNat - frameSz + k := by
    rw [BitVec.toNat_add, hsp_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

theorem reaches_spec_pure3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A1 A2 A3 B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ B) post) :
    Reaches onExit pc (A1 ∗ A2 ∗ A3 ∗ ⌜φ⌝ ∗ B) post :=
  Reaches.conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.rfl) (Reaches.pure_left h)

/-! ## 2. ProofLib V5 Setup & Linking -/

private theorem eval_rev32_16b_eq (v : BitVec 128) :
    arm64RawSimdEval 1408 [.v128 v] = some [.v128 (simdRev32_128 v)] := by
  have hKey : SimdRawKey.ofRawId? 1408 = some (.twoRegMisc true true 0b00#2 0b00000#5) := by decide
  have hRev : ∀ w : BitVec 32,
      (forIn (m := Id) ([:32 / (8 <<< 0)] : Std.Legacy.Range) 0#32 fun i acc =>
        ForInStep.yield (acc ||| ((w >>> (i * (8 <<< 0))) &&&
          BitVec.truncate 32 ((1#64 <<< (8 <<< 0)) - 1#64)) <<< ((32 / (8 <<< 0) - 1 - i) * (8 <<< 0)))) =
      simdRev32Word w := by
    intro w
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simpa [Std.Legacy.Range.size, List.range'_succ, List.range'_zero, List.forIn_cons,
      List.forIn_nil, pure, bind] using simdRev32Word_fold w
  have hCond2 : (true && (0#5 == 18#5)) = false := rfl
  simp only [arm64RawSimdEval, hKey]
  dsimp only [simdTwoRegMiscValid, simdTwoRegMiscReadsRd, evalSimdTwoRegMiscVal]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Nat.reduceLT,
    Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_or, decide_true,
    beq_self_eq_true, hCond2, Bool.false_eq_true, ↓reduceIte, Option.map_some,
    Id.run, bind, pure, hRev, simdRev32Word_quad_eq]

@[local prog_isa_raw 1408]
private theorem wpOps_isaRaw_rev32_16b {A : V4Arch SepProp} [HasArm64Raw A] {envCtx : A.EnvCtx}
    {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {v : BitVec 128}
    (hIns : envGetList env argVars = [.v128 v])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest (.v128 (simdRev32_128 v) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 1408 argVars :: rest) env k :=
  wpOps_isaRaw_arm64_simd_eval1 (id := 1408) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
    (by decide) (by decide) (by decide) hIns (eval_rev32_16b_eq v) hCont

private theorem hmac_ab0_facts {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayout cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks ab)
    (h384 : (ab 0).toNat + 384 ≤ 2 ^ 64) :
    ∀ k < 384, (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
      (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  rcases hAb with ⟨sp0, hsp16, rfl⟩
  have hab0 : frameChunksAb sp0 cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-480) := rfl
  have hNeg : (BitVec.ofInt 64 (-480)).toNat = 2 ^ 64 - 480 := by decide
  have hab16 : (frameChunksAb sp0 cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks 0).toNat % 16 = 0 := by
    rw [hab0, BitVec.toNat_add, hNeg]; omega
  intro k hk
  have hadd : (frameChunksAb sp0 cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks 0 +
      BitVec.ofNat 64 k).toNat =
      (frameChunksAb sp0 cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun hk4 => by omega⟩

private def hmacSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr hmacNewFromSliceAtom.id
  | 1 => pl.symAddr "memcpy"
  | 2 => pl.symAddr sha256CompressSym
  | 3 => pl.symAddr "memset"
  | 7 => pl.symAddr "_RNvNtCs2kXltWtc1W_4core6result13unwrap_failed"
  | 100 => pl.atomAddr hmacSha256Atom.id
  | s => match cryptoHmacSha256_hints.syms.find? (fun d => d.sym == s) with
         | some d => pl.resolveTarget d.target d.addend
         | none => 0#64

private def hmacStackOf : SymId → Nat
  | 0 => 4640
  | 2 => 4096
  | 100 => 5120
  | _ => 0

private def hmacNewPre (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (outPtr : BitVec 64) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = outPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
        outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 152 ≤ 2 ^ 64 ∧
        keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60⌝ ∗
      ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv
  | _ => ⌜False⌝

private def hmacNewPost (F : ShaCompress) (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac)
    (key : List (BitVec 8)) (outPtr : BitVec 64) (_ _ : List (BitVec 64)) : SepProp :=
  ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv

private def memcpyPre : Dfrac × List (BitVec 8) → List (BitVec 64) → SepProp
  | (dq, bs), [dst, src, n] =>
      ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsToUninit dst n.toNat ∗ ptsTo src dq bs
  | _, _ => ⌜False⌝

private def memcpyPost : Dfrac × List (BitVec 8) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (dq, bs), [dst, src, _], _ => ptsTo dst .full bs ∗ ptsTo src dq bs
  | _, _, _ => ⌜False⌝

private def sha256Pre (shaInv : SepProp) :
    BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8) → List (BitVec 64) → SepProp
  | (stPtr, blkPtr, dqBlk, st, n, bs), [x0, x1, x2] =>
      ⌜x0 = stPtr ∧ x1 = blkPtr ∧ x2 = BitVec.ofNat 64 n ∧
        1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧
        stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
  | _, _ => ⌜False⌝

private def sha256Post (F : ShaCompress) (shaInv : SepProp) :
    BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8) → List (BitVec 64) → List (BitVec 64) → SepProp
  | (stPtr, blkPtr, dqBlk, st, _, bs), _, _ =>
      shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs

private def memsetPre : List (BitVec 64) → SepProp
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  | _ => ⌜False⌝

private def memsetPost (xs _ : List (BitVec 64)) : SepProp :=
  match xs with | [dst, c, n] => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) | _ => ⌜False⌝

private def hmacExt (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (hmacSymAddr pl) cryptoHmacSha256_ccTable)
      |>.withCallFam 0 1 (fun outPtr => mkV4GprSpec 1 3 1 (hmacNewPre shaInv keyPtr dqKey key outPtr)
        (hmacNewPost F shaInv keyPtr dqKey key outPtr)))
      |>.withCallFam 1 1 (fun p => mkV4GprSpec 1 3 1 (memcpyPre p) (memcpyPost p)))
      |>.withCallFam 2 1 (fun p => mkV4GprSpec 1 3 1 (sha256Pre shaInv p) (sha256Post F shaInv p)))
      |>.withCall 3 1 (mkV4GprSpec 1 3 1 memsetPre memsetPost)

private def hmacAbPred : (AllocaId → BitVec 64) → Prop :=
  FrameChunksAbLayout cryptoHmacSha256_hints.frameSize cryptoHmacSha256_hints.chunks

private def hmacProg : MidProg :=
  MidProg.add MidProg.empty 100 { fn := cryptoHmacSha256_l1, cc := 0, abPred := hmacAbPred }

private theorem hmac_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ExtSound onExit ctx (hmacExt pl F shaInv keyPtr dqKey key) hmacStackOf .sysv := by
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (hmacSymAddr pl) cryptoHmacSha256_ccTable) hmacStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 0) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun outPtr => hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key)
    (preFn := hmacNewPre shaInv keyPtr dqKey key) (postFn := hmacNewPost F shaInv keyPtr dqKey key)
    h0 rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun outPtr => hmac_new_from_slice_atom_ok F shaInv outPtr keyPtr dqKey key hcrypto hven hsha256 hmemcpy hmemset)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 1) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : Dfrac × List (BitVec 8) => memcpyUninitSpec p.1 p.2)
    (preFn := memcpyPre) (postFn := memcpyPost) h1 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => AtomSep.sepConj_mono Entails.rfl (AtomSep.sepConj_elim_left _ _))
    (fun p => hmemcpy p.1 p.2)
  have h3 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 2) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := fun p : BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8) =>
      sha256CompressBlocksCallSpec F 4096 shaInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (preFn := sha256Pre shaInv) (postFn := sha256Post F shaInv) h2 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl) (fun p => hsha256 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
  exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 3) (ccId := 1) (nArgs := 3) (nRets := 1)
    (abiSpec := memsetUninitSpec) (preFn := memsetPre) (postFn := memsetPost)
    h3 rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => AtomSep.sepConj_elim_left _ _) hmemset

private theorem hmac_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx hmacProg (hmacExt pl F shaInv keyPtr dqKey key) hmacStackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded hmacSha256Atom pl :=
    Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded hmacSha256Atom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hven hmacSha256Atom.id))
  refine (arm64ProgLinked_empty (hmac_extSound F shaInv keyPtr dqKey key hcrypto hven hsha256 hmemcpy hmemset)).add
    (sym := 100) (mf := { fn := cryptoHmacSha256_l1, cc := 0, abPred := hmacAbPred }) rfl ?_
  intro envCtx hSym _ hConv hEnv
  have hSym' : envCtx.symAddr = hmacSymAddr pl := hSym
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit hmacSha256Atom pl ctx
    cryptoHmacSha256_ccTable cryptoHmacSha256_cc cryptoHmacSha256_hints cryptoHmacSha256_l1 envCtx
    4640 (fun d => hmacStackOf d.sym) rfl (fun _ h => h) hcode hvenL
    cryptoHmacSha256_atom_ok cryptoHmacSha256_no_tpidr
    (by intro d hd; simp only [cryptoHmacSha256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [cryptoHmacSha256_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_atom_zero]; exact hEnv 0 1 calleeCc sig spec hLk hSig hCall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hEnv 1 1 calleeCc sig spec hLk hSig hCall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hEnv 2 1 calleeCc sig spec hLk hSig hCall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hEnv 3 1 calleeCc sig spec hLk hSig hCall⟩
      · exact ⟨rfl, by rw [LinkPlacement.resolveTarget_sym_zero]; exact hEnv 7 2 calleeCc sig spec hLk hSig hCall⟩)
    (hSyms := by
      intro d hd; rw [hSym']
      simp only [cryptoHmacSha256_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> rfl)

/-! ## 3. `libsignal_protocol::crypto::hmac_sha256` V5 Block Proofs (`0-sorry`) -/

private theorem hmacExt_call_new (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (outPtr : BitVec 64) :
    (hmacExt pl F shaInv keyPtr dqKey key).calls 0 1
      (mkV4GprSpec 1 3 1 (hmacNewPre shaInv keyPtr dqKey key outPtr) (hmacNewPost F shaInv keyPtr dqKey key outPtr)) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, outPtr, rfl⟩)))

private theorem hmacExt_call_memcpy (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (hmacExt pl F shaInv keyPtr dqKey key).calls 1 1 (mkV4GprSpec 1 3 1 (memcpyPre (dq, srcBs)) (memcpyPost (dq, srcBs))) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, (dq, srcBs), rfl⟩))

private theorem hmacExt_call_sha (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    (hmacExt pl F shaInv keyPtr dqKey key).calls 2 1
      (mkV4GprSpec 1 3 1 (sha256Pre shaInv (stPtr, blkPtr, dqBlk, st, n, bs))
        (sha256Post F shaInv (stPtr, blkPtr, dqBlk, st, n, bs))) :=
  Or.inr (Or.inl ⟨rfl, rfl, (stPtr, blkPtr, dqBlk, st, n, bs), rfl⟩)

private theorem ptsTo_split2_16 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32) :
    ptsTo base .full bs =
      (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [bytes32_chunks2 bs hlen]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]

private theorem ptsTo_split4_16 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64) :
    ptsTo base .full bs =
      (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE bs 48))) := by
  conv_lhs => rw [bytes64_chunks4 bs hlen]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length,
      ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length,
      AtomSep.atomAddr_add_off_add, AtomSep.atomAddr_add_off_add]

private theorem ptsTo_split9_16 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 144) :
    ptsTo base .full bs =
      (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
       ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (base + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
       ptsTo (base + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
       ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  simp only [List.append_assoc]
  repeat' rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem split_chunk48_nil (F : ShaCompress) (base : BitVec 64) (key bufPad0 : List (BitVec 8))
    (hpad0 : bufPad0.length = 63) :
    ptsTo (base + 48#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F key [] bufPad0) 48)) =
      (ptsTo (base + 48#64) .full (bufPad0.drop 48) ∗ ptsToU8 (base + 63#64) .full 0#8) := by
  unfold ptsToU8
  rw [chunk48_hmacBytes_eq F key [] bufPad0 hpad0, List.drop_nil, List.nil_append,
      show BitVec.ofNat 8 ([].length % 64) = 0#8 from rfl,
      ptsTo_append (by simp [hpad0]), show (bufPad0.drop 48).length = 15 by simp [hpad0],
      AtomSep.atomAddr_add_off_add base 48 15]

private theorem demote_hmac_res152 (F : ShaCompress) (base : BitVec 64) (key bufPad0 : List (BitVec 8))
    (hpad0 : bufPad0.length = 63) :
    (ptsToU64 (base + 144#64) .full 0#64 ∗ ptsTo (base + 152#64) .full (hmacSha256Bytes F key [] bufPad0)) ⊢
      |==> (ptsToUninit (base + 144#64) 144 ∗ ptsToUninit (base + 288#64) 8) := by
  unfold ptsToU64
  rw [show base + 152#64 = (base + 144#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
      ptsTo_merge_at (base + 144#64) .full _ _ 8 (by simp [AtomSep.Pure.leBytes64_length])
        (by rw [hmacSha256Bytes_length F key [] bufPad0 hpad0]; simp)]
  have hl152 : (leBytes64 0#64 ++ hmacSha256Bytes F key [] bufPad0).length = 152 := by
    simp [AtomSep.Pure.leBytes64_length, hmacSha256Bytes_length F key [] bufPad0 hpad0]
  refine Entails.trans (ptsTo_demote_eq (base + 144#64) _ hl152) (bupd_mono (Entails.of_eq ?_))
  rw [@ptsToUninit_add (base + 144#64) 144 8 (by decide), AtomSep.atomAddr_add_off_add base 144 144]

private theorem elim_bupd_goal {P Q : SepProp} [hE : AtomSep.IPM.ElimBupd Q] (h : P ⊢ |==> Q) : P ⊢ Q :=
  Entails.trans h hE.elim_bupd

private theorem elim_bupd_done {P Q : SepProp} (h : P ⊢ Q) : P ⊢ |==> Q :=
  Entails.trans h (AtomSep.bupd_intro Q)

private theorem matchGprList_3_eq {a b c : BitVec 64} {k : List (BitVec 64) → SepProp} :
    matchGprList 3 [Val.int .w64 a, Val.int .w64 b, Val.int .w64 c] k = k [a, b, c] := rfl

private theorem matchGprList_one_elim {P : List (BitVec 64) → SepProp} {F : SepProp}
    {Q : List Val → SepProp} {rets : List Val}
    (h : ∀ v : BitVec 64, (P [v] ∗ F) ⊢ Q [Val.int .w64 v]) :
    (matchGprList 1 rets P ∗ F) ⊢ Q rets := by
  rcases rets with _ | ⟨⟨w, x⟩ | _ | _, _ | _⟩
  all_goals first
    | (cases w <;> first | exact h x | exact AtomSep.pure_sepConj_elim_left False.elim)
    | exact AtomSep.pure_sepConj_elim_left False.elim

private def hmacPost (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (ab : AllocaId → BitVec 64) :
    List Val → SepProp :=
  fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cryptoHmacSha256_l1.allocas ab ∗
    matchGprList 1 rets fun _ =>
      ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv)

private def hmacBlockCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := hmacProg
  ext := hmacExt pl F shaInv keyPtr dqKey key
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := cryptoHmacSha256_l1
  ab := ab
  post := hmacPost F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab
  tailPost := hmacPost F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab

private theorem split_hmac_tail48_16 (F : ShaCompress) (base : BitVec 64)
    (key data pad1 : List (BitVec 8)) (hpad1 : pad1.length = 63 - data.length % 64) :
    let bs := hmacSha256Bytes F key data pad1
    (ptsTo (base + 240#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
      ptsTo (base + 256#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo (base + 272#64) .full (leBytes128 (word128OfBytesLE bs 128))) =
    (ptsToU64 (base + 240#64) .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo (base + 248#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 (base + 280#64) .full 1#64) := by
  dsimp only
  rw [← sepConj_assoc,
      show base + 256#64 = (base + 240#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
      ptsTo_merge_at (base + 240#64) .full _ _ 16 (by simp [AtomSep.Pure.leBytes128_length])
        (by simp [AtomSep.Pure.leBytes128_length])]
  exact split_hmac_tail48_at F (base + 240#64) (base + 248#64) (base + 272#64) (base + 280#64)
    key data pad1 (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) hpad1

private theorem split_blk_tail8_lt56 (base : BitVec 64) (rem : List (BitVec 8)) (pos : Nat)
    (hrem : rem.length = pos) (h56 : pos < 56) :
    ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) =
      (ptsTo base .full (rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8) ∗
       ptsTo (base + 56#64) .full (List.replicate 8 0#8)) := by
  have hrep : List.replicate (63 - pos) 0#8 = List.replicate (55 - pos) 0#8 ++ List.replicate 8 0#8 := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hrep, ← List.append_assoc,
      ptsTo_append (by simp [hrem]; omega),
      show (rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8).length = 56 by simp [hrem]; omega]

private theorem ptsTo_split56_16_8 (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 56) :
    ptsTo base .full bs =
      (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (base + 48#64) .full (bs.drop 48)) := by
  have h1 : bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ bs.drop 48 := by
    conv_lhs => rw [← List.drop_zero (l := bs), drop_step16 (by omega), drop_step16 (by omega),
      drop_step16 (by omega)]
    simp [List.append_assoc]
  conv_lhs => rw [h1]
  simp only [List.append_assoc]
  repeat' rw [ptsTo_append (by simp [AtomSep.Pure.leBytes128_length, hlen]), AtomSep.Pure.leBytes128_length]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem leBytes128_word128_eq {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  have h1 : bs.drop 0 = leBytes128 (word128OfBytesLE bs 0) ++ bs.drop 16 := drop_step16 (by omega)
  simpa [List.drop_eq_nil_of_le (by omega : bs.length ≤ 16)] using h1.symm

private theorem ptsTo_merge4_16_off (base : BitVec 64) (off : Nat) (a b c d : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) (hd : d.length = 16) :
    (ptsTo (base + BitVec.ofNat 64 off) .full a ∗
      ptsTo (base + BitVec.ofNat 64 (off + 16)) .full b ∗
      ptsTo (base + BitVec.ofNat 64 (off + 32)) .full c ∗
      ptsTo (base + BitVec.ofNat 64 (off + 48)) .full d) =
      ptsTo (base + BitVec.ofNat 64 off) .full (a ++ b ++ c ++ d) := by
  simp only [← AtomSep.atomAddr_add_off_add]
  rw [← sepConj_assoc, ptsTo_merge_at _ .full a b 16 ha (by omega),
      ← sepConj_assoc, ptsTo_merge_at _ .full _ c 32 (by simp [ha, hb]) (by omega),
      ptsTo_merge_at _ .full _ d 48 (by simp [ha, hb, hc]) (by omega)]

private theorem bvBswap_w64_eq_rev64 (v : BitVec 64) : bvBswap .w64 v = rev64 v := by
  unfold bvBswap rev64; rfl

private theorem l128 (w : BitVec 128) : (leBytes128 w).length = 16 := AtomSep.Pure.leBytes128_length w

private theorem leBytes64_bswap_768 :
    leBytes64 (bvBswap .w64 (256#64 ||| 1#64 <<< 9)) = toBEBytes 8 768#64 := by
  decide +kernel

private theorem hmac_block10_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (pref56 : List (BitVec 8)) (stIn : ShaState) (P200 : SepProp)
    (h384 : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hab_k : ∀ k < 384, (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
      (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0))
    (hdataMax : data.length < 2 ^ 59) (hpref56 : pref56.length = 56)
    (h200 : P200 ⊢ |==> ptsToUninit (ab 0 + 200#64) 8)
    (hInner : F stIn (pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))) =
      sha256FinalizeState F (64 + data.length) (data.drop (64 * (data.length / 64)))
        ((chunks64 (data.take (64 * (data.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F key)))) :
    (ctx ∗ ptsTo (ab 0 + 144#64) .full pref56 ∗ P200 ∗
      ptsTo (ab 0 + 208#64) .full (shaStateBytes stIn) ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + data.length / 64)) ∗
      ptsTo (ab 0 + 248#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F key))) ∗
      ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
      ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
      ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗
      ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 64 ∗
      ptsToUninit (ab 0 + 368#64) 16) ⊢
      (hmacBlockCtx onExit pl F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab).wpBlk 10
        [Val.int .w64 (ab 0 + 384#64), Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 144#64),
         Val.int .w64 (ab 0 + 144#64), Val.int .w64 128#64,
         Val.int .w64 (BitVec.ofNat 64 (data.length % 64)),
         Val.int .w64 (BitVec.ofNat 64 (1 + data.length / 64))] := by
  have h1lt58 : 1 < 2 ^ 58 := by decide +kernel
  have h208_4 : (ab 0 + 208#64).toNat % 4 = 0 := (hab_k 208 (by decide)).2 (by decide)
  have h208_32 : (ab 0 + 208#64).toNat + 32 ≤ 2 ^ 64 := by have := (hab_k 208 (by decide)).1; omega
  have h248_4 : (ab 0 + 248#64).toNat % 4 = 0 := (hab_k 248 (by decide)).2 (by decide)
  have h248_32 : (ab 0 + 248#64).toNat + 32 ≤ 2 ^ 64 := by have := (hab_k 248 (by decide)).1; omega
  have h304_64 : (ab 0 + 304#64).toNat + 64 ≤ 2 ^ 64 := by have := (hab_k 304 (by decide)).1; omega
  clear hab_k
  set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key)
  set blkIn := pref56 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hblkIn64 : blkIn.length = 64 := by simp [blkIn, hpref56]
  have hbitlen : leBytes64 (rev64 ((BitVec.ofNat 64 (1 + nblk) <<< 9) ||| (BitVec.ofNat 64 pos <<< 3))) =
      toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length))) := by
    rw [bitlen_orr_eq hpos64 (by omega), leBytes64_rev64_eq_toBEBytes_8,
        show 64 * (1 + nblk) + pos = 64 + data.length by omega]
  clear hpos64 hdataMax
  rw [ptsTo_split56_16_8 (ab 0 + 144#64) pref56 hpref56]
  prog_alloca_split (ab 0 + 304#64) into [16, 16, 16, 16]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  dsimp only [hmacBlockCtx, MidBlockCtx.wpBlk]
  prog_enter
  prog_steps_block 9
  refine elim_bupd_goal ?_; sep_apply h200; refine elim_bupd_done ?_; clear h200
  prog_steps_block 4
  rw [bvBswap_w64_eq_rev64, hbitlen]; clear hbitlen
  have hM192 : (ptsTo (ab 0 + 192#64) .full (pref56.drop 48) ∗
      ptsTo (ab 0 + 200#64) .full (toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length))))) =
      ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (pref56.drop 48 ++
        toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))) 0)) := by
    rw [leBytes128_word128_eq (by simp [hpref56]),
        show ab 0 + 200#64 = (ab 0 + 192#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
        ptsTo_merge_at (ab 0 + 192#64) .full _ _ 8 (by simp [hpref56]) (by simp)]
  sep_rw [hM192]; clear hM192
  prog_steps_block
  have hChunkEq : leBytes128 (word128OfBytesLE pref56 0) ++ leBytes128 (word128OfBytesLE pref56 16) ++
      leBytes128 (word128OfBytesLE pref56 32) ++
      leBytes128 (word128OfBytesLE (pref56.drop 48 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))) 0) = blkIn := by
    rw [leBytes128_word128_eq (bs := pref56.drop 48 ++ toBEBytes 8 (BitVec.ofNat 64 (8 * (64 + data.length)))) (by simp [hpref56])]
    unfold blkIn; rw [← List.append_assoc]; congr 1
    conv_rhs => rw [← List.drop_zero (l := pref56), drop_step16 (by omega), drop_step16 (by omega), drop_step16 (by omega)]
    simp [List.append_assoc]
  have h144_blk := (ptsTo_merge4_16_off (ab 0) 144 _ _ _ _ (l128 _) (l128 _) (l128 _) (l128 _)).trans (by rw [hChunkEq])
  have h304_blk := (ptsTo_merge4_16_off (ab 0) 304 _ _ _ _ (l128 _) (l128 _) (l128 _) (l128 _)).trans (by rw [hChunkEq])
  sep_rw [h144_blk, h304_blk]; clear h144_blk h304_blk hChunkEq hpref56
  have _hSha1 : ab 0 + 208#64 = ab 0 + 208#64 ∧ ab 0 + 304#64 = ab 0 + 304#64 ∧
      (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧ 1 ≤ 1 ∧ 1 < 2 ^ 58 ∧ blkIn.length = 64 * 1 ∧
      (ab 0 + 208#64).toNat % 4 = 0 ∧ (ab 0 + 208#64).toNat + 32 ≤ 2 ^ 64 ∧
      (ab 0 + 304#64).toNat + blkIn.length ≤ 2 ^ 64 :=
    ⟨rfl, rfl, rfl, Nat.le_refl 1, h1lt58, by rw [hblkIn64], h208_4, h208_32, by rw [hblkIn64]; exact h304_64⟩
  prog_ext_call! (hmacExt_call_sha pl F shaInv keyPtr dqKey key (ab 0 + 208#64) (ab 0 + 304#64) .full stIn 1 blkIn) => _r5
  clear _hSha1 h208_4 h208_32
  rw [chunks64_exact_one blkIn hblkIn64, List.foldl_cons, List.foldl_nil, hInner]; clear hInner
  refine elim_bupd_goal ?_
  sep_apply ptsTo_demote_eq (ab 0 + 144#64) blkIn hblkIn64
  sep_apply ptsTo_demote_eq (ab 0 + 304#64) blkIn hblkIn64
  refine elim_bupd_done ?_; clear hblkIn64
  set innerSt := sha256FinalizeState F (64 + data.length) rem ipadSt
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 1, 8, 8, 15]
  prog_alloca_split (ab 0 + 304#64) into [16, 16, 16, 16]
  rw [ptsTo_split2_16 (ab 0 + 208#64) (shaStateBytes innerSt) (shaStateBytes_length innerSt)]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 16
  refine elim_bupd_goal ?_
  sep_apply split_byte48_zero8 (ab 0 + 144#64) (ab 0 + 185#64) (ab 0 + 192#64) (ab 0 + 193#64)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
  refine elim_bupd_done ?_
  prog_alloca_split (ab 0 + 192#64) into [8, 8]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 16
  rw [leBytes64_bswap_768]
  set outerBlk := innerSt.toList.flatMap (toBEBytes 4) ++ [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64
  have hi32 : (innerSt.toList.flatMap (toBEBytes 4)).length = 32 := by
    rw [← shaStateBytes_rev32_pair_eq]; simp [AtomSep.Pure.leBytes128_length]
  have houter64 : outerBlk.length = 64 := by simp [outerBlk, hi32]
  have h144_outer :
      (ptsTo (ab 0 + 160#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))) ∗
       ptsTo (ab 0 + 144#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) ∗
       ptsTo (ab 0 + 200#64) .full (toBEBytes 8 768#64) ∗
       ptsTo (ab 0 + 192#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 185#64) .full (List.replicate 7 0#8) ∗
       ptsTo (ab 0 + 177#64) .full (leBytes64 0#64) ∗
       ptsTo (ab 0 + 176#64) .full [128#8]) =
      ptsTo (ab 0 + 144#64) .full outerBlk := by
    have hmInner : (ptsTo (ab 0 + 144#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) ∗
        ptsTo (ab 0 + 160#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16)))) =
        ptsTo (ab 0 + 144#64) .full (innerSt.toList.flatMap (toBEBytes 4)) := by
      rw [show ab 0 + 160#64 = (ab 0 + 144#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (l128 _) (by simp), shaStateBytes_rev32_pair_eq]
    have hmOut := merge_outerBlk_64 (ab 0 + 144#64) (ab 0 + 176#64) (ab 0 + 177#64) (ab 0 + 185#64) (ab 0 + 192#64)
      (innerSt.toList.flatMap (toBEBytes 4)) (by rw [AtomSep.atomAddr_add_off_add])
      (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) hi32
    have h200_768 : ptsTo (ab 0 + 192#64) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 200#64) .full (toBEBytes 8 768#64) =
        ptsTo (ab 0 + 192#64) .full (leBytes64 0#64 ++ toBEBytes 8 768#64) := by
      rw [show ab 0 + 200#64 = (ab 0 + 192#64) + 8#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 192#64) .full _ _ 8 (by simp [AtomSep.Pure.leBytes64_length]) (by simp)]
    rw [show outerBlk = _ from rfl, ← hmOut, ← hmInner, ← h200_768]; sep_perm
  conv_lhs =>
    rw [show ∀ A B C1 C2 C3 C4 C5 C6 C7 R : SepProp,
          A ∗ B ∗ C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ C7 ∗ R =
          A ∗ B ∗ (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ C7) ∗ R by intros; sep_perm, h144_outer]
  clear h144_outer
  rw [ptsTo_split4_16 (ab 0 + 144#64) outerBlk houter64]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  conv_lhs => dsimp only [Val.encodeLE, Val.as128]
  have hO144 := (ptsTo_split4_16 (ab 0 + 144#64) outerBlk houter64).symm
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hO144
  have hO304 : (ptsTo (ab 0 + 304#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 0))) ∗
      ptsTo (ab 0 + 320#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes innerSt) 16))) ∗
      ptsTo (ab 0 + 336#64) .full (leBytes128 (word128OfBytesLE outerBlk 32)) ∗
      ptsTo (ab 0 + 352#64) .full (leBytes128 (word128OfBytesLE outerBlk 48))) =
      ptsTo (ab 0 + 304#64) .full outerBlk := by
    have hTail32 : leBytes128 (word128OfBytesLE outerBlk 32) ++ leBytes128 (word128OfBytesLE outerBlk 48) = outerBlk.drop 32 := by
      symm; conv_lhs => rw [drop_step16 (by omega), drop_step16 (by omega)]
      simp [List.drop_eq_nil_of_le (by omega : outerBlk.length ≤ 64)]
    have hDrop32 : outerBlk.drop 32 = [0x80#8] ++ List.replicate 23 0#8 ++ toBEBytes 8 768#64 := by
      unfold outerBlk
      rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
          List.drop_eq_nil_of_le (by omega), List.nil_append, List.append_assoc]
    rw [ptsTo_merge4_16_off (ab 0) 304 _ _ _ _ (l128 _) (l128 _) (l128 _) (l128 _),
        shaStateBytes_rev32_pair_eq, List.append_assoc, hTail32, hDrop32]
    simp [outerBlk, List.append_assoc]
  conv_lhs =>
    rw [show ∀ A352 A336 A320 A304 G144 R : SepProp,
          A352 ∗ A336 ∗ A320 ∗ A304 ∗ G144 ∗ R = G144 ∗ (A304 ∗ A320 ∗ A336 ∗ A352) ∗ R by intros; sep_perm,
        hO144, hO304]
  clear hO144 hO304 hi32
  have _hSha2 : ab 0 + 248#64 = ab 0 + 248#64 ∧ ab 0 + 304#64 = ab 0 + 304#64 ∧
      (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧ 1 ≤ 1 ∧ 1 < 2 ^ 58 ∧ outerBlk.length = 64 * 1 ∧
      (ab 0 + 248#64).toNat % 4 = 0 ∧ (ab 0 + 248#64).toNat + 32 ≤ 2 ^ 64 ∧
      (ab 0 + 304#64).toNat + outerBlk.length ≤ 2 ^ 64 :=
    ⟨rfl, rfl, rfl, Nat.le_refl 1, h1lt58, by rw [houter64], h248_4, h248_32, by rw [houter64]; exact h304_64⟩
  prog_ext_call (hmacExt_call_sha pl F shaInv keyPtr dqKey key (ab 0 + 248#64) (ab 0 + 304#64) .full opadSt 1 outerBlk)
  · dsimp only [mkV4GprSpec, sha256Pre, matchGprList]
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
      (Entails.trans (sepConj_mono (AtomSep.pure_intro _hSha2) Entails.rfl) (Entails.of_eq (by sep_perm)))
  intro rets; dsimp only [mkV4GprSpec]; rw [matchGprList_3_eq]
  refine matchGprList_one_elim (Q := fun rs => wpOps _ _ _ _ _ _ _ (rs.reverse ++ _) _) fun _r6 => ?_
  dsimp only [sha256Post, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  clear _hSha2 h1lt58 h248_4 h248_32 h304_64
  rw [chunks64_exact_one outerBlk houter64, List.foldl_cons, List.foldl_nil]
  refine elim_bupd_goal ?_
  sep_apply ptsTo_demote_eq (ab 0 + 144#64) outerBlk houter64
  sep_apply ptsTo_demote_eq (ab 0 + 304#64) outerBlk houter64
  refine elim_bupd_done ?_; clear houter64
  set outerSt := F opadSt outerBlk
  prog_alloca_split (ab 0 + 144#64) into [63, 1]
  prog_alloca_split (ab 0 + 304#64) into [16, 16, 16, 16]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 19
  conv_lhs => dsimp only [Val.encodeLE, Val.asInt]
  refine elim_bupd_goal ?_
  sep_apply demote_63_plus_zero1 (ab 0 + 144#64) (ab 0 + 207#64) (by rw [AtomSep.atomAddr_add_off_add])
  refine elim_bupd_done ?_
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 16]
  prog_alloca_split sretPtr into [16, 16]
  rw [ptsTo_split2_16 (ab 0 + 248#64) (shaStateBytes outerSt) (shaStateBytes_length outerSt)]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 18
  conv_lhs => dsimp only [Val.encodeLE, Val.as128]
  have hmOutFinal : (ptsTo sretPtr .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes outerSt) 0))) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes outerSt) 16)))) =
      ptsTo sretPtr .full (hmacWith F key data) := by
    rw [ptsTo_merge_at sretPtr .full _ _ 16 (l128 _) (by simp), shaStateBytes_rev32_pair_eq, hmacFinalize_eq_hmacWith]
  conv_lhs => rw [show ∀ A1 A0 R : SepProp, A1 ∗ A0 ∗ R = (A0 ∗ A1) ∗ R by intros; sep_perm, hmOutFinal]
  dsimp only [hmacPost, matchGprList]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (Entails.trans (sepConj_mono (AtomSep.pure_intro h384) Entails.rfl) ?_)
  prog_reclaim
  sep_perm

private theorem hmac_block8_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data bufPad0 : List (BitVec 8)) (ab : AllocaId → BitVec 64)
    (h384 : (ab 0).toNat + 384 ≤ 2 ^ 64)
    (hab_k : ∀ k < 384, (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
      (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0))
    (hdataMax : data.length < 2 ^ 59) (hpad0' : bufPad0.length = 63) :
    (ctx ∗ ptsTo (ab 0) .full (hmacSha256Bytes F key data (bufPad0.drop (data.length % 64))) ∗
      ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
      ptsToU64 (ab 0 + 144#64) .full 0#64 ∗
      ptsTo (ab 0 + 152#64) .full (hmacSha256Bytes F key [] bufPad0) ∗
      ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 64 ∗
      ptsToUninit (ab 0 + 368#64) 16) ⊢
      (hmacBlockCtx onExit pl F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab).wpBlk 8
        [Val.int .w64 (ab 0 + 384#64), Val.int .w64 sretPtr, Val.int .w64 (ab 0 + 144#64)] := by
  set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
  set ipadSt := (chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))
  set opadSt := F sha256IV (hmacOpadBlock F key); set pad1 := bufPad0.drop pos
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  have hpad1 : pad1.length = 63 - pos := by simp [pad1, pos, hpad0']
  set bs1 := hmacSha256Bytes F key data pad1
  have hbs1Len : bs1.length = 144 := hmacSha256Bytes_length F key data pad1 hpad1
  rw [ptsTo_split9_16 (ab 0) bs1 hbs1Len]
  dsimp only [hmacBlockCtx, MidBlockCtx.wpBlk]
  prog_enter
  prog_steps_block 17
  refine elim_bupd_goal ?_; sep_apply demote_hmac_res152 F (ab 0) key bufPad0 hpad0'; refine elim_bupd_done ?_
  prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 17
  have htail48 := split_hmac_tail48_16 F (ab 0) key data pad1 hpad1
  dsimp only at htail48
  conv_lhs =>
    rw [show ∀ A272 A256 A240 R : SepProp,
          A272 ∗ A256 ∗ A240 ∗ R = (A240 ∗ A256 ∗ A272) ∗ R by intros; sep_perm, htail48]
  prog_steps_block 14
  have hsplit192 : ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE bs1 48)) =
      (ptsTo (ab 0 + 192#64) .full ((rem ++ pad1).drop 48) ∗ ptsToU8 (ab 0 + 207#64) .full (BitVec.ofNat 8 pos)) := by
    unfold ptsToU8
    rw [chunk48_hmacBytes_eq F key data pad1 hpad1, ptsTo_append (by simp [hpad1]; omega),
        show ((rem ++ pad1).drop 48).length = 15 by simp [hremLen, hpad1]; omega,
        AtomSep.atomAddr_add_off_add (ab 0) 192 15]
  rw [hsplit192]
  prog_steps_block 17
  conv_lhs => dsimp only [Val.encodeLE, Val.as64, Val.as128]
  have htake96 : bs1.take 96 = ((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt := by
    have hh96 : (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt).length = 96 := by
      simp [hremLen, hpad1]; omega
    have hbs1 : bs1 = (((rem ++ pad1) ++ [BitVec.ofNat 8 pos]) ++ shaStateBytes ipadSt) ++
        (leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++ shaStateBytes opadSt ++ leBytes64 1#64) := by
      unfold bs1 hmacSha256Bytes; simp [rem, pos, nblk, ipadSt, opadSt, List.append_assoc]
    rw [hbs1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hr96 : (ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE bs1 0)) ∗
        ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE bs1 16)) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bs1 32)) ∗
        ptsTo (ab 0 + 192#64) .full ((rem ++ pad1).drop 48) ∗
        ptsToU8 (ab 0 + 207#64) .full (BitVec.ofNat 8 pos) ∗
        ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs1 64)) ∗
        ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bs1 80))) =
      (ptsTo (ab 0 + 144#64) .full rem ∗
       ptsTo (ab 0 + 144#64 + BitVec.ofNat 64 pos) .full (pad1 ++ [BitVec.ofNat 8 pos]) ∗
       ptsTo (ab 0 + 208#64) .full (shaStateBytes ipadSt)) := by
    have hm144 : (ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE bs1 0)) ∗
          ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE bs1 16)) ∗
          ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE bs1 32))) =
        ptsTo (ab 0 + 144#64) .full ((leBytes128 (word128OfBytesLE bs1 0) ++ leBytes128 (word128OfBytesLE bs1 16)) ++
          leBytes128 (word128OfBytesLE bs1 32)) := by
      rw [← sepConj_assoc, show ab 0 + 160#64 = (ab 0 + 144#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (l128 _) (by simp),
          show ab 0 + 176#64 = (ab 0 + 144#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 32 (by simp) (by simp)]
    have hm208 : (ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs1 64)) ∗
          ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE bs1 80))) =
        ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE bs1 64) ++ leBytes128 (word128OfBytesLE bs1 80)) := by
      rw [show ab 0 + 224#64 = (ab 0 + 208#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 208#64) .full _ _ 16 (l128 _) (by simp)]
    rw [← reasm_prefix96_at (ab 0 + 144#64) (ab 0 + 192#64) (ab 0 + 207#64) (ab 0 + 208#64)
          rem pad1 (shaStateBytes ipadSt) bs1 pos (by rw [AtomSep.atomAddr_add_off_add])
          (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
          hpos64 hremLen hpad1 (shaStateBytes_length _) htake96 (by omega) (by omega),
        ← hm144, ← hm208]
    sep_perm
  have hMerge0 := (ptsTo_split9_16 (ab 0) bs1 hbs1Len).symm
  refine Entails.trans (Entails.of_eq (show _ =
      ptsTo (ab 0) .full bs1 ∗
      (ptsTo (ab 0 + 144#64) .full rem ∗
       ptsTo (ab 0 + 144#64 + BitVec.ofNat 64 pos) .full (pad1 ++ [BitVec.ofNat 8 pos]) ∗
       ptsTo (ab 0 + 208#64) .full (shaStateBytes ipadSt)) ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
      ptsTo (ab 0 + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
      ctx ∗ ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
      ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 64 ∗ ptsToUninit (ab 0 + 368#64) 16 by
      rw [← hMerge0, ← hr96]; sep_perm)) ?_
  clear hMerge0 hr96 htail48 hsplit192 htake96
  refine elim_bupd_goal ?_
  sep_apply ptsTo_demote_eq (ab 0) bs1 hbs1Len
  sep_apply demote_pad1_at (ab 0 + 144#64) pad1 pos hpos64 hpad1 (by have := (hab_k 144 (by decide)).1; omega)
  refine elim_bupd_done ?_
  rw [eor63_of_lt64 hpos64, pos_zx64_eq hpos64,
      AtomSep.atomAddr_add_off_add (ab 0) 144 pos, AtomSep.atomAddr_add_off_add (ab 0) (144 + pos) 1,
      AtomSep.atomAddr_add_off_add (ab 0) 144 (pos + 1), Nat.add_assoc]
  prog_steps_block 1
  have htoNat63 : (BitVec.ofNat 64 (63 - pos)).toNat = 63 - pos := by simp [BitVec.toNat_ofNat]; omega
  rw [show ptsToUninit (ab 0 + BitVec.ofNat 64 (144 + (pos + 1))) (63 - pos) =
      ptsToUninit (ab 0 + BitVec.ofNat 64 (144 + (pos + 1))) (BitVec.ofNat 64 (63 - pos)).toNat by rw [htoNat63]]
  prog_ext_call! => _r3
  · rw [htoNat63]; have := (hab_k (144 + (pos + 1)) (by omega)).1; omega
  conv_lhs => dsimp only [Val.encodeLE, Val.as64, Val.asInt]
  rw [htoNat63, show BitVec.truncate 8 0#64 = 0#8 from rfl]
  have hmp := merge_rem_pad80_at (ab 0 + 144#64) (ab 0 + BitVec.ofNat 64 (144 + pos))
    (ab 0 + BitVec.ofNat 64 (144 + (pos + 1))) rem pos
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add]) hremLen hpos64
  refine Entails.trans (Entails.of_eq (show _ =
      ptsTo (ab 0 + 144#64) .full (rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8) ∗
      ptsTo (ab 0 + 208#64) .full (shaStateBytes ipadSt) ∗
      ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
      ptsTo (ab 0 + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
      ctx ∗ ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
      ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8 ∗
      ptsToUninit (ab 0 + 304#64) 64 ∗ ptsToUninit (ab 0 + 368#64) 16 by rw [← hmp]; sep_perm)) ?_
  clear hmp
  prog_steps_block 9
  prog_branch
  · rename_i hbr
    have h56 : pos < 56 := by revert hbr; interval_cases pos <;> decide
    set pref56 := rem ++ [0x80#8] ++ List.replicate (55 - pos) 0#8
    have hpref56 : pref56.length = 56 := by simp [pref56, hremLen]; omega
    rw [split_blk_tail8_lt56 (ab 0 + 144#64) rem pos hremLen h56, AtomSep.atomAddr_add_off_add (ab 0) 144 56]
    refine Entails.trans (Entails.of_eq (by sep_perm))
      (hmac_block10_ok (ctx := ctx) F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab pref56 ipadSt
        (ptsTo (ab 0 + 200#64) .full (List.replicate 8 0#8))
        h384 hab_k hdataMax hpref56 (ptsTo_demote_eq (ab 0 + 200#64) _ (by simp)) (by
          change F ipadSt _ = sha256FinalizeState F (64 + data.length) rem ipadSt
          unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, pref56]))
  · rename_i hbr
    have h56 : ¬(pos < 56) := by revert hbr; interval_cases pos <;> decide
    set blk1 := rem ++ [0x80#8] ++ List.replicate (63 - pos) 0#8
    have hblk1_64 : blk1.length = 64 := by simp [blk1, hremLen]; omega
    rw [ptsTo_split4_16 (ab 0 + 144#64) blk1 hblk1_64]
    prog_alloca_split (ab 0 + 304#64) into [16, 16, 16, 16]
    conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    prog_enter
    prog_steps_block 28
    conv_lhs => dsimp only [Val.encodeLE]
    have hM144 := (ptsTo_split4_16 (ab 0 + 144#64) blk1 hblk1_64).symm
    have hM304 := (ptsTo_split4_16 (ab 0 + 304#64) blk1 hblk1_64).symm
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hM144 hM304
    refine Entails.trans (Entails.of_eq (show _ =
        ptsTo (ab 0 + 144#64) .full blk1 ∗ ptsTo (ab 0 + 304#64) .full blk1 ∗
        ptsTo (ab 0 + 208#64) .full (shaStateBytes ipadSt) ∗
        ptsToU64 (ab 0 + 240#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
        ptsTo (ab 0 + 248#64) .full (shaStateBytes opadSt) ∗ ptsToU64 (ab 0 + 280#64) .full 1#64 ∗
        ctx ∗ ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
        ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToUninit (ab 0 + 296#64) 8 ∗
        ptsToUninit (ab 0 + 368#64) 16 by rw [← hM144, ← hM304]; sep_perm)) ?_
    clear hM144 hM304
    have h208_4 : (ab 0 + 208#64).toNat % 4 = 0 := (hab_k 208 (by decide)).2 (by decide)
    have h208_32 : (ab 0 + 208#64).toNat + 32 ≤ 2 ^ 64 := by have := (hab_k 208 (by decide)).1; omega
    have h304_64 : (ab 0 + 304#64).toNat + 64 ≤ 2 ^ 64 := by have := (hab_k 304 (by decide)).1; omega
    have _hSha1 : ab 0 + 208#64 = ab 0 + 208#64 ∧ ab 0 + 304#64 = ab 0 + 304#64 ∧
        (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧ 1 ≤ 1 ∧ 1 < 2 ^ 58 ∧ blk1.length = 64 * 1 ∧
        (ab 0 + 208#64).toNat % 4 = 0 ∧ (ab 0 + 208#64).toNat + 32 ≤ 2 ^ 64 ∧
        (ab 0 + 304#64).toNat + blk1.length ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, Nat.le_refl 1, by decide +kernel, hblk1_64, h208_4, h208_32, by rw [hblk1_64]; exact h304_64⟩
    prog_ext_call (hmacExt_call_sha pl F shaInv keyPtr dqKey key (ab 0 + 208#64) (ab 0 + 304#64) .full ipadSt 1 blk1)
    · dsimp only [mkV4GprSpec, sha256Pre, matchGprList]
      refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
        (Entails.trans (sepConj_mono (AtomSep.pure_intro _hSha1) Entails.rfl) (Entails.of_eq (by sep_perm)))
    intro rets; dsimp only [mkV4GprSpec]; rw [matchGprList_3_eq]
    refine matchGprList_one_elim (Q := fun rs => wpOps _ _ _ _ _ _ _ (rs.reverse ++ _) _) fun _r4 => ?_
    dsimp only [sha256Post, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    clear _hSha1 h208_4 h208_32 h304_64
    rw [chunks64_exact_one blk1 hblk1_64, List.foldl_cons, List.foldl_nil]
    prog_steps_block 3
    refine elim_bupd_goal ?_
    sep_apply ptsTo_demote_eq (ab 0 + 144#64) blk1 hblk1_64
    sep_apply ptsTo_demote_eq (ab 0 + 304#64) blk1 hblk1_64
    refine elim_bupd_done ?_
    prog_alloca_split (ab 0 + 144#64) into [16, 16, 16, 8, 8]
    conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    prog_steps_block 8
    conv_lhs => dsimp only [Val.encodeLE]
    have hZero56 : (ptsTo (ab 0 + 144#64) .full (leBytes128 0#128) ∗
        ptsTo (ab 0 + 160#64) .full (leBytes128 0#128) ∗
        ptsTo (ab 0 + 176#64) .full (leBytes128 0#128) ∗
        ptsTo (ab 0 + 192#64) .full (leBytes64 0#64)) =
        ptsTo (ab 0 + 144#64) .full (List.replicate 56 0#8) := by
      have h16 : (leBytes128 0#128 : List (BitVec 8)) = List.replicate 16 0#8 := by decide +kernel
      have h8 : (leBytes64 0#64 : List (BitVec 8)) = List.replicate 8 0#8 := by decide +kernel
      rw [h16, h8, ← sepConj_assoc, show ab 0 + 160#64 = (ab 0 + 144#64) + 16#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (by simp) (by simp), ← sepConj_assoc,
          show ab 0 + 176#64 = (ab 0 + 144#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 32 (by simp) (by simp),
          show ab 0 + 192#64 = (ab 0 + 144#64) + 48#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 144#64) .full _ _ 48 (by simp) (by simp)]
      simp
    refine Entails.trans (Entails.of_eq (by rw [← hZero56]; sep_perm))
      (hmac_block10_ok (ctx := ctx) F shaInv sretPtr keyPtr dataPtr dqKey dqData key data ab
        (List.replicate 56 0#8) (F ipadSt blk1) (ptsToUninit (ab 0 + 200#64) 8)
        h384 hab_k hdataMax (by simp) (AtomSep.bupd_intro _)
        (by change F (F ipadSt blk1) _ = sha256FinalizeState F (64 + data.length) rem ipadSt
            unfold sha256FinalizeState; simp only [hremLen, h56, ↓reduceIte, blk1]))

private theorem hmac_sha256_wp_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64)
    (dqKey dqData : Dfrac) (key data : List (BitVec 8))
    (_hsret32 : sretPtr.toNat + 32 ≤ 2 ^ 64)
    (hkeyNw : keyPtr.toNat + key.length ≤ 2 ^ 64) (hkeyMax : key.length < 2 ^ 60)
    (hdataNw : dataPtr.toNat + data.length ≤ 2 ^ 64) (hdataMax : data.length < 2 ^ 59) :
    (ctx ∗ ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv) ⊢
      wpProgCall arm64V4Arch .erased hmacProg (hmacExt pl F shaInv keyPtr dqKey key)
        { tlsBase := 0#64 } (fun o _ => onExit o) 100 0
        ([sretPtr, keyPtr, BitVec.ofNat 64 key.length, dataPtr, BitVec.ofNat 64 data.length].map (Val.int .w64))
        (fun rets => matchGprList 1 rets fun _ =>
          ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv) := by
  prog_inline
  intro ab hAb
  prog_alloca_split (ab 0) into [16, 16, 16, 16, 16, 16, 16, 16, 16, 152, 8, 64, 16]
  rw [← sepConj_assoc, AtomSep.sepConj_comm (ctx ∗ _), sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun h384 => ?_
  change (ab 0).toNat + 384 ≤ 2 ^ 64 at h384
  have hab_k := hmac_ab0_facts hAb h384
  prog_steps_block
  prog_ext_call! (hmacExt_call_new pl F shaInv keyPtr dqKey key (ab 0 + 144#64)) => _r0
  · exact ⟨rfl, rfl, rfl, (hab_k 144 (by decide)).2 (by decide), by have := (hab_k 144 (by decide)).1; omega, hkeyNw, hkeyMax⟩
  dsimp only [HmacSha256Own, HmacSha256At]
  rw [AtomSep.atomAddr_add_off_add (ab 0) 144 8]
  rw [sepConj_assoc, AtomSep.sepConj_comm (ptsToU64 _ _ _), sepConj_assoc,
      AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPad0 => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hpad0⟩ => ?_
  have hpad0' : bufPad0.length = 63 := by simpa using hpad0
  prog_steps_block
  rw [ptsTo_split9_16 (ab 0 + 152#64) _ (hmacSha256Bytes_length F key [] bufPad0 hpad0')]
  conv_lhs => simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_branch
  prog_enter
  prog_steps_block
  rw [split_chunk48_nil F (ab 0) key bufPad0 hpad0']
  prog_steps_block
  rw [← split_chunk48_nil F (ab 0) key bufPad0 hpad0']
  simp only [Val.encodeLE]
  have hMerge0 := (ptsTo_split9_16 (ab 0) (hmacSha256Bytes F key [] bufPad0)
      (hmacSha256Bytes_length F key [] bufPad0 hpad0')).symm
  have hMerge152 := (ptsTo_split9_16 (ab 0 + 152#64) (hmacSha256Bytes F key [] bufPad0)
      (hmacSha256Bytes_length F key [] bufPad0 hpad0')).symm
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hMerge152
  refine Entails.trans (Entails.of_eq (show _ =
      ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsTo (ab 0 + 152#64) .full (hmacSha256Bytes F key [] bufPad0) ∗
      ptsTo (ab 0) .full (hmacSha256Bytes F key [] bufPad0) ∗
      ctx ∗ ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv ∗
      ptsToUninit (ab 0 + 296#64) 8 ∗ ptsToUninit (ab 0 + 304#64) 64 ∗
      ptsToUninit (ab 0 + 368#64) 16 ∗ AtomSep.emp by rw [← hMerge0, ← hMerge152]; sep_perm)) ?_
  clear hMerge0 hMerge152
  rw [hmacBytes_split_nil F (ab 0) .full key bufPad0 (by omega) hpad0']
  prog_branch
  · rename_i hge
    have hge64 : 64 ≤ data.length := by
      unfold BitVec.ule at hge
      simp only [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64)] at hge
      omega
    prog_enter; prog_steps_block
    prog_enter; prog_steps_block
    set nblk := data.length / 64; set pos := data.length % 64; set rem := data.drop (64 * nblk)
    have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
    have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
    rw [bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
    prog_branch
    prog_enter; prog_steps_block
    conv_lhs => rw [ptsTo_split_64mul dataPtr dqData data (by omega)]
    prog_ext_call! (hmacExt_call_sha pl F shaInv keyPtr dqKey key (ab 0 + 64#64) dataPtr dqData
      (F sha256IV (hmacIpadBlock F key)) nblk (data.take (64 * nblk))) => _r1
    · exact ⟨rfl, rfl, rfl, by omega, by omega, by rw [List.length_take_of_le (by omega)],
        (hab_k 64 (by decide)).2 (by decide), by have := (hab_k 64 (by decide)).1; omega,
        by rw [List.length_take_of_le (by omega)]; omega⟩
    prog_steps_block
    have htoNatPos : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
    refine elim_bupd_goal ?_
    sep_apply demote_take_at (ab 0) bufPad0 pos (by omega) (by omega)
    refine elim_bupd_done ?_
    rw [show ptsToUninit (ab 0) pos = ptsToUninit (ab 0) (BitVec.ofNat 64 pos).toNat by rw [htoNatPos]]
    prog_ext_call! (hmacExt_call_memcpy pl F shaInv keyPtr dqKey key dqData rem) => _r2
    · refine ⟨by rw [htoNatPos, hremLen], by rw [htoNatPos]; omega, ?_⟩
      by_cases hpos0 : pos = 0
      · rw [htoNatPos, hpos0]; omega
      · rw [htoNatPos, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by dsimp only [nblk]; omega : 64 * nblk < 2 ^ 64),
            Nat.mod_eq_of_lt (by dsimp only [nblk, pos]; omega)]
        dsimp only [nblk, pos]; omega
    dsimp only [wpOps, wpTerm, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.encodeLE, Val.as64, Val.asInt]
    rw [pos_tr8_eq pos]
    have hm7 := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 pos) (ab 0 + 63#64) (ab 0 + 64#64)
      (ab 0 + 96#64) (ab 0 + 104#64) (ab 0 + 136#64) rem (bufPad0.drop pos) (BitVec.ofNat 8 pos)
      ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key)))
      (1#64 + BitVec.ofNat 64 nblk) (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key data (bufPad0.drop pos))
      (by rw [hremLen]) (by simp [hremLen, hpad0']; omega) rfl rfl rfl rfl rfl (by omega)
      (hmacSha256Bytes_stream0_ge64 F key data (bufPad0.drop pos))
    have hDataM := (ptsTo_split_64mul dataPtr dqData data (by omega)).symm
    have hPosU8 : ptsTo (ab 0 + 63#64) .full [BitVec.ofNat 8 pos] = ptsToU8 (ab 0 + 63#64) .full (BitVec.ofNat 8 pos) := rfl
    have hNblkU64 : ptsTo (ab 0 + 96#64) .full (leBytes64 (1#64 + BitVec.ofNat 64 nblk)) =
        ptsToU64 (ab 0 + 96#64) .full (1#64 + BitVec.ofNat 64 nblk) := rfl
    refine Entails.trans (Entails.of_eq (by rw [← hm7, ← hDataM, ← hPosU8, ← hNblkU64]; sep_perm))
      (hmac_block8_ok (ctx := ctx) F shaInv sretPtr keyPtr dataPtr dqKey dqData key data bufPad0 ab
        h384 hab_k hdataMax hpad0')
  · rename_i hlt
    have hlt64 : data.length < 64 := by
      unfold BitVec.ule at hlt
      simp only [decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : data.length < 2 ^ 64)] at hlt
      omega
    prog_enter; prog_steps_block
    have htoNatData : (BitVec.ofNat 64 data.length).toNat = data.length := by simp [BitVec.toNat_ofNat]; omega
    refine elim_bupd_goal ?_
    sep_apply demote_take_at (ab 0) bufPad0 data.length (by omega) (by omega)
    refine elim_bupd_done ?_
    rw [show ptsToUninit (ab 0) data.length = ptsToUninit (ab 0) (BitVec.ofNat 64 data.length).toNat by rw [htoNatData]]
    prog_ext_call! (hmacExt_call_memcpy pl F shaInv keyPtr dqKey key dqData data) => _r1
    prog_steps_block
    conv_lhs => dsimp only [Val.encodeLE]
    have htruncData : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 data.length)) = BitVec.ofNat 8 data.length := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hm7 := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 data.length) (ab 0 + 63#64) (ab 0 + 64#64)
      (ab 0 + 96#64) (ab 0 + 104#64) (ab 0 + 136#64) data (bufPad0.drop data.length) (BitVec.ofNat 8 data.length)
      (F sha256IV (hmacIpadBlock F key)) 1#64 (F sha256IV (hmacOpadBlock F key))
      (hmacSha256Bytes F key data (bufPad0.drop data.length))
      rfl (by simp [hpad0']; omega) rfl rfl rfl rfl rfl (by omega)
      (hmacSha256Bytes_stream0_lt64 F key data bufPad0 hpad0' hlt64)
    have hPosU8 : ptsTo (ab 0 + 63#64) .full [BitVec.ofNat 8 data.length] =
        ptsToU8 (ab 0 + 63#64) .full (BitVec.ofNat 8 data.length) := rfl
    refine Entails.trans (Entails.of_eq (by rw [Nat.mod_eq_of_lt hlt64, ← hm7, ← hPosU8, ← htruncData]; sep_perm))
      (hmac_block8_ok (ctx := ctx) F shaInv sretPtr keyPtr dataPtr dqKey dqData key data bufPad0 ab
        h384 hab_k hdataMax hpad0')

theorem hmac_sha256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (sretPtr keyPtr dataPtr : BitVec 64) (dqKey dqData : Dfrac) (key data : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx (hmacSha256Spec F shaInv sretPtr keyPtr dataPtr dqKey dqData key data) := by
  have hLinked := hmac_linked F shaInv keyPtr dqKey key hcrypto hven hsha256 hmemcpy hmemset
  refine abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 5) (nRets := 1)
    (tp := 0#64) hLinked rfl (Nat.le_refl _)
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
          ⌜x0 = sretPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧
            x3 = dataPtr ∧ x4 = BitVec.ofNat 64 data.length ∧ sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
            keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60 ∧ dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ data.length < 2 ^ 59⌝ ∗
          ptsToUninit sretPtr 32 ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv
      | _ => ⌜False⌝)
    (fun _ _ => ptsTo sretPtr .full (hmacWith F key data) ∗ ptsTo keyPtr dqKey key ∗ ptsTo dataPtr dqData data ∗ shaInv)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hLen
  dsimp only
  rw [← sepConj_assoc, AtomSep.sepConj_comm ctx, sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left ?_
  rintro ⟨rfl, rfl, rfl, rfl, rfl, hsret32, hkeyNw, hkeyMax, hdataNw, hdataMax⟩
  exact hmac_sha256_wp_ok F shaInv x0 x1 x3 dqKey dqData key data hsret32 hkeyNw hkeyMax hdataNw hdataMax

end LibsignalBinary.Proofs.Protocol.CryptoHmac
