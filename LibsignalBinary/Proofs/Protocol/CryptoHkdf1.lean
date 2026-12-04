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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
public import LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs
import GeneratedLean.ProtocolAtoms
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.ProtoHkdfExtractDecomp

/-!
# HKDF Pure Lemmas & `GenericHkdf<Hmac<Sha256>>::extract` (`Protocol.CryptoHkdf1`)

Proves pure `hkdfBlocks`/`hkdfExpand` reduction lemmas, bridges `hkdfExtractRawBytes` to
`HKDFProofDefs.hkdfExtractRaw` / `CryptoGames.HKDF.hkdfExtract`, and proves `AbiCallOk` for
`GenericHkdf<Hmac<Sha256>>::extract` over an abstract `F : ShaCompress` via `ProofLib.VDec`
(`GeneratedLean.VDec.ProtoHkdfExtractDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHkdf1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails Dfrac AbiSpec AbiCallOk Reaches
  CodeAtomLoaded bupd_mono bupd_frame_r bupd_intro
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames (effectiveHkdfSalt fit32_toList_of_length_le)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open CryptoGames.HKDF (hkdfExtract hkdfBlocks hkdfExpand hkdfExtractRaw hmacWith_append_zeros hkdfExtractRaw_eq_saltKey)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Generated.Protocol (
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtom
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacNewFromSliceAtom
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length
  chunks64_of_length_lt chunks64_append_of_dvd chunks64_exact_one
  bv_lsr6_eq bv_and_mod64_eq bv_and_align64_eq
  bytes144_chunks9 ptsTo_demote_eq ptsTo_merge_at hmacOwn_intro
)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacIpadBlock hmacOpadBlock hmacSha256Bytes hmacSha256Bytes_length
  HmacSha256At HmacSha256Own hmacBytes_split
  hmacNewFromSliceSpec hmacFinalizeFixedAtom hmacFinalizeFixedSpec
  hmac_new_from_slice_atom_ok hmac_finalize_fixed_atom_ok
)
open VDec.IR (
  AllocaId CalleeEnv IRFnOkAlloca AllocaBaseOk IRReaches Op Val
  wpOps wpOps_step wpOps_call0 wpOps_call1 wpOps_load64 wpOps_load64_at
  wpOps_store64 wpOps_store8 wpOps_storeQ_uninit_at wpOps_storePairQ_uninit_at
  allocasUninit envGet
)
open VDec.Lift (
  abiCallSpec abiCallPost calleeEnvOfList calleeAbiEnv_4 calleeEntryOk_abi calleeEntryOk_abi_atom
  irFnOkAlloca_abi5 liftFnAtom_abi_sound_withMaxCalleeStack_alloca sepPure_frame_intro
)
open GeneratedLean.VDec.ProtoHkdfExtractDecomp (
  protoHkdfExtractMachCFG protoHkdfExtractHints protoHkdfExtractIR
  protoHkdfExtract_decompiled protoHkdfExtract_all64
  protoHkdfExtract_ir_0 protoHkdfExtract_ir_1 protoHkdfExtract_ir_2 protoHkdfExtract_ir_3
  protoHkdfExtract_ir_5 protoHkdfExtract_ir_6 protoHkdfExtract_ir_7 protoHkdfExtract_ir_8
  protoHkdfExtract_ir_9
)

attribute [local simp]
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length

abbrev hkdfExtractAtom :=
  rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtom

/-! ## 1. Pure `hkdfExtractRawBytes`, `hkdfBlocks`, & `hkdfExpand` Lemmas -/

/-- Transparent `Option (List (BitVec 8))` HKDF-Extract expression matching `HKDFProofDefs.hkdfExtractRaw`. -/
@[expose] def hkdfExtractRawBytes (F : ShaCompress) (salt? : Option (List (BitVec 8)))
    (ikm : List (BitVec 8)) : List (BitVec 8) :=
  hmacWith F (salt?.getD (List.replicate 32 0#8)) ikm

theorem hkdfExtractRawBytes_length (F : ShaCompress) (salt? : Option (List (BitVec 8)))
    (ikm : List (BitVec 8)) : (hkdfExtractRawBytes F salt? ikm).length = 32 :=
  hmacWith_length F _ _

theorem hkdfExtractRawBytes_eq_hkdfExtract (F : ShaCompress)
    (salt? : Option (List (BitVec 8))) (h : ∀ s ∈ salt?, s.length ≤ 32)
    (ikm : List (BitVec 8)) :
    hkdfExtractRawBytes F salt? ikm = hkdfExtract F (some (effectiveHkdfSalt salt?)) ikm := by
  cases salt? with
  | none => rfl
  | some s =>
    simp only [hkdfExtractRawBytes, hkdfExtract, effectiveHkdfSalt, Option.map_some, Option.getD_some,
      fit32_toList_of_length_le (h s rfl)]
    exact (hmacWith_append_zeros F s ikm _ (by have := h s rfl; omega)).symm

theorem hkdfExtractRawBytes_eq_hkdfExtractRaw (F : ShaCompress)
    (salt? : Option (List (BitVec 8))) (h : ∀ s ∈ salt?, s.length ≤ 32)
    (ikm : List (BitVec 8)) :
    hkdfExtractRawBytes F salt? ikm = hkdfExtractRaw F salt? ikm := by
  rw [hkdfExtractRawBytes_eq_hkdfExtract F salt? h ikm, ← hkdfExtractRaw_eq_saltKey F salt? h ikm]

theorem hkdfBlocks_flatten_length (F : ShaCompress) (prk info : List (BitVec 8)) (k : Nat) :
    (hkdfBlocks F prk info k).flatten.length = 32 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hkdfBlocks, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_append, ih, hmacWith_length]; omega

theorem hkdfBlocks_getLastD_succ (F : ShaCompress) (prk info : List (BitVec 8)) (k : Nat) :
    (hkdfBlocks F prk info (k + 1)).getLastD [] =
      hmacWith F prk (((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]) := by
  simp [hkdfBlocks]

theorem hkdfBlocks_getLastD_length (F : ShaCompress) (prk info : List (BitVec 8))
    (k : Nat) (hk : 1 ≤ k) : ((hkdfBlocks F prk info k).getLastD []).length = 32 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [hkdfBlocks_getLastD_succ]; exact hmacWith_length F _ _

theorem hkdfBlocks_step_flatten (F : ShaCompress) (prk info : List (BitVec 8)) (k : Nat) :
    (hkdfBlocks F prk info k).flatten ++
      hmacWith F prk (((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]) =
    (hkdfBlocks F prk info (k + 1)).flatten := by
  simp [hkdfBlocks, List.flatten_append]

theorem hkdfExpand_last_chunk (F : ShaCompress) (prk info : List (BitVec 8))
    (k remOkm : Nat) (h1 : 1 ≤ remOkm) (h32 : remOkm ≤ 32) :
    (hkdfBlocks F prk info k).flatten ++
      (hmacWith F prk (((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)])).take remOkm =
    hkdfExpand F prk info (32 * k + remOkm) := by
  unfold hkdfExpand
  rw [show (32 * k + remOkm + 31) / 32 = k + 1 by omega, ← hkdfBlocks_step_flatten,
      show 32 * k + remOkm = (hkdfBlocks F prk info k).flatten.length + remOkm by
        rw [hkdfBlocks_flatten_length],
      List.take_append]
  simp [List.take_of_length_le]

theorem hkdfExpand_le32 (F : ShaCompress) (prk info : List (BitVec 8))
    (L : Nat) (hL : L ≤ 32) :
    (hmacWith F prk (info ++ [1#8])).take L = hkdfExpand F prk info L := by
  by_cases h0 : L = 0
  · subst h0; rfl
  · simpa [hkdfBlocks] using hkdfExpand_last_chunk F prk info 0 L (by omega) hL

theorem hmacSha256Bytes_stream0_lt64 (F : ShaCompress) (key data bufPad0 : List (BitVec 8))
    (_hpad0 : bufPad0.length = 63) (hlt : data.length < 64) :
    data ++ bufPad0.drop data.length ++ [BitVec.ofNat 8 data.length] ++
      shaStateBytes (F sha256IV (hmacIpadBlock F key)) ++ leBytes64 1#64 ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data (bufPad0.drop data.length) := by
  unfold hmacSha256Bytes
  simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, chunks64_of_length_lt, List.append_assoc]

theorem hmacSha256Bytes_stream0_ge64 (F : ShaCompress) (key data remPad : List (BitVec 8)) :
    let nblk := data.length / 64
    let pos := data.length % 64
    data.drop (64 * nblk) ++ remPad ++ [BitVec.ofNat 8 pos] ++
      shaStateBytes ((chunks64 (data.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F key))) ++
      leBytes64 (1#64 + BitVec.ofNat 64 nblk) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F key)) ++ leBytes64 1#64 =
    hmacSha256Bytes F key data remPad := by
  dsimp only; unfold hmacSha256Bytes; dsimp only
  rw [show (1#64 + BitVec.ofNat 64 (data.length / 64)) = BitVec.ofNat 64 (1 + data.length / 64) by
    rw [← BitVec.ofNat_add]]

theorem hmacSha256Bytes_append_byte_lt63 (F : ShaCompress) (prk msg padTail : List (BitVec 8))
    (b : BitVec 8) (hlt : msg.length % 64 < 63) :
    let nblk := msg.length / 64
    let pos := msg.length % 64
    (msg.drop (64 * nblk) ++ [b]) ++ padTail ++ [BitVec.ofNat 8 (pos + 1)] ++
      shaStateBytes ((chunks64 (msg.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))) ++
      leBytes64 (BitVec.ofNat 64 (1 + nblk)) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F prk)) ++ leBytes64 1#64 =
    hmacSha256Bytes F prk (msg ++ [b]) padTail := by
  dsimp only; unfold hmacSha256Bytes; dsimp only
  have hdiv : (msg ++ [b]).length / 64 = msg.length / 64 := by simp; omega
  have hmod : (msg ++ [b]).length % 64 = msg.length % 64 + 1 := by simp; omega
  have htake : (msg ++ [b]).take (64 * (msg.length / 64)) = msg.take (64 * (msg.length / 64)) :=
    List.take_append_of_le_length (Nat.mul_div_le msg.length 64)
  have hdrop : (msg ++ [b]).drop (64 * (msg.length / 64)) = msg.drop (64 * (msg.length / 64)) ++ [b] :=
    List.drop_append_of_le_length (Nat.mul_div_le msg.length 64)
  rw [hdiv, hmod, htake, hdrop]

theorem hmacSha256Bytes_append_byte_eq63 (F : ShaCompress) (prk msg : List (BitVec 8))
    (b : BitVec 8) (heq : msg.length % 64 = 63) :
    let nblk := msg.length / 64
    let rem := msg.drop (64 * nblk)
    let ipadSt := (chunks64 (msg.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))
    rem ++ [0#8] ++ shaStateBytes (F ipadSt (rem ++ [b])) ++
      leBytes64 (BitVec.ofNat 64 (1 + nblk) + 1#64) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F prk)) ++ leBytes64 1#64 =
    hmacSha256Bytes F prk (msg ++ [b]) rem := by
  dsimp only; unfold hmacSha256Bytes; dsimp only
  set nblk := msg.length / 64
  have hdiv : (msg ++ [b]).length / 64 = nblk + 1 := by simp; omega
  have hmod : (msg ++ [b]).length % 64 = 0 := by simp; omega
  have hlen1 : (msg ++ [b]).length = 64 * (nblk + 1) := by simp; omega
  have hdrop : (msg ++ [b]).drop (64 * (nblk + 1)) = [] := by rw [← hlen1, List.drop_length]
  have htake : (msg ++ [b]).take (64 * (nblk + 1)) = msg.take (64 * nblk) ++ (msg.drop (64 * nblk) ++ [b]) := by
    rw [← hlen1, List.take_length, ← List.append_assoc, List.take_append_drop]
  have h1 : BitVec.ofNat 64 (1 + nblk) + 1#64 = BitVec.ofNat 64 (1 + (nblk + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [hdiv, hmod, hdrop, htake, List.nil_append, h1,
      chunks64_append_of_dvd _ _ (by rw [List.length_take_of_le (by omega)]; omega),
      chunks64_exact_one (msg.drop (64 * nblk) ++ [b]) (by dsimp only [nblk]; simp; omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hmacSha256Bytes_stream32_lt32 (F : ShaCompress) (prk prev info pad31 : List (BitVec 8))
    (hp : prev.length = 32) (hi : info.length < 32) :
    prev ++ info ++ pad31.drop info.length ++ [BitVec.ofNat 8 (32 + info.length)] ++
      shaStateBytes (F sha256IV (hmacIpadBlock F prk)) ++ leBytes64 1#64 ++
      shaStateBytes (F sha256IV (hmacOpadBlock F prk)) ++ leBytes64 1#64 =
    hmacSha256Bytes F prk (prev ++ info) (pad31.drop info.length) := by
  unfold hmacSha256Bytes; dsimp only
  have hlt : (prev ++ info).length < 64 := by simp [hp]; omega
  rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.mul_zero, List.drop_zero, List.take_zero,
      chunks64_of_length_lt (by simp), List.foldl_nil]
  simp [hp, List.append_assoc]

theorem hmacSha256Bytes_stream32_ge32 (F : ShaCompress) (prk prev info padRest : List (BitVec 8))
    (hp : prev.length = 32) (hi : 32 ≤ info.length) :
    let rest := info.drop 32
    let q := rest.length / 64
    let r := rest.length % 64
    let blk0 := prev ++ info.take 32
    let st1 := F (F sha256IV (hmacIpadBlock F prk)) blk0
    rest.drop (64 * q) ++ padRest ++ [BitVec.ofNat 8 r] ++
      shaStateBytes ((chunks64 (rest.take (64 * q))).foldl F st1) ++
      leBytes64 (2#64 + BitVec.ofNat 64 q) ++
      shaStateBytes (F sha256IV (hmacOpadBlock F prk)) ++ leBytes64 1#64 =
    hmacSha256Bytes F prk (prev ++ info) padRest := by
  dsimp only; unfold hmacSha256Bytes; dsimp only
  set rest := info.drop 32
  set q := rest.length / 64
  have hrest_len : rest.length = info.length - 32 := List.length_drop
  have hdiv : (prev ++ info).length / 64 = 1 + q := by
    rw [List.length_append, hp]; have := Nat.div_add_mod rest.length 64
    have := Nat.mod_lt rest.length (by decide : 0 < 64); omega
  have hmod : (prev ++ info).length % 64 = rest.length % 64 := by
    rw [List.length_append, hp]; have := Nat.div_add_mod rest.length 64
    have := Nat.mod_lt rest.length (by decide : 0 < 64); omega
  have hsplit_pi : prev ++ info = (prev ++ info.take 32) ++ rest := by
    rw [List.append_assoc, List.take_append_drop]
  have hb0 : (prev ++ info.take 32).length = 64 := by
    rw [List.length_append, hp, List.length_take_of_le hi]
  have hdrop : (prev ++ info).drop (64 * (1 + q)) = rest.drop (64 * q) := by
    rw [hsplit_pi, show 64 * (1 + q) = (prev ++ info.take 32).length + 64 * q by rw [hb0]; omega,
        List.drop_append]
    simp
  have htake : (prev ++ info).take (64 * (1 + q)) = (prev ++ info.take 32) ++ rest.take (64 * q) := by
    rw [hsplit_pi, show 64 * (1 + q) = (prev ++ info.take 32).length + 64 * q by rw [hb0]; omega,
        List.take_append]
    simp [List.take_of_length_le]
  have h2q : (2#64 + BitVec.ofNat 64 q) = BitVec.ofNat 64 (1 + (1 + q)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  rw [hdiv, hmod, hdrop, htake, h2q,
      chunks64_append_of_dvd _ _ (by rw [hb0]),
      chunks64_exact_one _ hb0, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-! ## 2. `GenericHkdf<Hmac<Sha256>>::extract` Specification & Proof -/

/-- Register side-condition for niche-encoded `Option<&[u8]>` passed in `(x1, x2)`. -/
@[expose] def HkdfSaltRegs (r1 r2 saltPtr : BitVec 64) : Option (List (BitVec 8)) → Prop
  | none => r1 = 0#64
  | some salt =>
    r1 = saltPtr ∧ saltPtr ≠ 0#64 ∧ r2 = BitVec.ofNat 64 salt.length ∧
      saltPtr.toNat + salt.length ≤ 2 ^ 64 ∧ salt.length < 2 ^ 60

/-- Spatial ownership for `Option<&[u8]>` passed in `(x1, x2)`. -/
@[expose] def HkdfSaltMem (saltPtr : BitVec 64) (dqSalt : Dfrac) : Option (List (BitVec 8)) → SepProp
  | none => emp
  | some salt => ptsTo saltPtr dqSalt salt

/-- `AbiSpec` for `GenericHkdf<Hmac<Sha256>>::extract(outPtr, saltOptPtr, saltOptLen, ikmPtr, ikmLen)`. -/
@[expose] def hkdfExtractSpec (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) : AbiSpec where
  stackNeed := 5072
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ HkdfSaltRegs rb.x1 rb.x2 saltPtr salt? ∧
      rb.x3 = ikmPtr ∧ rb.x4 = BitVec.ofNat 64 ikm.length ∧
      outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
    ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv
  post := fun _ _ =>
    let prk := hkdfExtractRawBytes F salt? ikm
    ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
    HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv

theorem hkdfExtractSpec_frameX16 (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) :
    (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem hkdfExtractSpec_frameX30 (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) :
    (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem reaches_spec_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B) post) :
    Reaches onExit pc (A ∗ (⌜φ⌝ ∗ B)) post :=
  Reaches.conseq (Entails.of_eq (by sep_perm)) (fun _ => Entails.rfl) (Reaches.pure_left h)

theorem reaches_pure_left2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B) post) :
    Reaches onExit pc ((⌜φ⌝ ∗ A) ∗ B) post := by
  rw [sepConj_assoc]; exact Reaches.pure_left h

theorem bind_reaches_frame' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (midPc : BitVec 64) {P A : SepProp} (R B : SepProp) {post : BitVec 64 → SepProp}
    (hsplit : P = (R ∗ A))
    (h1 : Reaches onExit pc A (fun pc' => ⌜pc' = midPc⌝ ∗ B))
    (h2 : Reaches onExit midPc (B ∗ R) post) : Reaches onExit pc P post := by
  rw [hsplit, sepConj_comm]; exact (Carbon.ReachesAt.frame R h1).to_reaches h2

theorem merge_hmac_parts7 (base a1 a2 a3 a4 a5 a6 : BitVec 64)
    (b1 b2 : List (BitVec 8)) (posB : BitVec 8) (stIn : ShaState) (nblkW : BitVec 64)
    (stOut : ShaState) (target : List (BitVec 8))
    (ha1 : a1 = base + BitVec.ofNat 64 b1.length)
    (hb12 : b1.length + b2.length = 63)
    (ha2 : a2 = base + 63#64) (ha3 : a3 = base + 64#64)
    (ha4 : a4 = base + 96#64) (ha5 : a5 = base + 104#64) (ha6 : a6 = base + 136#64)
    (_hnw : base.toNat + 144 ≤ 2 ^ 64)
    (ht : b1 ++ b2 ++ [posB] ++ shaStateBytes stIn ++ leBytes64 nblkW ++
      shaStateBytes stOut ++ leBytes64 1#64 = target) :
    (ptsTo base .full b1 ∗ ptsTo a1 .full b2 ∗ ptsToU8 a2 .full posB ∗
      ptsTo a3 .full (shaStateBytes stIn) ∗ ptsToU64 a4 .full nblkW ∗
      ptsTo a5 .full (shaStateBytes stOut) ∗ ptsToU64 a6 .full 1#64) =
    ptsTo base .full target := by
  unfold ptsToU8 ptsToU64
  rw [ha1, ha2, ha3, ha4, ha5, ha6,
      ← sepConj_assoc, ptsTo_merge_at base .full b1 b2 b1.length rfl (by omega),
      ← sepConj_assoc, ptsTo_merge_at base .full _ [posB] 63 (by simp [hb12]) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 64 (by simp; omega) (by simp),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 96 (by simp; omega)
        (by simp [Carbon.Pure.leBytes64_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 104
        (by simp [Carbon.Pure.leBytes64_length]; omega) (by simp),
      ptsTo_merge_at base .full _ _ 136
        (by simp [Carbon.Pure.leBytes64_length]; omega)
        (by simp [Carbon.Pure.leBytes64_length]), ht]

theorem merge_bytes144_at (base a1 a2 a3 a4 : BitVec 64) (bs : List (BitVec 8))
    (ha1 : a1 = base + 32#64) (ha2 : a2 = base + 64#64)
    (ha3 : a3 = base + 96#64) (ha4 : a4 = base + 128#64)
    (hlen : bs.length = 144) (_hnw : base.toNat + 144 ≤ 2 ^ 64) :
    (ptsTo base .full (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
      ptsTo a1 .full (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
      ptsTo a2 .full (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsTo a3 .full (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112)) ∗
      ptsTo a4 .full (leBytes128 (word128OfBytesLE bs 128))) =
    ptsTo base .full bs := by
  rw [ha1, ha2, ha3, ha4, ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 32 (by simp [Carbon.Pure.leBytes128_length])
        (by simp [Carbon.Pure.leBytes128_length]),
      ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 64 (by simp [Carbon.Pure.leBytes128_length])
        (by simp [Carbon.Pure.leBytes128_length]),
      ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 96 (by simp [Carbon.Pure.leBytes128_length])
        (by simp [Carbon.Pure.leBytes128_length]),
      ptsTo_merge_at base .full _ _ 128 (by simp [Carbon.Pure.leBytes128_length])
        (by simp [Carbon.Pure.leBytes128_length])]
  congr 1; simp only [List.append_assoc]
  exact (bytes144_chunks9 bs hlen).symm

/-! ### VDec Helpers & Proof of `extract` -/

private theorem ptsTo_focus_slice (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off len : Nat) (h : off + len ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hsp : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hl1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hl2 : ((bs.drop off).take len).length = len := by simp; omega
  have hl12 : (bs.take off ++ (bs.drop off).take len).length = off + len := by rw [List.length_append, hl1, hl2]
  conv => lhs; rw [hsp]
  rw [ptsTo_append (by rw [hl12, List.length_drop]; omega), hl12,
      ptsTo_append (by rw [hl1, hl2]; omega), hl1]; sep_perm

private theorem wpOps_sub {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P A B R : SepProp} {k : List Val → SepProp → Prop}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B)
    (hnext : wpOps callees ab ops env (B ∗ R) k) : wpOps callees ab ops env P k :=
  wpOps.conseq (Entails.trans hpull (sepConj_mono_left R hsub)) hnext

private theorem wpOps_bupd_sub {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P A B R : SepProp} {k : List Val → SepProp → Prop}
    (hpull : P ⊢ A ∗ R) (hsub : A ⊢ |==> B)
    (hnext : wpOps callees ab ops env (B ∗ R) k) : wpOps callees ab ops env P k :=
  wpOps.conseq (Entails.trans hpull (Entails.trans (sepConj_mono_left R hsub) (bupd_frame_r _ _)))
    (wpOps.bupd hnext)

private theorem wpOps_loadQ_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {k : List Val → SepProp → Prop}
    (hoff : off + 16 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest (.v128 (word128OfBytesLE ((bs.drop off).take 16) 0) :: env)
      (ptsTo base dq bs ∗ R) k) : wpOps callees ab (.loadQ addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 16 hoff hbs
  refine wpOps.conseq hent (wpOps_step ⟨dq, (bs.drop off).take 16,
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (bs.drop (off + 16))) ∗ R,
    by simp; omega, by rw [haddr, hf]; sep_perm, wpOps.conseq (by rw [haddr, hf]; sep_perm) hnext⟩)

private theorem wpOps_loadPairQ_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {k : List Val → SepProp → Prop}
    (hoff : off + 32 ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest
      (.v128 (word128OfBytesLE ((bs.drop (off + 16)).take 16) 0) ::
        .v128 (word128OfBytesLE ((bs.drop off).take 16) 0) :: env)
      (ptsTo base dq bs ∗ R) k) : wpOps callees ab (.loadPairQ addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 32 hoff hbs
  have hsp32 : (bs.drop off).take 32 = (bs.drop off).take 16 ++ (bs.drop (off + 16)).take 16 := by
    have h1 : ((bs.drop off).take 32).take 16 = (bs.drop off).take 16 := by rw [List.take_take]; simp
    have h2 : ((bs.drop off).take 32).drop 16 = (bs.drop (off + 16)).take 16 := by rw [List.drop_take, List.drop_drop, Nat.add_comm]
    rw [← h1, ← h2, List.take_append_drop]
  have hp32 : ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 32) =
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take 16) ∗
        ptsTo ((base + BitVec.ofNat 64 off) + 16#64) dq ((bs.drop (off + 16)).take 16)) := by
    rw [hsp32, ptsTo_append (by simp; omega), show ((bs.drop off).take 16).length = 16 by simp; omega]
  refine wpOps.conseq hent (wpOps_step ⟨dq, (bs.drop off).take 16, (bs.drop (off + 16)).take 16,
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 32)) dq (bs.drop (off + 32))) ∗ R,
    by simp; omega, by simp; omega, by rw [haddr, hf, hp32]; sep_perm,
    wpOps.conseq (by rw [haddr, hf, hp32]; sep_perm) hnext⟩)

private theorem wpOps_load8_slice {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {k : List Val → SepProp → Prop}
    (hoff : off < bs.length) (hbs : bs.length ≤ 2 ^ 64)
    (hent : P ⊢ ptsTo base dq bs ∗ R) (haddr : (envGet env addrIdx).as64 = base + BitVec.ofNat 64 off)
    (hnext : wpOps callees ab rest (.i32 (bs[off].zeroExtend 32) :: env) (ptsTo base dq bs ∗ R) k) :
    wpOps callees ab (.load .B8 false false addrIdx :: rest) env P k := by
  have hf := ptsTo_focus_slice base dq bs off 1 (by omega) hbs
  rw [show (bs.drop off).take 1 = [bs[off]] by rw [List.drop_eq_getElem_cons hoff]; rfl] at hf
  refine wpOps.conseq hent (wpOps_step ⟨dq, [bs[off]],
    (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + 1)) dq (bs.drop (off + 1))) ∗ R,
    rfl, by rw [haddr, hf]; sep_perm, wpOps.conseq (by rw [haddr, hf]; sep_perm) hnext⟩)

private theorem leBytes128_chunk {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE ((bs.drop off).take 16) 0) = (bs.drop off).take 16 := by
  have hl : ((bs.drop off).take 16).length = 16 := by simp; omega
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [hl]

private theorem ptsTo_merge_32_leBytes (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE ((bs.drop 0).take 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0))) =
    ptsTo dst .full bs := by
  rw [leBytes128_chunk (by omega), leBytes128_chunk (by omega),
      ptsTo_merge_at dst .full _ _ 16 (by simp; omega) (by simp; omega)]
  congr 1; simp only [List.drop_zero]
  have h2 : bs.drop 16 = (bs.drop 16).take 16 := (List.take_of_length_le (by simp; omega)).symm
  rw [← h2, List.take_append_drop]

private theorem ptsTo_merge_144_leBytes (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE ((bs.drop 0).take 16) 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
      ptsTo (dst + 32#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
      ptsTo (dst + 48#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
      ptsTo (dst + 64#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
      ptsTo (dst + 80#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
      ptsTo (dst + 96#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
      ptsTo (dst + 112#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 112).take 16) 0)) ∗
      ptsTo (dst + 128#64) .full (leBytes128 (word128OfBytesLE ((bs.drop 128).take 16) 0))) =
    ptsTo dst .full bs := by
  have hm := fun (k : Nat) (hk : k + 16 ≤ 144) =>
    ptsTo_merge_at dst .full (bs.take k) ((bs.drop k).take 16) k
      (List.length_take_of_le (by omega)) (by simp; omega)
  have hcat : ∀ k, k + 16 ≤ 144 → bs.take k ++ (bs.drop k).take 16 = bs.take (k + 16) := fun k hk => by
    have h1 : (bs.take (k + 16)).take k = bs.take k := by rw [List.take_take]; simp
    have h2 : (bs.take (k + 16)).drop k = (bs.drop k).take 16 := by rw [List.drop_take]; simp
    rw [← h1, ← h2, List.take_append_drop]
  rw [leBytes128_chunk (by omega : 0 + 16 ≤ bs.length)]
  simp only [leBytes128_chunk (by omega : 16 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 32 + 16 ≤ bs.length), leBytes128_chunk (by omega : 48 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 64 + 16 ≤ bs.length), leBytes128_chunk (by omega : 80 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 96 + 16 ≤ bs.length), leBytes128_chunk (by omega : 112 + 16 ≤ bs.length),
    leBytes128_chunk (by omega : 128 + 16 ≤ bs.length), List.drop_zero]
  rw [← sepConj_assoc, hm 16 (by decide), hcat 16 (by decide),
      ← sepConj_assoc, hm 32 (by decide), hcat 32 (by decide),
      ← sepConj_assoc, hm 48 (by decide), hcat 48 (by decide),
      ← sepConj_assoc, hm 64 (by decide), hcat 64 (by decide),
      ← sepConj_assoc, hm 80 (by decide), hcat 80 (by decide),
      ← sepConj_assoc, hm 96 (by decide), hcat 96 (by decide),
      ← sepConj_assoc, hm 112 (by decide), hcat 112 (by decide),
      hm 128 (by decide), hcat 128 (by decide), List.take_of_length_le (by omega)]

private theorem ptsToUninit_split5 (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 32 ∗ ptsToUninit (p + 64#64) 32 ∗
        ptsToUninit (p + 96#64) 32 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 32 + (32 + (32 + (32 + 16))) from rfl, ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_take_at (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega), List.length_take_of_le hn]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq base _ (List.length_take_of_le hn)) Entails.rfl) (bupd_frame_r _ _)

private theorem alloca336_facts {ab : AllocaId → BitVec 64} (hab : AllocaBaseOk [336] ab) :
    (ab 0).toNat % 4 = 0 ∧ (ab 0).toNat + 336 ≤ 2 ^ 64 ∧
      ∀ k, k ≤ 336 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨_, hal8, hva⟩ := hab 0 336 rfl
  have h264 : (ab 0).toNat + 336 < 2 ^ 64 := Nat.lt_of_le_of_lt hva (by unfold Arm64.USER_VA_LIMIT; decide)
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hadd : (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

private def hkdfExtractCallees (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) : CalleeEnv :=
  calleeEnvOfList pl protoHkdfExtractMachCFG.symSigs [
    fun s => ∃ stPtr blkPtr dqBlk st n bs,
      s = abiCallSpec 3 0 (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs),
    fun s => ∃ dq srcBs, s = abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun s => ∃ outPtr keyPtr dqKey key,
      s = abiCallSpec 3 1 (hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key),
    fun s => ∃ outPtr selfPtr key streamed,
      s = abiCallSpec 2 1 (hmacFinalizeFixedSpec F shaInv outPtr selfPtr key streamed)
  ]

private theorem hkdfExtractCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    VDec.Lift.CalleeAbiEnv onExit hkdfExtractAtom pl ctx 4640 protoHkdfExtractMachCFG.symSigs
      (hkdfExtractCallees pl F shaInv) := by
  refine calleeAbiEnv_4 ?_ ?_ ?_ ?_
  · refine calleeEntryOk_abi (symName := sha256CompressSym) rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨stPtr, blkPtr, dqBlk, st, n, bs, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [sha256CompressBlocksCallSpec]; omega,
      hsha256 stPtr blkPtr dqBlk st n bs⟩
  · refine calleeEntryOk_abi (symName := "memcpy") rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨dq, srcBs, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [memcpyUninitSpec]; omega, hmemcpy dq srcBs⟩
  · refine calleeEntryOk_abi_atom (calleeId := hmacNewFromSliceAtom.id) rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨outPtr, keyPtr, dqKey, key, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacNewFromSliceSpec]; omega,
      hmac_new_from_slice_atom_ok F shaInv outPtr keyPtr dqKey key hcrypto hven hsha256 hmemcpy hmemset⟩
  · refine calleeEntryOk_abi_atom (calleeId := hmacFinalizeFixedAtom.id) rfl (fun r _ _ _ => hven _ _) ?_
    rintro _ ⟨outPtr, selfPtr, key, streamed, rfl⟩
    exact ⟨_, rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [hmacFinalizeFixedSpec]; omega,
      hmac_finalize_fixed_atom_ok F shaInv outPtr selfPtr key streamed hcrypto hven hsha256 hmemset⟩

private theorem wpOps_open_hmacOwn {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P R : SepProp} {F : ShaCompress} {p : BitVec 64}
    {key streamed : List (BitVec 8)} {k : List Val → SepProp → Prop}
    (hpull : P ⊢ HmacSha256Own F p key streamed ∗ R)
    (hnext : ∀ bufPad : List (BitVec 8),
      p.toNat % 4 = 0 → p.toNat + 144 ≤ 2 ^ 64 → bufPad.length = 63 - streamed.length % 64 →
      wpOps callees ab ops env (ptsTo p .full (hmacSha256Bytes F key streamed bufPad) ∗ R) k) :
    wpOps callees ab ops env P k := by
  refine wpOps.conseq hpull ?_
  dsimp only [HmacSha256Own, HmacSha256At]
  refine wpOps.conseq (by simp only [sepExists_sepConj_left]; exact Entails.rfl)
    (wpOps.exists_left fun bufPad =>
      wpOps.conseq (Q := ⌜p.toNat % 4 = 0 ∧ p.toNat + 144 ≤ 2 ^ 64 ∧ bufPad.length = 63 - streamed.length % 64⌝ ∗
        (ptsTo p .full (hmacSha256Bytes F key streamed bufPad) ∗ R))
        (Entails.of_eq (sepConj_assoc _ _ _))
        (wpOps.pure_left fun ⟨h1, h2, h3⟩ => hnext bufPad h1 h2 h3))

private theorem wpOps_call_memcpy {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {dst src lenBv : BitVec 64} {n : Nat} {k : List Val → SepProp → Prop}
    (hdst : envGet env a0 = .i64 dst) (hsrc : envGet env a1 = .i64 src)
    (hlenBv : envGet env a2 = .i64 lenBv) (hlen : lenBv.toNat = n)
    (hcond : srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64)
    (hpull : P ⊢ (ptsToUninit dst n ∗ ptsTo src dq srcBs) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfExtractCallees pl F shaInv) ab rest (.i64 r :: env)
      (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) k) :
    wpOps (hkdfExtractCallees pl F shaInv) ab (.call 1 [a0, a1, a2] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 3 1 (memcpyUninitSpec dq srcBs)) (R := R)
    (by dsimp [hkdfExtractCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; rw [hlen]; exact sepPure_frame_intro hcond (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hdst, hsrc, hlenBv]
    ir_abi_simp; dsimp only [memcpyUninitSpec]; sep_cancel

private theorem wpOps_call_sha256 {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {stPtr blkPtr : BitVec 64} {dqBlk : Dfrac} {st : ShaState} {n : Nat} {bs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (hst : envGet env a0 = .i64 stPtr) (hblk : envGet env a1 = .i64 blkPtr)
    (hn : envGet env a2 = .i64 (BitVec.ofNat 64 n))
    (hcond : 1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧ stPtr.toNat % 4 = 0 ∧
      stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : P ⊢ (shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs) ∗ R)
    (hnext : wpOps (hkdfExtractCallees pl F shaInv) ab rest env
      (shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs ∗ R) k) :
    wpOps (hkdfExtractCallees pl F shaInv) ab (.call 0 [a0, a1, a2] 0 :: rest) env P k := by
  refine wpOps_call0 (spec := abiCallSpec 3 0 (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (R := R) (by dsimp [hkdfExtractCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, _, _, rfl⟩) ?_ ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressBlocksCallSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ hnext; dsimp only [VDec.IR.envGetList, List.map]; rw [hst, hblk, hn]
    ir_abi_simp; dsimp only [sha256CompressBlocksCallSpec]; sep_perm

private theorem wpOps_call_hmacNew {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 a2 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {outPtr keyPtr : BitVec 64} {dqKey : Dfrac} {key : List (BitVec 8)} {k : List Val → SepProp → Prop}
    (hout : envGet env a0 = .i64 outPtr) (hkey : envGet env a1 = .i64 keyPtr)
    (hlen : envGet env a2 = .i64 (BitVec.ofNat 64 key.length))
    (hcond : outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60)
    (hpull : P ⊢ (ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfExtractCallees pl F shaInv) ab rest (.i64 r :: env)
      (ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv ∗ R) k) :
    wpOps (hkdfExtractCallees pl F shaInv) ab (.call 2 [a0, a1, a2] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 3 1 (hmacNewFromSliceSpec F shaInv outPtr keyPtr dqKey key))
    (R := R) (by dsimp [hkdfExtractCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hkey, hlen]
    ir_abi_simp; dsimp only [hmacNewFromSliceSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, rfl, hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hkey, hlen]
    ir_abi_simp; dsimp only [hmacNewFromSliceSpec]; sep_perm

private theorem wpOps_call_hmacFin {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {ab : AllocaId → BitVec 64} {a0 a1 : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {outPtr selfPtr : BitVec 64} {key streamed : List (BitVec 8)} {k : List Val → SepProp → Prop}
    (hout : envGet env a0 = .i64 outPtr) (hself : envGet env a1 = .i64 selfPtr)
    (hcond : outPtr.toNat + 32 ≤ 2 ^ 64 ∧ streamed.length < 2 ^ 59)
    (hpull : P ⊢ (ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv) ∗ R)
    (hnext : ∀ r : BitVec 64, wpOps (hkdfExtractCallees pl F shaInv) ab rest (.i64 r :: env)
      (ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv ∗ R) k) :
    wpOps (hkdfExtractCallees pl F shaInv) ab (.call 3 [a0, a1] 1 :: rest) env P k := by
  refine wpOps_call1 (spec := abiCallSpec 2 1 (hmacFinalizeFixedSpec F shaInv outPtr selfPtr key streamed))
    (R := R) (by dsimp [hkdfExtractCallees, calleeEnvOfList, VDec.Lift.calleePredAt]; exact ⟨_, _, _, _, rfl⟩) ?_ fun r => ?_
  · refine Entails.trans hpull ?_; dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hself]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpec]
    exact sepPure_frame_intro ⟨rfl, rfl, hcond.1, hcond.2⟩ (by sep_perm)
  · refine wpOps.conseq ?_ (hnext r); dsimp only [VDec.IR.envGetList, List.map]; rw [hout, hself]
    ir_abi_simp; dsimp only [hmacFinalizeFixedSpec]; sep_perm

local macro "ext_blk" : tactic =>
  `(tactic| (
    refine IRReaches.step rfl ?_
    dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append,
      protoHkdfExtract_ir_0, protoHkdfExtract_ir_1, protoHkdfExtract_ir_2, protoHkdfExtract_ir_3,
      protoHkdfExtract_ir_5, protoHkdfExtract_ir_6, protoHkdfExtract_ir_7, protoHkdfExtract_ir_8,
      protoHkdfExtract_ir_9]
    ir_pure))

local macro "ext_loadQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "ext_loadPQ" bs:term "," off:term : tactic =>
  `(tactic| (
    refine wpOps_loadPairQ_slice (bs := $bs) (off := $off) (by omega) (by omega)
      (by ir_pull_frame) (by simp [envGet, BitVec.add_assoc]; try rfl) ?_
    ir_pure))

local macro "ext_storeQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storeQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl
      (by ir_pull_frame) ?_
    ir_pure))

local macro "ext_storePQ" addr:term : tactic =>
  `(tactic| (
    refine wpOps_storePairQ_uninit_at (addr := $addr) (by simp [envGet, BitVec.add_assoc]; try rfl) rfl rfl
      (by ir_pull_frame) ?_
    ir_pure))

private abbrev ExtractIRPost (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (args : List Val) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rv =>
    abiCallPost (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm) args 1 rv ∗
      allocasUninit ab protoHkdfExtractIR.allocas 0

private theorem extract_from_ir8 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm bufPad0 : List (BitVec 8))
    {args : List Val} (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [336] ab) (houtAl : outPtr.toNat % 4 = 0) (hout176 : outPtr.toNat + 176 ≤ 2 ^ 64)
    (hikmMax : ikm.length < 2 ^ 59) (hpad0 : bufPad0.length = 63) :
    let saltEff := salt?.getD (List.replicate 32 0#8)
    let bs1 := hmacSha256Bytes F saltEff ikm (bufPad0.drop (ikm.length % 64))
    IRReaches protoHkdfExtractIR (hkdfExtractCallees pl F shaInv) ab
      (ExtractIRPost F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm args ab)
      8 [.i64 outPtr]
      (ptsTo (ab 0) .full bs1 ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
        ptsToUninit (ab 0 + 176#64) 152 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
        ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv)
      (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha336, ha_k⟩ := alloca336_facts hab
  set saltEff := salt?.getD (List.replicate 32 0#8)
  set pad1 := bufPad0.drop (ikm.length % 64); set bs1 := hmacSha256Bytes F saltEff ikm pad1
  have hpad1 : pad1.length = 63 - ikm.length % 64 := by simp [pad1, hpad0]
  have hbs1 : bs1.length = 144 := hmacSha256Bytes_length F saltEff ikm pad1 hpad1
  have h144_n := (ha_k 144 (by decide)).1; have h176_n := (ha_k 176 (by decide)).1
  have h176_a := (ha_k 176 (by decide)).2 (by decide)
  have hsp152 : ptsToUninit (ab 0 + 176#64) 152 =
      (ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 8) := by
    rw [show (152 : Nat) = 144 + 8 from rfl, ptsToUninit_add (by decide), Carbon.atomAddr_add_off_add]
  have hsp152_5 : ptsToUninit (ab 0 + 176#64) 152 =
      ((ptsToUninit (ab 0 + 176#64) 32 ∗ ptsToUninit (ab 0 + 208#64) 32 ∗
        ptsToUninit (ab 0 + 240#64) 32 ∗ ptsToUninit (ab 0 + 272#64) 32 ∗
        ptsToUninit (ab 0 + 304#64) 16) ∗ ptsToUninit (ab 0 + 320#64) 8) := by
    rw [hsp152, ptsToUninit_split5 (ab 0 + 176#64)]; simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  ext_blk
  refine wpOps_sub (A := ptsToUninit (ab 0 + 176#64) 152) (by ir_pull_frame) (Entails.of_eq hsp152_5) ?_
  ext_loadPQ bs1, 96; ext_loadQ bs1, 128; ext_storePQ (ab 0 + 272#64)
  ext_loadPQ bs1, 32; ext_storeQ (ab 0 + 304#64); ext_storePQ (ab 0 + 208#64)
  ext_loadPQ bs1, 64; ext_storePQ (ab 0 + 240#64); ext_loadPQ bs1, 0; ext_storePQ (ab 0 + 176#64)
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  have hm176 := ptsTo_merge_144_leBytes (ab 0 + 176#64) bs1 hbs1
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hm176
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8)) (by ir_pull_frame)
    (ptsTo_demote_eq (ab 0 + 144#64) _ rfl) ?_
  refine wpOps_bupd_sub (A := ptsTo (ab 0 + 176#64) .full bs1) (by rw [← hm176]; ir_pull_frame)
    (hmacOwn_intro F (ab 0 + 176#64) saltEff ikm pad1 h176_a (by omega) hpad1) ?_
  refine wpOps_call_hmacFin (outPtr := ab 0 + 144#64) (selfPtr := ab 0 + 176#64)
    (by simp [envGet]) (by simp [envGet]) ⟨by omega, hikmMax⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  set prk := hkdfExtractRawBytes F salt? ikm
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F salt? ikm
  rw [show hmacWith F saltEff ikm = prk from rfl]
  refine wpOps_sub (A := ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 8) (by ir_pull_frame)
    (Entails.of_eq hsp152.symm) ?_
  refine wpOps_call_hmacNew (outPtr := ab 0 + 176#64) (keyPtr := ab 0 + 144#64) (key := prk)
    (by simp [envGet]) (by simp [envGet]) (by simp [envGet, hprk32])
    ⟨h176_a, by omega, by omega, by omega⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
  refine wpOps_load64_at (addr := ab 0 + 176#64) (v := 0#64) (by simp [envGet, BitVec.add_assoc])
    (by ir_pull_frame) ?_; ir_pure
  ir_branch_bv hbr
  · exfalso; simp at hbr
  · ext_blk
    refine wpOps_open_hmacOwn (by ir_pull_frame) fun bufPadPrk _ _ hpadPrk => ?_
    have hspOut176 : ptsToUninit outPtr 176 =
        (ptsToUninit outPtr 32 ∗ (ptsToUninit (outPtr + 32#64) 32 ∗ ptsToUninit (outPtr + 64#64) 32 ∗
          ptsToUninit (outPtr + 96#64) 32 ∗ ptsToUninit (outPtr + 128#64) 32 ∗
          ptsToUninit (outPtr + 160#64) 16)) := by
      rw [show (176 : Nat) = 32 + 144 from rfl, ptsToUninit_add (by decide), ptsToUninit_split5 (outPtr + 32#64)]
      simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
    refine wpOps_sub (A := ptsToUninit outPtr 176) (by ir_pull_frame) (Entails.of_eq hspOut176) ?_
    set bsPrk := hmacSha256Bytes F prk [] bufPadPrk
    have hbsPrk : bsPrk.length = 144 := hmacSha256Bytes_length F prk [] bufPadPrk hpadPrk
    ext_loadQ bsPrk, 96; ext_loadQ bsPrk, 112; ext_loadQ bsPrk, 128; ext_storePQ (outPtr + 128#64)
    ext_loadQ bsPrk, 32; ext_loadQ bsPrk, 48; ext_storeQ (outPtr + 160#64); ext_loadQ bsPrk, 80; ext_storePQ (outPtr + 64#64)
    ext_loadQ bsPrk, 64; ext_loadQ bsPrk, 16; ext_storePQ (outPtr + 96#64); ext_loadQ bsPrk, 0; ext_storePQ (outPtr + 32#64)
    ext_loadPQ prk, 0
    refine wpOps_storePairQ_uninit_at (addr := outPtr) (by simp [envGet]) rfl rfl (by ir_pull_frame) ?_
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
    have hmOut := ptsTo_merge_144_leBytes (outPtr + 32#64) bsPrk hbsPrk
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd] at hmOut
    have hmPrk := ptsTo_merge_32_leBytes outPtr prk hprk32
    have hout32_n : (outPtr + 32#64).toNat = outPtr.toNat + 32 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
    refine wpOps_sub (A := ptsTo outPtr .full prk) (by rw [← hmPrk]; ir_pull_frame) Entails.rfl ?_
    refine wpOps_bupd_sub (A := ptsTo (outPtr + 32#64) .full bsPrk) (by rw [← hmOut]; ir_pull_frame)
      (hmacOwn_intro F (outPtr + 32#64) prk [] bufPadPrk (by omega) (by omega) hpadPrk) ?_
    refine wpOps_bupd_sub (A := ptsTo (ab 0) .full bs1) (by ir_pull_frame) (ptsTo_demote_eq _ bs1 hbs1) ?_
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 144#64) .full prk) (by ir_pull_frame) (ptsTo_demote_eq _ prk hprk32) ?_
    refine wpOps_bupd_sub (A := ptsToU64 (ab 0 + 176#64) .full 0#64) (by ir_pull_frame)
      (by unfold ptsToU64; exact ptsTo_demote_eq _ _ (n := 8) (by simp [Carbon.Pure.leBytes64_length])) ?_
    refine wpOps_bupd_sub (A := ptsTo (ab 0 + 184#64) .full bsPrk) (by ir_pull_frame) (ptsTo_demote_eq _ bsPrk hbsPrk) ?_
    ir_pure; ir_ret
    simp only [ExtractIRPost, abiCallPost, hkdfExtractSpec, protoHkdfExtractIR, allocasUninit, Carbon.sepConj_emp]
    rw [show (336 : Nat) = 144 + (32 + (8 + (144 + 8))) from rfl, ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]; sep_perm

private theorem extract_from_ir1 {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    {args : List Val} (ab : AllocaId → BitVec 64) {tailPost : List Val → SepProp}
    (hab : AllocaBaseOk [336] ab) (houtAl : outPtr.toNat % 4 = 0) (hout176 : outPtr.toNat + 176 ≤ 2 ^ 64)
    (hikmNw : ikmPtr.toNat + ikm.length ≤ 2 ^ 64) (hikmMax : ikm.length < 2 ^ 59) :
    let saltEff := salt?.getD (List.replicate 32 0#8)
    IRReaches protoHkdfExtractIR (hkdfExtractCallees pl F shaInv) ab
      (ExtractIRPost F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm args ab)
      1 [.i64 (BitVec.ofNat 64 ikm.length), .i64 ikmPtr, .i64 outPtr]
      (ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
        ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ HmacSha256Own F (ab 0 + 184#64) saltEff [] ∗
        ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit outPtr 176 ∗
        HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv) (tailPost := tailPost) := by
  dsimp only; obtain ⟨_, ha336, ha_k⟩ := alloca336_facts hab
  set saltEff := salt?.getD (List.replicate 32 0#8)
  have h64_n := (ha_k 64 (by decide)).1; have h64_a := (ha_k 64 (by decide)).2 (by decide)
  ext_blk
  refine wpOps_open_hmacOwn (by ir_pull_frame) fun bufPad0 _ _ hpad0' => ?_
  refine wpOps_sub (A := ptsToUninit (ab 0) 144) (by ir_pull_frame) (Entails.of_eq (ptsToUninit_split5 (ab 0))) ?_
  have hpad0 : bufPad0.length = 63 := by simpa using hpad0'
  set bs0 := hmacSha256Bytes F saltEff [] bufPad0
  have hbs0 : bs0.length = 144 := hmacSha256Bytes_length F saltEff [] bufPad0 hpad0'
  ext_loadQ bs0, 96; ext_loadQ bs0, 112; ext_loadQ bs0, 32; ext_storePQ (ab 0 + 96#64)
  ext_loadQ bs0, 48; ext_loadQ bs0, 128; ext_storePQ (ab 0 + 32#64); ext_loadQ bs0, 16; ext_loadQ bs0, 80; ext_storeQ (ab 0 + 128#64)
  have hbs0_63 : ((bs0.drop 48).take 16)[15]'(by simp; omega) = 0#8 := by
    simp only [bs0, hmacSha256Bytes, List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
      List.drop_nil, List.nil_append, List.getElem_take, List.getElem_drop, List.append_assoc]
    rw [List.getElem_append_right (by omega)]; simp [hpad0]
  refine wpOps_load8_slice (base := ab 0 + 48#64) (bs := (bs0.drop 48).take 16) (off := 15) (by simp; omega) (by simp)
    (by rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length), Carbon.atomAddr_add_off_add]; ir_pull_frame)
    (by simp [envGet, BitVec.add_assoc]) ?_
  rw [hbs0_63]; ir_pure; ext_loadQ bs0, 0; ext_storePQ (ab 0); ext_loadQ bs0, 64
  refine wpOps_storePairQ_uninit_at (addr := ab 0 + 64#64) (by simp [envGet]) rfl rfl (by ir_pull_frame) ?_
  simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  have hm0 := ptsTo_merge_144_leBytes (ab 0) bs0 hbs0
  rw [leBytes128_chunk (by omega : 48 + 16 ≤ bs0.length)] at hm0
  have hspBs0 : ptsTo (ab 0) .full bs0 =
      (ptsTo (ab 0) .full bufPad0 ∗ ptsToU8 (ab 0 + 63#64) .full 0#8 ∗
        ptsTo (ab 0 + 64#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F saltEff))) ∗
        ptsToU64 (ab 0 + 96#64) .full 1#64 ∗
        ptsTo (ab 0 + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F saltEff))) ∗
        ptsToU64 (ab 0 + 136#64) .full 1#64) := by
    rw [hmacBytes_split F (ab 0) .full saltEff [] bufPad0 (by omega) hpad0']
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
      chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
      ptsTo_nil, Carbon.emp_sepConj, BitVec.add_zero]
  refine wpOps_sub (A := ptsTo (ab 0) .full bs0) (by rw [← hm0]; ir_pull_frame) (Entails.of_eq hspBs0) ?_
  refine wpOps_bupd_sub (A := ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ ptsTo (ab 0 + 184#64) .full bs0) (by ir_pull_frame)
    (by
      unfold ptsToU64; rw [show ab 0 + 184#64 = (ab 0 + 176#64) + 8#64 by rw [Carbon.atomAddr_add_off_add],
        ptsTo_merge_at (ab 0 + 176#64) .full _ _ 8 (by simp [Carbon.Pure.leBytes64_length]) (by omega)]
      exact ptsTo_demote_eq (ab 0 + 176#64) _ (n := 152) (by simp [Carbon.Pure.leBytes64_length, hbs0])) ?_
  ir_pure; ir_branch_bv hge
  · have hge64 : 64 ≤ ikm.length := by
      have h := of_decide_eq_true hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ikm.length < 2 ^ 64)] at h; exact h
    ext_blk; ir_branch hpos0
    · ext_blk
      rw [bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
      set nblk := ikm.length / 64; set pos := ikm.length % 64; set rem := ikm.drop (64 * nblk)
      have hnblk1 : 1 ≤ nblk := by omega
      have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
      have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
      ir_branch hnz
      · exfalso; have h := congrArg BitVec.toNat (beq_iff_eq.mp hnz); simp [BitVec.toNat_ofNat] at h; omega
      · ext_blk
        refine wpOps_load64 (v := 1#64) (by ir_pull_frame) ?_; ir_pure
        refine wpOps_store64 (oldV := 1#64) (by ir_pull_frame) ?_; ir_pure
        have hikmSp : ptsTo ikmPtr dqIkm ikm =
            (ptsTo ikmPtr dqIkm (ikm.take (64 * nblk)) ∗ ptsTo (ikmPtr + BitVec.ofNat 64 (64 * nblk)) dqIkm rem) := by
          conv_lhs => rw [← List.take_append_drop (64 * nblk) ikm,
            ptsTo_append (by rw [List.length_take_of_le (by omega), List.length_drop]; omega), List.length_take_of_le (by omega)]
        refine wpOps_call_sha256 (stPtr := ab 0 + 64#64) (blkPtr := ikmPtr) (bs := ikm.take (64 * nblk))
          (by simp [envGet]) rfl rfl
          ⟨hnblk1, by omega, List.length_take_of_le (by omega), h64_a, by omega, by rw [List.length_take_of_le (by omega)]; omega⟩
          (by rw [hikmSp]; ir_pull_frame) ?_; ir_pure
        ext_blk
        refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
        refine wpOps_bupd_sub (by ir_pull_frame) (demote_take_at (ab 0) bufPad0 pos (by omega) (by omega)) ?_
        have hrem_nw : (ikmPtr + BitVec.ofNat 64 (64 * nblk)).toNat + rem.length ≤ 2 ^ 64 := by
          rcases Nat.eq_zero_or_pos pos with hp0 | hppos
          · rw [hremLen, hp0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
          · have hdm : 64 * nblk + pos = ikm.length := Nat.div_add_mod ikm.length 64
            have hadd : (ikmPtr + BitVec.ofNat 64 (64 * nblk)).toNat = ikmPtr.toNat + 64 * nblk := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * nblk < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            rw [hadd, hremLen]; omega
        refine wpOps_call_memcpy rfl rfl rfl (by simp [BitVec.toNat_ofNat]; omega)
          ⟨hremLen, by omega, by rw [← hremLen]; exact hrem_nw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
        have htr : ((BitVec.ofNat 64 pos).truncate 32).truncate 8 = BitVec.ofNat 8 pos := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
        have hmg := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 pos) (ab 0 + 63#64) (ab 0 + 64#64) (ab 0 + 96#64)
          (ab 0 + 104#64) (ab 0 + 136#64) rem (bufPad0.drop pos) (BitVec.ofNat 8 pos)
          ((chunks64 (ikm.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F saltEff)))
          (1#64 + BitVec.ofNat 64 nblk) (F sha256IV (hmacOpadBlock F saltEff))
          (hmacSha256Bytes F saltEff ikm (bufPad0.drop pos))
          (by rw [hremLen]) (by simp [hremLen, hpad0]; omega) rfl rfl rfl rfl rfl (by omega)
          (hmacSha256Bytes_stream0_ge64 F saltEff ikm (bufPad0.drop pos))
        refine IRReaches.conseq ?_ (extract_from_ir8 F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm
          salt? ikm bufPad0 ab hab houtAl hout176 hikmMax hpad0)
        rw [← hmg, hikmSp]; unfold ptsToU8; rw [htr]; sep_perm
    · exfalso; simp at hpos0
  · have hlt64 : ikm.length < 64 := by
      have h := of_decide_eq_false hge
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ikm.length < 2 ^ 64)] at h; exact Nat.lt_of_not_ge h
    ext_blk
    refine wpOps_bupd_sub (by ir_pull_frame) (demote_take_at (ab 0) bufPad0 ikm.length (by omega) (by omega)) ?_
    refine wpOps_call_memcpy (by simp [envGet]; rfl) rfl rfl (by simp [BitVec.toNat_ofNat]; omega)
      ⟨rfl, by omega, hikmNw⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_store8 (oldB := 0#8) (by ir_pull_frame) ?_; ir_pure
    have htr : ((BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 0#8)) +
        (BitVec.ofNat 64 ikm.length).truncate 32).truncate 8) =
        BitVec.ofNat 8 ikm.length := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hmg := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 ikm.length) (ab 0 + 63#64) (ab 0 + 64#64) (ab 0 + 96#64)
      (ab 0 + 104#64) (ab 0 + 136#64) ikm (bufPad0.drop ikm.length) (BitVec.ofNat 8 ikm.length)
      (F sha256IV (hmacIpadBlock F saltEff)) 1#64 (F sha256IV (hmacOpadBlock F saltEff))
      (hmacSha256Bytes F saltEff ikm (bufPad0.drop ikm.length))
      rfl (by simp [hpad0]; omega) rfl rfl rfl rfl rfl (by omega)
      (hmacSha256Bytes_stream0_lt64 F saltEff ikm bufPad0 hpad0 hlt64)
    refine IRReaches.conseq ?_ (extract_from_ir8 F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm
      salt? ikm bufPad0 ab hab houtAl hout176 hikmMax hpad0)
    rw [Nat.mod_eq_of_lt hlt64, ← hmg]; unfold ptsToU8; rw [htr]; sep_perm

private theorem hkdf_extract_ir_ok {pl : LinkPlacement} (F : ShaCompress) (shaInv : SepProp)
    (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) :
    IRFnOkAlloca protoHkdfExtractIR (hkdfExtractCallees pl F shaInv)
      (abiCallSpec 5 1 (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)) := by
  apply irFnOkAlloca_abi5; intro ab a0 a1 a2 a3 a4 hab
  have hab' : AllocaBaseOk [336] ab := hab
  refine IRReaches.conseq (P' :=
    ⌜a0 = outPtr ∧ HkdfSaltRegs a1 a2 saltPtr salt? ∧ a3 = ikmPtr ∧ a4 = BitVec.ofNat 64 ikm.length ∧
      outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧
      ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
    (ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv ∗
      ptsToUninit (ab 0) 336))
    (by dsimp only [hkdfExtractSpec]; rw [show protoHkdfExtractIR.allocas = [336] from rfl]; dsimp only [allocasUninit]; sep_perm) ?_
  refine IRReaches.pure_left fun ⟨hx0, hsaltR, hx3, hx4, houtAl, hout176, hikmNw, hikmMax⟩ => ?_
  subst a0 a3 a4
  obtain ⟨_, ha336, ha_k⟩ := alloca336_facts hab'
  have h144_n := (ha_k 144 (by decide)).1; have h176_n := (ha_k 176 (by decide)).1
  have h176_a := (ha_k 176 (by decide)).2 (by decide)
  have hz32 : (ptsTo (ab 0 + 144#64) .full (leBytes128 0#128) ∗
      ptsTo ((ab 0 + 144#64) + 16#64) .full (leBytes128 0#128)) =
      ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) := by
    rw [ptsTo_merge_at (ab 0 + 144#64) .full _ _ 16 (by decide) (by decide)]; congr 1
  have hsp336 : ptsToUninit (ab 0) 336 =
      (ptsToUninit (ab 0) 144 ∗ ptsToUninit (ab 0 + 144#64) 32 ∗ ptsToUninit (ab 0 + 176#64) 152 ∗ ptsToUninit (ab 0 + 328#64) 8) := by
    rw [show (336 : Nat) = 144 + (32 + (152 + 8)) from rfl, ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [Carbon.atomAddr_add_off_add, Nat.reduceAdd]
  ext_blk
  refine wpOps_sub (A := ptsToUninit (ab 0) 336) (by ir_pull_frame) (Entails.of_eq hsp336) ?_
  ext_storePQ (ab 0 + 144#64)
  refine wpOps_sub (A := ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8)) (by rw [← hz32]; ir_pull_frame) Entails.rfl ?_
  cases salt? with
  | none =>
    dsimp only [HkdfSaltRegs, HkdfSaltMem] at hsaltR ⊢; subst hsaltR
    refine wpOps_call_hmacNew (outPtr := ab 0 + 176#64) (keyPtr := ab 0 + 144#64) (key := List.replicate 32 0#8)
      (by simp [envGet]) (by simp [envGet, ConditionHolds, Carbon.subPState_z])
      (by simp [envGet, ConditionHolds, Carbon.subPState_z]) ⟨h176_a, by omega, by simp; omega, by decide⟩
      (by ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_load64_at (addr := ab 0 + 176#64) (v := 0#64) (by simp [envGet, BitVec.add_assoc])
      (by ir_pull_frame) ?_; ir_pure
    ir_branch_bv hbr
    · exfalso; simp at hbr
    · refine IRReaches.conseq ?_ (extract_from_ir1 (pl := pl)
        (args := [.i64 outPtr, .i64 0#64, .i64 a2, .i64 ikmPtr, .i64 (BitVec.ofNat 64 ikm.length)])
        F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm none ikm ab hab' houtAl hout176 hikmNw hikmMax)
      dsimp only [HkdfSaltMem, Option.getD_none]
      rw [show ab 0 + 176#64 + 8#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]; sep_perm
  | some salt =>
    dsimp only [HkdfSaltRegs, HkdfSaltMem] at hsaltR ⊢
    rcases hsaltR with ⟨ha1, hne0, rfl, hsaltNw, hsaltMax⟩; subst a1
    have hcond : ConditionHolds .EQ (Carbon.subPState saltPtr 0#64) = false := by
      simp [ConditionHolds, Carbon.subPState_z, hne0]
    refine wpOps_call_hmacNew (outPtr := ab 0 + 176#64) (keyPtr := saltPtr) (key := salt)
      (by simp [envGet]) (by simp [envGet, hcond]) (by simp [envGet, hcond])
      ⟨h176_a, by omega, hsaltNw, hsaltMax⟩ (by ir_pull_frame) fun _ => ?_; ir_pure
    refine wpOps_load64_at (addr := ab 0 + 176#64) (v := 0#64) (by simp [envGet, BitVec.add_assoc])
      (by ir_pull_frame) ?_; ir_pure
    ir_branch_bv hbr
    · exfalso; simp at hbr
    · refine IRReaches.conseq ?_ (extract_from_ir1 (pl := pl)
        (args := [.i64 outPtr, .i64 saltPtr, .i64 (BitVec.ofNat 64 salt.length), .i64 ikmPtr, .i64 (BitVec.ofNat 64 ikm.length)])
        F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm (some salt) ikm ab hab' houtAl hout176 hikmNw hikmMax)
      dsimp only [HkdfSaltMem, Option.getD_some]
      rw [show ab 0 + 176#64 + 8#64 = ab 0 + 184#64 by rw [BitVec.add_assoc]; rfl]; sep_perm

/-- `GenericHkdf<Hmac<Sha256>>::extract` satisfies `hkdfExtractSpec` (`0-sorry`). -/
theorem hkdf_extract_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp) (outPtr saltPtr ikmPtr : BitVec 64) (dqSalt dqIkm : Dfrac)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hkdfExtractAtom.id) ctx
      (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm) :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca
    hkdfExtractAtom protoHkdfExtractMachCFG protoHkdfExtractHints protoHkdfExtractIR
    (hkdfExtractCallees pl F shaInv)
    (hkdfExtractSpec F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm) 5 1 4640
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    protoHkdfExtract_decompiled protoHkdfExtract_all64 rfl rfl rfl rfl
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (hkdfExtractCallees_ok F shaInv hcrypto hven hsha256 hmemcpy hmemset)
    (hkdf_extract_ir_ok F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)

end LibsignalBinary.Proofs.Protocol.CryptoHkdf1
