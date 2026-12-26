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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
public import LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs
import GeneratedLean.ProtocolAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.ProtoV5HkdfExtractDecomp

/-!
# HKDF Pure Lemmas & `GenericHkdf<Hmac<Sha256>>::extract` (`Protocol.CryptoHkdf1`)

Proves pure `hkdfBlocks`/`hkdfExpand` reduction lemmas, bridges `hkdfExtractRawBytes` to
`HKDFProofDefs.hkdfExtractRaw` / `CryptoGames.HKDF.hkdfExtract`, and proves `AbiCallOk` for
`GenericHkdf<Hmac<Sha256>>::extract` over an abstract `F : ShaCompress` via ProofLib V5
(`GeneratedLean.VDec.ProtoV5HkdfExtractDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.CryptoHkdf1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac AbiSpec AbiCallOk Reaches
  CodeAtomLoaded bupd_mono bupd_frame_r bupd_intro
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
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

attribute [local simp]
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length

public section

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

#derive_abi_frames hkdfExtractSpec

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
  rw [hsplit, sepConj_comm]; exact (AtomSep.ReachesAt.frame R h1).to_reaches h2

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
        (by simp [AtomSep.Pure.leBytes64_length]),
      ← sepConj_assoc, ptsTo_merge_at base .full _ _ 104
        (by simp [AtomSep.Pure.leBytes64_length]; omega) (by simp),
      ptsTo_merge_at base .full _ _ 136
        (by simp [AtomSep.Pure.leBytes64_length]; omega)
        (by simp [AtomSep.Pure.leBytes64_length]), ht]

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
      ptsTo_merge_at base .full _ _ 32 (by simp [AtomSep.Pure.leBytes128_length])
        (by simp [AtomSep.Pure.leBytes128_length]),
      ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 64 (by simp [AtomSep.Pure.leBytes128_length])
        (by simp [AtomSep.Pure.leBytes128_length]),
      ← sepConj_assoc,
      ptsTo_merge_at base .full _ _ 96 (by simp [AtomSep.Pure.leBytes128_length])
        (by simp [AtomSep.Pure.leBytes128_length]),
      ptsTo_merge_at base .full _ _ 128 (by simp [AtomSep.Pure.leBytes128_length])
        (by simp [AtomSep.Pure.leBytes128_length])]
  congr 1; simp only [List.append_assoc]
  exact (bytes144_chunks9 bs hlen).symm

end

/-! ### ProofLib V5 (`MidProg`) Proof of `extract` -/

section V5Proof

open AtomSep.ABI.V2 (atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (AllocaId SymId Val V4CallSpec)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg FrameChunksAbLayout frameChunksAb aapcs64CallConv arm64V4Arch
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
)
open GeneratedLean.VDec.ProtoV5HkdfExtractDecomp (
  protoHkdfExtract_cc protoHkdfExtract_ccEntries protoHkdfExtract_ccTable protoHkdfExtract_hints
  protoHkdfExtract_l2 protoHkdfExtract_lowerSoundWith
)

private abbrev hkdfSym : SymId := 4

private def hkdfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr hmacNewFromSliceAtom.id
  | 1 => pl.symAddr "memcpy"
  | 2 => pl.symAddr sha256CompressSym
  | 3 => pl.atomAddr hmacFinalizeFixedAtom.id
  | 4 => pl.atomAddr hkdfExtractAtom.id
  | _ => 0#64

private def hkdfStackOf : SymId → Nat | 4 => 5072 | _ => 4640

private abbrev hmacNewV4Spec (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun | [x0, x1, x2] =>
            ⌜x0 = outPtr ∧ x1 = keyPtr ∧ x2 = BitVec.ofNat 64 key.length ∧ outPtr.toNat % 4 = 0 ∧
              outPtr.toNat + 152 ≤ 2 ^ 64 ∧ keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ key.length < 2 ^ 60⌝ ∗
            ptsToUninit outPtr 152 ∗ ptsTo keyPtr dqKey key ∗ shaInv
         | _ => ⌜False⌝)
    (fun _ _ => ptsToU64 outPtr .full 0#64 ∗ HmacSha256Own F (outPtr + 8#64) key [] ∗ ptsTo keyPtr dqKey key ∗ shaInv)

private abbrev memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun | [dst, src, n] =>
            ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
         | _ => ⌜False⌝)
    (fun | [dst, src, _] => fun _ => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs | _ => fun _ => ⌜False⌝)

private abbrev sha256V4Spec (F : ShaCompress) (shaInv : SepProp)
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun | [x0, x1, x2] =>
            ⌜x0 = stPtr ∧ x1 = blkPtr ∧ x2 = BitVec.ofNat 64 n ∧ 1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧
              stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
         | _ => ⌜False⌝)
    (fun _ _ => shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs)

private abbrev hmacFinV4Spec (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun | [x0, x1] =>
            ⌜x0 = outPtr ∧ x1 = selfPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ streamed.length < 2 ^ 59⌝ ∗
            ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv
         | _ => ⌜False⌝)
    (fun _ _ => ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv)

private def hkdfExt (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) : Arm64EnvCtx where
  symAddr := hkdfSymAddr pl
  callConvs := protoHkdfExtract_ccTable
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ ∃ outPtr keyPtr dqKey key, spec = hmacNewV4Spec F shaInv outPtr keyPtr dqKey key) ∨
    (sym = 1 ∧ cc = 1 ∧ ∃ dq srcBs, spec = memcpyV4Spec dq srcBs) ∨
    (sym = 2 ∧ cc = 2 ∧ ∃ stPtr blkPtr dqBlk st n bs, spec = sha256V4Spec F shaInv stPtr blkPtr dqBlk st n bs) ∨
    (sym = 3 ∧ cc = 3 ∧ ∃ outPtr selfPtr key streamed, spec = hmacFinV4Spec F shaInv outPtr selfPtr key streamed)
  callsInd := fun _ _ _ => False

private def hkdfProg : MidProg :=
  MidProg.add MidProg.empty hkdfSym
    { fn := protoHkdfExtract_l2, cc := 0,
      abPred := FrameChunksAbLayout protoHkdfExtract_hints.frameSize protoHkdfExtract_hints.chunks }

private theorem hkdfExt_hmacNew (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (outPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 0 1 (hmacNewV4Spec F shaInv outPtr keyPtr dqKey key) :=
  Or.inl ⟨rfl, rfl, _, _, _, _, rfl⟩

private theorem hkdfExt_memcpy (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 1 1 (memcpyV4Spec dq srcBs) :=
  Or.inr (Or.inl ⟨rfl, rfl, _, _, rfl⟩)

private theorem hkdfExt_sha256 (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 2 2 (sha256V4Spec F shaInv stPtr blkPtr dqBlk st n bs) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, _, _, _, _, _, _, rfl⟩))

private theorem hkdfExt_hmacFin (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) :
    (hkdfExt pl F shaInv).calls 3 3 (hmacFinV4Spec F shaInv outPtr selfPtr key streamed) :=
  Or.inr (Or.inr (Or.inr ⟨rfl, rfl, _, _, _, _, rfl⟩))

private theorem hkdfLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx hkdfProg (hkdfExt pl F shaInv) hkdfStackOf .sysv := by
  have hExtSound : Arm64ExtSound onExit ctx (hkdfExt pl F shaInv) hkdfStackOf .sysv := by
    intro s cId c sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, outPtr, keyPtr, dqKey, key, rfl⟩ | ⟨rfl, rfl, dq, srcBs, rfl⟩ |
      ⟨rfl, rfl, stPtr, blkPtr, dqBlk, st, n, bs, rfl⟩ | ⟨rfl, rfl, outPtr, selfPtr, key, streamed, rfl⟩ <;>
      (dsimp [hkdfExt, protoHkdfExtract_ccTable, protoHkdfExtract_ccEntries] at hCc
       injection hCc with hc; subst hc
       dsimp [hkdfStackOf, ProofLib.Arm64.V4.callConvToCallSig?] at hSig
       injection hSig with hsig; subst hsig)
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1) (stackNeed := 4640)
        (by dsimp [hmacNewFromSliceSpec]; omega)
        (fun _ => by dsimp [hmacNewFromSliceSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp [hmacNewFromSliceSpec, aapcs64GprVals]; exact Entails.rfl)
        (hmac_new_from_slice_atom_ok F shaInv outPtr keyPtr dqKey key hcrypto hven hsha256 hmemcpy hmemset)
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 3) (nRets := 1) (stackNeed := 4640)
        (by dsimp [memcpyUninitSpec]; omega)
        (fun _ => by simp only [memcpyUninitSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by simp only [memcpyUninitSpec, aapcs64GprVals]; sep_cancel)
        (hmemcpy dq srcBs)
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 2) (nArgs := 3) (nRets := 0) (stackNeed := 4640)
        (by dsimp [sha256CompressBlocksCallSpec]; omega)
        (fun _ => by dsimp [sha256CompressBlocksCallSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp [sha256CompressBlocksCallSpec, aapcs64GprVals]; exact Entails.rfl)
        (hsha256 stPtr blkPtr dqBlk st n bs)
    · exact fnSpecAt_of_abiCallOk_gpr (ccId := 3) (nArgs := 2) (nRets := 1) (stackNeed := 4640)
        (by dsimp [hmacFinalizeFixedSpec]; omega)
        (fun _ => by dsimp [hmacFinalizeFixedSpec, aapcs64GprVals]; exact Entails.rfl)
        (fun _ _ => by dsimp [hmacFinalizeFixedSpec, aapcs64GprVals]; exact Entails.rfl)
        (hmac_finalize_fixed_atom_ok F shaInv outPtr selfPtr key streamed hcrypto hven hsha256 hmemset)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound)
    (cc := protoHkdfExtract_cc) rfl fun envCtx _ _ _ hCalls => ?_
  have hCode : ctx ⊢ CodeAtomLoaded hkdfExtractAtom pl :=
    Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have hVen : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded hkdfExtractAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (fun off => hven _ off))
  refine protoHkdfExtract_lowerSoundWith onExit pl ctx envCtx 4640 (fun _ => 4640)
    hCode hVen (fun _ _ => Nat.le_refl _) fun desc calleeCc sig spec hMem hLookup hSig hCall => ?_
  have hcc' : (hkdfExt pl F shaInv).callConvs.lookup desc.ccId = some calleeCc := hLookup
  simp only [protoHkdfExtract_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
  have h0i : BitVec.ofInt 64 0 = 0#64 := rfl
  rcases hMem with rfl | rfl | rfl | rfl <;>
    (refine ⟨rfl, ?_⟩; simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, h0i, BitVec.add_zero]
     dsimp only at hcc' hSig hCall
     refine hCalls _ _ calleeCc sig spec hcc' ?_ hCall; exact hSig)

private theorem ab0_align4 {ab : AllocaId → BitVec 64}
    (hlay : FrameChunksAbLayout protoHkdfExtract_hints.frameSize protoHkdfExtract_hints.chunks ab) :
    (ab 0).toNat % 4 = 0 := by
  rcases hlay with ⟨sp0, hsp16, rfl⟩
  have hab0 : frameChunksAb sp0 protoHkdfExtract_hints.frameSize protoHkdfExtract_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-432) := rfl
  rw [hab0, BitVec.toNat_add]
  have h432 : (BitVec.ofInt 64 (-432)).toNat = 2 ^ 64 - 432 := by decide
  rw [h432]; omega

private theorem ab0_off_facts {base : BitVec 64} (hal : base.toNat % 4 = 0)
    (hnw : base.toNat + 336 ≤ 2 ^ 64) (k : Nat) (hk : k < 336) :
    (base + BitVec.ofNat 64 k).toNat = base.toNat + k ∧
      (k % 4 = 0 → (base + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  have hadd : (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

private theorem ptsTo_merge_zero32 (base a1 : BitVec 64) (h : a1 = base + 16#64) :
    (ptsTo base .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsTo a1 .full (Val.encodeLE .w128 (.v128 0#128))) ⊢
    ptsTo base .full (List.replicate 32 0#8) := by
  have h16 : Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide
  rw [h, h16, ptsTo_merge_at base .full _ _ 16 (by decide) (by decide)]
  exact Entails.of_eq (by congr 1)

private theorem ptsTo_chunks2_ex (bs : List (BitVec 8)) (h : bs.length = 32) :
    ∃ c0 c1 : List (BitVec 8), c0.length = 16 ∧ c1.length = 16 ∧
      ∀ p : BitVec 64, ptsTo p .full bs = (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1) :=
  ⟨bs.take 16, bs.drop 16, by simp; omega, by simp; omega, fun p => by
    rw [ptsTo_merge_at p .full _ _ 16 (by simp; omega) (by simp; omega), List.take_append_drop]⟩

private theorem ptsTo_chunks9_ex (bs : List (BitVec 8)) (h : bs.length = 144) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 : List (BitVec 8),
      c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧
      c4.length = 16 ∧ c5.length = 16 ∧ c6.length = 16 ∧ c7.length = 16 ∧ c8.length = 16 ∧
      c3 = (bs.drop 48).take 16 ∧
      ∀ p : BitVec 64, ptsTo p .full bs =
        (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
         ptsTo (p + 48#64) .full c3 ∗ ptsTo (p + 64#64) .full c4 ∗ ptsTo (p + 80#64) .full c5 ∗
         ptsTo (p + 96#64) .full c6 ∗ ptsTo (p + 112#64) .full c7 ∗ ptsTo (p + 128#64) .full c8) := by
  refine ⟨bs.take 16, (bs.drop 16).take 16, (bs.drop 32).take 16, (bs.drop 48).take 16,
    (bs.drop 64).take 16, (bs.drop 80).take 16, (bs.drop 96).take 16, (bs.drop 112).take 16,
    (bs.drop 128).take 16,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega, rfl, fun p => ?_⟩
  symm
  have hm := fun (k : Nat) (hk : k + 16 ≤ 144) =>
    ptsTo_merge_at p .full (bs.take k) ((bs.drop k).take 16) k (List.length_take_of_le (by omega)) (by simp; omega)
  have hcat : ∀ k, k + 16 ≤ 144 → bs.take k ++ (bs.drop k).take 16 = bs.take (k + 16) := fun k _ => by
    rw [← show (bs.take (k + 16)).take k = bs.take k by rw [List.take_take]; simp,
        ← show (bs.take (k + 16)).drop k = (bs.drop k).take 16 by rw [List.drop_take]; simp, List.take_append_drop]
  rw [← sepConj_assoc, hm 16 (by decide), hcat 16 (by decide), ← sepConj_assoc, hm 32 (by decide), hcat 32 (by decide),
      ← sepConj_assoc, hm 48 (by decide), hcat 48 (by decide), ← sepConj_assoc, hm 64 (by decide), hcat 64 (by decide),
      ← sepConj_assoc, hm 80 (by decide), hcat 80 (by decide), ← sepConj_assoc, hm 96 (by decide), hcat 96 (by decide),
      ← sepConj_assoc, hm 112 (by decide), hcat 112 (by decide), hm 128 (by decide), hcat 128 (by decide),
      List.take_of_length_le (by omega)]

private theorem ptsToUninit_split16_9 (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16) := by
  rw [show (144 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + 16))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem demote_take_at (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega), List.length_take_of_le hn]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq base _ (List.length_take_of_le hn)) Entails.rfl) (bupd_frame_r _ _)

private theorem encodeLE_decodeLE_take16 {c : List (BitVec 8)} (h : c.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 ((c.drop 0).take ProofLib.V4.MemW.w128.bytes)) = c := by
  simp only [List.drop_zero, ProofLib.V4.MemW.bytes]
  rw [List.take_of_length_le (by omega), Val.encodeLE_decodeLE .w128 h]

private theorem hmacOwn_open_entails (F : ShaCompress) (p : BitVec 64) (key streamed : List (BitVec 8)) :
    HmacSha256Own F p key streamed ⊢
      ∃ₛ bufPad : List (BitVec 8),
        ⌜p.toNat % 4 = 0 ∧ p.toNat + 144 ≤ 2 ^ 64 ∧ bufPad.length = 63 - streamed.length % 64⌝ ∗
        ptsTo p .full (hmacSha256Bytes F key streamed bufPad) :=
  Entails.rfl

private abbrev hkdfCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (F : ShaCompress) (shaInv : SepProp) (outPtr : BitVec 64)
    (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (R : SepProp) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := hkdfProg; ext := hkdfExt pl F shaInv; cfg := cfg
  onExit := fun o _ => onExit o; fn := protoHkdfExtract_l2; ab := ab
  post := fun rets =>
    |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoHkdfExtract_l2.allocas ab ∗
      ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
        let prk := hkdfExtractRawBytes F salt? ikm
        ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗ shaInv ∗ R)

private theorem extract_from_blk8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr : BitVec 64)
    (salt? : Option (List (BitVec 8))) (ikm bufPad0 : List (BitVec 8))
    (R : SepProp) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (habAl : (ab 0).toNat % 4 = 0) (hAbNw : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (houtAl : outPtr.toNat % 4 = 0) (hout176 : outPtr.toNat + 176 ≤ 2 ^ 64)
    (hikmMax : ikm.length < 2 ^ 59) (hpad0 : bufPad0.length = 63) :
    let saltEff := salt?.getD (List.replicate 32 0#8)
    let bs1 := hmacSha256Bytes F saltEff ikm (bufPad0.drop (ikm.length % 64))
    (ptsTo (ab 0) .full bs1 ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
      ptsToUninit (ab 0 + 176#64) 152 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsToUninit outPtr 176 ∗ R ∗ shaInv) ⊢
    (hkdfCtx onExit pl F shaInv outPtr salt? ikm R cfg ab).wpBlk 8
      [.int .w64 outPtr, .int .w64 (ab 0 + 336#64), .int .w64 (ab 0 + 176#64)] := by
  dsimp only
  set saltEff := salt?.getD (List.replicate 32 0#8)
  set pad1 := bufPad0.drop (ikm.length % 64)
  set bs1 := hmacSha256Bytes F saltEff ikm pad1
  have hpad1 : pad1.length = 63 - ikm.length % 64 := by simp [pad1, hpad0]
  have hbs1 : bs1.length = 144 := hmacSha256Bytes_length F saltEff ikm pad1 hpad1
  have h144_n := (ab0_off_facts habAl hAbNw 144 (by decide)).1
  have h176_n := (ab0_off_facts habAl hAbNw 176 (by decide)).1
  have h176_a := (ab0_off_facts habAl hAbNw 176 (by decide)).2 (by decide)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, _, hspBs1⟩ :=
    ptsTo_chunks9_ex bs1 hbs1
  rw [hspBs1 (ab 0)]
  rw [show (152 : Nat) = 144 + 8 from rfl, ptsToUninit_add (by decide),
    ptsToUninit_split16_9 (ab 0 + 176#64)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  dsimp only [MidBlockCtx.wpBlk, hkdfCtx]
  prog_enter
  prog_steps_block
  simp only [encodeLE_decodeLE_take16 hl0, encodeLE_decodeLE_take16 hl1, encodeLE_decodeLE_take16 hl2,
    encodeLE_decodeLE_take16 hl3, encodeLE_decodeLE_take16 hl4, encodeLE_decodeLE_take16 hl5,
    encodeLE_decodeLE_take16 hl6, encodeLE_decodeLE_take16 hl7, encodeLE_decodeLE_take16 hl8]
  -- Reassemble bs1 at ab 0 + 176 (for hmacFin) and at ab 0 (for reclaim), demote ab 0 + 144 (32B zeros)
  have h152 : ptsToUninit (ab 0 + 176#64) 152 =
      (ptsToUninit (ab 0 + 176#64) 144 ∗ ptsToUninit (ab 0 + 320#64) 8) := by
    rw [show (152 : Nat) = 144 + 8 from rfl, ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  have hm176 := hspBs1 (ab 0 + 176#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hm176
  refine Entails.trans (Q := ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
      ptsTo (ab 0 + 176#64) .full bs1 ∗ ptsTo (ab 0) .full bs1 ∗
      ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsToUninit outPtr 176 ∗ R ∗ shaInv) (by rw [hspBs1 (ab 0), hm176]; sep_perm) ?_
  ipm enter as [hZ32, hBs176, hRest]
  ipm update hU144 consuming hZ32 by ptsTo_demote_eq (ab 0 + 144#64) (List.replicate 32 0#8) (n := 32) rfl
  ipm update hHmac176 consuming hBs176 by hmacOwn_intro F (ab 0 + 176#64) saltEff ikm pad1 h176_a (by omega) hpad1
  ipm exit
  prog_ext_call! (hkdfExt_hmacFin pl F shaInv (ab 0 + 144#64) (ab 0 + 176#64) saltEff ikm) => r1
  · exact ⟨rfl, by bv_solve, by omega, hikmMax⟩
  set prk := hkdfExtractRawBytes F salt? ikm
  have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F salt? ikm
  rw [show hmacWith F saltEff ikm = prk from rfl]
  prog_steps_block
  refine Entails.trans (Q := ptsToUninit (ab 0 + 176#64) 152 ∗ ptsTo (ab 0 + 144#64) .full prk ∗
      ptsTo (ab 0) .full bs1 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit outPtr 176 ∗ R ∗ shaInv)
    (by rw [h152]; sep_perm) ?_
  prog_ext_call! (hkdfExt_hmacNew pl F shaInv (ab 0 + 176#64) (ab 0 + 144#64) .full prk) => r2
  · exact ⟨by bv_solve, rfl, by rw [hprk32], h176_a, by omega, by omega, by omega⟩
  prog_steps_block
  -- Now in Block 9!
  ipm enter as [[hTag, hHmacPrk, hPrk, hSha], hBs1, hPad8, hOut, hR]
  ipm have exists bufPadPrk, [pure hPrkCond, hBsPrk] consuming hHmacPrk by
    hmacOwn_open_entails F (ab 0 + 176#64 + 8#64) prk []
  rcases hPrkCond with ⟨_, _, hpadPrk⟩
  ipm exit
  set bsPrk := hmacSha256Bytes F prk [] bufPadPrk
  have hbsPrk : bsPrk.length = 144 := hmacSha256Bytes_length F prk [] bufPadPrk hpadPrk
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8,
      hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, _, hspPrkBs⟩ := ptsTo_chunks9_ex bsPrk hbsPrk
  obtain ⟨k0, k1, hk0, hk1, hspPrk⟩ := ptsTo_chunks2_ex prk hprk32
  have hmPrkSrc := hspPrkBs (ab 0 + 184#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmPrkSrc
  have hmPrkDst := hspPrkBs (outPtr + 32#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmPrkDst
  rw [show ab 0 + 176#64 + 8#64 = ab 0 + 184#64 by bv_solve, hmPrkSrc, hspPrk (ab 0 + 144#64),
      show (176 : Nat) = 16 + (16 + 144) from rfl, ptsToUninit_add (by decide),
      ptsToUninit_add (by decide), ptsToUninit_split16_9]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block
  simp only [encodeLE_decodeLE_take16 hp0, encodeLE_decodeLE_take16 hp1, encodeLE_decodeLE_take16 hp2,
    encodeLE_decodeLE_take16 hp3, encodeLE_decodeLE_take16 hp4, encodeLE_decodeLE_take16 hp5,
    encodeLE_decodeLE_take16 hp6, encodeLE_decodeLE_take16 hp7, encodeLE_decodeLE_take16 hp8,
    encodeLE_decodeLE_take16 hk0, encodeLE_decodeLE_take16 hk1]
  have hout32_n : (outPtr + 32#64).toNat = outPtr.toNat + 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  -- Pack HmacSha256Own at outPtr + 32 and reclaim alloca ab 0 (336B)
  simp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  refine Entails.trans (Q := (ptsTo outPtr .full prk ∗ ptsTo (outPtr + 32#64) .full bsPrk ∗ R ∗ shaInv) ∗
      (ptsTo (ab 0) .full bs1 ∗ ptsTo (ab 0 + 144#64) .full prk ∗
        ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ ptsTo (ab 0 + 184#64) .full bsPrk ∗
        ptsToUninit (ab 0 + 328#64) 8)) ?_ ?_
  · rw [hspPrk outPtr, hmPrkDst, hspPrk (ab 0 + 144#64), hmPrkSrc]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]; sep_perm
  · ipm enter as [[hOutPrk, hOutBs, hR, hSha], [hBs1, hPrk, hTag, hBsPrk, hPad8]]
    ipm update hOutHmac consuming hOutBs by
      hmacOwn_intro F (outPtr + 32#64) prk [] bufPadPrk (by omega) (by omega) hpadPrk
    ipm exit
    prog_reclaim
    sep_perm

private theorem extract_from_blk1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr ikmPtr : BitVec 64)
    (dqIkm : Dfrac) (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (R : SepProp) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (habAl : (ab 0).toNat % 4 = 0) (hAbNw : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (houtAl : outPtr.toNat % 4 = 0) (hout176 : outPtr.toNat + 176 ≤ 2 ^ 64)
    (hikmNw : ikmPtr.toNat + ikm.length ≤ 2 ^ 64) (hikmMax : ikm.length < 2 ^ 59) :
    let saltEff := salt?.getD (List.replicate 32 0#8)
    (ptsToUninit (ab 0) 144 ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ HmacSha256Own F (ab 0 + 184#64) saltEff [] ∗
      ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit outPtr 176 ∗ R ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv) ⊢
    (hkdfCtx onExit pl F shaInv outPtr salt? ikm (R ∗ ptsTo ikmPtr dqIkm ikm) cfg ab).wpBlk 1
      [.int .w64 outPtr, .int .w64 ikmPtr, .int .w64 (BitVec.ofNat 64 ikm.length),
        .int .w64 (ab 0 + 336#64)] := by
  dsimp only
  set saltEff := salt?.getD (List.replicate 32 0#8)
  have h64_n := (ab0_off_facts habAl hAbNw 64 (by decide)).1
  have h64_a := (ab0_off_facts habAl hAbNw 64 (by decide)).2 (by decide)
  ipm enter as [hU0, hZ32, hTag, hHmac0, hPad8, hOut, hR, hIkm, hSha]
  ipm have exists bufPad0, [pure hPadCond, hBs0] consuming hHmac0 by
    hmacOwn_open_entails F (ab 0 + 184#64) saltEff []
  rcases hPadCond with ⟨_, _, hpad0'⟩
  ipm exit
  have hpad0 : bufPad0.length = 63 := by simpa using hpad0'
  set bs0 := hmacSha256Bytes F saltEff [] bufPad0
  have hbs0 : bs0.length = 144 := hmacSha256Bytes_length F saltEff [] bufPad0 hpad0'
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8,
      hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hc3, hspBs0⟩ := ptsTo_chunks9_ex bs0 hbs0
  have hmBs0Src := hspBs0 (ab 0 + 184#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hmBs0Src
  rw [hmBs0Src, ptsToUninit_split16_9 (ab 0)]
  dsimp only [MidBlockCtx.wpBlk, hkdfCtx]
  prog_enter
  prog_steps_block
  simp only [encodeLE_decodeLE_take16 hl3]
  have hc3_15 : c3 = c3.take 15 ++ [0#8] := by
    have hlast : c3[15]'(by omega) = 0#8 := by
      simp only [hc3, bs0, hmacSha256Bytes, List.length_nil, Nat.zero_div, Nat.zero_mod,
        Nat.mul_zero, List.drop_nil, List.nil_append, List.getElem_take, List.getElem_drop,
        List.append_assoc]
      rw [List.getElem_append_right (by omega)]; simp [hpad0]
    have hdrop : c3.drop 15 = [0#8] := by
      rw [List.drop_eq_getElem_cons (by omega), hlast, List.drop_of_length_le (by omega)]
    rw [← hdrop, List.take_append_drop]
  have hsp_c3 : ptsTo (ab 0 + 48#64) .full c3 =
      (ptsTo (ab 0 + 48#64) .full (c3.take 15) ∗ ptsTo (ab 0 + 63#64) .full [0#8]) := by
    conv_lhs => rw [hc3_15]
    rw [ptsTo_append (by simp)]
    rw [List.length_take_of_le (by omega), AtomSep.atomAddr_add_off_add]
  conv_lhs => rw [hsp_c3]
  prog_steps_block
  have hz0 : BitVec.zeroExtend 64 0#8 = 0#64 := rfl
  simp only [encodeLE_decodeLE_take16 hl0, encodeLE_decodeLE_take16 hl1, encodeLE_decodeLE_take16 hl2,
    encodeLE_decodeLE_take16 hl4, encodeLE_decodeLE_take16 hl5, encodeLE_decodeLE_take16 hl6,
    encodeLE_decodeLE_take16 hl7, encodeLE_decodeLE_take16 hl8,
    List.getElem_cons_zero, hz0, BitVec.sub_zero]
  -- Split bs0 at ab 0 into 6 HMAC fields, and reassemble bs0 at ab 0 + 184 for later demotion
  have hspBs0_6 : ptsTo (ab 0) .full bs0 =
      (ptsTo (ab 0) .full bufPad0 ∗ ptsToU8 (ab 0 + 63#64) .full 0#8 ∗
        ptsTo (ab 0 + 64#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F saltEff))) ∗
        ptsToU64 (ab 0 + 96#64) .full 1#64 ∗
        ptsTo (ab 0 + 104#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F saltEff))) ∗
        ptsToU64 (ab 0 + 136#64) .full 1#64) := by
    rw [hmacBytes_split F (ab 0) .full saltEff [] bufPad0 (by omega) hpad0']
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
      chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
      ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero]
  have hDem152 : (ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ ptsTo (ab 0 + 184#64) .full bs0) ⊢
      |==> ptsToUninit (ab 0 + 176#64) 152 := by
    unfold ptsToU64
    rw [show ab 0 + 184#64 = (ab 0 + 176#64) + 8#64 by bv_solve,
      ptsTo_merge_at (ab 0 + 176#64) .full _ _ 8 (by simp [AtomSep.Pure.leBytes64_length]) (by omega)]
    exact ptsTo_demote_eq (ab 0 + 176#64) _ (n := 152) (by simp [AtomSep.Pure.leBytes64_length, hbs0])
  refine Entails.trans (Q := ptsTo (ab 0) .full bs0 ∗ ptsTo (ab 0 + 144#64) .full (List.replicate 32 0#8) ∗
      ptsToU64 (ab 0 + 176#64) .full 0#64 ∗ ptsTo (ab 0 + 184#64) .full bs0 ∗
      ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit outPtr 176 ∗ R ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv)
    (by rw [hspBs0 (ab 0), hmBs0Src, hsp_c3]; sep_cancel) ?_
  rw [hspBs0_6]
  split_ifs with hbr
  · -- Branch: 64 ≤ ikm.length (Blocks 3 -> 5 -> 6 -> 7 -> 8)
    have hge64 : 64 ≤ ikm.length := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq] at hbr
      have : ikm.length % 2 ^ 64 = ikm.length := Nat.mod_eq_of_lt (by omega)
      omega
    prog_enter; prog_steps_block; prog_enter; prog_steps_block
    set nblk := ikm.length / 64; set pos := ikm.length % 64; set rem := ikm.drop (64 * nblk)
    have hnblk1 : 1 ≤ nblk := by omega
    have hpos64 : pos < 64 := Nat.mod_lt _ (by decide)
    have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
    rw [bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
    have hnz : (BitVec.ofNat 64 (ikm.length / 64) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_ofNat] at this; omega
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_steps_block
    have hikmSp : ptsTo ikmPtr dqIkm ikm =
        (ptsTo ikmPtr dqIkm (ikm.take (64 * nblk)) ∗ ptsTo (ikmPtr + BitVec.ofNat 64 (64 * nblk)) dqIkm rem) := by
      conv_lhs => rw [← List.take_append_drop (64 * nblk) ikm,
        ptsTo_append (by rw [List.length_take_of_le (by omega), List.length_drop]; omega), List.length_take_of_le (by omega)]
    conv_lhs => rw [hikmSp]
    prog_ext_call! (hkdfExt_sha256 pl F shaInv (ab 0 + 64#64) ikmPtr dqIkm
      (F sha256IV (hmacIpadBlock F saltEff)) nblk (ikm.take (64 * nblk))) => _
    · exact ⟨rfl, rfl, rfl, hnblk1, by omega, List.length_take_of_le (by omega),
        h64_a, by omega, by rw [List.length_take_of_le (by omega)]; omega⟩
    prog_steps_block
    ipm enter as [hPos, hCnt, hShaOut, [hBuf, hOpad, hOcnt], hZ32, hTag, hBs0, hRest]
    ipm update [hU, hDrop] consuming hBuf by demote_take_at (ab 0) bufPad0 pos (by omega) (by omega)
    ipm update hU152 consuming [hTag, hBs0] by hDem152
    ipm exit
    have hrem_nw : (ikmPtr + BitVec.ofNat 64 (64 * nblk)).toNat + rem.length ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos pos with hp0 | hppos
      · rw [hremLen, hp0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · have hdm : 64 * nblk + pos = ikm.length := Nat.div_add_mod ikm.length 64
        have hadd : (ikmPtr + BitVec.ofNat 64 (64 * nblk)).toNat = ikmPtr.toNat + 64 * nblk := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * nblk < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        rw [hadd, hremLen]; omega
    have hposToNat : (BitVec.ofNat 64 pos).toNat = pos := by simp [BitVec.toNat_ofNat]; omega
    rw [show ptsToUninit (ab 0) pos = ptsToUninit (ab 0) (BitVec.ofNat 64 pos).toNat by rw [hposToNat]]
    prog_ext_call! (hkdfExt_memcpy pl F shaInv dqIkm rem) => r3
    · rw [hposToNat]; exact ⟨hremLen, by omega, by rw [← hremLen]; exact hrem_nw⟩
    prog_term; prog_term
    have hmg := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 pos) (ab 0 + 63#64) (ab 0 + 64#64)
      (ab 0 + 96#64) (ab 0 + 104#64) (ab 0 + 136#64) rem (bufPad0.drop pos) (BitVec.ofNat 8 pos)
      ((chunks64 (ikm.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F saltEff)))
      (1#64 + BitVec.ofNat 64 nblk) (F sha256IV (hmacOpadBlock F saltEff))
      (hmacSha256Bytes F saltEff ikm (bufPad0.drop pos))
      (by rw [hremLen]) (by simp [hremLen, hpad0]; omega) rfl rfl rfl rfl rfl (by omega)
      (hmacSha256Bytes_stream0_ge64 F saltEff ikm (bufPad0.drop pos))
    refine Entails.trans ?_ (extract_from_blk8 F shaInv outPtr salt? ikm bufPad0
      (R ∗ ptsTo ikmPtr dqIkm ikm) cfg ab habAl hAbNw houtAl hout176 hikmMax hpad0)
    have htr : Val.encodeLE .w8 (.int .w8 ((BitVec.ofNat 64 pos).truncate 8)) = [BitVec.ofNat 8 pos] := by
      rw [show (BitVec.ofNat 64 pos).truncate 8 = BitVec.ofNat 8 pos by bv_solve]; rfl
    rw [← hmg, hikmSp]; unfold ptsToU8 ptsToU64; rw [htr]; sep_perm
  · -- Branch: ikm.length < 64 (Blocks 2 -> 8)
    have hlt64 : ikm.length < 64 := by
      simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq, Nat.not_le] at hbr
      have : ikm.length % 2 ^ 64 = ikm.length := Nat.mod_eq_of_lt (by omega)
      omega
    prog_enter; prog_steps_block
    ipm enter as [[hBuf, h63, hSt, hCnt, hOpad, hOcnt], hZ32, hTag, hBs0, hRest]
    ipm update [hU, hDrop] consuming hBuf by demote_take_at (ab 0) bufPad0 ikm.length (by omega) (by omega)
    ipm update hU152 consuming [hTag, hBs0] by hDem152
    ipm exit
    have hikmToNat : (BitVec.ofNat 64 ikm.length).toNat = ikm.length := by simp [BitVec.toNat_ofNat]; omega
    rw [show ptsToUninit (ab 0) ikm.length = ptsToUninit (ab 0) (BitVec.ofNat 64 ikm.length).toNat by rw [hikmToNat]]
    prog_ext_call! (hkdfExt_memcpy pl F shaInv dqIkm ikm) => r3
    prog_pure_n 5; prog_store; prog_term
    have hmg := merge_hmac_parts7 (ab 0) (ab 0 + BitVec.ofNat 64 ikm.length) (ab 0 + 63#64) (ab 0 + 64#64)
      (ab 0 + 96#64) (ab 0 + 104#64) (ab 0 + 136#64) ikm (bufPad0.drop ikm.length) (BitVec.ofNat 8 ikm.length)
      (F sha256IV (hmacIpadBlock F saltEff)) 1#64 (F sha256IV (hmacOpadBlock F saltEff))
      (hmacSha256Bytes F saltEff ikm (bufPad0.drop ikm.length))
      rfl (by simp [hpad0]; omega) rfl rfl rfl rfl rfl (by omega)
      (hmacSha256Bytes_stream0_lt64 F saltEff ikm bufPad0 hpad0 hlt64)
    refine Entails.trans ?_ (extract_from_blk8 F shaInv outPtr salt? ikm bufPad0
      (R ∗ ptsTo ikmPtr dqIkm ikm) cfg ab habAl hAbNw houtAl hout176 hikmMax hpad0)
    have htr : Val.encodeLE .w8 (.int .w8 (((BitVec.ofNat 64 ikm.length).truncate 32).truncate 8)) = [BitVec.ofNat 8 ikm.length] := by
      rw [show ((BitVec.ofNat 64 ikm.length).truncate 32).truncate 8 = BitVec.ofNat 8 ikm.length by bv_solve]; rfl
    rw [Nat.mod_eq_of_lt hlt64, ← hmg]; unfold ptsToU8; rw [htr]; sep_perm

private abbrev hkdfPre (shaInv : SepProp) (outPtr saltPtr ikmPtr : BitVec 64)
    (dqSalt dqIkm : Dfrac) (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (a0 a1 a2 a3 a4 : BitVec 64) : SepProp :=
  ⌜a0 = outPtr ∧ HkdfSaltRegs a1 a2 saltPtr salt? ∧ a3 = ikmPtr ∧ a4 = BitVec.ofNat 64 ikm.length ∧
    outPtr.toNat % 4 = 0 ∧ outPtr.toNat + 176 ≤ 2 ^ 64 ∧ ikmPtr.toNat + ikm.length ≤ 2 ^ 64 ∧ ikm.length < 2 ^ 59⌝ ∗
  ptsToUninit outPtr 176 ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm ∗ shaInv

private abbrev hkdfPost (F : ShaCompress) (shaInv : SepProp) (outPtr saltPtr ikmPtr : BitVec 64)
    (dqSalt dqIkm : Dfrac) (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8)) : SepProp :=
  let prk := hkdfExtractRawBytes F salt? ikm
  ptsTo outPtr .full prk ∗ HmacSha256Own F (outPtr + 32#64) prk [] ∗
  shaInv ∗ HkdfSaltMem saltPtr dqSalt salt? ∗ ptsTo ikmPtr dqIkm ikm

private theorem hkdf_extract_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp) (outPtr saltPtr ikmPtr : BitVec 64)
    (dqSalt dqIkm : Dfrac) (salt? : Option (List (BitVec 8))) (ikm : List (BitVec 8))
    (cfg : Arm64CallCfg) (a0 a1 a2 a3 a4 : BitVec 64) :
    hkdfPre shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm a0 a1 a2 a3 a4 ⊢
    wpProgCall arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)
      hkdfSym 0 ([a0, a1, a2, a3, a4].map (Val.int .w64))
      (fun rets => ProofLib.Arm64.V4.Bridges.matchGprList 1 rets fun _ =>
        hkdfPost F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm) := by
  ipm enter as [pure hPure, hPre]
  rcases hPure with ⟨rfl, hsaltR, rfl, rfl, houtAl, hout176, hikmNw, hikmMax⟩
  ipm exit
  prog_inline
  intro ab hlay
  have habAl := ab0_align4 hlay
  prog_alloca_split (ab 0) into [144, 16, 16, 152, 8]
  ipm enter as [hPre, pure hAbNw, [hAb0, hAb144, hAb160, hAb176, hAb328], _]
  ipm exit
  have h144_n := (ab0_off_facts habAl hAbNw 144 (by decide)).1
  have h176_n := (ab0_off_facts habAl hAbNw 176 (by decide)).1
  have h176_a := (ab0_off_facts habAl hAbNw 176 (by decide)).2 (by decide)
  prog_enter; prog_steps_block
  ipm enter as [hz160, hz144, hRest]
  ipm have hz32 consuming [hz144, hz160] by ptsTo_merge_zero32 (ab 0 + 144#64) (ab 0 + 160#64) (by bv_solve)
  ipm exit
  cases salt? with
  | none =>
    dsimp only [HkdfSaltRegs, HkdfSaltMem] at hsaltR ⊢; subst hsaltR
    prog_ext_call! (hkdfExt_hmacNew pl F shaInv (ab 0 + 176#64) (ab 0 + 144#64) .full (List.replicate 32 0#8)) => r
    · refine ⟨by bv_solve, by simp, by simp, h176_a, by omega, by simp; omega, by decide⟩
    prog_steps_block
    refine Entails.trans ?_ (extract_from_blk1 F shaInv a0 a3 dqIkm none ikm emp cfg ab
      habAl hAbNw houtAl hout176 hikmNw hikmMax)
    dsimp only [Option.getD_none]; rw [show ab 0 + 176#64 + 8#64 = ab 0 + 184#64 by bv_solve]; sep_cancel
  | some salt =>
    dsimp only [HkdfSaltRegs, HkdfSaltMem] at hsaltR ⊢
    rcases hsaltR with ⟨rfl, hne0, rfl, hsaltNw, hsaltMax⟩
    have hneq : (a1 == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
    prog_ext_call! (hkdfExt_hmacNew pl F shaInv (ab 0 + 176#64) a1 dqSalt salt) => r
    · exact ⟨by bv_solve, by simp [hneq], by simp [hneq], h176_a, by omega, hsaltNw, hsaltMax⟩
    prog_steps_block
    refine Entails.trans ?_ (extract_from_blk1 F shaInv a0 a3 dqIkm (some salt) ikm (ptsTo a1 dqSalt salt) cfg ab
      habAl hAbNw houtAl hout176 hikmNw hikmMax)
    dsimp only [Option.getD_some]; rw [show ab 0 + 176#64 + 8#64 = ab 0 + 184#64 by bv_solve]; sep_cancel

/-- `GenericHkdf<Hmac<Sha256>>::extract` satisfies `hkdfExtractSpec` (`0-sorry`). -/
public theorem hkdf_extract_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  abiCallOk_of_wpProgCall_gpr
    (hkdfLinked F shaInv hcrypto hven hsha256 hmemcpy hmemset)
    (sym := hkdfSym) (ccId := 0) (nArgs := 5) (nRets := 1) (tp := 0#64) rfl (Nat.le_refl 5072)
    (fun | [a0, a1, a2, a3, a4] => hkdfPre shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm a0 a1 a2 a3 a4
         | _ => ⌜False⌝)
    (fun _ _ => hkdfPost F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm)
    (fun _ => by dsimp [hkdfExtractSpec, hkdfPre, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp [hkdfExtractSpec, hkdfPost, aapcs64GprVals]; sep_perm)
    (fun xs hlen => by
      rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
      exact Entails.trans (by dsimp only; sep_cancel)
        (hkdf_extract_wp F shaInv outPtr saltPtr ikmPtr dqSalt dqIkm salt? ikm _ a0 a1 a2 a3 a4))

end V5Proof

end LibsignalBinary.Proofs.Protocol.CryptoHkdf1
