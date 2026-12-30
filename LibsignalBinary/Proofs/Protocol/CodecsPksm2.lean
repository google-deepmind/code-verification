/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm3a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i

/-!
# `P028` (`PreKeySignalMessage::try_from`) Pure & Spatial Helpers (`Protocol.CodecsPksm2`)

Pure `BitVec`/protobuf helpers, `sretPtr` (248-byte) splits/packers, and `ab 0` (496-byte)
stack-frame split/reclaim lemmas supporting the ProofLib V5 verification in
`Protocol.CodecsPksm3b` (zero V5 or `GeneratedLean` imports) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2

open Arm64
open AtomSep (
  SepProp Dfrac Entails emp
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full
  bupd_intro bupd_mono bupd_sepConj
  sepConj_assoc sepConj_mono sepConj_mono_right sepImp_intro
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open CryptoGames.LibsignalSession (PublicKey SignalProtocolError preKyberVersion currentVersion)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeKey)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (emptyProto decodeProto pksmParse)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag RustVecU8Own PublicKeyAt
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (
  bupd_u bupd_u8 bupd_u16 bupd_u32 bupd_u64 bupd_join_u uninit_split2 ab0_hdr3_bupd
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i (pack_optU32_none pack_optVecU8_none)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (PreKeySignalMessageOptOwn)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmProtoFieldsOwn vb_lt_48_iff vb_gt_79_iff vb_ge_64_iff
  pksmOptNone_of_copyTag pksmOptNone_of_string24
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm3a (
  CleanupVecOwn SomeCleanupVecOwn add_off_bd pack_baseKey_32
)

private theorem bupd_pair_local {P Q P' Q' : SepProp} (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') := Entails.trans (sepConj_mono h1 h2) (bupd_sepConj _ _)

/-! ## 1. Pure `BitVec`, Version, & Protobuf Helpers -/

theorem bv64_sub1_eq {n : Nat} (h1 : 1 ≤ n) (h32 : n < 2 ^ 32) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ht1 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ (BitVec.ofNat 64 n).toNat; omega),
      htn, ht1]
  rfl

theorem lsr4_trunc8_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 b) >>> 4) = b >>> 4 := by
  bv_omega

theorem decodeKey_none_of_varint_none {cur : List (BitVec 8)}
    (hdv : decodeVarint cur = none) : decodeKey cur = none := by
  unfold decodeKey; rw [hdv]

theorem pksmParse_none_of_decode_none {vb : BitVec 8} {protoBs : List (BitVec 8)}
    (hv3 : ¬ (vb >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < vb >>> 4))
    (hdec : decodeProto protoBs = none) :
    pksmParse (vb :: protoBs) = none := by
  unfold pksmParse; simp [hv3, hv4, hdec]

theorem vb_ge30_of_not_lt {vb : BitVec 8} (h : ¬ (vb >>> 4 < preKyberVersion)) :
    BitVec.ule 0x30#32 (BitVec.zeroExtend 32 vb) = true := by
  have hnl : ¬ (vb.zeroExtend 32 < 48#32) := fun hlt => h ((vb_lt_48_iff vb).mp hlt)
  revert hnl; generalize vb = b; revert b; decide

theorem vb_lt30_of_lt {vb : BitVec 8} (h : vb >>> 4 < preKyberVersion) :
    BitVec.ule 0x30#32 (BitVec.zeroExtend 32 vb) = false := by
  have hlt : vb.zeroExtend 32 < 48#32 := (vb_lt_48_iff vb).mpr h
  revert hlt; generalize vb = b; revert b; decide

theorem vb_le4f_of_not_gt {vb : BitVec 8} (h : ¬ (currentVersion < vb >>> 4)) :
    BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 vb)) 0x4f#32 = true := by
  have hng : ¬ (79#32 < vb.zeroExtend 32) := fun hgt => h ((vb_gt_79_iff vb).mp hgt)
  revert hng; generalize vb = b; revert b; decide

theorem vb_gt4f_of_gt {vb : BitVec 8} (h : currentVersion < vb >>> 4) :
    BitVec.ule (BitVec.truncate 32 (BitVec.zeroExtend 64 vb)) 0x4f#32 = false := by
  have hgt : 79#32 < vb.zeroExtend 32 := (vb_gt_79_iff vb).mpr h
  revert hgt; generalize vb = b; revert b; decide

theorem vb_ge40_iff {vb : BitVec 8}
    (hv3 : ¬ (vb >>> 4 < preKyberVersion)) (hv4 : ¬ (currentVersion < vb >>> 4)) :
    BitVec.ule 0x40#32 (BitVec.truncate 32 (BitVec.zeroExtend 64 vb)) = true ↔
      ¬ (vb >>> 4 ≤ preKyberVersion) := by
  have hlo : ¬ (vb.zeroExtend 32 < 48#32) := fun h => hv3 ((vb_lt_48_iff vb).mp h)
  have hhi : ¬ (79#32 < vb.zeroExtend 32) := fun h => hv4 ((vb_gt_79_iff vb).mp h)
  rw [← vb_ge_64_iff hlo hhi]
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 vb) = vb.zeroExtend 32 := by bv_omega
  rw [htr, BitVec.ule, decide_eq_true_eq, BitVec.le_def]

theorem slt1_true_of_zero_or_niche {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    BitVec.slt capW 1#64 = true := by
  rcases h with rfl | rfl <;> decide

theorem slt1_false_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_false_iff_not]; omega

theorem add2_ne0_of_opt {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ ∃ cap : Nat, capW = BitVec.ofNat 64 cap ∧ cap < 2 ^ 63) :
    (capW + 2#64 != 0#64) = true := by
  rcases h with rfl | ⟨cap, rfl, h63⟩
  · decide
  · simp only [bne_iff_ne]; intro heq
    have ht := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap + 2 < 2 ^ 64)] at ht
    omega

theorem add1_eq0_of_lt63 {cap : Nat} (h63 : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  simp only [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cap + 1 < 2 ^ 64)] at ht
  omega

theorem word64OfBytesLE_u32_pair (a b : BitVec 32) :
    word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = b ++ a := by
  have h0 : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 0 = a := by
    simpa [word32OfBytesLE, leBytes32] using AtomSep.Pure.word32OfBytesLE_leBytes32 a
  have h4 : word32OfBytesLE (leBytes32 a ++ leBytes32 b) 4 = b := by
    simpa [word32OfBytesLE, leBytes32] using AtomSep.Pure.word32OfBytesLE_leBytes32 b
  simp only [word64OfBytesLE, Nat.zero_add, h0, h4]

theorem w64_lo_u32_pair (a b : BitVec 32) :
    BitVec.truncate 32 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0) = a := by
  rw [word64OfBytesLE_u32_pair]; bv_solve

theorem w64_hi_u32_pair (a b : BitVec 32) :
    BitVec.truncate 32 (word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 >>> 32) = b := by
  rw [word64OfBytesLE_u32_pair]; bv_solve

theorem pack_u32_pair_le64 (a b : BitVec 32) :
    leBytes64 (a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32)) = leBytes32 a ++ leBytes32 b := by
  have heq : a.zeroExtend 64 ||| (b.zeroExtend 64 <<< 32) =
      word64OfBytesLE (leBytes32 a ++ leBytes32 b) 0 := by
    rw [word64OfBytesLE_u32_pair]; bv_solve
  rw [heq]
  exact AtomSep.Pure.leBytes64_word64OfBytesLE (xs := leBytes32 a ++ leBytes32 b) (off := 0) (by simp [leBytes32])

theorem pksm_select_optU32 (opt : Option (BitVec 32)) (val : BitVec 32)
    (hv : ∀ v, opt = some v → val = v) :
    (if ((optU32Tag opt &&& 1#32) != 0#32) = true then val else 0#32) = opt.getD 0#32 := by
  cases opt with
  | none => rfl
  | some v => simp [optU32Tag, hv v rfl]

/-! ## 2. Cleanup, Peek, & Slice Separation Helpers -/

theorem elim_pksmCleanup {block : BitVec 64 → Nat → SepProp} (capW ptrW : BitVec 64) {F G : SepProp}
    (h0 : capW = vecNoneNicheWord ∨ capW = 0#64 → F ⊢ G)
    (hpos : ∀ cap : Nat, 1 ≤ cap → cap < 2 ^ 63 → capW = BitVec.ofNat 64 cap →
      ptrW ≠ 0#64 → ptrW.toNat + cap ≤ 2 ^ 64 → (ptsToUninit ptrW cap ∗ block ptrW cap ∗ F) ⊢ G) :
    (CleanupVecOwn block capW ptrW ∗ F) ⊢ G := by
  unfold CleanupVecOwn; rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocCap => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hcap => ?_
  rcases hcap with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbd⟩
  · simp only [↓reduceIte]; exact Entails.trans (by sep_perm) (h0 hz)
  · have hne0 : allocCap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]; exact Entails.trans (by sep_perm) (hpos allocCap h1 h63 rfl hnz hbd)

theorem elim_pksmSomeCleanup {block : BitVec 64 → Nat → SepProp} (capW ptrW : BitVec 64) {F G : SepProp}
    (h0 : capW = 0#64 → F ⊢ G)
    (hpos : ∀ cap : Nat, 1 ≤ cap → cap < 2 ^ 63 → capW = BitVec.ofNat 64 cap →
      ptrW ≠ 0#64 → ptrW.toNat + cap ≤ 2 ^ 64 → (ptsToUninit ptrW cap ∗ block ptrW cap ∗ F) ⊢ G) :
    (SomeCleanupVecOwn block capW ptrW ∗ F) ⊢ G := by
  unfold SomeCleanupVecOwn; rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocCap => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hcap => ?_
  rcases hcap with ⟨rfl, rfl⟩ | ⟨h1, h63, rfl, hnz, hbd⟩
  · simp only [↓reduceIte]; exact Entails.trans (by sep_perm) (h0 rfl)
  · have hne0 : allocCap ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]; exact Entails.trans (by sep_perm) (hpos allocCap h1 h63 rfl hnz hbd)

theorem curve_err_tag_peek (p : BitVec 64) (err : SignalProtocolError)
    (hsh : err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n)) :
    CurvePubKeyResultOwn p .full (.error err) ⊢
      ptsToU8 p .full 1#8 ∗ (ptsToU8 p .full 1#8 -∗ CurvePubKeyResultOwn p .full (.error err)) := by
  rcases hsh with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩ <;>
  · dsimp only [CurvePubKeyResultOwn]
    refine sepExists_elim fun p7 => sepExists_elim fun tail => pure_sepConj_elim_left fun hp => ?_
    refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro ?_))
    refine Entails.trans ?_ (sepExists_intro _ p7)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left hp (by sep_perm)

theorem slice_split_first {slicePtr : BitVec 64} {dq : Dfrac} {vb : BitVec 8} {protoBs : List (BitVec 8)}
    (hbd : slicePtr.toNat + (vb :: protoBs).length ≤ 2 ^ 64) :
    ptsTo slicePtr dq (vb :: protoBs) =
      (ptsTo slicePtr dq [vb] ∗ ptsTo (slicePtr + 1#64) dq protoBs) := by
  have h := ptsTo_append (addr := slicePtr) (dq := dq) (bs1 := [vb]) (bs2 := protoBs)
    (by simp only [List.length_cons, List.length_nil] at hbd ⊢; omega)
  rwa [show ([vb] : List (BitVec 8)).length = 1 from rfl] at h

theorem pack_pksm_empty_proto_fields (block : BitVec 64 → Nat → SepProp) {ab0 : BitVec 64}
    {tKct tBk tIk tMsg tReg tPk tSid tKpk : List (BitVec 8)}
    (hab0 : ab0.toNat + 496 ≤ 2 ^ 64)
    (htKct : tKct.length = 16) (htBk : tBk.length = 16) (htIk : tIk.length = 16) (htMsg : tMsg.length = 16)
    (htReg : tReg.length = 4) (htPk : tPk.length = 4) (htSid : tSid.length = 4) (htKpk : tKpk.length = 4) :
    (ptsToU64 (ab0 + 0x128#64) .full 0xffffffffffffffff#64 ∗ ptsTo (ab0 + 0x130#64) .full tKct ∗
     ptsToU64 (ab0 + 0x140#64) .full 0xffffffffffffffff#64 ∗ ptsTo (ab0 + 0x148#64) .full tBk ∗
     ptsToU64 (ab0 + 0x158#64) .full 0xffffffffffffffff#64 ∗ ptsTo (ab0 + 0x160#64) .full tIk ∗
     ptsToU64 (ab0 + 0x170#64) .full 0xffffffffffffffff#64 ∗ ptsTo (ab0 + 0x178#64) .full tMsg ∗
     ptsToU32 (ab0 + 0x188#64) .full 0#32 ∗ ptsTo (ab0 + 0x18c#64) .full tReg ∗
     ptsToU32 (ab0 + 0x190#64) .full 0#32 ∗ ptsTo (ab0 + 0x194#64) .full tPk ∗
     ptsToU32 (ab0 + 0x198#64) .full 0#32 ∗ ptsTo (ab0 + 0x19c#64) .full tSid ∗
     ptsToU32 (ab0 + 0x1a0#64) .full 0#32 ∗ ptsTo (ab0 + 0x1a4#64) .full tKpk) ⊢
      PksmProtoFieldsOwn block ab0 emptyProto := by
  unfold PksmProtoFieldsOwn; dsimp only [emptyProto]
  have h1 := pack_optVecU8_none block (slot := ab0 + 0x128#64) (add_off_bd (tot := 496) hab0 (by omega)) htKct
  have h2 := pack_optVecU8_none block (slot := ab0 + 0x140#64) (add_off_bd (tot := 496) hab0 (by omega)) htBk
  have h3 := pack_optVecU8_none block (slot := ab0 + 0x158#64) (add_off_bd (tot := 496) hab0 (by omega)) htIk
  have h4 := pack_optVecU8_none block (slot := ab0 + 0x170#64) (add_off_bd (tot := 496) hab0 (by omega)) htMsg
  have h5 := pack_optU32_none (slot := ab0 + 0x188#64) (add_off_bd (tot := 496) hab0 (by omega)) htReg
  have h6 := pack_optU32_none (slot := ab0 + 0x190#64) (add_off_bd (tot := 496) hab0 (by omega)) htPk
  have h7 := pack_optU32_none (slot := ab0 + 0x198#64) (add_off_bd (tot := 496) hab0 (by omega)) htSid
  have h8 := pack_optU32_none (slot := ab0 + 0x1a0#64) (add_off_bd (tot := 496) hab0 (by omega)) htKpk
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  dsimp only [vecNoneNicheWord, ptsToU64, ptsToU32] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  sep_rw [h1, h2, h3, h4, h5, h6, h7, h8]; sep_frame

/-! ## 3. 248-Byte `sretPtr` Splits & Packers -/

private theorem ptsTo_split_prefix {a : BitVec 64} {bs : List (BitVec 8)} {m n : Nat}
    (hl : bs.length = m + n) (hbd : m + n ≤ 2 ^ 64 := by decide +kernel) :
    ptsTo a .full bs = (ptsTo a .full (bs.take m) ∗ ptsTo (a + BitVec.ofNat 64 m) .full (bs.drop m)) := by
  have heq : bs = bs.take m ++ bs.drop m := (List.take_append_drop m bs).symm
  have h1 := ptsTo_append (addr := a) (dq := .full) (bs1 := bs.take m) (bs2 := bs.drop m)
    (by simp [hl]; exact hbd)
  rw [← heq, List.length_take, Nat.min_eq_left (by omega)] at h1
  exact h1

theorem sret248_split_err0 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsTo (sretPtr + 0x18#64) .full ((sretBs.drop 24).take 32) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 16) (n := 232) hl,
      ptsTo_split_prefix (bs := sretBs.drop 16) (m := 8) (n := 224) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 16).drop 8) (m := 32) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _))

theorem sret248_split_err1 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
        ptsTo (sretPtr + 0x11#64) .full ((sretBs.drop 17).take 39) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 16) (n := 232) hl,
      ptsTo_split_prefix (bs := sretBs.drop 16) (m := 1) (n := 231) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 16).drop 1) (m := 39) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _))

theorem sret248_split_err16 {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsTo (sretPtr + 0x10#64) .full (sretBs.drop 16)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 16) (n := 232) hl]
  exact bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _)

theorem sret248_split_err_str {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsToUninit (sretPtr + 0x18#64) 8 ∗ ptsToUninit (sretPtr + 0x20#64) 8 ∗
        ptsToUninit (sretPtr + 0x28#64) 1 ∗
        ptsTo (sretPtr + 0x29#64) .full ((sretBs.drop 41).take 15) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 16) (n := 232) hl,
      ptsTo_split_prefix (bs := sretBs.drop 16) (m := 8) (n := 224) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 16).drop 8) (m := 8) (n := 216) (by simp [hl]),
      ptsTo_split_prefix (bs := ((sretBs.drop 16).drop 8).drop 8) (m := 8) (n := 208) (by simp [hl]),
      ptsTo_split_prefix (bs := (((sretBs.drop 16).drop 8).drop 8).drop 8) (m := 1) (n := 207) (by simp [hl]),
      ptsTo_split_prefix (bs := ((((sretBs.drop 16).drop 8).drop 8).drop 8).drop 1) (m := 15) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl]))
      (bupd_pair_local (bupd_u (by simp [hl]))
        (bupd_pair_local (bupd_u (by simp [hl]))
          (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _)))))

theorem sret248_split_deser_err {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 0x10#64) 8 ∗
        ptsTo (sretPtr + 0x18#64) .full ((sretBs.drop 24).take 32) ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 8) (n := 240) hl,
      ptsTo_split_prefix (bs := sretBs.drop 8) (m := 8) (n := 232) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 8).drop 8) (m := 8) (n := 224) (by simp [hl]),
      ptsTo_split_prefix (bs := ((sretBs.drop 8).drop 8).drop 8) (m := 32) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl]))
      (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _)))

theorem sret248_split_ik_err {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
        ptsToUninit (sretPtr + 0x10#64) 16 ∗ ptsToUninit (sretPtr + 0x20#64) 16 ∗
        ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 8) (n := 240) hl,
      ptsTo_split_prefix (bs := sretBs.drop 8) (m := 8) (n := 232) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 8).drop 8) (m := 16) (n := 216) (by simp [hl]),
      ptsTo_split_prefix (bs := ((sretBs.drop 8).drop 8).drop 16) (m := 16) (n := 200) (by simp [hl]),
      ptsTo_split_prefix (bs := (((sretBs.drop 8).drop 8).drop 16).drop 16) (m := 8) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl]))
      (bupd_pair_local (bupd_u (by simp [hl]))
        (bupd_pair_local (bupd_u (by simp [hl]))
          (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _)))))

theorem sret248_split_sm_err {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗
        ptsToUninit (sretPtr + 0x18#64) 16 ∗ ptsToUninit (sretPtr + 0x28#64) 16 ∗
        ptsTo (sretPtr + 0x38#64) .full (sretBs.drop 56)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 8) (n := 240) hl,
      ptsTo_split_prefix (bs := sretBs.drop 8) (m := 16) (n := 224) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 8).drop 16) (m := 16) (n := 208) (by simp [hl]),
      ptsTo_split_prefix (bs := ((sretBs.drop 8).drop 16).drop 16) (m := 16) (n := 192) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  exact bupd_pair_local (bupd_u (by simp [hl]))
    (bupd_pair_local (bupd_u (by simp [hl]))
      (bupd_pair_local (bupd_u (by simp [hl]))
        (bupd_pair_local (bupd_u (by simp [hl])) (bupd_intro _))))

theorem sret248_split_ok {sretPtr : BitVec 64} {sretBs : List (BitVec 8)} (hl : sretBs.length = 248) :
    ptsTo sretPtr .full sretBs ⊢
      |==> (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗
        ptsToUninit (sretPtr + 0x28#64) 16 ∗ ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗
        ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 16 ∗ ptsToUninit (sretPtr + 0x78#64) 8 ∗
        ptsToUninit (sretPtr + 0x80#64) 8 ∗ ptsToUninit (sretPtr + 0x88#64) 8 ∗
        ptsToUninit (sretPtr + 0x90#64) 8 ∗ ptsToUninit (sretPtr + 0x98#64) 8 ∗
        ptsToUninit (sretPtr + 0xa0#64) 4 ∗ ptsTo (sretPtr + 0xa4#64) .full ((sretBs.drop 164).take 4) ∗
        ptsToUninit (sretPtr + 0xa8#64) 4 ∗ ptsToUninit (sretPtr + 0xac#64) 3 ∗
        ptsToUninit (sretPtr + 0xaf#64) 1 ∗ ptsToUninit (sretPtr + 0xb0#64) 1 ∗
        ptsToUninit (sretPtr + 0xb1#64) 4 ∗ ptsToUninit (sretPtr + 0xb5#64) 2 ∗
        ptsToUninit (sretPtr + 0xb7#64) 8 ∗ ptsToUninit (sretPtr + 0xbf#64) 8 ∗
        ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗
        ptsToUninit (sretPtr + 0xd8#64) 16 ∗ ptsToUninit (sretPtr + 0xe8#64) 8 ∗
        ptsToUninit (sretPtr + 0xf0#64) 1 ∗ ptsTo (sretPtr + 0xf1#64) .full (sretBs.drop 241)) := by
  rw [ptsTo_split_prefix (bs := sretBs) (m := 164) (n := 84) hl,
      ptsTo_split_prefix (bs := sretBs.drop 164) (m := 4) (n := 80) (by simp [hl]),
      ptsTo_split_prefix (bs := (sretBs.drop 164).drop 4) (m := 73) (n := 7) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  have h164 : ptsToUninit sretPtr 164 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 0x08#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 16 ∗
       ptsToUninit (sretPtr + 0x28#64) 16 ∗ ptsToUninit (sretPtr + 0x38#64) 16 ∗ ptsToUninit (sretPtr + 0x48#64) 16 ∗
       ptsToUninit (sretPtr + 0x58#64) 16 ∗ ptsToUninit (sretPtr + 0x68#64) 16 ∗ ptsToUninit (sretPtr + 0x78#64) 8 ∗
       ptsToUninit (sretPtr + 0x80#64) 8 ∗ ptsToUninit (sretPtr + 0x88#64) 8 ∗
       ptsToUninit (sretPtr + 0x90#64) 8 ∗ ptsToUninit (sretPtr + 0x98#64) 8 ∗
       ptsToUninit (sretPtr + 0xa0#64) 4) := by
    rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 156) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 140) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64 + 16#64) (m := 16) (n := 124) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64) (m := 16) (n := 108) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 92) (by decide),
        ptsToUninit_add (addr := sretPtr + 8#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 76) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := sretPtr + 0x58#64) (m := 16) (n := 60) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64) (m := 16) (n := 44) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64) (m := 8) (n := 36) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64) (m := 8) (n := 28) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 8#64) (m := 8) (n := 20) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 12) (by decide),
        ptsToUninit_add (addr := sretPtr + 0x58#64 + 16#64 + 16#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h73 : ptsToUninit (sretPtr + 0xa8#64) 73 =
      (ptsToUninit (sretPtr + 0xa8#64) 4 ∗ ptsToUninit (sretPtr + 0xac#64) 3 ∗
       ptsToUninit (sretPtr + 0xaf#64) 1 ∗ ptsToUninit (sretPtr + 0xb0#64) 1 ∗
       ptsToUninit (sretPtr + 0xb1#64) 4 ∗ ptsToUninit (sretPtr + 0xb5#64) 2 ∗
       ptsToUninit (sretPtr + 0xb7#64) 8 ∗ ptsToUninit (sretPtr + 0xbf#64) 8 ∗
       ptsToUninit (sretPtr + 0xc7#64) 1 ∗ ptsToUninit (sretPtr + 0xc8#64) 16 ∗
       ptsToUninit (sretPtr + 0xd8#64) 16 ∗ ptsToUninit (sretPtr + 0xe8#64) 8 ∗
       ptsToUninit (sretPtr + 0xf0#64) 1) := by
    rw [ptsToUninit_add (addr := sretPtr + 0xa8#64) (m := 4) (n := 69) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xa8#64 + 4#64) (m := 3) (n := 66) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xa8#64 + 4#64 + 3#64) (m := 1) (n := 65) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xa8#64 + 4#64 + 3#64 + 1#64) (m := 1) (n := 64) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xa8#64 + 4#64 + 3#64 + 1#64 + 1#64) (m := 4) (n := 60) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xa8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64) (m := 2) (n := 58) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_add (addr := sretPtr + 0xb7#64) (m := 8) (n := 50) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xb7#64 + 8#64) (m := 8) (n := 42) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xb7#64 + 8#64 + 8#64) (m := 1) (n := 41) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xb7#64 + 8#64 + 8#64 + 1#64) (m := 16) (n := 25) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xb7#64 + 8#64 + 8#64 + 1#64 + 16#64) (m := 16) (n := 9) (by decide),
        ptsToUninit_add (addr := sretPtr + 0xb7#64 + 8#64 + 8#64 + 1#64 + 16#64 + 16#64) (m := 8) (n := 1) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (bupd_pair_local (bupd_u (n := 164) (by simp [hl]))
    (bupd_pair_local (bupd_intro _) (bupd_pair_local (bupd_u (n := 73) (by simp [hl])) (bupd_intro _)))) (bupd_mono ?_)
  rw [h164, h73]; sep_perm

theorem pack_sret248_copy_q0 (block : BitVec 64 → Nat → SepProp) {sretPtr : BitVec 64}
    {tag : Nat} {payloadK tailRest tail192 : List (BitVec 8)}
    (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (h40 : payloadK.length + tailRest.length = 40) (ht192 : tail192.length = 192) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)) ∗
     ptsTo (sretPtr + 0x10#64) .full payloadK ∗
     ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest ∗
     ptsTo (sretPtr + 0x38#64) .full tail192) ⊢
      PreKeySignalMessageOptOwn block sretPtr none := by
  have h128 : leBytes128 (word128OfBytesLE
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by simp [leBytes64])
  rw [h128, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  have hj := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full) (bs1 := payloadK) (bs2 := tailRest)
    (by omega)).symm
  refine Entails.trans (by dsimp only [ptsToU64]; sep_rw [Entails.of_eq hj]; sep_perm)
    (pksmOptNone_of_copyTag block sretPtr tag (payloadK ++ tailRest) tail192 hsret hcopy
      (by simp [h40]) ht192)

theorem pack_sret248_copy2_tail232 (block : BitVec 64 → Nat → SepProp) {sretPtr : BitVec 64}
    {tail232 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64) (ht : tail232.length = 232) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) 0)) ∗
     ptsTo (sretPtr + 0x10#64) .full tail232) ⊢
      PreKeySignalMessageOptOwn block sretPtr none := by
  have hsp : ptsTo (sretPtr + 0x10#64) .full tail232 =
      (ptsTo (sretPtr + 0x10#64) .full (tail232.take 40) ∗
       ptsTo (sretPtr + 0x38#64) .full (tail232.drop 40)) := by
    have h := ptsTo_split_prefix (a := sretPtr + 0x10#64) (bs := tail232) (m := 40) (n := 192) ht
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  rw [hsp]
  have h128 : leBytes128 (word128OfBytesLE
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64)) 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 2#64) :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by simp [leBytes64])
  rw [h128, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  exact Entails.trans (by dsimp only [ptsToU64]; sep_perm)
    (pksmOptNone_of_copyTag block sretPtr 2 (tail232.take 40) (tail232.drop 40) hsret (by decide)
      (by simp [ht]) (by simp [ht]))

theorem pack_sret248_str24 (block : BitVec 64 → Nat → SepProp) {sretPtr bufPtr : BitVec 64}
    {strBs tail15 tail192 : List (BitVec 8)} (hsret : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hstr_pos : 1 ≤ strBs.length) (hstr63 : strBs.length < 2 ^ 63)
    (hnz : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + strBs.length ≤ 2 ^ 64)
    (ht15 : tail15.length = 15) (ht192 : tail192.length = 192) :
    (ptsTo sretPtr .full (leBytes128 (word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) 0)) ∗
     ptsToU64 (sretPtr + 0x10#64) .full (BitVec.ofNat 64 strBs.length) ∗
     ptsToU64 (sretPtr + 0x18#64) .full bufPtr ∗
     ptsToU64 (sretPtr + 0x20#64) .full (BitVec.ofNat 64 strBs.length) ∗
     ptsToU8 (sretPtr + 0x28#64) .full 3#8 ∗ ptsTo (sretPtr + 0x29#64) .full tail15 ∗
     ptsTo (sretPtr + 0x38#64) .full tail192 ∗
     ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢
      PreKeySignalMessageOptOwn block sretPtr none := by
  have h128 : leBytes128 (word128OfBytesLE
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64)) 0) =
      leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + 24#64) :=
    AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by simp [leBytes64])
  rw [h128, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  have h28 : (ptsToU8 (sretPtr + 0x28#64) .full 3#8 ∗ ptsTo (sretPtr + 0x29#64) .full tail15) =
      ptsTo (sretPtr + 40#64) .full (3#8 :: tail15) := by
    have h := (ptsTo_append (addr := sretPtr + 0x28#64) (dq := .full) (bs1 := [3#8]) (bs2 := tail15)
      (by simp [ht15])).symm
    rwa [show ([3#8] : List (BitVec 8)).length = 1 from rfl,
         show (sretPtr + 0x28#64) + 1#64 = sretPtr + 0x29#64 by bv_omega] at h
  have hvec : (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗
      ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗
      ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ⊢
      RustVecU8Own block (sretPtr + 16#64) .full strBs := by
    dsimp only [RustVecU8Own]
    let V : Nat → BitVec 64 → SepProp := fun c p =>
      ⌜(sretPtr + 16#64).toNat + 24 ≤ 2 ^ 64 ∧ strBs.length ≤ c ∧ c < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + c ≤ 2 ^ 64⌝ ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 c) ∗ ptsToU64 ((sretPtr + 16#64) + 8#64) .full p ∗
      ptsToU64 ((sretPtr + 16#64) + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗
      (if c = 0 then emp else ptsTo p .full strBs ∗
        (if (Dfrac.full : Dfrac) = .full then ptsToUninit (p + BitVec.ofNat 64 strBs.length) (c - strBs.length) ∗ block p c else emp))
    refine Entails.trans ?_ (Entails.trans (sepExists_intro (V strBs.length) bufPtr)
      (sepExists_intro (fun c => sepExists (V c)) strBs.length))
    dsimp only [V]; simp only [show ¬(strBs.length = 0) by omega, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    rw [show (sretPtr + 16#64) + 8#64 = sretPtr + 24#64 by bv_omega,
        show (sretPtr + 16#64) + 16#64 = sretPtr + 32#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨add_off_bd (tot := 248) hsret (by omega), Nat.le_refl _, hstr63, hnz, hbnd⟩
      (by sep_frame)
  refine Entails.trans (show _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗
      ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 24#64) ∗
      (ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 strBs.length) ∗
       ptsToU64 (sretPtr + 24#64) .full bufPtr ∗
       ptsToU64 (sretPtr + 32#64) .full (BitVec.ofNat 64 strBs.length) ∗
       ptsTo bufPtr .full strBs ∗ block bufPtr strBs.length) ∗
      (ptsToU8 (sretPtr + 0x28#64) .full 3#8 ∗ ptsTo (sretPtr + 0x29#64) .full tail15) ∗
      ptsTo (sretPtr + 0x38#64) .full tail192 by dsimp only [ptsToU64]; sep_perm) ?_
  rw [h28]; sep_rw [hvec]
  exact Entails.trans (by sep_perm)
    (pksmOptNone_of_string24 block sretPtr strBs (3#8 :: tail15) tail192 hsret (by simp [ht15]) ht192)

theorem pksm_b148_overlap54_bupd (r0 : BitVec 64) (bs16 : List (BitVec 8)) (h16 : bs16.length = 16) :
    (ptsTo (r0 + 32#64) .full bs16 ∗ ptsToUninit (r0 + 48#64) 6) ⊢
      |==> (ptsTo (r0 + 32#64) .full (bs16.take 14) ∗ ptsToUninit (r0 + 46#64) 8) := by
  have hsp := ptsTo_split_prefix (a := r0 + 32#64) (bs := bs16) (m := 14) (n := 2) h16
  rw [hsp, show (r0 + 32#64) + 14#64 = r0 + 46#64 by bv_omega]
  refine Entails.trans (by sep_perm)
    (Entails.trans (bupd_pair_local (bupd_intro (ptsTo (r0 + 32#64) .full (bs16.take 14)))
      (bupd_join_u (bupd_u (a := r0 + 46#64) (bs := bs16.drop 14) (n := 2) (by simp [h16]))
        (bupd_intro (ptsToUninit (r0 + 48#64) 6)))) (bupd_mono (by sep_perm)))

theorem pksm_b143_pack_baseKey (p : BitVec 64) (pk : PublicKey)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8)
    (hp32 : p.toNat + 32 ≤ 2 ^ 64)
    (hbs : pk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]) :
    (ptsTo p .full [b0, b1, b2] ∗
     ptsToU32 (p + 3#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0) ∗
     ptsToU8 (p + 7#64) .full b7 ∗ ptsToU8 (p + 8#64) .full b8 ∗
     ptsToU32 (p + 9#64) .full (word32OfBytesLE [b9, b10, b11, b12] 0) ∗
     ptsToU16 (p + 13#64) .full (word16OfBytesLE [b13, b14] 0) ∗
     ptsToU64 (p + 15#64) .full (word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0) ∗
     ptsToU64 (p + 23#64) .full (word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0) ∗
     ptsToU8 (p + 31#64) .full b31) ⊢ PublicKeyAt p .full pk := by
  dsimp only [ptsToU64, ptsToU32, ptsToU16, ptsToU8]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp),
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b9, b10, b11, b12]) (off := 0) (by simp),
      AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b13, b14]) (off := 0) (by simp),
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b15, b16, b17, b18, b19, b20, b21, b22]) (off := 0) (by simp),
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b23, b24, b25, b26, b27, b28, b29, b30]) (off := 0) (by simp)]
  exact pack_baseKey_32 p pk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
    b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 hp32 hbs

/-! ## 4. 496-Byte `ab 0` Stack-Frame Split & Reclaim Helpers -/

theorem ab0_split_b6 (ab0 : BitVec 64) :
    ptsToUninit ab0 496 =
      (ptsToUninit ab0 280 ∗ ptsToUninit (ab0 + 0x118#64) 8 ∗ ptsToUninit (ab0 + 0x120#64) 8 ∗
       ptsToUninit (ab0 + 0x128#64) 8 ∗ ptsToUninit (ab0 + 0x130#64) 16 ∗
       ptsToUninit (ab0 + 0x140#64) 8 ∗ ptsToUninit (ab0 + 0x148#64) 16 ∗
       ptsToUninit (ab0 + 0x158#64) 8 ∗ ptsToUninit (ab0 + 0x160#64) 16 ∗
       ptsToUninit (ab0 + 0x170#64) 8 ∗ ptsToUninit (ab0 + 0x178#64) 16 ∗
       ptsToUninit (ab0 + 0x188#64) 4 ∗ ptsToUninit (ab0 + 0x18c#64) 4 ∗
       ptsToUninit (ab0 + 0x190#64) 4 ∗ ptsToUninit (ab0 + 0x194#64) 4 ∗
       ptsToUninit (ab0 + 0x198#64) 4 ∗ ptsToUninit (ab0 + 0x19c#64) 4 ∗
       ptsToUninit (ab0 + 0x1a0#64) 4 ∗ ptsToUninit (ab0 + 0x1a4#64) 4 ∗
       ptsToUninit (ab0 + 0x1a8#64) 8 ∗ ptsToUninit (ab0 + 0x1b0#64) 64) := by
  rw [ptsToUninit_add (addr := ab0) (m := 280) (n := 216) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64) (m := 8) (n := 208) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64 + 8#64) (m := 8) (n := 200) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64 + 8#64 + 8#64) (m := 8) (n := 192) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64 + 8#64 + 8#64 + 8#64) (m := 16) (n := 176) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64 + 8#64 + 8#64 + 8#64 + 16#64) (m := 8) (n := 168) (by decide),
      ptsToUninit_add (addr := ab0 + 280#64 + 8#64 + 8#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 152) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := ab0 + 0x158#64) (m := 8) (n := 144) (by decide),
      ptsToUninit_add (addr := ab0 + 0x158#64 + 8#64) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := ab0 + 0x158#64 + 8#64 + 16#64) (m := 8) (n := 120) (by decide),
      ptsToUninit_add (addr := ab0 + 0x158#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := ab0 + 0x158#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := ab0 + 0x158#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64) (m := 4) (n := 96) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := ab0 + 0x190#64) (m := 4) (n := 92) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64) (m := 4) (n := 88) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64 + 4#64) (m := 4) (n := 84) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 80) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 76) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 72) (by decide),
      ptsToUninit_add (addr := ab0 + 0x190#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 8) (n := 64) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_reclaim_b83_tail (ab0 c0 p0 l0 c1 p1 l1 c2 p2 l2 c3 p3 l3 : BitVec 64)
    (u0 v0 u1 v1 u2 v2 u3 v3 : BitVec 32) :
    (ptsToU64 (ab0 + 0x128#64) .full c0 ∗ ptsToU64 (ab0 + 0x130#64) .full p0 ∗ ptsToU64 (ab0 + 0x138#64) .full l0 ∗
     ptsToU64 (ab0 + 0x140#64) .full c1 ∗ ptsToU64 (ab0 + 0x148#64) .full p1 ∗ ptsToU64 (ab0 + 0x150#64) .full l1 ∗
     ptsToU64 (ab0 + 0x158#64) .full c2 ∗ ptsToU64 (ab0 + 0x160#64) .full p2 ∗ ptsToU64 (ab0 + 0x168#64) .full l2 ∗
     ptsToU64 (ab0 + 0x170#64) .full c3 ∗ ptsToU64 (ab0 + 0x178#64) .full p3 ∗ ptsToU64 (ab0 + 0x180#64) .full l3 ∗
     ptsToU32 (ab0 + 0x188#64) .full u0 ∗ ptsToU32 (ab0 + 0x18c#64) .full v0 ∗
     ptsToU32 (ab0 + 0x190#64) .full u1 ∗ ptsToU32 (ab0 + 0x194#64) .full v1 ∗
     ptsToU32 (ab0 + 0x198#64) .full u2 ∗ ptsToU32 (ab0 + 0x19c#64) .full v2 ∗
     ptsToU32 (ab0 + 0x1a0#64) .full u3 ∗ ptsToU32 (ab0 + 0x1a4#64) .full v3 ∗
     ptsToUninit (ab0 + 0x1a8#64) 72) ⊢ |==> ptsToUninit (ab0 + 0x128#64) 200 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x128#64) c0 p0 l0)
      (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x140#64) c1 p1 l1)
        (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x158#64) c2 p2 l2)
          (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x170#64) c3 p3 l3)
            (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x188#64) u0) (bupd_u32 (ab0 + 0x18c#64) v0))
              (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x190#64) u1) (bupd_u32 (ab0 + 0x194#64) v1))
                (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x198#64) u2) (bupd_u32 (ab0 + 0x19c#64) v2))
                  (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x1a0#64) u3) (bupd_u32 (ab0 + 0x1a4#64) v3))
                    (bupd_intro (ptsToUninit (ab0 + 0x1a8#64) 72))))))))))

theorem ab0_reclaim_b97_tail (ab0 p0 l0 c1 p1 l1 c2 p2 l2 c3 p3 l3 : BitVec 64)
    (u0 v0 u1 v1 u2 v2 u3 v3 : BitVec 32) :
    (ptsToU64 (ab0 + 0x130#64) .full p0 ∗ ptsToU64 (ab0 + 0x138#64) .full l0 ∗
     ptsToU64 (ab0 + 0x140#64) .full c1 ∗ ptsToU64 (ab0 + 0x148#64) .full p1 ∗ ptsToU64 (ab0 + 0x150#64) .full l1 ∗
     ptsToU64 (ab0 + 0x158#64) .full c2 ∗ ptsToU64 (ab0 + 0x160#64) .full p2 ∗ ptsToU64 (ab0 + 0x168#64) .full l2 ∗
     ptsToU64 (ab0 + 0x170#64) .full c3 ∗ ptsToU64 (ab0 + 0x178#64) .full p3 ∗ ptsToU64 (ab0 + 0x180#64) .full l3 ∗
     ptsTo (ab0 + 0x188#64) .full (leBytes32 u0 ++ leBytes32 v0) ∗
     ptsTo (ab0 + 0x190#64) .full (leBytes32 u1 ++ leBytes32 v1) ∗
     ptsTo (ab0 + 0x198#64) .full (leBytes32 u2 ++ leBytes32 v2) ∗
     ptsTo (ab0 + 0x1a0#64) .full (leBytes32 u3 ++ leBytes32 v3) ∗
     ptsToUninit (ab0 + 0x1a8#64) 72) ⊢ |==> ptsToUninit (ab0 + 0x130#64) 192 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_join_u (bupd_u64 (ab0 + 0x130#64) p0) (bupd_u64 (ab0 + 0x138#64) l0))
      (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x140#64) c1 p1 l1)
        (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x158#64) c2 p2 l2)
          (bupd_join_u (ab0_hdr3_bupd (ab0 + 0x170#64) c3 p3 l3)
            (bupd_join_u (bupd_u (a := ab0 + 0x188#64) (bs := leBytes32 u0 ++ leBytes32 v0) (n := 8) (by simp [leBytes32]))
              (bupd_join_u (bupd_u (a := ab0 + 0x190#64) (bs := leBytes32 u1 ++ leBytes32 v1) (n := 8) (by simp [leBytes32]))
                (bupd_join_u (bupd_u (a := ab0 + 0x198#64) (bs := leBytes32 u2 ++ leBytes32 v2) (n := 8) (by simp [leBytes32]))
                  (bupd_join_u (bupd_u (a := ab0 + 0x1a0#64) (bs := leBytes32 u3 ++ leBytes32 v3) (n := 8) (by simp [leBytes32]))
                    (bupd_intro (ptsToUninit (ab0 + 0x1a8#64) 72))))))))))

theorem ab0_reclaim_80_88 (ab0 ptrBk ptrMsg : BitVec 64) :
    (ptsToUninit ab0 80 ∗ ptsToU64 (ab0 + 0x50#64) .full ptrBk ∗
     ptsToU64 (ab0 + 0x58#64) .full ptrMsg ∗ ptsToUninit (ab0 + 0x60#64) 400) ⊢
      |==> ptsToUninit ab0 496 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit ab0 80))
      (bupd_join_u (bupd_u64 (ab0 + 0x50#64) ptrBk)
        (bupd_join_u (bupd_u64 (ab0 + 0x58#64) ptrMsg) (bupd_intro (ptsToUninit (ab0 + 0x60#64) 400)))))

theorem ab0_reclaim_80 (ab0 ptrBk : BitVec 64) :
    (ptsToUninit ab0 80 ∗ ptsToU64 (ab0 + 0x50#64) .full ptrBk ∗ ptsToUninit (ab0 + 0x58#64) 408) ⊢
      |==> ptsToUninit ab0 496 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit ab0 80))
      (bupd_join_u (bupd_u64 (ab0 + 0x50#64) ptrBk) (bupd_intro (ptsToUninit (ab0 + 0x58#64) 408))))

theorem ab0_reclaim_88 (ab0 ptrMsg : BitVec 64) :
    (ptsToU64 (ab0 + 0x58#64) .full ptrMsg ∗ ptsToUninit (ab0 + 0x60#64) 400) ⊢
      |==> ptsToUninit (ab0 + 0x58#64) 408 :=
  bupd_join_u (bupd_u64 (ab0 + 0x58#64) ptrMsg) (bupd_intro (ptsToUninit (ab0 + 0x60#64) 400))

theorem ab0_split_b98_head (ab0 : BitVec 64) :
    ptsToUninit ab0 296 =
      (ptsToUninit ab0 16 ∗ ptsToUninit (ab0 + 0x10#64) 4 ∗ ptsToUninit (ab0 + 0x14#64) 4 ∗
       ptsToUninit (ab0 + 0x18#64) 4 ∗ ptsToUninit (ab0 + 0x1c#64) 4 ∗
       ptsToUninit (ab0 + 0x20#64) 8 ∗ ptsToUninit (ab0 + 0x28#64) 8 ∗
       ptsToUninit (ab0 + 0x30#64) 4 ∗ ptsToUninit (ab0 + 0x34#64) 4 ∗
       ptsToUninit (ab0 + 0x38#64) 8 ∗ ptsToUninit (ab0 + 0x40#64) 4 ∗
       ptsToUninit (ab0 + 0x44#64) 4 ∗ ptsToUninit (ab0 + 0x48#64) 8 ∗
       ptsToUninit (ab0 + 0x50#64) 8 ∗ ptsToUninit (ab0 + 0x58#64) 8 ∗
       ptsToUninit (ab0 + 0x60#64) 200) := by
  rw [ptsToUninit_add (addr := ab0) (m := 16) (n := 280) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64) (m := 4) (n := 276) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64 + 4#64) (m := 4) (n := 272) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64 + 4#64 + 4#64) (m := 4) (n := 268) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 264) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64 + 4#64 + 4#64 + 4#64 + 4#64) (m := 8) (n := 256) (by decide),
      ptsToUninit_add (addr := ab0 + 16#64 + 4#64 + 4#64 + 4#64 + 4#64 + 8#64) (m := 8) (n := 248) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [ptsToUninit_add (addr := ab0 + 0x30#64) (m := 4) (n := 244) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64) (m := 4) (n := 240) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64) (m := 8) (n := 232) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64 + 8#64) (m := 4) (n := 228) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64 + 8#64 + 4#64) (m := 4) (n := 224) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64 + 8#64 + 4#64 + 4#64) (m := 8) (n := 216) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64 + 8#64 + 4#64 + 4#64 + 8#64) (m := 8) (n := 208) (by decide),
      ptsToUninit_add (addr := ab0 + 0x30#64 + 4#64 + 4#64 + 8#64 + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 200) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_reclaim_b98_head (ab0 : BitVec 64) (w10 w14 w18 w1c w30 w34 w44 : BitVec 32)
    (w20 w28 w38 w48 : BitVec 64) :
    (ptsToUninit ab0 16 ∗ ptsToU32 (ab0 + 0x10#64) .full w10 ∗ ptsToU32 (ab0 + 0x14#64) .full w14 ∗
     ptsToU32 (ab0 + 0x18#64) .full w18 ∗ ptsToU32 (ab0 + 0x1c#64) .full w1c ∗
     ptsToU64 (ab0 + 0x20#64) .full w20 ∗ ptsToU64 (ab0 + 0x28#64) .full w28 ∗
     ptsToU32 (ab0 + 0x30#64) .full w30 ∗ ptsToU32 (ab0 + 0x34#64) .full w34 ∗
     ptsToU64 (ab0 + 0x38#64) .full w38 ∗ ptsToUninit (ab0 + 0x40#64) 4 ∗
     ptsToU32 (ab0 + 0x44#64) .full w44 ∗ ptsToU64 (ab0 + 0x48#64) .full w48) ⊢
      |==> ptsToUninit ab0 80 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit ab0 16))
      (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x10#64) w10) (bupd_u32 (ab0 + 0x14#64) w14))
        (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x18#64) w18) (bupd_u32 (ab0 + 0x1c#64) w1c))
          (bupd_join_u (bupd_join_u (bupd_u64 (ab0 + 0x20#64) w20) (bupd_u64 (ab0 + 0x28#64) w28))
            (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x30#64) w30) (bupd_u32 (ab0 + 0x34#64) w34))
              (bupd_join_u (bupd_u64 (ab0 + 0x38#64) w38)
                (bupd_join_u (bupd_join_u (bupd_intro (ptsToUninit (ab0 + 0x40#64) 4)) (bupd_u32 (ab0 + 0x44#64) w44))
                  (bupd_u64 (ab0 + 0x48#64) w48))))))))

theorem ab0_split_b117_bk (ab0 : BitVec 64) :
    ptsToUninit (ab0 + 0x60#64) 200 =
      (ptsToUninit (ab0 + 0x60#64) 8 ∗ ptsToUninit (ab0 + 0x68#64) 1 ∗ ptsToUninit (ab0 + 0x69#64) 7 ∗
       ptsToUninit (ab0 + 0x70#64) 4 ∗ ptsToUninit (ab0 + 0x74#64) 2 ∗ ptsToUninit (ab0 + 0x76#64) 2 ∗
       ptsToUninit (ab0 + 0x78#64) 4 ∗ ptsToUninit (ab0 + 0x7c#64) 3 ∗ ptsToUninit (ab0 + 0x7f#64) 1 ∗
       ptsToUninit (ab0 + 0x80#64) 168) := by
  rw [ptsToUninit_add (addr := ab0 + 0x60#64) (m := 8) (n := 192) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64) (m := 1) (n := 191) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64) (m := 7) (n := 184) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64) (m := 4) (n := 180) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64 + 4#64) (m := 2) (n := 178) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64) (m := 2) (n := 176) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64) (m := 4) (n := 172) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64 + 4#64) (m := 3) (n := 169) (by decide),
      ptsToUninit_add (addr := ab0 + 0x60#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64 + 4#64 + 3#64) (m := 1) (n := 168) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem ab0_reclaim_b117_bk (ab0 : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b9 b10 b11 b12 b13 b14 b23 b24 b25 b26 b27 b28 b29 b30 b31 : BitVec 8) :
    (ptsTo (ab0 + 0x60#64) .full [b23, b24, b25, b26, b27, b28, b29, b30] ∗
     ptsTo (ab0 + 0x68#64) .full [b31] ∗ ptsToUninit (ab0 + 0x69#64) 7 ∗
     ptsTo (ab0 + 0x70#64) .full [b9, b10, b11, b12] ∗ ptsTo (ab0 + 0x74#64) .full [b13, b14] ∗
     ptsToUninit (ab0 + 0x76#64) 2 ∗ ptsTo (ab0 + 0x78#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
     ptsToUninit (ab0 + 0x7f#64) 1) ⊢ |==> ptsToUninit (ab0 + 0x60#64) 32 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_u (a := ab0 + 0x60#64) (bs := [b23, b24, b25, b26, b27, b28, b29, b30]) (n := 8) rfl)
      (bupd_join_u (bupd_join_u (bupd_u (a := ab0 + 0x68#64) (bs := [b31]) (n := 1) rfl) (bupd_intro (ptsToUninit (ab0 + 0x69#64) 7)))
        (bupd_join_u (bupd_u (a := ab0 + 0x70#64) (bs := [b9, b10, b11, b12]) (n := 4) rfl)
          (bupd_join_u (bupd_join_u (bupd_u (a := ab0 + 0x74#64) (bs := [b13, b14]) (n := 2) rfl) (bupd_intro (ptsToUninit (ab0 + 0x76#64) 2)))
            (bupd_join_u (bupd_u (a := ab0 + 0x78#64) (bs := [b0, b1, b2, b3, b4, b5, b6]) (n := 7) rfl) (bupd_intro (ptsToUninit (ab0 + 0x7f#64) 1)))))))

theorem ab0_reclaim_b143_head (ab0 : BitVec 64)
    (w0c w10 w14 w18 w1c w30 w34 w44 : BitVec 32) (w20 w38 w48 : BitVec 64) :
    (ptsToUninit ab0 12 ∗ ptsToU32 (ab0 + 0x0c#64) .full w0c ∗
     ptsToU32 (ab0 + 0x10#64) .full w10 ∗ ptsToU32 (ab0 + 0x14#64) .full w14 ∗
     ptsToU32 (ab0 + 0x18#64) .full w18 ∗ ptsToU32 (ab0 + 0x1c#64) .full w1c ∗
     ptsToU64 (ab0 + 0x20#64) .full w20 ∗ ptsToUninit (ab0 + 0x28#64) 8 ∗
     ptsToU32 (ab0 + 0x30#64) .full w30 ∗ ptsToU32 (ab0 + 0x34#64) .full w34 ∗
     ptsToU64 (ab0 + 0x38#64) .full w38 ∗ ptsToUninit (ab0 + 0x40#64) 4 ∗
     ptsToU32 (ab0 + 0x44#64) .full w44 ∗ ptsToU64 (ab0 + 0x48#64) .full w48) ⊢
      |==> ptsToUninit ab0 80 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_join_u (bupd_intro (ptsToUninit ab0 12)) (bupd_u32 (ab0 + 0x0c#64) w0c))
      (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x10#64) w10) (bupd_u32 (ab0 + 0x14#64) w14))
        (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x18#64) w18) (bupd_u32 (ab0 + 0x1c#64) w1c))
          (bupd_join_u (bupd_join_u (bupd_u64 (ab0 + 0x20#64) w20) (bupd_intro (ptsToUninit (ab0 + 0x28#64) 8)))
            (bupd_join_u (bupd_join_u (bupd_u32 (ab0 + 0x30#64) w30) (bupd_u32 (ab0 + 0x34#64) w34))
              (bupd_join_u (bupd_u64 (ab0 + 0x38#64) w38)
                (bupd_join_u (bupd_join_u (bupd_intro (ptsToUninit (ab0 + 0x40#64) 4)) (bupd_u32 (ab0 + 0x44#64) w44))
                  (bupd_u64 (ab0 + 0x48#64) w48))))))))

theorem ab0_reclaim_b143_tail (ab0 : BitVec 64) (ikBs raw112 : List (BitVec 8))
    (hik : ikBs.length = 32) (h112 : raw112.length = 112) :
    (ptsToUninit (ab0 + 0x60#64) 32 ∗ ptsTo (ab0 + 0x80#64) .full ikBs ∗
     ptsTo (ab0 + 0xa0#64) .full raw112 ∗ ptsToUninit (ab0 + 0x110#64) 224) ⊢
      |==> ptsToUninit (ab0 + 0x60#64) 400 :=
  Entails.trans (by sep_perm)
    (bupd_join_u (bupd_intro (ptsToUninit (ab0 + 0x60#64) 32))
      (bupd_join_u (bupd_u (a := ab0 + 0x80#64) hik)
        (bupd_join_u (bupd_u (a := ab0 + 0xa0#64) h112)
          (bupd_intro (ptsToUninit (ab0 + 0x110#64) 224)))))

theorem ab0_cur_err_reclaim (ab0 : BitVec 64) (w : BitVec 64) :
    (ptsToUninit ab0 280 ∗ ptsToUninit (ab0 + 0x118#64) 16 ∗
     ptsToU64 (ab0 + 0x1a8#64) .full (ab0 + 0x118#64) ∗
     ptsToU64 (ab0 + 0x1b0#64) .full w ∗ ptsToUninit (ab0 + 0x1b8#64) 56) ⊢
      |==> (ptsToUninit ab0 296 ∗ ptsToUninit (ab0 + 0x1a8#64) 72) :=
  Entails.trans (by sep_perm)
    (bupd_pair_local
      (bupd_join_u (bupd_intro (ptsToUninit ab0 280)) (bupd_intro (ptsToUninit (ab0 + 0x118#64) 16)))
      (bupd_join_u (bupd_u64 (ab0 + 0x1a8#64) (ab0 + 0x118#64))
        (bupd_join_u (bupd_u64 (ab0 + 0x1b0#64) w) (bupd_intro (ptsToUninit (ab0 + 0x1b8#64) 56)))))

end LibsignalBinary.Proofs.Protocol.CodecsPksm2
