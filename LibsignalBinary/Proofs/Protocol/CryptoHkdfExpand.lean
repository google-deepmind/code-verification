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
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmacInit -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HKDFDefs
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5HkdfExpandMultiDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `GenericHkdf<Hmac<Sha256>>::expand_multi_info` Proof (`Protocol.CryptoHkdfExpand`)

Proves `AbiCallOk` for `DefsSpecsHkdf.hkdfExpandMultiInfoSpec` (`hkdfExpandMultiInfoAtom`, `P127`,
`305` insns, `1 ≤ okmLen ≤ 8160`) via ProofLib V5 (`GeneratedLean.VDec.ProtoV5HkdfExpandMultiDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails Dfrac AbiCallOk CodeAtomLoaded
  bupd_mono bupd_frame_r bupd_intro
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (FnSpecAt atomVeneersLoaded_of_noVeneers)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memsetUninitSpec)
open CryptoGames.HMAC (ShaState sha256IV chunks64 hmacWith)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolCryptoCtx sha256CompressSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (shaStateBytes sha256CompressBlocksCallSpec)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoAtom hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  hmacIpadBlock hmacOpadBlock hmacSha256Bytes hmacSha256Bytes_length
  HmacSha256At HmacSha256Own hmacBytes_split hmacOwn_intro
  hmacFinalizeFixedAtom hmacFinalizeFixedSpecGen hmac_finalize_fixed_atom_ok_gen
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length
  chunks64_of_length_lt bv_lsr6_eq bv_and_mod64_eq bv_and_align64_eq
  ptsTo_demote_eq ptsTo_merge_at
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfBlocks_flatten_length hkdfBlocks_getLastD_succ hkdfBlocks_getLastD_length
  hkdfBlocks_step_flatten hkdfExpand_last_chunk hkdfExpand_le32
  hmacSha256Bytes_stream32_lt32 hmacSha256Bytes_stream32_ge32
  merge_hmac_parts7
)
open ProofLib.V4 (
  AllocaId BlockId CallConvId SymId Val MemW V4CallSpec V4Fn
  wpOps wpTerm wpBlockTerm wpFnTerm envGet envGetList
)
open ProofLib.V4.Tactics (wpOps_load_slice_erased wpOps_store_uninit_erased wpOps_store_full_erased)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg arm64V4Arch FrameChunksAbLayout frameChunksAb
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (
  MidProg MidFn MidBlockCtx progArch wpProgCall midAllocaRes midAllocaRes_singleton
  val_decodeLE_leBytes64 val_decodeLE_w8_singleton
)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked arm64ExtSound_empty arm64ExtSound_withCallFam
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_gpr1_bupd
  matchGprList
)
open GeneratedLean.VDec.ProtoV5HkdfExpandMultiDecomp (
  protoHkdfExpandMulti_cc protoHkdfExpandMulti_ccTable protoHkdfExpandMulti_hints
  protoHkdfExpandMulti_l1 protoHkdfExpandMulti_atom_ok protoHkdfExpandMulti_no_tpidr
)
open scoped LibsignalBinary.Proofs.Common.FastSep

attribute [local simp]
  shaStateBytes_length hmacWith_length hmacIpadBlock_length hmacOpadBlock_length

/-! ## 1. Pure Layout, Slice, & Alloca Helpers -/

private theorem ptsTo_merge_32_chunks (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 32) :
    (ptsTo dst .full ((bs.drop 0).take 16) ∗
      ptsTo (dst + 16#64) .full ((bs.drop 16).take 16)) =
    ptsTo dst .full bs := by
  rw [ptsTo_merge_at dst .full _ _ 16 (by simp; omega) (by simp; omega)]
  congr 1; simp only [List.drop_zero]
  have ha : (bs.take 32).take 16 = bs.take 16 := by rw [List.take_take]; simp
  have hb : (bs.take 32).drop 16 = (bs.drop 16).take 16 := by rw [List.drop_take]
  rw [← ha, ← hb, List.take_append_drop, List.take_of_length_le (by omega)]

private theorem ptsTo_merge_144_chunks (dst : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 144) :
    (ptsTo dst .full ((bs.drop 0).take 16) ∗
      ptsTo (dst + 16#64) .full ((bs.drop 16).take 16) ∗
      ptsTo (dst + 32#64) .full ((bs.drop 32).take 16) ∗
      ptsTo (dst + 48#64) .full ((bs.drop 48).take 16) ∗
      ptsTo (dst + 64#64) .full ((bs.drop 64).take 16) ∗
      ptsTo (dst + 80#64) .full ((bs.drop 80).take 16) ∗
      ptsTo (dst + 96#64) .full ((bs.drop 96).take 16) ∗
      ptsTo (dst + 112#64) .full ((bs.drop 112).take 16) ∗
      ptsTo (dst + 128#64) .full ((bs.drop 128).take 16)) =
    ptsTo dst .full bs := by
  have hm := fun (k : Nat) (hk : k + 16 ≤ 144) =>
    ptsTo_merge_at dst .full (bs.take k) ((bs.drop k).take 16) k (List.length_take_of_le (by omega)) (by simp; omega)
  have hcat : ∀ k, k + 16 ≤ 144 → bs.take k ++ (bs.drop k).take 16 = bs.take (k + 16) := fun k hk => by
    have h1 : (bs.take (k + 16)).take k = bs.take k := by rw [List.take_take]; simp
    have h2 : (bs.take (k + 16)).drop k = (bs.drop k).take 16 := by rw [List.drop_take]; simp
    rw [← h1, ← h2, List.take_append_drop]
  rw [show (bs.drop 0).take 16 = bs.take 16 by simp]
  rw [← sepConj_assoc, hm 16 (by decide +kernel), hcat 16 (by decide +kernel),
      ← sepConj_assoc, hm 32 (by decide +kernel), hcat 32 (by decide +kernel),
      ← sepConj_assoc, hm 48 (by decide +kernel), hcat 48 (by decide +kernel),
      ← sepConj_assoc, hm 64 (by decide +kernel), hcat 64 (by decide +kernel),
      ← sepConj_assoc, hm 80 (by decide +kernel), hcat 80 (by decide +kernel),
      ← sepConj_assoc, hm 96 (by decide +kernel), hcat 96 (by decide +kernel),
      ← sepConj_assoc, hm 112 (by decide +kernel), hcat 112 (by decide +kernel),
      hm 128 (by decide +kernel), hcat 128 (by decide +kernel),
      List.take_of_length_le (by omega)]

private theorem ptsTo_split_32_eq (bs : List (BitVec 8)) (h : bs.length = 32) :
    ∃ c0 c1 : List (BitVec 8), c0.length = 16 ∧ c1.length = 16 ∧
      ∀ p : BitVec 64, ptsTo p .full bs = (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1) :=
  ⟨(bs.drop 0).take 16, (bs.drop 16).take 16, by simp; omega, by simp; omega,
   fun p => (ptsTo_merge_32_chunks p bs h).symm⟩

private theorem ptsTo_split_144_eq (bs : List (BitVec 8)) (h : bs.length = 144) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 : List (BitVec 8),
      c0.length = 16 ∧ c1.length = 16 ∧ c2.length = 16 ∧ c3.length = 16 ∧ c4.length = 16 ∧
      c5.length = 16 ∧ c6.length = 16 ∧ c7.length = 16 ∧ c8.length = 16 ∧
      ∀ p : BitVec 64, ptsTo p .full bs =
        (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
          ptsTo (p + 48#64) .full c3 ∗ ptsTo (p + 64#64) .full c4 ∗ ptsTo (p + 80#64) .full c5 ∗
          ptsTo (p + 96#64) .full c6 ∗ ptsTo (p + 112#64) .full c7 ∗ ptsTo (p + 128#64) .full c8) :=
  ⟨(bs.drop 0).take 16, (bs.drop 16).take 16, (bs.drop 32).take 16,
   (bs.drop 48).take 16, (bs.drop 64).take 16, (bs.drop 80).take 16,
   (bs.drop 96).take 16, (bs.drop 112).take 16, (bs.drop 128).take 16,
   by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
   by simp; omega, by simp; omega, by simp; omega, by simp; omega,
   fun p => (ptsTo_merge_144_chunks p bs h).symm⟩

private theorem bs0_byte_63 (F : ShaCompress) (prk bufPad0 : List (BitVec 8)) (hpad0 : bufPad0.length = 63) :
    (((hmacSha256Bytes F prk [] bufPad0).drop 48).take 16)[15]'(by
      have := hmacSha256Bytes_length F prk [] bufPad0 (by simpa using hpad0); simp; omega) = 0#8 := by
  simp only [hmacSha256Bytes, List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero,
    List.drop_nil, List.nil_append, List.getElem_take, List.getElem_drop, List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp [hpad0]

private theorem demote_take_at (base : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs ⊢ |==> (ptsToUninit base n ∗ ptsTo (base + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  conv_lhs =>
    rw [← List.take_append_drop n bs,
        ptsTo_append (by rw [List.length_take_of_le hn, List.length_drop]; omega), List.length_take_of_le hn]
  exact Entails.trans (sepConj_mono (ptsTo_demote_eq base _ (List.length_take_of_le hn)) Entails.rfl) (bupd_frame_r _ _)

private theorem alloca400_facts {ab : AllocaId → BitVec 64}
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64) :
    (ab 0).toNat % 4 = 0 ∧ (ab 0).toNat + 400 ≤ 2 ^ 64 ∧
      ∀ k, k < 400 → (ab 0 + BitVec.ofNat 64 k).toNat = (ab 0).toNat + k ∧
        (k % 4 = 0 → (ab 0 + BitVec.ofNat 64 k).toNat % 4 = 0) := by
  obtain ⟨sp0, hsp16, rfl⟩ := hab
  have hab0 : frameChunksAb sp0 protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks 0 =
      sp0 + BitVec.ofInt 64 (-496) := rfl
  have hal16 : (frameChunksAb sp0 protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks 0).toNat % 16 = 0 := by
    rw [hab0, BitVec.toNat_add]
    have hneg : (BitVec.ofInt 64 (-496)).toNat = 2 ^ 64 - 496 := by decide +kernel
    rw [hneg]; omega
  refine ⟨by omega, h400, fun k hk => ?_⟩
  have hadd : (frameChunksAb sp0 protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks 0 + BitVec.ofNat 64 k).toNat =
      (frameChunksAb sp0 protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks 0).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  exact ⟨hadd, fun _ => by omega⟩

private theorem demote_byte_144 (p : BitVec 64) (b : BitVec 8) :
    (ptsTo p .full [b] ∗ ptsToUninit (p + 1#64) 143) ⊢ |==> ptsToUninit p 144 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_demote_eq p [b] (n := 1) rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.of_eq ?_))
  rw [show (144 : Nat) = 1 + 143 from rfl, ptsToUninit_add (by decide +kernel)]

/-! ## 2. ProofLib V5 Callees, Linking, & Stepping Helpers -/

private def hkdfSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memcpy"
  | 1 => pl.symAddr sha256CompressSym
  | 2 => pl.atomAddr hmacFinalizeFixedAtom.id
  | 3 => match protoHkdfExpandMulti_hints.syms.head? with
         | some d => pl.resolveTarget d.target d.addend
         | none => 0#64
  | 4 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 5 => pl.atomAddr hkdfExpandMultiInfoAtom.id
  | _ => 0#64

private def hkdfStackOf : SymId → Nat
  | 0 => 0
  | 1 => 4096
  | 2 => 4240
  | 5 => 496 + 4240
  | _ => 0

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 1 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
        ⌜srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit dst n.toNat ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [r0] => ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
      | _, _ => ⌜False⌝)

private def sha256V4Spec (F : ShaCompress) (shaInv : SepProp)
    (stPtr blkPtr : BitVec 64) (dqBlk : Dfrac) (st : ShaState) (n : Nat) (bs : List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 2 3 0
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = stPtr ∧ x1 = blkPtr ∧ x2 = BitVec.ofNat 64 n ∧
          1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧
          stPtr.toNat % 4 = 0 ∧ stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs
      | _ => ⌜False⌝)
    (fun _ _ =>
      shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs)

private def hmacFinV4Spec (F : ShaCompress) (shaInv : SepProp)
    (outPtr selfPtr : BitVec 64) (key streamed : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = outPtr ∧ x1 = selfPtr ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧ 1 + streamed.length / 64 < 2 ^ 55⌝ ∗
        ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv
      | _ => ⌜False⌝)
    (fun _ _ =>
      ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv)

private def hkdfExt (pl : LinkPlacement) (F : ShaCompress) (shaInv : SepProp) : Arm64EnvCtx :=
  Arm64EnvCtx.withCallFam
    (Arm64EnvCtx.withCallFam
      (Arm64EnvCtx.withCallFam
        (Arm64EnvCtx.empty (hkdfSymAddr pl) protoHkdfExpandMulti_ccTable)
        0 1 (fun p : Dfrac × List (BitVec 8) => memcpyV4Spec p.1 p.2))
      1 2 (fun p : BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8) =>
        sha256V4Spec F shaInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2))
    2 3 (fun p : BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) =>
      hmacFinV4Spec F shaInv p.1 p.2.1 p.2.2.1 p.2.2.2)

private def hkdfProg : MidProg :=
  MidProg.add MidProg.empty 5 {
    fn := protoHkdfExpandMulti_l1,
    cc := 0,
    abPred := FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks
  }

private theorem hkdfExtSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ExtSound onExit ctx (hkdfExt pl F shaInv) hkdfStackOf .sysv := by
  have hcodeFin : ctx ⊢ CodeAtomLoaded hmacFinalizeFixedAtom pl :=
    Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel)
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (hkdfSymAddr pl) protoHkdfExpandMulti_ccTable) hkdfStackOf .sysv :=
    arm64ExtSound_empty _ _ _
  have h1 := arm64ExtSound_withCallFam (sym := 0) (ccId := 1)
    (specFam := fun p : Dfrac × List (BitVec 8) => memcpyV4Spec p.1 p.2)
    h0 rfl rfl fun ⟨dq, srcBs⟩ =>
      FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 1) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hmemcpy dq srcBs)
  have h2 := arm64ExtSound_withCallFam (sym := 1) (ccId := 2)
    (specFam := fun p : BitVec 64 × BitVec 64 × Dfrac × ShaState × Nat × List (BitVec 8) =>
      sha256V4Spec F shaInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    h1 rfl rfl fun ⟨stPtr, blkPtr, dqBlk, st, n, bs⟩ =>
      FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hsha256 stPtr blkPtr dqBlk st n bs)
  exact arm64ExtSound_withCallFam (sym := 2) (ccId := 3)
    (specFam := fun p : BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8) =>
      hmacFinV4Spec F shaInv p.1 p.2.1 p.2.2.1 p.2.2.2)
    h2 rfl rfl fun ⟨outPtr, selfPtr, key, streamed⟩ =>
      FnSpecAt.ofAbiCallOk (nArgs := 2) (nRets := 1) (by show 144 + 4096 ≤ 4240; decide +kernel)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (hmac_finalize_fixed_atom_ok_gen F shaInv outPtr selfPtr key streamed 4096
          hcodeFin (hven _ _) (hven _ _) (hven _ _) (hven _ _) hsha256 hmemset)

private theorem hkdfLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (F : ShaCompress) (shaInv : SepProp)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    Arm64ProgLinked onExit ctx hkdfProg (hkdfExt pl F shaInv) hkdfStackOf .sysv := by
  refine (arm64ProgLinked_empty (hkdfExtSound F shaInv hcrypto hven hsha256 hmemcpy hmemset)).add
    (sym := 5) rfl fun envCtx hSym _ _ hEnvCalls => ?_
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith onExit hkdfExpandMultiInfoAtom pl ctx
    protoHkdfExpandMulti_ccTable protoHkdfExpandMulti_cc protoHkdfExpandMulti_hints
    protoHkdfExpandMulti_l1 envCtx 4240 (fun d => hkdfStackOf d.sym)
    rfl (fun _ h => h)
    (Entails.trans hcrypto (by unfold ProtocolCryptoCtx; sep_cancel))
    (Entails.trans (by sep_cancel : ctx ⊢ AtomSep.emp) (atomVeneersLoaded_of_noVeneers (fun off => hven _ off)))
    protoHkdfExpandMulti_atom_ok protoHkdfExpandMulti_no_tpidr
    (by intro d hd; simp only [protoHkdfExpandMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel)
    ?_ (hSyms := ?_)
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    simp only [protoHkdfExpandMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget_sym_zero, hkdfExt, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, hkdfSymAddr] using hEnvCalls 0 1 calleeCc sig spec hLk hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget_sym_zero, hkdfExt, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, hkdfSymAddr, sha256CompressSym] using hEnvCalls 1 2 calleeCc sig spec hLk hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget_atom_zero, hkdfExt, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, hkdfSymAddr,
        show hmacFinalizeFixedAtom.id = Generated.Protocol.rNvYINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256ENtCsc8n3Qfw3Ax5_6digest11FixedOutput14finalize_fixedCsaH01afIOROt_18libsignal_protocolAtomId from rfl] using
        hEnvCalls 2 3 calleeCc sig spec hLk hSig hCall
    · refine ⟨rfl, ?_⟩
      simpa only [LinkPlacement.resolveTarget_sym_zero, hkdfExt, Arm64EnvCtx.withCallFam_symAddr,
        Arm64EnvCtx.empty, hkdfSymAddr] using hEnvCalls 4 4 calleeCc sig spec hLk hSig hCall
  · intro desc hMem
    simp only [protoHkdfExpandMulti_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    rw [hSym]; rfl

private theorem wpOps_call_memcpy {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {a0 a1 a2 : Nat} {rest : List ProofLib.V4.Op} {env : List Val} {Pre R : SepProp}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {dst src lenBv : BitVec 64} {n : Nat}
    {k : List Val → SepProp}
    (hargs : envGetList env [a0, a1, a2] = [.int .w64 dst, .int .w64 src, .int .w64 lenBv])
    (hlen : lenBv.toNat = n)
    (hcond : srcBs.length = n ∧ dst.toNat + n ≤ 2 ^ 64 ∧ src.toNat + n ≤ 2 ^ 64)
    (hpull : Pre ⊢ |==> ((ptsToUninit dst n ∗ ptsTo src dq srcBs) ∗ R))
    (hnext : ∀ r0 : BitVec 64, (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
        (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
      (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) (.call 0 1 [a0, a1, a2] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := hkdfProg) (ext := hkdfExt pl F shaInv)
    (xs := [dst, src, lenBv]) (F := R) rfl
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (dq, srcBs))))
    hargs rfl ?_ fun r0 => ?_
  · refine Entails.trans hpull (bupd_mono ?_)
    dsimp only [memcpyV4Spec]; rw [hlen]
    exact Entails.trans (by sep_perm) (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left hcond Entails.rfl))
  · dsimp only [memcpyV4Spec]
    exact Entails.trans (by sep_cancel) (hnext r0)

private theorem wpOps_call_sha256 {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {a0 a1 a2 : Nat} {rest : List ProofLib.V4.Op} {env : List Val} {Pre R : SepProp}
    {stPtr blkPtr : BitVec 64} {dqBlk : Dfrac} {st : ShaState} {n : Nat} {bs : List (BitVec 8)}
    {k : List Val → SepProp}
    (hargs : envGetList env [a0, a1, a2] = [.int .w64 stPtr, .int .w64 blkPtr, .int .w64 (BitVec.ofNat 64 n)])
    (hcond : 1 ≤ n ∧ n < 2 ^ 58 ∧ bs.length = 64 * n ∧ stPtr.toNat % 4 = 0 ∧
      stPtr.toNat + 32 ≤ 2 ^ 64 ∧ blkPtr.toNat + bs.length ≤ 2 ^ 64)
    (hpull : Pre ⊢ (shaInv ∗ ptsTo stPtr .full (shaStateBytes st) ∗ ptsTo blkPtr dqBlk bs) ∗ R)
    (hnext : (shaInv ∗ ptsTo stPtr .full (shaStateBytes ((chunks64 bs).foldl F st)) ∗ ptsTo blkPtr dqBlk bs ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
        (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
      (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) (.call 1 2 [a0, a1, a2] :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (P := hkdfProg) (ext := hkdfExt pl F shaInv)
    (xs := [stPtr, blkPtr, BitVec.ofNat 64 n]) (F := R) rfl
    (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self _ _ _ _ (stPtr, blkPtr, dqBlk, st, n, bs)))
    hargs rfl ?_ ?_
  · refine Entails.trans hpull ?_
    dsimp only [sha256V4Spec]
    exact sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, hcond⟩ Entails.rfl)
  · dsimp only [sha256V4Spec]
    exact Entails.trans (by sep_perm) hnext

private theorem wpOps_call_hmacFin {pl : LinkPlacement} {F : ShaCompress} {shaInv : SepProp}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {a0 a1 : Nat} {rest : List ProofLib.V4.Op} {env : List Val} {Pre R : SepProp}
    {outPtr selfPtr : BitVec 64} {key streamed : List (BitVec 8)} {k : List Val → SepProp}
    (hargs : envGetList env [a0, a1] = [.int .w64 outPtr, .int .w64 selfPtr])
    (hcond : outPtr.toNat + 32 ≤ 2 ^ 64 ∧ 1 + streamed.length / 64 < 2 ^ 55)
    (hpull : Pre ⊢ |==> ((ptsToUninit outPtr 32 ∗ HmacSha256Own F selfPtr key streamed ∗ shaInv) ∗ R))
    (hnext : ∀ r0 : BitVec 64, (ptsTo outPtr .full (hmacWith F key streamed) ∗ ptsToUninit selfPtr 144 ∗ shaInv ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
        (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) cfg (fun o _ => onExit o)) .erased
      (hkdfExt pl F shaInv) cfg ab (fun o _ => onExit o) (.call 2 3 [a0, a1] :: rest) env k := by
  refine wpProgOps_call_ext_gpr1_bupd (P := hkdfProg) (ext := hkdfExt pl F shaInv)
    (xs := [outPtr, selfPtr]) (F := R) rfl
    (Arm64EnvCtx.withCallFam_self _ _ _ _ (outPtr, selfPtr, key, streamed))
    hargs rfl ?_ fun r0 => ?_
  · refine Entails.trans hpull (bupd_mono ?_)
    dsimp only [hmacFinV4Spec]
    exact sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hcond⟩ Entails.rfl)
  · dsimp only [hmacFinV4Spec]
    exact Entails.trans (by sep_perm) (hnext r0)

/-- Shared immutable caller-context resource framed across the entire function. -/
private abbrev ExpandCallerFrame (F : ShaCompress) (hkdfPtr infoCellPtr infoPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac) (prk info bufPad0 : List (BitVec 8)) : SepProp :=
  ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ∗
  ptsToU64 infoCellPtr dqCell infoPtr ∗
  ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
  ptsTo infoPtr dqInfo info

private def hkdfPostFn (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) : List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ =>
    HmacSha256At F hkdfPtr dqHkdf prk [] ∗
    ptsToU64 infoCellPtr dqCell infoPtr ∗
    ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
    ptsTo infoPtr dqInfo info ∗
    ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗
    shaInv

private def hkdfPreFn (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) : List (BitVec 64) → SepProp :=
  fun xs => match xs with
    | [x0, x1, x2, x3] =>
      ⌜x0 = hkdfPtr ∧ x1 = infoCellPtr ∧ x2 = okmPtr ∧ x3 = BitVec.ofNat 64 okmLen ∧
        1 ≤ okmLen ∧ okmLen ≤ 8160 ∧ hkdfPtr.toNat % 4 = 0 ∧ hkdfPtr.toNat + 144 ≤ 2 ^ 64 ∧
        infoCellPtr.toNat + 16 ≤ 2 ^ 64 ∧ infoPtr.toNat + info.length ≤ 2 ^ 64 ∧
        info.length < 2 ^ 59 ∧ okmPtr.toNat + okmLen ≤ 2 ^ 64⌝ ∗
      HmacSha256At F hkdfPtr dqHkdf prk [] ∗
      ptsToU64 infoCellPtr dqCell infoPtr ∗
      ptsToU64 (infoCellPtr + 8#64) dqCell (BitVec.ofNat 64 info.length) ∗
      ptsTo infoPtr dqInfo info ∗
      ptsToUninit okmPtr okmLen ∗
      shaInv
    | _ => ⌜False⌝

private def hkdfCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64) (ab : AllocaId → BitVec 64) :
    MidBlockCtx arm64V4Arch .erased where
  prog := hkdfProg
  ext := hkdfExt pl F shaInv
  cfg := { tlsBase := tp }
  onExit := fun o _ => onExit o
  fn := protoHkdfExpandMulti_l1
  ab := ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic protoHkdfExpandMulti_l1.allocas ab ∗
    matchGprList 1 rets (hkdfPostFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen
      [hkdfPtr, infoCellPtr, okmPtr, BitVec.ofNat 64 okmLen]))
  tailPost := fun rets => |==> (midAllocaRes arm64V4Arch.logic protoHkdfExpandMulti_l1.allocas ab ∗
    matchGprList 1 rets (hkdfPostFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen
      [hkdfPtr, infoCellPtr, okmPtr, BitVec.ofNat 64 okmLen]))

private abbrev SpillSlots (infoCellPtr : BitVec 64) (ab : AllocaId → BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 8 ∗
  ptsToU64 (ab 0 + 8#64) .full infoCellPtr ∗
  ptsToU64 (ab 0 + 16#64) .full (ab 0 + 32#64) ∗
  ptsToUninit (ab 0 + 24#64) 8

private theorem expand_blk25_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr retV : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 prev : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hpad0 : bufPad0.length = 63) (hprev : prev.length = 32) :
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsTo okmPtr .full (hkdfExpand F prk info okmLen) ∗ shaInv ∗
      SpillSlots infoCellPtr ab ∗
      ptsTo (ab 0 + 32#64) .full prev ∗ ptsToUninit (ab 0 + 64#64) 144 ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 240#64) 144 ∗
      ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 25 [.int .w64 retV] := by
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  have hhkdf : ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ⊢ HmacSha256At F hkdfPtr dqHkdf prk [] := by
    dsimp only [HmacSha256At]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ bufPad0)
    exact AtomSep.pure_sepConj_intro_left ⟨hhkdfAl, hhkdfNw, by simp [hpad0]⟩ Entails.rfl
  dsimp only [SpillSlots, ExpandCallerFrame, hkdfPostFn, matchGprList]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo hkdfPtr dqHkdf (hmacSha256Bytes F prk [] bufPad0) ∗ _)
    (Entails.trans (sepConj_mono_left _ hhkdf) ?_)
  prog_enter; prog_steps_block; prog_reclaim; dsimp only [matchGprList, hkdfPostFn]; sep_perm

/-! ## 3. Multi-Block Loop (`blk 13`, `k ≥ 1`) -/

private abbrev LoopInv (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (ab : AllocaId → BitVec 64) (k remOkm : Nat) : SepProp :=
  ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
  ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
  ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
  SpillSlots infoCellPtr ab ∗
  ptsTo (ab 0 + 32#64) .full ((hkdfBlocks F prk info k).getLastD []) ∗
  ptsToUninit (ab 0 + 64#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32 ∗
  ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 384#64) 16

private theorem entails_sub {P A B R Q : SepProp} (hpull : P ⊢ A ∗ R) (hsub : A ⊢ B)
    (hnext : (B ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) hnext)

private theorem encodeLE_decodeLE_16 {c : List (BitVec 8)} (h : c.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 ((c.drop 0).take MemW.w128.bytes)) = c := by
  rw [List.drop_zero, show MemW.w128.bytes = 16 from rfl, List.take_of_length_le (by omega)]
  exact ProofLib.V4.Val.encodeLE_decodeLE .w128 h

private theorem encodeLE_decodeLE_8 {c : List (BitVec 8)} (h : c.length = 8) :
    Val.encodeLE .w64 (Val.decodeLE .w64 ((c.drop 0).take MemW.w64.bytes)) = c := by
  rw [List.drop_zero, show MemW.w64.bytes = 8 from rfl, List.take_of_length_le (by omega)]
  exact ProofLib.V4.Val.encodeLE_decodeLE .w64 h

private theorem ptsTo_append_fixed {p : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = n) (hab : a.length + b.length ≤ 2 ^ 64) :
    ptsTo p dq (a ++ b) = (ptsTo p dq a ∗ ptsTo (p + BitVec.ofNat 64 n) dq b) := by
  rw [ptsTo_append hab, ha]

private theorem ptsTo_split_15_1 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 16) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 15) ∗ ptsTo (p + 15#64) .full [bs[15]'(by omega)]) := by
  have hsp := AtomSep.ptsTo_split_at (addr := p) (dq := .full) (bs := bs) (n := 15) (by omega) (by omega)
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)] at hsp; exact hsp

private theorem ptsTo_split_144_10 (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 144) :
    ptsTo p dq bs =
      (ptsTo p dq ((bs.drop 0).take 16) ∗ ptsTo (p + 16#64) dq ((bs.drop 16).take 16) ∗
        ptsTo (p + 32#64) dq ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) dq ((bs.drop 48).take 16) ∗
        ptsTo (p + 64#64) dq ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) dq ((bs.drop 80).take 16) ∗
        ptsTo (p + 96#64) dq ((bs.drop 96).take 8) ∗ ptsTo (p + 104#64) dq ((bs.drop 104).take 16) ∗
        ptsTo (p + 120#64) dq ((bs.drop 120).take 16) ∗ ptsTo (p + 136#64) dq ((bs.drop 136).take 8)) := by
  have hstep : ∀ a b, bs.drop a = (bs.drop a).take b ++ bs.drop (a + b) := fun a b => by
    rw [← List.drop_drop, List.take_append_drop]
  have heq : bs = (bs.drop 0).take 16 ++ ((bs.drop 16).take 16 ++ ((bs.drop 32).take 16 ++
      ((bs.drop 48).take 16 ++ ((bs.drop 64).take 16 ++ ((bs.drop 80).take 16 ++
      ((bs.drop 96).take 8 ++ ((bs.drop 104).take 16 ++ ((bs.drop 120).take 16 ++ (bs.drop 136).take 8)))))))) := by
    conv_lhs =>
      rw [show bs = bs.drop 0 from rfl, hstep 0 16, hstep 16 16, hstep 32 16, hstep 48 16, hstep 64 16,
          hstep 80 16, hstep 96 8, hstep 104 16, hstep 120 16,
          show bs.drop 136 = (bs.drop 136).take 8 by rw [List.take_of_length_le (by simp; omega)]]
  conv_lhs => rw [heq]
  have hlen : ∀ (a b : Nat), ((bs.drop a).take b).length = min b (144 - a) := by
    intro a b; simp [h]
  rw [ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 8) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [List.length_append, hlen]; decide +kernel),
      ptsTo_append_fixed (n := 16) (by rw [hlen]; rfl) (by simp only [hlen]; decide +kernel)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem ptsTo_hkdf_copy_chunks (bs : List (BitVec 8)) (h : bs.length = 144) :
    ∃ (d0 d1 d2 d3 d4 d5 d7 d8 e6 e7 e8 : List (BitVec 8)) (d6 d9 : List (BitVec 8)),
      d0.length = 16 ∧ d1.length = 16 ∧ d2.length = 16 ∧ d3.length = 16 ∧ d4.length = 16 ∧ d5.length = 16 ∧
      d6.length = 8 ∧ d7.length = 16 ∧ d8.length = 16 ∧ d9.length = 8 ∧
      e6.length = 16 ∧ e7.length = 16 ∧ e8.length = 16 ∧
      d3 = (bs.drop 48).take 16 ∧
      (∀ p dq, ptsTo p dq bs =
        (ptsTo p dq d0 ∗ ptsTo (p + 16#64) dq d1 ∗ ptsTo (p + 32#64) dq d2 ∗ ptsTo (p + 48#64) dq d3 ∗
         ptsTo (p + 64#64) dq d4 ∗ ptsTo (p + 80#64) dq d5 ∗ ptsTo (p + 96#64) dq d6 ∗
         ptsTo (p + 104#64) dq d7 ∗ ptsTo (p + 120#64) dq d8 ∗ ptsTo (p + 136#64) dq d9)) ∧
      (∀ p, (ptsTo p .full d6 ∗ ptsTo (p + 8#64) .full d7 ∗ ptsTo (p + 24#64) .full d8 ∗ ptsTo (p + 40#64) .full d9) =
        (ptsTo p .full e6 ∗ ptsTo (p + 16#64) .full e7 ∗ ptsTo (p + 32#64) .full e8)) ∧
      (∀ p, (ptsTo p .full d0 ∗ ptsTo (p + 16#64) .full d1 ∗ ptsTo (p + 32#64) .full d2 ∗ ptsTo (p + 48#64) .full d3 ∗
         ptsTo (p + 64#64) .full d4 ∗ ptsTo (p + 80#64) .full d5 ∗ ptsTo (p + 96#64) .full e6 ∗
         ptsTo (p + 112#64) .full e7 ∗ ptsTo (p + 128#64) .full e8) = ptsTo p .full bs) := by
  refine ⟨(bs.drop 0).take 16, (bs.drop 16).take 16, (bs.drop 32).take 16, (bs.drop 48).take 16,
    (bs.drop 64).take 16, (bs.drop 80).take 16, (bs.drop 104).take 16, (bs.drop 120).take 16,
    (bs.drop 96).take 16, (bs.drop 112).take 16, (bs.drop 128).take 16,
    (bs.drop 96).take 8, (bs.drop 136).take 8,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, rfl,
    fun p dq => ptsTo_split_144_10 p dq bs h, ?_, fun p => ptsTo_merge_144_chunks p bs h⟩
  intro p
  have h1 : (bs.drop 96).take 8 ++ ((bs.drop 104).take 16 ++ ((bs.drop 120).take 16 ++ (bs.drop 136).take 8)) =
      (bs.drop 96).take 16 ++ ((bs.drop 112).take 16 ++ (bs.drop 128).take 16) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi _; simp only [List.getElem_append, List.getElem_take, List.getElem_drop,
        List.length_take, List.length_drop, h]; split_ifs <;> congr 1 <;> omega
  have hL : ptsTo p .full ((bs.drop 96).take 8 ++ ((bs.drop 104).take 16 ++ ((bs.drop 120).take 16 ++ (bs.drop 136).take 8))) =
      (ptsTo p .full ((bs.drop 96).take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 104).take 16) ∗
        ptsTo (p + 24#64) .full ((bs.drop 120).take 16) ∗ ptsTo (p + 40#64) .full ((bs.drop 136).take 8)) := by
    rw [ptsTo_append_fixed (n := 8) (by simp; omega) (by simp; omega),
        ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega),
        ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  have hR : ptsTo p .full ((bs.drop 96).take 16 ++ ((bs.drop 112).take 16 ++ (bs.drop 128).take 16)) =
      (ptsTo p .full ((bs.drop 96).take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 128).take 16)) := by
    rw [ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega),
        ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  rw [← hL, h1, hR]

private theorem demote_scratch5_144 (p : BitVec 64) (c0 c1 c2 c3 c4 : List (BitVec 8))
    (h0 : c0.length = 16) (h1 : c1.length = 16) (h2 : c2.length = 16) (h3 : c3.length = 16) (h4 : c4.length = 16) :
    (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
      ptsTo (p + 48#64) .full c3 ∗ ptsTo (p + 64#64) .full c4 ∗ ptsToUninit (p + 80#64) 64) ⊢
    |==> ptsToUninit p 144 := by
  have hd : (ptsTo p .full c0 ∗ ptsTo (p + 16#64) .full c1 ∗ ptsTo (p + 32#64) .full c2 ∗
      ptsTo (p + 48#64) .full c3 ∗ ptsTo (p + 64#64) .full c4) ⊢
      |==> (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16) :=
    AtomSep.bupd_sep_pair (ptsTo_demote_eq _ _ h0)
      (AtomSep.bupd_sep_pair (ptsTo_demote_eq _ _ h1)
        (AtomSep.bupd_sep_pair (ptsTo_demote_eq _ _ h2)
          (AtomSep.bupd_sep_pair (ptsTo_demote_eq _ _ h3) (ptsTo_demote_eq _ _ h4))))
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hd)
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
  have h144 : ptsToUninit p 144 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 64) := by
    rw [show (144 : Nat) = 16 + 128 from rfl, ptsToUninit_add (by decide +kernel),
        show (128 : Nat) = 16 + 112 from rfl, ptsToUninit_add (by decide +kernel),
        show (112 : Nat) = 16 + 96 from rfl, ptsToUninit_add (by decide +kernel),
        show (96 : Nat) = 16 + 80 from rfl, ptsToUninit_add (by decide +kernel),
        show (80 : Nat) = 16 + 64 from rfl, ptsToUninit_add (by decide +kernel)]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  rw [h144]; sep_perm

private theorem select_min32 {n : Nat} (hn : n ≤ 8160) :
    (if (!(32#64).ule (BitVec.ofNat 64 n)) = true then BitVec.ofNat 64 n else 32#64) =
      BitVec.ofNat 64 (min n 32) := by
  by_cases hlt : n < 32
  · have h1 : (32#64).ule (BitVec.ofNat 64 n) = false := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    simp [h1, Nat.min_eq_left (Nat.le_of_lt hlt)]
  · have h1 : (32#64).ule (BitVec.ofNat 64 n) = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    simp [h1, Nat.min_eq_right (Nat.le_of_not_lt hlt)]

private def opsAbsorbArm64 (termOk : Bool) : List ProofLib.V4.Op → Bool
  | [] => termOk
  | .pure _ _ :: rest => opsAbsorbArm64 termOk rest
  | .load _ _ :: _ | .store _ _ _ :: _ | .call _ _ _ :: _ => true
  | _ => false

private def blkAbsorbsArm64 (fn : ProofLib.V4.V4Fn) : Nat → ProofLib.V4.BlockId → Bool
  | 0, _ => false
  | fuel + 1, b =>
    match fn.blocks[b]? with
    | none => false
    | some blk =>
      let termOk := match blk.term with
        | .ret _ => true
        | .br tgt _ => blkAbsorbsArm64 fn fuel tgt
        | .condBr _ tb _ eb _ => blkAbsorbsArm64 fn fuel tb && blkAbsorbsArm64 fn fuel eb
        | _ => false
      opsAbsorbArm64 termOk blk.ops

private theorem wpBlockTerm_bupd_arm64 {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : ProofLib.V4.V4Fn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {fuel : Nat} {b : BlockId} {args : List Val}
    (hPost : ∀ vs, |==> post vs ⊢ post vs) (hOk : blkAbsorbsArm64 fn fuel b = true) :
    |==> wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit b args ⊢
    wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit b args := by
  induction fuel generalizing b args with
  | zero => cases hOk
  | succ fuel ih =>
    unfold blkAbsorbsArm64 at hOk
    cases hBlk : fn.blocks[b]? with
    | none => simp [hBlk] at hOk
    | some blk =>
      simp only [hBlk] at hOk
      have hE := ProofLib.V4.wpBlockTerm_elim (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit b args
      have hU := ProofLib.V4.wpBlockTerm_unfold (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit b args
      refine Entails.trans (bupd_mono hE) (Entails.trans ?_ hU)
      unfold ProofLib.V4.wpBlockStep; rw [hBlk]; dsimp only
      rw [(progArch arm64V4Arch .erased P ext cfg onExit).emitLeak_erased]
      rw [show ∀ (Q : SepProp), (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepConj
        (progArch arm64V4Arch .erased P ext cfg onExit).logic.emp Q = Q from
        fun Q => AtomSep.emp_sepConj Q]
      let termOk := match blk.term with
        | .ret _ => true
        | .br tgt _ => blkAbsorbsArm64 fn fuel tgt
        | .condBr _ tb _ eb _ => blkAbsorbsArm64 fn fuel tb && blkAbsorbsArm64 fn fuel eb
        | _ => false
      have hLoop : ∀ (ops : List ProofLib.V4.Op) (env : List Val), opsAbsorbArm64 termOk ops = true →
          |==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env
            (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext b
              (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit)
              post tailPost blk.term env') ⊢
          wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit ops env
            (fun env' => wpTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext b
              (wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab post tailPost onExit)
              post tailPost blk.term env') := by
        intro ops; induction ops with
        | nil =>
          intro env hOps; simp only [opsAbsorbArm64] at hOps
          cases hT : blk.term with
          | ret rv => exact hPost (envGetList env rv)
          | br tgt av => simp only [termOk, hT] at hOps; exact ih hOps
          | condBr c tb ta eb ea =>
            simp only [termOk, hT, Bool.and_eq_true] at hOps
            dsimp only [wpOps, ProofLib.V4.wpTerm]
            rw [(progArch arm64V4Arch .erased P ext cfg onExit).emitLeak_erased]
            rw [show ∀ (Q : SepProp), (progArch arm64V4Arch .erased P ext cfg onExit).logic.sepConj
              (progArch arm64V4Arch .erased P ext cfg onExit).logic.emp Q = Q from
              fun Q => AtomSep.emp_sepConj Q]
            split
            · exact ih hOps.1
            · exact ih hOps.2
          | _ => simp only [termOk, hT] at hOps; cases hOps
        | cons op rest ihOps =>
          intro env hOps
          cases op with
          | pure pop av =>
            exact (@ProofLib.Arm64.V5.instElimBupdArm64WpOpsPure P ext cfg ab onExit pop av rest env _ ⟨ihOps _ hOps⟩).elim_bupd
          | load w a => exact (ProofLib.Arm64.V5.instElimBupdArm64ProgWpOpsLoad P ext cfg ab onExit w a rest env _).elim_bupd
          | store w a v => exact (ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore P ext cfg ab onExit w a v rest env _).elim_bupd
          | call s c a => exact (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall P ext cfg ab onExit s c a rest env _).elim_bupd
          | _ => cases hOps
      exact hLoop blk.ops args.reverse hOk

private theorem wpBlk_bupd_sub {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {fn : ProofLib.V4.V4Fn} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {postFn : List Val → SepProp}
    {Pre A B R : SepProp} {b : BlockId} {args : List Val}
    (hpull : Pre ⊢ A ∗ R) (hsub : A ⊢ |==> B)
    (hnext : (B ∗ R) ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab
      (fun rets => |==> postFn rets) (fun rets => |==> postFn rets) onExit b args)
    (habs : blkAbsorbsArm64 fn 10 b = true := by decide +kernel) :
    Pre ⊢ wpBlockTerm (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg fn ab
      (fun rets => |==> postFn rets) (fun rets => |==> postFn rets) onExit b args :=
  Entails.trans hpull (Entails.trans (sepConj_mono_left _ hsub) (Entails.trans (bupd_frame_r _ _)
    (Entails.trans (bupd_mono hnext) (wpBlockTerm_bupd_arm64 (fun _ => Entails.of_eq (AtomSep.bupd_trans _)) habs))))

private theorem expand_loop_blk12 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padFin : List (BitVec 8)) (okmLen k remOkm : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoMax : info.length < 2 ^ 59) (hpad0 : bufPad0.length = 63)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem' ⊢
      (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
        [.int .w64 (BitVec.ofNat 64 k'), .int .w64 hkdfPtr,
         .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k')), .int .w64 64#64,
         .int .w64 (BitVec.ofNat 64 rem'), .int .w64 (ab 0 + 64#64),
         .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)])
    (hpadFin : padFin.length = 63 - (((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]).length % 64)
    (oldPos : BitVec 8) :
    let msg := ((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]
    let chunk := min remOkm 32
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
      SpillSlots infoCellPtr ab ∗
      ptsTo (ab 0 + 32#64) .full ((hkdfBlocks F prk info k).getLastD []) ∗
      ptsTo (ab 0 + 64#64) .full (msg.drop (64 * (msg.length / 64))) ∗
      ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
      ptsToU8 (ab 0 + 127#64) .full oldPos ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
        (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 12
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 hkdfPtr,
       .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k)), .int .w64 (BitVec.ofNat 64 chunk),
       .int .w64 64#64, .int .w64 (BitVec.ofNat 64 remOkm),
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 (msg.length % 64))] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h208_n := (ha_k 208 (by decide +kernel)).1
  have h240_n := (ha_k 240 (by decide +kernel)).1
  have h240_a := (ha_k 240 (by decide +kernel)).2 (by decide +kernel)
  set msg := ((hkdfBlocks F prk info k).getLastD []) ++ info ++ [BitVec.ofNat 8 (k + 1)]
  set chunk := min remOkm 32
  have hprevLen : ((hkdfBlocks F prk info k).getLastD []).length = 32 := hkdfBlocks_getLastD_length F prk info k hk1
  have hmsgLen : msg.length = 32 + info.length + 1 := by dsimp only [msg]; rw [List.length_append, List.length_append, hprevLen]; simp
  have hbsFin : (hmacSha256Bytes F prk msg padFin).length = 144 := hmacSha256Bytes_length F prk msg padFin hpadFin
  generalize hbsFin_eq : hmacSha256Bytes F prk msg padFin = bsFin at hbsFin
  have hmod64 : msg.length % 64 < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremMsgLen : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hmgFin := merge_hmac_parts7 (ab 0 + 64#64) (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64))
    (ab 0 + 127#64) (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 168#64) (ab 0 + 200#64)
    (msg.drop (64 * (msg.length / 64))) padFin (BitVec.ofNat 8 (msg.length % 64))
    ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F prk)))
    (BitVec.ofNat 64 (1 + msg.length / 64)) (F sha256IV (hmacOpadBlock F prk)) bsFin
    (by rw [hremMsgLen]) (by omega)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by have := (ha_k 64 (by decide +kernel)).1; omega)
    (by rw [← hbsFin_eq]; rfl)
  unfold ptsToU8 at hmgFin
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block 3
  have htrPos : (BitVec.ofNat 64 (msg.length % 64)).truncate 8 = BitVec.ofNat 8 (msg.length % 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [ProofLib.V4.Tactics.val_encodeLE_w8, htrPos]
  refine entails_sub (A := ptsTo (ab 0 + 64#64) .full (msg.drop (64 * (msg.length / 64))) ∗
      ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
      ptsTo (ab 0 + 127#64) .full [BitVec.ofNat 8 (msg.length % 64)] ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
        (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64) (by sep_perm) (Entails.of_eq hmgFin) ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, h144⟩ :=
    ptsTo_split_144_eq bsFin hbsFin
  have hsp64 := h144 (ab 0 + 64#64); have hsp240 := h144 (ab 0 + 240#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsp64 hsp240
  rw [hsp64]
  prog_alloca_split (ab 0 + 240#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 65
  simp only [encodeLE_decodeLE_16 hc0, encodeLE_decodeLE_16 hc1, encodeLE_decodeLE_16 hc2,
    encodeLE_decodeLE_16 hc3, encodeLE_decodeLE_16 hc4, encodeLE_decodeLE_16 hc5,
    encodeLE_decodeLE_16 hc6, encodeLE_decodeLE_16 hc7, encodeLE_decodeLE_16 hc8]
  refine entails_sub (by sep_perm) (Entails.of_eq hsp64.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hsp240.symm) ?_
  have hown : ptsTo (ab 0 + 240#64) .full bsFin ⊢ |==> HmacSha256Own F (ab 0 + 240#64) prk msg := by
    rw [← hbsFin_eq]; exact hmacOwn_intro F (ab 0 + 240#64) prk msg padFin h240_a (by omega) hpadFin
  refine wpOps_call_hmacFin (outPtr := ab 0 + 208#64) (selfPtr := ab 0 + 240#64) (key := prk) (streamed := msg)
    (by simp [envGetList, envGet]) ⟨by omega, by omega⟩
    (Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 240#64) .full bsFin ∗ _)
      (Entails.trans (sepConj_mono_left _ hown) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
    fun _ => ?_
  prog_steps_block 8
  have htNext32 : (hmacWith F prk msg).length = 32 := hmacWith_length F prk msg
  generalize htNext_eq : hmacWith F prk msg = tNext at htNext32 ⊢
  have hchunkLe : chunk ≤ 32 := Nat.min_le_right _ _; have hchunkRem : chunk ≤ remOkm := Nat.min_le_left _ _
  have hcurNw : (okmPtr + BitVec.ofNat 64 (32 * k)).toNat + remOkm ≤ 2 ^ 64 := by
    have hadd : (okmPtr + BitVec.ofNat 64 (32 * k)).toNat = okmPtr.toNat + 32 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 * k < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]; omega
  have hspOkm : ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm =
      (ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) chunk ∗
        ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k + chunk)) (remOkm - chunk)) := by
    conv_lhs => rw [show remOkm = chunk + (remOkm - chunk) by omega, ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add]
  have hspT := AtomSep.ptsTo_split_at (addr := ab 0 + 208#64) (dq := .full) (bs := tNext) (n := chunk) (by omega) (by omega)
  refine wpOps_call_memcpy (dq := .full) (dst := okmPtr + BitVec.ofNat 64 (32 * k)) (src := ab 0 + 208#64)
    (lenBv := BitVec.ofNat 64 chunk) (srcBs := tNext.take chunk) (n := chunk) (by simp [envGetList, envGet])
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) ⟨by simp; omega, by omega, by omega⟩
    (Entails.trans (by rw [hspOkm, hspT]; sep_perm) (bupd_intro _)) fun r1 => ?_
  have hmOkm := ptsTo_merge_at okmPtr .full (hkdfBlocks F prk info k).flatten (tNext.take chunk) (32 * k)
    (hkdfBlocks_flatten_length F prk info k) (by simp; omega)
  refine entails_sub (by sep_perm) (Entails.of_eq hspT.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmOkm) ?_
  obtain ⟨t0, t1, ht0, ht1, ht32⟩ := ptsTo_split_32_eq tNext htNext32
  obtain ⟨p0, p1, hp0, hp1, hp32⟩ := ptsTo_split_32_eq ((hkdfBlocks F prk info k).getLastD []) hprevLen
  have hspT2 := ht32 (ab 0 + 208#64); have hspP2 := hp32 (ab 0 + 32#64); have hmPrev := ht32 (ab 0 + 32#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspT2 hspP2 hmPrev
  dsimp only [SpillSlots]
  rw [hspT2, hspP2]
  prog_steps_block 25
  simp only [encodeLE_decodeLE_16 ht0, encodeLE_decodeLE_16 ht1]
  refine entails_sub (by sep_perm) (Entails.of_eq hspT2.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmPrev.symm) ?_
  have hsubRem : BitVec.ofNat 64 remOkm - BitVec.ofNat 64 chunk = BitVec.ofNat 64 (remOkm - chunk) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  rw [hsubRem]
  have hdemBoth : (ptsTo (ab 0 + 64#64) .full bsFin ∗ ptsTo (ab 0 + 208#64) .full tNext) ⊢
      |==> (ptsToUninit (ab 0 + 64#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32) :=
    AtomSep.bupd_sep_pair (ptsTo_demote_eq _ bsFin hbsFin) (ptsTo_demote_eq _ tNext htNext32)
  split_ifs with hdone
  · have hremEq : remOkm = chunk := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change remOkm - chunk = 0 at ht; omega
    have hlast := hkdfExpand_last_chunk F prk info k remOkm hrem1 (by omega); rw [hsum] at hlast
    refine wpBlk_bupd_sub (by sep_perm) hdemBoth ?_
    refine Entails.trans ?_ (expand_blk25_ret (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr r1
      dqHkdf dqCell dqInfo prk info bufPad0 tNext okmLen tp ab h400 hhkdfAl hhkdfNw hpad0 htNext32)
    rw [show remOkm - chunk = 0 by omega, ptsToUninit_zero, ← hremEq, ← htNext_eq]
    dsimp only [msg, SpillSlots]; rw [hlast]; sep_perm
  · have hremGt32 : 32 < remOkm := by
      have hne : remOkm - chunk ≠ 0 := fun hz => hdone (by rw [hz]; rfl); omega
    have hch32 : chunk = 32 := Nat.min_eq_right (by omega)
    rw [show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat],
        hch32, AtomSep.atomAddr_add_off_add, show 32 * k + 32 = 32 * (k + 1) by omega]
    refine wpBlk_bupd_sub (by sep_perm) hdemBoth ?_
    refine Entails.trans ?_ (hih (k + 1) (remOkm - 32) (by omega) (by omega) (by omega) (by omega))
    dsimp only [LoopInv, SpillSlots]
    rw [List.take_of_length_le (by omega : tNext.length ≤ 32), ← htNext_eq]
    dsimp only [msg]; rw [hkdfBlocks_step_flatten F prk info k, ← hkdfBlocks_getLastD_succ F prk info k]; sep_perm

private theorem expand_loop_blk22 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen k remOkm : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoMax : info.length < 2 ^ 59) (hpad0 : bufPad0.length = 63)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem' ⊢
      (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
        [.int .w64 (BitVec.ofNat 64 k'), .int .w64 hkdfPtr,
         .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k')), .int .w64 64#64,
         .int .w64 (BitVec.ofNat 64 rem'), .int .w64 (ab 0 + 64#64),
         .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)])
    (hpadMid : padMid.length = 63 - (((hkdfBlocks F prk info k).getLastD []) ++ info).length % 64) :
    let msg0 := ((hkdfBlocks F prk info k).getLastD []) ++ info
    let chunk := min remOkm 32
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
      SpillSlots infoCellPtr ab ∗
      ptsTo (ab 0 + 32#64) .full ((hkdfBlocks F prk info k).getLastD []) ∗
      ptsTo (ab 0 + 64#64) .full (hmacSha256Bytes F prk msg0 padMid) ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 22
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 hkdfPtr,
       .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k)), .int .w64 (BitVec.ofNat 64 chunk),
       .int .w64 (BitVec.ofNat 64 remOkm), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1; have h128_n := (ha_k 128 (by decide +kernel)).1
  have h128_a := (ha_k 128 (by decide +kernel)).2 (by decide +kernel); have h240_n := (ha_k 240 (by decide +kernel)).1
  have hkLt255 : k < 255 := by omega
  set msg0 := ((hkdfBlocks F prk info k).getLastD []) ++ info
  set pos := msg0.length % 64; set nblk := msg0.length / 64; set rem := msg0.drop (64 * nblk)
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block
  split_ifs with hk255
  · exfalso; have h := congrArg BitVec.toNat (beq_iff_eq.mp hk255)
    simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at h; omega
  · prog_alloca_split (ab 0 + 240#64) into [1, 143]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    have hspMsg := hmacBytes_split F (ab 0 + 64#64) .full prk msg0 padMid (by omega) hpadMid
    rw [show (ab 0 + 64#64) + 63#64 = ab 0 + 127#64 by rw [AtomSep.atomAddr_add_off_add],
        show (ab 0 + 64#64) + 64#64 = ab 0 + 128#64 by rw [AtomSep.atomAddr_add_off_add],
        show (ab 0 + 64#64) + 96#64 = ab 0 + 160#64 by rw [AtomSep.atomAddr_add_off_add],
        show (ab 0 + 64#64) + 104#64 = ab 0 + 168#64 by rw [AtomSep.atomAddr_add_off_add],
        show (ab 0 + 64#64) + 136#64 = ab 0 + 200#64 by rw [AtomSep.atomAddr_add_off_add]] at hspMsg
    rw [hspMsg]
    prog_enter; prog_steps_block 20
    have htrK1 : (BitVec.zeroExtend 64 ((BitVec.ofNat 64 k).truncate 32 + 1#32)).truncate 8 = BitVec.ofNat 8 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hpos64E : BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    rw [ProofLib.V4.Tactics.val_encodeLE_w8, htrK1]
    split_ifs with hpos63
    · have heq63 : pos = 63 := by
        have h := congrArg BitVec.toNat (beq_iff_eq.mp hpos63)
        simp only [show msg0.length % 64 = pos from rfl, hpos64E, BitVec.toNat_sub,
          BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h
        change (2 ^ 32 - 63 + pos % 2 ^ 64 % 2 ^ 32) % 2 ^ 32 = 0 at h; omega
      have hpad0' : padMid = [] := List.eq_nil_of_length_eq_zero (by omega)
      prog_enter; prog_steps_block 5
      have hdem127 : ptsToU8 (ab 0 + 127#64) .full (BitVec.ofNat 8 pos) ⊢ |==> ptsToUninit (ab 0 + 127#64) 1 := by
        unfold ptsToU8; exact ptsTo_demote_eq (ab 0 + 127#64) _ (n := 1) rfl
      refine wpOps_call_memcpy (dq := .full) (dst := ab 0 + 127#64) (src := ab 0 + 240#64) (lenBv := 1#64)
        (srcBs := [BitVec.ofNat 8 (k + 1)]) (n := 1)
        (by simp [envGetList, envGet, show msg0.length % 64 = 63 from heq63]) rfl
        ⟨rfl, by have := (ha_k 127 (by decide +kernel)).1; omega, by omega⟩
        (Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 127#64) .full (BitVec.ofNat 8 pos) ∗ _)
          (Entails.trans (sepConj_mono_left _ hdem127) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
        fun _ => ?_
      prog_steps_block 15
      rw [ProofLib.V4.Tactics.val_encodeLE_w64]
      have hblk64 : (ptsTo (ab 0 + 64#64) .full rem ∗ ptsTo (ab 0 + 127#64) .full [BitVec.ofNat 8 (k + 1)]) =
          ptsTo (ab 0 + 64#64) .full (rem ++ [BitVec.ofNat 8 (k + 1)]) := by
        rw [show ab 0 + 127#64 = (ab 0 + 64#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add]]
        exact ptsTo_merge_at (ab 0 + 64#64) .full rem [BitVec.ofNat 8 (k + 1)] 63 (by omega) (by simp)
      refine wpOps_call_sha256 (stPtr := ab 0 + 128#64) (blkPtr := ab 0 + 64#64) (dqBlk := .full)
        (st := (chunks64 (msg0.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))
        (n := 1) (bs := rem ++ [BitVec.ofNat 8 (k + 1)]) (by simp [envGetList, envGet])
        ⟨Nat.le_refl 1, by decide +kernel, by simp; omega, h128_a, by omega, by simp; omega⟩
        (by rw [← hblk64]; dsimp only [rem, nblk]; sep_perm) ?_
      prog_steps_block
      have hdiv1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64 = nblk + 1 := by simp; omega
      have hmod1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = 0 := by simp; omega
      have hpadR : rem.length = 63 - (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 := by rw [hmod1]; omega
      have hdrop1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).drop (64 * ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64)) = [] := by
        rw [hdiv1]; exact List.drop_eq_nil_of_le (by simp; omega)
      have hst1 : (chunks64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).take (64 * (nblk + 1)))).foldl F
          (F sha256IV (hmacIpadBlock F prk)) =
          (chunks64 (rem ++ [BitVec.ofNat 8 (k + 1)])).foldl F
            ((chunks64 (msg0.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))) := by
        have hl : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length = 64 * (nblk + 1) := by simp; omega
        rw [show (msg0 ++ [BitVec.ofNat 8 (k + 1)]).take (64 * (nblk + 1)) = msg0.take (64 * nblk) ++ (rem ++ [BitVec.ofNat 8 (k + 1)]) by
          rw [← hl, List.take_length, ← List.append_assoc, List.take_append_drop],
          CryptoHmacInit.chunks64_append_of_dvd _ _ (by rw [List.length_take_of_le (by omega)]; omega), List.foldl_append]
      have hnblk1 : BitVec.ofNat 64 (1 + nblk) + 1#64 = BitVec.ofNat 64 (1 + (nblk + 1)) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      have hdem240 : (ptsTo (ab 0 + 240#64) .full [BitVec.ofNat 8 (k + 1)] ∗ ptsToUninit (ab 0 + 241#64) 143) ⊢
          |==> ptsToUninit (ab 0 + 240#64) 144 := by
        rw [show ab 0 + 241#64 = (ab 0 + 240#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
        exact demote_byte_144 (ab 0 + 240#64) _
      refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64) by rw [hmod1]]
      refine Entails.trans ?_ (expand_loop_blk12 (pl := pl) F shaInv
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 rem okmLen k remOkm tp ab hab h400
        hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpadR (BitVec.ofNat 8 (k + 1)))
      rw [hpad0', ← hblk64, hdrop1, hdiv1, hmod1, hst1, show msg0.length / 64 = nblk from rfl, hnblk1, BitVec.add_zero]
      simp only [ptsTo_nil]; unfold ptsToU8 ptsToU64; sep_perm
    · have hlt63 : pos < 63 := by
        by_contra hge; apply hpos63
        rw [show msg0.length % 64 = 63 by omega]; rfl
      obtain ⟨hdB, tlPad, hpadCons⟩ : ∃ b tl, padMid = b :: tl :=
        List.exists_cons_of_ne_nil (by intro hn; simp [hn] at hpadMid; omega)
      have hpadTailLen : tlPad.length = 63 - (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 := by
        rw [show (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = pos + 1 by simp; omega]
        simp [hpadCons] at hpadMid; omega
      have hspPad : ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 pos) .full padMid =
          (ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 pos) .full [hdB] ∗
            ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (pos + 1)) .full tlPad) := by
        have htl : tlPad.length + 1 = 63 - pos := by simpa [hpadCons] using hpadMid
        rw [hpadCons, show hdB :: tlPad = [hdB] ++ tlPad from rfl, ptsTo_append (by simp; omega), List.length_singleton,
            show (ab 0 + 64#64 + BitVec.ofNat 64 pos) + 1#64 = ab 0 + 64#64 + BitVec.ofNat 64 (pos + 1) by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]]
      rw [show msg0.length % 64 = pos from rfl, hspPad, hpos64E]
      prog_enter; prog_steps_block
      have hdiv1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length / 64 = nblk := by simp; omega
      have hmod1 : (msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64 = pos + 1 := by simp; omega
      have hposSucc : BitVec.zeroExtend 64 ((BitVec.ofNat 64 pos).truncate 32 + 1#32) =
          BitVec.ofNat 64 ((msg0 ++ [BitVec.ofNat 8 (k + 1)]).length % 64) := by
        rw [hmod1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
      have hmgRem := ptsTo_merge_at (ab 0 + 64#64) .full rem [BitVec.ofNat 8 (k + 1)] pos hremLen (by simp; omega)
      have hdem240 : (ptsTo (ab 0 + 240#64) .full [BitVec.ofNat 8 (k + 1)] ∗ ptsToUninit (ab 0 + 241#64) 143) ⊢
          |==> ptsToUninit (ab 0 + 240#64) 144 := by
        rw [show ab 0 + 241#64 = (ab 0 + 240#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
        exact demote_byte_144 (ab 0 + 240#64) _
      rw [ProofLib.V4.Tactics.val_encodeLE_w8, htrK1, hposSucc]
      refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
      refine Entails.trans ?_ (expand_loop_blk12 (pl := pl) F shaInv
        hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 tlPad okmLen k remOkm tp ab hab h400
        hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpadTailLen (BitVec.ofNat 8 pos))
      rw [hdiv1, hmod1, List.drop_append_of_le_length (Nat.mul_div_le msg0.length 64),
          List.take_append_of_le_length (Nat.mul_div_le msg0.length 64), ← hmgRem]
      dsimp only [rem, nblk, pos]; sep_perm

private theorem expand_loop_blk19 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen k remOkm : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hinfoGe32 : 32 ≤ info.length)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem' ⊢
      (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
        [.int .w64 (BitVec.ofNat 64 k'), .int .w64 hkdfPtr,
         .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k')), .int .w64 64#64,
         .int .w64 (BitVec.ofNat 64 rem'), .int .w64 (ab 0 + 64#64),
         .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)]) :
    let prev := (hkdfBlocks F prk info k).getLastD []
    let chunk := min remOkm 32
    let rest := info.drop 32
    let q := rest.length / 64
    let buf63 := (prev ++ info.take 32).take 63
    let st1 := F (F sha256IV (hmacIpadBlock F prk)) (prev ++ info.take 32)
    (ptsTo (ab 0 + 64#64) .full buf63 ∗ ptsToU8 (ab 0 + 127#64) .full 0#8 ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (rest.take (64 * q))).foldl F st1)) ∗
      ptsToU64 (ab 0 + 160#64) .full (2#64 + BitVec.ofNat 64 q) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
      ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      SpillSlots infoCellPtr ab ∗
      ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗ ptsTo (ab 0 + 32#64) .full prev) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 19
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 hkdfPtr,
       .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k)), .int .w64 (BitVec.ofNat 64 chunk),
       .int .w64 (infoPtr + 32#64), .int .w64 (BitVec.ofNat 64 rest.length),
       .int .w64 (BitVec.ofNat 64 remOkm), .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1
  set prev := (hkdfBlocks F prk info k).getLastD []
  have hprevLen : prev.length = 32 := hkdfBlocks_getLastD_length F prk info k hk1
  set rest := info.drop 32; set q := rest.length / 64; set r := rest.length % 64
  have hrestLen : rest.length = info.length - 32 := List.length_drop
  have hr64 : r < 64 := Nat.mod_lt _ (by decide +kernel)
  set buf63 := (prev ++ info.take 32).take 63
  have hbuf63 : buf63.length = 63 := by simp [buf63, hprevLen]; omega
  set st1 := F (F sha256IV (hmacIpadBlock F prk)) (prev ++ info.take 32)
  have hinfoSp32 := AtomSep.ptsTo_split_at (addr := infoPtr) (dq := dqInfo) (bs := info) (n := 32) hinfoGe32 (by omega)
  have hrestNw : (infoPtr + 32#64).toNat + rest.length ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos rest.length with hr0 | hrpos
    · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · rw [show (infoPtr + 32#64).toNat = infoPtr.toNat + 32 by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega, hrestLen]; omega
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block 10
  rw [ProofLib.V4.Tactics.val_encodeLE_w8, bv_and_align64_eq (by omega : rest.length < 2 ^ 60),
      bv_and_mod64_eq (by omega : rest.length < 2 ^ 60)]
  have htrR : (BitVec.ofNat 64 r).truncate 8 = BitVec.ofNat 8 r := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hrestSp := AtomSep.ptsTo_split_at (addr := infoPtr + 32#64) (dq := dqInfo) (bs := rest) (n := 64 * q) (Nat.mul_div_le _ 64) (by omega)
  have hremRLen : (rest.drop (64 * q)).length = r := by simp [q, r]; omega
  have hremRNw : ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat + (rest.drop (64 * q)).length ≤ 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · rw [hremRLen, hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · have hdm : 64 * q + r = rest.length := Nat.div_add_mod rest.length 64
      rw [show ((infoPtr + 32#64) + BitVec.ofNat 64 (64 * q)).toNat = (infoPtr + 32#64).toNat + 64 * q by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * q < 2 ^ 64), Nat.mod_eq_of_lt (by omega)],
        hremRLen]; omega
  have hdemR := demote_take_at (ab 0 + 64#64) buf63 r (by omega) (by omega)
  refine wpOps_call_memcpy (dq := dqInfo) (dst := ab 0 + 64#64) (src := (infoPtr + 32#64) + BitVec.ofNat 64 (64 * q))
    (lenBv := BitVec.ofNat 64 r) (srcBs := rest.drop (64 * q)) (n := r) (by simp [envGetList, envGet, q, r])
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨hremRLen, by omega, by rw [← hremRLen]; exact hremRNw⟩
    (Entails.trans (by dsimp only [ExpandCallerFrame]; rw [hinfoSp32, hrestSp]; sep_perm : _ ⊢ ptsTo (ab 0 + 64#64) .full buf63 ∗ _)
      (Entails.trans (sepConj_mono_left _ hdemR) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
    fun _ => ?_
  prog_steps_block 1
  prog_enter; prog_steps_block 2
  have hpadR : (buf63.drop r).length = 63 - (prev ++ info).length % 64 := by
    rw [List.length_drop, hbuf63, show (prev ++ info).length % 64 = r by rw [List.length_append, hprevLen]; dsimp only [r]; rw [hrestLen]; omega]
  have hmg := merge_hmac_parts7 (ab 0 + 64#64) (ab 0 + 64#64 + BitVec.ofNat 64 r)
    (ab 0 + 127#64) (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 168#64) (ab 0 + 200#64)
    (rest.drop (64 * q)) (buf63.drop r) (BitVec.ofNat 8 r)
    ((chunks64 (rest.take (64 * q))).foldl F st1) (2#64 + BitVec.ofNat 64 q)
    (F sha256IV (hmacOpadBlock F prk)) (hmacSha256Bytes F prk (prev ++ info) (buf63.drop r))
    (by rw [hremRLen]) (by simp [hremRLen, hbuf63]; omega)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by omega)
    (hmacSha256Bytes_stream32_ge32 F prk prev info (buf63.drop r) hprevLen hinfoGe32)
  refine Entails.trans ?_ (expand_loop_blk22 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
    dqHkdf dqCell dqInfo prk info bufPad0 (buf63.drop r) okmLen k remOkm tp ab hab h400
    hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpadR)
  dsimp only [ExpandCallerFrame]; rw [← hmg, hinfoSp32, hrestSp, htrR]; unfold ptsToU8; sep_perm

private theorem expand_loop_blk14 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen k remOkm : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63)
    (hk1 : 1 ≤ k) (hrem1 : 1 ≤ remOkm) (hsum : 32 * k + remOkm = okmLen)
    (hih : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen →
      LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k' rem' ⊢
      (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
        [.int .w64 (BitVec.ofNat 64 k'), .int .w64 hkdfPtr,
         .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k')), .int .w64 64#64,
         .int .w64 (BitVec.ofNat 64 rem'), .int .w64 (ab 0 + 64#64),
         .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)]) :
    let chunk := min remOkm 32
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsTo okmPtr .full (hkdfBlocks F prk info k).flatten ∗
      ptsToUninit (okmPtr + BitVec.ofNat 64 (32 * k)) remOkm ∗ shaInv ∗
      SpillSlots infoCellPtr ab ∗
      ptsTo (ab 0 + 32#64) .full ((hkdfBlocks F prk info k).getLastD []) ∗
      ptsTo (ab 0 + 64#64) .full (hmacSha256Bytes F prk [] bufPad0) ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 14
      [.int .w64 (BitVec.ofNat 64 k), .int .w64 hkdfPtr,
       .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k)), .int .w64 (BitVec.ofNat 64 chunk),
       .int .w64 64#64, .int .w64 (BitVec.ofNat 64 remOkm),
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 400#64), .int .w64 0#64] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1; have h96_n := (ha_k 96 (by decide +kernel)).1
  have h128_n := (ha_k 128 (by decide +kernel)).1; have h128_a := (ha_k 128 (by decide +kernel)).2 (by decide +kernel)
  set prev := (hkdfBlocks F prk info k).getLastD []
  have hprevLen : prev.length = 32 := hkdfBlocks_getLastD_length F prk info k hk1
  have hspBs0 : ptsTo (ab 0 + 64#64) .full (hmacSha256Bytes F prk [] bufPad0) =
      (ptsTo (ab 0 + 64#64) .full (bufPad0.take 32) ∗ ptsTo (ab 0 + 96#64) .full (bufPad0.drop 32) ∗
        ptsToU8 (ab 0 + 127#64) .full 0#8 ∗
        ptsTo (ab 0 + 128#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 160#64) .full 1#64 ∗
        ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 200#64) .full 1#64) := by
    have hsplitBuf := AtomSep.ptsTo_split_at (addr := ab 0 + 64#64) (dq := .full) (bs := bufPad0) (n := 32) (by omega) (by omega)
    rw [AtomSep.atomAddr_add_off_add] at hsplitBuf
    rw [hmacBytes_split F (ab 0 + 64#64) .full prk [] bufPad0 (by omega) (by simpa using hpad0)]
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
      chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
      ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    rw [hsplitBuf]; sep_perm
  obtain ⟨b0, b1, hb0, hb1, hb32⟩ := ptsTo_split_32_eq (bufPad0.take 32) (by simp [hpad0])
  obtain ⟨p0, p1, hp0, hp1, hp32⟩ := ptsTo_split_32_eq prev hprevLen
  have hspB := hb32 (ab 0 + 64#64); have hspP := hp32 (ab 0 + 32#64); have hmP64 := hp32 (ab 0 + 64#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspB hspP hmP64
  dsimp only [SpillSlots, ExpandCallerFrame, hkdfCtx, MidBlockCtx.wpBlk]
  rw [hspBs0, hspB, hspP]
  prog_enter; prog_steps_block 45
  simp only [encodeLE_decodeLE_16 hp0, encodeLE_decodeLE_16 hp1, ProofLib.V4.Tactics.val_encodeLE_w8]
  refine entails_sub (by sep_perm) (Entails.of_eq hspP.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmP64.symm) ?_
  split_ifs with hlt32
  · have hinfoLt32 : info.length < 32 := by
      revert hlt32; simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    prog_enter; prog_steps_block 10
    have hdemInfo := demote_take_at (ab 0 + 96#64) (bufPad0.drop 32) info.length (by simp [hpad0]; omega) (by simp [hpad0])
    refine wpOps_call_memcpy (dq := dqInfo) (dst := ab 0 + 96#64) (src := infoPtr)
      (lenBv := BitVec.ofNat 64 info.length) (srcBs := info) (n := info.length)
      (by simp [envGetList, envGet])
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) ⟨rfl, by omega, hinfoNw⟩
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 96#64) .full (bufPad0.drop 32) ∗ _)
        (Entails.trans (sepConj_mono_left _ hdemInfo) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
      fun _ => ?_
    prog_steps_block 1
    prog_enter; prog_steps_block 8
    rw [ProofLib.V4.Tactics.val_encodeLE_w8]
    have hpad32 : ((bufPad0.drop 32).drop info.length).length = 63 - (prev ++ info).length % 64 := by
      simp [hpad0, hprevLen, Nat.mod_eq_of_lt (by omega : 32 + info.length < 64)]
    have hmgPI : (ptsTo (ab 0 + 64#64) .full prev ∗ ptsTo (ab 0 + 96#64) .full info) =
        ptsTo (ab 0 + 64#64) .full (prev ++ info) := by
      rw [show ab 0 + 96#64 = (ab 0 + 64#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add]]
      exact ptsTo_merge_at (ab 0 + 64#64) .full prev info 32 hprevLen (by omega)
    have htr32 : (BitVec.zeroExtend 64 (32#32 + (BitVec.ofNat 64 info.length).truncate 32)).truncate 8 =
        BitVec.ofNat 8 (32 + info.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hmg := merge_hmac_parts7 (ab 0 + 64#64) (ab 0 + 96#64 + BitVec.ofNat 64 info.length)
      (ab 0 + 127#64) (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 168#64) (ab 0 + 200#64)
      (prev ++ info) ((bufPad0.drop 32).drop info.length) (BitVec.ofNat 8 (32 + info.length))
      (F sha256IV (hmacIpadBlock F prk)) 1#64 (F sha256IV (hmacOpadBlock F prk))
      (hmacSha256Bytes F prk (prev ++ info) ((bufPad0.drop 32).drop info.length))
      (by simp [hprevLen, BitVec.add_assoc, BitVec.ofNat_add]; rw [← BitVec.add_assoc, show (64#64 : BitVec 64) + 32#64 = 96#64 from rfl])
      (by simp [hprevLen, hpad0]; omega)
      (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
      (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
      (by rw [AtomSep.atomAddr_add_off_add]) (by omega)
      (hmacSha256Bytes_stream32_lt32 F prk prev info (bufPad0.drop 32) hprevLen hinfoLt32)
    refine Entails.trans ?_ (expand_loop_blk22 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 ((bufPad0.drop 32).drop info.length) okmLen k remOkm tp ab hab h400
      hhkdfAl hhkdfNw hokmMax hokmNw hinfoMax hpad0 hk1 hrem1 hsum hih hpad32)
    rw [← hmg, ← hmgPI, htr32]; dsimp only [ExpandCallerFrame, SpillSlots]
    unfold ptsToU8; sep_perm
  · have hinfoGe32 : 32 ≤ info.length := by
      revert hlt32; simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    prog_enter; prog_steps_block
    -- Block 16
    set rest := info.drop 32; set q := rest.length / 64
    have hrestLen : rest.length = info.length - 32 := List.length_drop
    have hinfoSp32 := AtomSep.ptsTo_split_at (addr := infoPtr) (dq := dqInfo) (bs := info) (n := 32) hinfoGe32 (by omega)
    have hrestNw : (infoPtr + 32#64).toNat + rest.length ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos rest.length with hr0 | hrpos
      · rw [hr0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · rw [show (infoPtr + 32#64).toNat = infoPtr.toNat + 32 by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega, hrestLen]; omega
    prog_enter; prog_steps_block 8
    have hdem32 : (ptsTo (ab 0 + 96#64) .full (bufPad0.drop 32) ∗ ptsTo (ab 0 + 127#64) .full [32#8]) ⊢
        |==> ptsToUninit (ab 0 + 96#64) 32 := by
      rw [show ab 0 + 127#64 = (ab 0 + 96#64) + 31#64 by rw [AtomSep.atomAddr_add_off_add],
          ptsTo_merge_at (ab 0 + 96#64) .full (bufPad0.drop 32) [32#8] 31 (by simp [hpad0]) (by decide +kernel)]
      exact ptsTo_demote_eq (ab 0 + 96#64) _ (n := 32) (by simp [hpad0])
    refine wpOps_call_memcpy (dq := dqInfo) (dst := ab 0 + 96#64) (src := infoPtr) (lenBv := 32#64)
      (srcBs := info.take 32) (n := 32) (by simp [envGetList, envGet]) rfl
      ⟨by simp; omega, by omega, by omega⟩
      (Entails.trans (by rw [hinfoSp32]; sep_perm : _ ⊢ (ptsTo (ab 0 + 96#64) .full (bufPad0.drop 32) ∗ ptsTo (ab 0 + 127#64) .full [32#8]) ∗ _)
        (Entails.trans (sepConj_mono_left _ hdem32) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
      fun _ => ?_
    prog_steps_block 15
    rw [ProofLib.V4.Tactics.val_encodeLE_w64,
        show ptsTo (ab 0 + 160#64) .full (leBytes64 2#64) = ptsToU64 (ab 0 + 160#64) .full 2#64 from rfl]
    have hblk0 : (ptsTo (ab 0 + 64#64) .full prev ∗ ptsTo (ab 0 + 96#64) .full (info.take 32)) =
        ptsTo (ab 0 + 64#64) .full (prev ++ info.take 32) := by
      rw [show ab 0 + 96#64 = (ab 0 + 64#64) + 32#64 by rw [AtomSep.atomAddr_add_off_add]]
      exact ptsTo_merge_at (ab 0 + 64#64) .full prev (info.take 32) 32 hprevLen (by simp; omega)
    refine wpOps_call_sha256 (stPtr := ab 0 + 128#64) (blkPtr := ab 0 + 64#64) (dqBlk := .full)
      (st := F sha256IV (hmacIpadBlock F prk)) (n := 1) (bs := prev ++ info.take 32)
      (by simp [envGetList, envGet])
      ⟨Nat.le_refl 1, by decide +kernel, by simp [hprevLen]; omega, h128_a, by omega, by simp [hprevLen]; omega⟩
      (by rw [← hblk0]; sep_perm) ?_
    have hblk0Sp : ptsTo (ab 0 + 64#64) .full (prev ++ info.take 32) =
        (ptsTo (ab 0 + 64#64) .full ((prev ++ info.take 32).take 63) ∗
          ptsTo (ab 0 + 127#64) .full [(prev ++ info.take 32)[63]'(by simp [hprevLen]; omega)]) := by
      have h := AtomSep.ptsTo_split_at (addr := ab 0 + 64#64) (dq := .full) (bs := prev ++ info.take 32) (n := 63) (by simp [hprevLen]; omega) (by simp [hprevLen]; omega)
      rw [AtomSep.atomAddr_add_off_add, List.drop_eq_getElem_cons (by simp [hprevLen]; omega),
          List.drop_eq_nil_of_le (by simp [hprevLen]; omega)] at h; exact h
    rw [hblk0Sp]
    prog_steps_block
    rw [ProofLib.V4.Tactics.val_encodeLE_w8]
    have hrestSub : BitVec.ofNat 64 info.length - 32#64 = BitVec.ofNat 64 rest.length := by
      rw [hrestLen]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]; simp [BitVec.toNat_ofNat]; omega
    rw [hrestSub]
    have hdemSpill : ptsTo (ab 0) .full (leBytes64 (infoPtr + 32#64)) ⊢ |==> ptsToUninit (ab 0) 8 :=
      ptsTo_demote_eq (ab 0) _ (by simp [leBytes64])
    refine wpBlk_bupd_sub (by sep_perm) hdemSpill ?_
    set st1 := F (F sha256IV (hmacIpadBlock F prk)) (prev ++ info.take 32)
    rw [show (chunks64 (prev ++ info.take 32)).foldl F (F sha256IV (hmacIpadBlock F prk)) = st1 by
      rw [CryptoHmacInit.chunks64_exact_one _ (by simp [hprevLen]; omega)]; rfl]
    prog_enter; prog_steps_block
    rw [bv_lsr6_eq (by omega : rest.length < 2 ^ 60)]
    split_ifs with hq0
    · have hqz : q = 0 := by
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp hq0)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)] at ht; exact ht
      refine Entails.trans ?_ (expand_loop_blk19 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info bufPad0 okmLen k remOkm tp ab hab h400 hhkdfAl hhkdfNw
        hokmMax hokmNw hinfoNw hinfoMax hpad0 hinfoGe32 hk1 hrem1 hsum hih)
      dsimp only [ExpandCallerFrame, SpillSlots]
      rw [show (info.drop 32).length / 64 = q from rfl, hqz, Nat.mul_zero, List.take_zero,
          chunks64_of_length_lt (by simp), List.foldl_nil,
          show (2#64 : BitVec 64) + BitVec.ofNat 64 0 = 2#64 from rfl, hinfoSp32]
      unfold ptsToU8; sep_perm
    · have hq1 : 1 ≤ q := by by_contra hlt; exact hq0 (by rw [show rest.length / 64 = 0 by omega]; rfl)
      prog_enter; prog_steps_block 12
      rw [ProofLib.V4.Tactics.val_encodeLE_w64]
      have hrestSp := AtomSep.ptsTo_split_at (addr := infoPtr + 32#64) (dq := dqInfo) (bs := rest) (n := 64 * q) (Nat.mul_div_le _ 64) (by omega)
      refine wpOps_call_sha256 (stPtr := ab 0 + 128#64) (blkPtr := infoPtr + 32#64) (dqBlk := dqInfo)
        (st := st1) (n := q) (bs := rest.take (64 * q)) (by simp [envGetList, envGet, q])
        ⟨hq1, by omega, List.length_take_of_le (Nat.mul_div_le _ 64), h128_a, by omega,
          by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
        (by rw [hrestSp]; sep_perm) ?_
      prog_steps_block 1
      refine Entails.trans ?_ (expand_loop_blk19 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info bufPad0 okmLen k remOkm tp ab hab h400 hhkdfAl hhkdfNw
        hokmMax hokmNw hinfoNw hinfoMax hpad0 hinfoGe32 hk1 hrem1 hsum hih)
      dsimp only [ExpandCallerFrame, SpillSlots]
      rw [show (info.drop 32).length / 64 = q from rfl, hinfoSp32, hrestSp]
      unfold ptsToU8 ptsToU64; sep_perm

private theorem expand_loop_blk13 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63)
    (k0 rem0 : Nat) (hk0 : 1 ≤ k0) (hrem0 : 1 ≤ rem0) (hsum0 : 32 * k0 + rem0 = okmLen) :
    LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k0 rem0 ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
      [.int .w64 (BitVec.ofNat 64 k0), .int .w64 hkdfPtr,
       .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k0)), .int .w64 64#64,
       .int .w64 (BitVec.ofNat 64 rem0), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)] := by
  suffices ∀ remOkm k, 1 ≤ k → 1 ≤ remOkm → 32 * k + remOkm = okmLen →
      LoopInv F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 ab k remOkm ⊢
      (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 13
        [.int .w64 (BitVec.ofNat 64 k), .int .w64 hkdfPtr,
         .int .w64 (okmPtr + BitVec.ofNat 64 (32 * k)), .int .w64 64#64,
         .int .w64 (BitVec.ofNat 64 remOkm), .int .w64 (ab 0 + 64#64),
         .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)] from this rem0 k0 hk0 hrem0 hsum0
  intro remOkm; induction remOkm using Nat.strongRecOn with | ind remOkm ih =>
  intro k hk1 hrem1 hsum
  have hih' : ∀ k' rem', rem' < remOkm → 1 ≤ k' → 1 ≤ rem' → 32 * k' + rem' = okmLen → _ :=
    fun k' rem' hlt hk' hrem' hsum' => ih rem' hlt k' hk' hrem' hsum'
  have hbs0 : (hmacSha256Bytes F prk [] bufPad0).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad0 (by simpa using hpad0)
  generalize hbs0_eq : hmacSha256Bytes F prk [] bufPad0 = bs0 at hbs0
  obtain ⟨d0, d1, d2, d3, d4, d5, d7, d8, e6, e7, e8, d6, d9,
      hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, he6, he7, he8,
      hd3_eq, hspHkdf, hrechunk, hm144⟩ := ptsTo_hkdf_copy_chunks bs0 hbs0
  have hspH := hspHkdf hkdfPtr dqHkdf
  have hrc := hrechunk (ab 0 + 272#64)
  have hmWork := hm144 (ab 0 + 64#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hrc hmWork
  dsimp only [LoopInv, ExpandCallerFrame, hkdfCtx, MidBlockCtx.wpBlk]
  rw [hbs0_eq, hspH]
  prog_alloca_split (ab 0 + 64#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  prog_alloca_split (ab 0 + 240#64) into [16, 16, 8, 16, 16, 8, 64]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_enter; prog_steps_block 55
  simp only [encodeLE_decodeLE_16 hd4, encodeLE_decodeLE_16 hd5, encodeLE_decodeLE_16 hd7,
    encodeLE_decodeLE_16 hd8, encodeLE_decodeLE_8 hd6, encodeLE_decodeLE_8 hd9]
  refine entails_sub (by sep_perm) (Entails.of_eq hrc) ?_
  prog_steps_block 30
  simp only [encodeLE_decodeLE_16 hd2, encodeLE_decodeLE_16 hd3, encodeLE_decodeLE_16 he6,
    encodeLE_decodeLE_16 he7, encodeLE_decodeLE_16 he8]
  have hd3_sp := ptsTo_split_15_1 (ab 0 + 112#64) d3 hd3
  have hd3_byte : d3[15]'(by omega) = 0#8 := by
    simp only [hd3_eq, ← hbs0_eq]; exact bs0_byte_63 F prk bufPad0 hpad0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd, hd3_byte] at hd3_sp
  rw [hd3_sp]
  prog_steps_block 25
  rw [show BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] = 0#64 from rfl]
  simp only [encodeLE_decodeLE_16 hd0, encodeLE_decodeLE_16 hd1]
  refine entails_sub (by sep_perm) (Entails.of_eq hd3_sp.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmWork) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hspH.symm) ?_
  rw [select_min32 (by omega : remOkm ≤ 8160)]
  have hdem240 := demote_scratch5_144 (ab 0 + 240#64) d4 d5 e6 e7 e8 hd4 hd5 he6 he7 he8
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hdem240
  refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
  refine Entails.trans ?_ (expand_loop_blk14 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
    dqHkdf dqCell dqInfo prk info bufPad0 okmLen k remOkm tp ab hab h400 hhkdfAl hhkdfNw
    hokmMax hokmNw hinfoNw hinfoMax hpad0 hk1 hrem1 hsum hih')
  dsimp only [ExpandCallerFrame]; rw [hbs0_eq]; sep_perm

/-! ## 4. Iteration 1 (`ir_0 .. ir_10`) & Top-Level Theorem -/

private theorem expand_iter1_blk9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padFin : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63)
    (hpadFin : padFin.length = 63 - (info ++ [1#8]).length % 64) (oldPos : BitVec 8) :
    let msg := info ++ [1#8]
    let chunk1 := min okmLen 32
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsToUninit okmPtr okmLen ∗ shaInv ∗ SpillSlots infoCellPtr ab ∗ ptsToUninit (ab 0 + 32#64) 32 ∗
      ptsTo (ab 0 + 64#64) .full (msg.drop (64 * (msg.length / 64))) ∗
      ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
      ptsToU8 (ab 0 + 127#64) .full oldPos ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
        (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 9
      [.int .w64 hkdfPtr, .int .w64 okmPtr, .int .w64 (BitVec.ofNat 64 chunk1),
       .int .w64 (BitVec.ofNat 64 (okmLen - chunk1)), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 (msg.length % 64))] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h208_n := (ha_k 208 (by decide +kernel)).1; have h240_n := (ha_k 240 (by decide +kernel)).1
  have h240_a := (ha_k 240 (by decide +kernel)).2 (by decide +kernel)
  set msg := info ++ [1#8]; set chunk1 := min okmLen 32
  have hmsgLen : msg.length = info.length + 1 := by simp [msg]
  have hbsFin : (hmacSha256Bytes F prk msg padFin).length = 144 := hmacSha256Bytes_length F prk msg padFin hpadFin
  generalize hbsFin_eq : hmacSha256Bytes F prk msg padFin = bsFin at hbsFin
  have hmod64 : msg.length % 64 < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremMsgLen : (msg.drop (64 * (msg.length / 64))).length = msg.length % 64 := by simp; omega
  have hmgFin := merge_hmac_parts7 (ab 0 + 64#64) (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64))
    (ab 0 + 127#64) (ab 0 + 128#64) (ab 0 + 160#64) (ab 0 + 168#64) (ab 0 + 200#64)
    (msg.drop (64 * (msg.length / 64))) padFin (BitVec.ofNat 8 (msg.length % 64))
    ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F (F sha256IV (hmacIpadBlock F prk)))
    (BitVec.ofNat 64 (1 + msg.length / 64)) (F sha256IV (hmacOpadBlock F prk)) bsFin
    (by rw [hremMsgLen]) (by omega)
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by rw [AtomSep.atomAddr_add_off_add])
    (by rw [AtomSep.atomAddr_add_off_add]) (by have := (ha_k 64 (by decide +kernel)).1; omega)
    (by rw [← hbsFin_eq]; rfl)
  unfold ptsToU8 at hmgFin
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block 3
  have htrPos : (BitVec.ofNat 64 (msg.length % 64)).truncate 8 = BitVec.ofNat 8 (msg.length % 64) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [ProofLib.V4.Tactics.val_encodeLE_w8, htrPos]
  refine entails_sub (A := ptsTo (ab 0 + 64#64) .full (msg.drop (64 * (msg.length / 64))) ∗
      ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (msg.length % 64)) .full padFin ∗
      ptsTo (ab 0 + 127#64) .full [BitVec.ofNat 8 (msg.length % 64)] ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (msg.take (64 * (msg.length / 64)))).foldl F
        (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + msg.length / 64)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64) (by sep_perm) (Entails.of_eq hmgFin) ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, h144⟩ :=
    ptsTo_split_144_eq bsFin hbsFin
  have hsp64 := h144 (ab 0 + 64#64); have hsp240 := h144 (ab 0 + 240#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hsp64 hsp240
  rw [hsp64]
  prog_alloca_split (ab 0 + 240#64) into [16, 16, 16, 16, 16, 16, 16, 16, 16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 60
  simp only [encodeLE_decodeLE_16 hc0, encodeLE_decodeLE_16 hc1, encodeLE_decodeLE_16 hc2,
    encodeLE_decodeLE_16 hc3, encodeLE_decodeLE_16 hc4, encodeLE_decodeLE_16 hc5,
    encodeLE_decodeLE_16 hc6, encodeLE_decodeLE_16 hc7, encodeLE_decodeLE_16 hc8]
  refine entails_sub (by sep_perm) (Entails.of_eq hsp64.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hsp240.symm) ?_
  have hown : ptsTo (ab 0 + 240#64) .full bsFin ⊢ |==> HmacSha256Own F (ab 0 + 240#64) prk msg := by
    rw [← hbsFin_eq]; exact hmacOwn_intro F (ab 0 + 240#64) prk msg padFin h240_a (by omega) hpadFin
  refine wpOps_call_hmacFin (outPtr := ab 0 + 208#64) (selfPtr := ab 0 + 240#64) (key := prk) (streamed := msg)
    (by simp [envGetList, envGet]) ⟨by omega, by omega⟩
    (Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 240#64) .full bsFin ∗ _)
      (Entails.trans (sepConj_mono_left _ hown) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
    fun _ => ?_
  prog_steps_block 8
  have ht132 : (hmacWith F prk msg).length = 32 := hmacWith_length F prk msg
  generalize ht1_eq : hmacWith F prk msg = t1 at ht132 ⊢
  have hch1Le : chunk1 ≤ 32 := Nat.min_le_right _ _; have hch1Okm : chunk1 ≤ okmLen := Nat.min_le_left _ _
  have hspOkm : ptsToUninit okmPtr okmLen =
      (ptsToUninit okmPtr chunk1 ∗ ptsToUninit (okmPtr + BitVec.ofNat 64 chunk1) (okmLen - chunk1)) := by
    conv_lhs => rw [show okmLen = chunk1 + (okmLen - chunk1) by omega, ptsToUninit_add (by omega)]
  have hspT1 := AtomSep.ptsTo_split_at (addr := ab 0 + 208#64) (dq := .full) (bs := t1) (n := chunk1) (by omega) (by omega)
  refine wpOps_call_memcpy (dq := .full) (dst := okmPtr) (src := ab 0 + 208#64)
    (lenBv := BitVec.ofNat 64 chunk1) (srcBs := t1.take chunk1) (n := chunk1)
    (by simp [envGetList, envGet]) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨by simp; omega, by omega, by omega⟩
    (Entails.trans (by rw [hspOkm, hspT1]; sep_perm) (bupd_intro _)) fun r1 => ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hspT1.symm) ?_
  obtain ⟨u0, u1, hu0, hu1, hu32⟩ := ptsTo_split_32_eq t1 ht132
  have hspT2 := hu32 (ab 0 + 208#64); have hmPrev := hu32 (ab 0 + 32#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hspT2 hmPrev
  dsimp only [SpillSlots]
  rw [hspT2]
  prog_alloca_split (ab 0 + 32#64) into [16, 16]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_steps_block 20
  simp only [encodeLE_decodeLE_16 hu0, encodeLE_decodeLE_16 hu1]
  refine entails_sub (by sep_perm) (Entails.of_eq hspT2.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmPrev.symm) ?_
  have hdemBoth : (ptsTo (ab 0 + 64#64) .full bsFin ∗ ptsTo (ab 0 + 208#64) .full t1) ⊢
      |==> (ptsToUninit (ab 0 + 64#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32) :=
    AtomSep.bupd_sep_pair (ptsTo_demote_eq _ bsFin hbsFin) (ptsTo_demote_eq _ t1 ht132)
  split_ifs with hdone
  · have hokmLe32 : okmLen ≤ 32 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hdone)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; change okmLen - chunk1 = 0 at ht; omega
    have hchEq : chunk1 = okmLen := Nat.min_eq_left hokmLe32
    refine wpBlk_bupd_sub (by sep_perm) hdemBoth ?_
    refine Entails.trans ?_ (expand_blk25_ret (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr r1
      dqHkdf dqCell dqInfo prk info bufPad0 t1 okmLen tp ab h400 hhkdfAl hhkdfNw hpad0 ht132)
    rw [show okmLen.sub chunk1 = 0 by simp [hchEq], hchEq, ptsToUninit_zero, ← ht1_eq]
    dsimp only [msg, SpillSlots]; rw [hkdfExpand_le32 F prk info okmLen hokmLe32]; sep_perm
  · have hokmGt32 : 32 < okmLen := by
      have hne : okmLen - chunk1 ≠ 0 := fun hz => hdone (by rw [hz]; rfl); omega
    have hch32 : chunk1 = 32 := Nat.min_eq_right (by omega)
    prog_enter; prog_steps_block
    rw [hch32]
    refine wpBlk_bupd_sub (by sep_perm) hdemBoth ?_
    refine Entails.trans ?_ (expand_loop_blk13 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 okmLen tp ab hab h400 hhkdfAl hhkdfNw hokmMax hokmNw
      hinfoNw hinfoMax hpad0 1 (okmLen - 32) (Nat.le_refl 1) (by omega) (by omega))
    dsimp only [LoopInv, SpillSlots]
    rw [List.take_of_length_le (by omega : t1.length ≤ 32), ← ht1_eq]
    rw [show (hkdfBlocks F prk info 1).flatten = hmacWith F prk msg by simp [hkdfBlocks, msg],
        show (hkdfBlocks F prk info 1).getLastD [] = hmacWith F prk msg by simp [hkdfBlocks, msg]]
    sep_perm

private theorem expand_iter1_blk2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hlt63 : info.length % 64 < 63)
    (hpadMid : padMid.length = 63 - info.length % 64) :
    let chunk1 := min okmLen 32; let nblk := info.length / 64; let pos := info.length % 64
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsToUninit okmPtr okmLen ∗ shaInv ∗ SpillSlots infoCellPtr ab ∗ ptsToUninit (ab 0 + 32#64) 32 ∗
      ptsTo (ab 0 + 64#64) .full (info.drop (64 * nblk)) ∗
      ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 pos) .full padMid ∗
      ptsToU8 (ab 0 + 127#64) .full (BitVec.ofNat 8 pos) ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToU8 (ab 0 + 240#64) .full 1#8 ∗
      ptsToUninit (ab 0 + 241#64) 143 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 2
      [.int .w64 hkdfPtr, .int .w64 okmPtr, .int .w64 (BitVec.ofNat 64 chunk1),
       .int .w64 (BitVec.ofNat 64 (okmLen - chunk1)), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 400#64), .int .w64 (BitVec.ofNat 64 pos), .int .w64 1#64] := by
  dsimp only; set nblk := info.length / 64; set pos := info.length % 64
  have hremLen : (info.drop (64 * nblk)).length = pos := by simp [nblk, pos]; omega
  obtain ⟨hdB, tlPad, hpadCons⟩ : ∃ b tl, padMid = b :: tl :=
    List.exists_cons_of_ne_nil (by intro hn; simp [hn] at hpadMid; omega)
  have hpadTailLen : tlPad.length = 63 - (info ++ [1#8]).length % 64 := by
    rw [show (info ++ [1#8]).length % 64 = pos + 1 by simp [pos]; omega]; simp [hpadCons] at hpadMid; omega
  have hspPad : ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 pos) .full padMid =
      (ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 pos) .full [hdB] ∗
        ptsTo (ab 0 + 64#64 + BitVec.ofNat 64 (pos + 1)) .full tlPad) := by
    have htl : tlPad.length + 1 = 63 - pos := by simpa [hpadCons] using hpadMid
    rw [hpadCons, show hdB :: tlPad = [hdB] ++ tlPad from rfl, ptsTo_append (by simp; omega), List.length_singleton,
        show (ab 0 + 64#64 + BitVec.ofNat 64 pos) + 1#64 = ab 0 + 64#64 + BitVec.ofNat 64 (pos + 1) by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]]
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  rw [hspPad]
  prog_enter; prog_steps_block
  rw [ProofLib.V4.Tactics.val_encodeLE_w8]
  have hdiv1 : (info ++ [1#8]).length / 64 = nblk := by simp [nblk]; omega
  have hmod1 : (info ++ [1#8]).length % 64 = pos + 1 := by simp [pos]; omega
  have hmgRem := ptsTo_merge_at (ab 0 + 64#64) .full (info.drop (64 * nblk)) [1#8] pos hremLen (by simp; omega)
  rw [show BitVec.zeroExtend 64 ((BitVec.ofNat 64 pos).truncate 32 + 1#32) = BitVec.ofNat 64 ((info ++ [1#8]).length % 64) by
    rw [hmod1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega]
  have hdem240 : (ptsToU8 (ab 0 + 240#64) .full 1#8 ∗ ptsToUninit (ab 0 + 241#64) 143) ⊢
      |==> ptsToUninit (ab 0 + 240#64) 144 := by
    unfold ptsToU8; rw [show ab 0 + 241#64 = (ab 0 + 240#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact demote_byte_144 (ab 0 + 240#64) 1#8
  refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
  refine Entails.trans ?_ (expand_iter1_blk9 (pl := pl) F shaInv
    hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 tlPad okmLen tp ab hab h400
    hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hpadTailLen (BitVec.ofNat 8 pos))
  rw [hdiv1, hmod1, List.drop_append_of_le_length (Nat.mul_div_le info.length 64),
      List.take_append_of_le_length (Nat.mul_div_le info.length 64), ← hmgRem]
  dsimp only [nblk, pos]; sep_perm

private theorem expand_iter1_blk8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 padMid : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (heq63 : info.length % 64 = 63)
    (hpadMid : padMid.length = 63 - info.length % 64) :
    let chunk1 := min okmLen 32; let nblk := info.length / 64
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsToUninit okmPtr okmLen ∗ shaInv ∗ SpillSlots infoCellPtr ab ∗ ptsToUninit (ab 0 + 32#64) 32 ∗
      ptsTo (ab 0 + 64#64) .full (info.drop (64 * nblk)) ∗
      ptsTo (ab 0 + 64#64 + 63#64) .full padMid ∗
      ptsToU8 (ab 0 + 127#64) .full 63#8 ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))) ∗
      ptsToU64 (ab 0 + 160#64) .full (BitVec.ofNat 64 (1 + nblk)) ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToU8 (ab 0 + 240#64) .full 1#8 ∗
      ptsToUninit (ab 0 + 241#64) 143 ∗ ptsToUninit (ab 0 + 384#64) 16) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 8
      [.int .w64 hkdfPtr, .int .w64 okmPtr, .int .w64 (BitVec.ofNat 64 chunk1),
       .int .w64 (BitVec.ofNat 64 (okmLen - chunk1)), .int .w64 (ab 0 + 64#64),
       .int .w64 (ab 0 + 400#64), .int .w64 63#64] := by
  dsimp only; obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1; have h128_n := (ha_k 128 (by decide +kernel)).1
  have h128_a := (ha_k 128 (by decide +kernel)).2 (by decide +kernel); have h240_n := (ha_k 240 (by decide +kernel)).1
  set nblk := info.length / 64; set rem := info.drop (64 * nblk)
  have hremLen : rem.length = 63 := by simp [rem, nblk]; omega
  have hpadNil : padMid = [] := List.eq_nil_of_length_eq_zero (by omega)
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block 8
  have hdem127 : ptsToU8 (ab 0 + 127#64) .full 63#8 ⊢ |==> ptsToUninit (ab 0 + 127#64) 1 := by
    unfold ptsToU8; exact ptsTo_demote_eq (ab 0 + 127#64) [63#8] (n := 1) rfl
  refine wpOps_call_memcpy (dq := .full) (dst := ab 0 + 127#64) (src := ab 0 + 240#64) (lenBv := 1#64)
    (srcBs := [1#8]) (n := 1) (by simp [envGetList, envGet]) rfl
    ⟨rfl, by have := (ha_k 127 (by decide +kernel)).1; omega, by omega⟩
    (Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 127#64) .full 63#8 ∗ _)
      (Entails.trans (sepConj_mono_left _ hdem127) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by unfold ptsToU8; sep_perm)))))
    fun _ => ?_
  prog_steps_block 15
  rw [ProofLib.V4.Tactics.val_encodeLE_w64]
  have hblk64 : (ptsTo (ab 0 + 64#64) .full rem ∗ ptsTo (ab 0 + 127#64) .full [1#8]) =
      ptsTo (ab 0 + 64#64) .full (rem ++ [1#8]) := by
    rw [show ab 0 + 127#64 = (ab 0 + 64#64) + 63#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact ptsTo_merge_at (ab 0 + 64#64) .full rem [1#8] 63 hremLen (by decide +kernel)
  refine wpOps_call_sha256 (stPtr := ab 0 + 128#64) (blkPtr := ab 0 + 64#64) (dqBlk := .full)
    (st := (chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk)))
    (n := 1) (bs := rem ++ [1#8]) (by simp [envGetList, envGet])
    ⟨Nat.le_refl 1, by decide +kernel, by simp [hremLen], h128_a, by omega, by simp [hremLen]; omega⟩
    (by rw [← hblk64]; dsimp only [rem, nblk]; sep_perm) ?_
  prog_steps_block
  have hdiv1 : (info ++ [1#8]).length / 64 = nblk + 1 := by simp [nblk]; omega
  have hmod1 : (info ++ [1#8]).length % 64 = 0 := by simp; omega
  have hpadR : rem.length = 63 - (info ++ [1#8]).length % 64 := by rw [hmod1]; omega
  have hdrop1 : (info ++ [1#8]).drop (64 * ((info ++ [1#8]).length / 64)) = [] := by
    rw [hdiv1]; exact List.drop_eq_nil_of_le (by simp [nblk]; omega)
  have hst1 : (chunks64 ((info ++ [1#8]).take (64 * (nblk + 1)))).foldl F (F sha256IV (hmacIpadBlock F prk)) =
      (chunks64 (rem ++ [1#8])).foldl F ((chunks64 (info.take (64 * nblk))).foldl F (F sha256IV (hmacIpadBlock F prk))) := by
    have hl : (info ++ [1#8]).length = 64 * (nblk + 1) := by simp [nblk]; omega
    rw [show (info ++ [1#8]).take (64 * (nblk + 1)) = info.take (64 * nblk) ++ (rem ++ [1#8]) by
      rw [← hl, List.take_length, ← List.append_assoc, List.take_append_drop],
      CryptoHmacInit.chunks64_append_of_dvd _ _ (by rw [List.length_take_of_le (by omega)]; omega), List.foldl_append]
  have hnblk1 : BitVec.ofNat 64 (1 + nblk) + 1#64 = BitVec.ofNat 64 (1 + (nblk + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hdem240 : (ptsTo (ab 0 + 240#64) .full [1#8] ∗ ptsToUninit (ab 0 + 241#64) 143) ⊢
      |==> ptsToUninit (ab 0 + 240#64) 144 := by
    rw [show ab 0 + 241#64 = (ab 0 + 240#64) + 1#64 by rw [AtomSep.atomAddr_add_off_add]]
    exact demote_byte_144 (ab 0 + 240#64) 1#8
  refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 ((info ++ [1#8]).length % 64) by rw [hmod1]]
  refine Entails.trans ?_ (expand_iter1_blk9 (pl := pl) F shaInv
    hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info bufPad0 rem okmLen tp ab hab h400
    hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hpadR 1#8)
  rw [hpadNil, ← hblk64, hdrop1, hdiv1, hmod1, hst1, show info.length / 64 = nblk from rfl, hnblk1, BitVec.add_zero]
  simp only [ptsTo_nil]; unfold ptsToU8 ptsToU64; sep_perm

private theorem expand_iter1_blk3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hge64 : 64 ≤ info.length) :
    (ptsTo (ab 0 + 64#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 127#64) .full 0#8 ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 160#64) .full 1#64 ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
      ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      SpillSlots infoCellPtr ab ∗ ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0 + 32#64) 32) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 3
      [.int .w64 64#64, .int .w64 0#64, .int .w64 hkdfPtr, .int .w64 okmPtr,
       .int .w64 (BitVec.ofNat 64 (min okmLen 32)), .int .w64 (BitVec.ofNat 64 okmLen),
       .int .w64 infoPtr, .int .w64 (BitVec.ofNat 64 info.length),
       .int .w64 (ab 0 + 64#64), .int .w64 (BitVec.ofNat 64 info.length - 64#64),
       .int .w64 (ab 0 + 400#64)] := by
  obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1; have h128_n := (ha_k 128 (by decide +kernel)).1
  have h128_a := (ha_k 128 (by decide +kernel)).2 (by decide +kernel)
  set chunk1 := min okmLen 32
  have hsubOkm : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 chunk1 = BitVec.ofNat 64 (okmLen - chunk1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  set nblk := info.length / 64; set pos := info.length % 64; set rem := info.drop (64 * nblk)
  have hnblk1 : 1 ≤ nblk := by omega
  have hpos64 : pos < 64 := Nat.mod_lt _ (by decide +kernel)
  have hremLen : rem.length = pos := by simp [rem, nblk, pos]; omega
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_enter; prog_steps_block
  prog_enter; prog_steps_block
  rw [bv_lsr6_eq (by omega), bv_and_align64_eq (by omega), bv_and_mod64_eq (by omega)]
  split_ifs with hnz
  · exfalso; have h := congrArg BitVec.toNat (beq_iff_eq.mp hnz); simp [BitVec.toNat_ofNat] at h; omega
  · prog_enter; prog_steps_block 12
    rw [ProofLib.V4.Tactics.val_encodeLE_w64]
    have hinfoSp := AtomSep.ptsTo_split_at (addr := infoPtr) (dq := dqInfo) (bs := info) (n := 64 * nblk) (Nat.mul_div_le _ 64) (by omega)
    refine wpOps_call_sha256 (stPtr := ab 0 + 128#64) (blkPtr := infoPtr) (dqBlk := dqInfo)
      (st := F sha256IV (hmacIpadBlock F prk)) (n := nblk) (bs := info.take (64 * nblk))
      (by simp [envGetList, envGet, nblk])
      ⟨hnblk1, by omega, List.length_take_of_le (Nat.mul_div_le _ 64), h128_a, by omega,
        by rw [List.length_take_of_le (Nat.mul_div_le _ 64)]; omega⟩
      (by dsimp only [ExpandCallerFrame]; rw [hinfoSp]; sep_perm) ?_
    prog_steps_block 1
    prog_alloca_split (ab 0 + 240#64) into [1, 143]
    simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    prog_enter; prog_steps_block 8
    have htrPos : (BitVec.ofNat 64 pos).truncate 8 = BitVec.ofNat 8 pos := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [ProofLib.V4.Tactics.val_encodeLE_w8, show info.length % 64 = pos from rfl, htrPos,
        show ptsTo (ab 0 + 127#64) .full [BitVec.ofNat 8 pos] = ptsToU8 (ab 0 + 127#64) .full (BitVec.ofNat 8 pos) from rfl]
    have hremNw : (infoPtr + BitVec.ofNat 64 (64 * nblk)).toNat + rem.length ≤ 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos pos with hp0 | hppos
      · rw [hremLen, hp0, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
      · have hdm : 64 * nblk + pos = info.length := Nat.div_add_mod info.length 64
        rw [show (infoPtr + BitVec.ofNat 64 (64 * nblk)).toNat = infoPtr.toNat + 64 * nblk by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * nblk < 2 ^ 64), Nat.mod_eq_of_lt (by omega)],
          hremLen]; omega
    have hdemPos := demote_take_at (ab 0 + 64#64) bufPad0 pos (by omega) (by omega)
    refine wpOps_call_memcpy (dq := dqInfo) (dst := ab 0 + 64#64) (src := infoPtr + BitVec.ofNat 64 (64 * nblk))
      (lenBv := BitVec.ofNat 64 pos) (srcBs := rem) (n := pos) (by simp [envGetList, envGet, nblk, pos])
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      ⟨hremLen, by omega, by rw [← hremLen]; exact hremNw⟩
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 64#64) .full bufPad0 ∗ _)
        (Entails.trans (sepConj_mono_left _ hdemPos) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
      fun _ => ?_
    prog_steps_block 22
    have hpos64E : BitVec.zeroExtend 64 (BitVec.ofNat 8 pos) = BitVec.ofNat 64 pos := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
    have h1n : (1#64 : BitVec 64) + BitVec.ofNat 64 nblk = BitVec.ofNat 64 (1 + nblk) := by rw [← BitVec.ofNat_add]
    rw [ProofLib.V4.Tactics.val_encodeLE_w8, hsubOkm, hpos64E]
    split_ifs with hne63
    · have hlt63 : pos < 63 := by
        by_contra hge; rw [show pos = 63 by omega] at hne63; cases hne63
      refine Entails.trans ?_ (expand_iter1_blk2 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop pos) okmLen tp ab hab h400
        hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hlt63 (by simp [hpad0, pos]))
      dsimp only [ExpandCallerFrame]
      rw [hinfoSp, show info.length / 64 = nblk from rfl, h1n]
      dsimp only [rem, pos]; unfold ptsToU8 ptsToU64; sep_perm
    · have heq63 : pos = 63 := by
        have h : ((BitVec.ofNat 64 pos).truncate 32 - 63#32 == 0#32) = true := by
          cases h' : ((BitVec.ofNat 64 pos).truncate 32 - 63#32 == 0#32)
          · exfalso; exact hne63 (by rw [h']; rfl)
          · rfl
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
        simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht
        change (2 ^ 32 - 63 + pos % 2 ^ 64 % 2 ^ 32) % 2 ^ 32 = 0 at ht; omega
      rw [show BitVec.ofNat 64 pos = 63#64 by rw [heq63]]
      refine Entails.trans ?_ (expand_iter1_blk8 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop pos) okmLen tp ab hab h400
        hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 heq63 (by simp [hpad0, pos]))
      dsimp only [ExpandCallerFrame]
      rw [hinfoSp, show info.length / 64 = nblk from rfl, h1n, heq63]
      dsimp only [rem, pos]; unfold ptsToU8 ptsToU64; sep_perm

private theorem expand_iter1_blk1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) (hlt64 : info.length < 64) :
    (ptsTo (ab 0 + 64#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 127#64) .full 0#8 ∗
      ptsTo (ab 0 + 128#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 160#64) .full 1#64 ∗
      ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
      ptsToU64 (ab 0 + 200#64) .full 1#64 ∗
      ptsToUninit (ab 0 + 240#64) 144 ∗ ptsToUninit (ab 0 + 208#64) 32 ∗ ptsToUninit (ab 0 + 384#64) 16 ∗
      ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      SpillSlots infoCellPtr ab ∗ ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0 + 32#64) 32) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 1
      [.int .w64 0#64, .int .w64 hkdfPtr, .int .w64 okmPtr,
       .int .w64 (BitVec.ofNat 64 (min okmLen 32)), .int .w64 (BitVec.ofNat 64 okmLen),
       .int .w64 infoPtr, .int .w64 (BitVec.ofNat 64 info.length),
       .int .w64 (ab 0 + 64#64), .int .w64 (ab 0 + 400#64)] := by
  obtain ⟨_, _, ha_k⟩ := alloca400_facts hab h400
  have h64_n := (ha_k 64 (by decide +kernel)).1; set chunk1 := min okmLen 32
  have hsubOkm : BitVec.ofNat 64 okmLen - BitVec.ofNat 64 chunk1 = BitVec.ofNat 64 (okmLen - chunk1) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
    simp [BitVec.toNat_ofNat]; omega
  dsimp only [hkdfCtx, MidBlockCtx.wpBlk]
  prog_alloca_split (ab 0 + 240#64) into [1, 143]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  prog_enter; prog_steps_block 6
  have hdemInfo := demote_take_at (ab 0 + 64#64) bufPad0 info.length (by omega) (by omega)
  refine wpOps_call_memcpy (dq := dqInfo) (dst := ab 0 + 64#64) (src := infoPtr)
    (lenBv := BitVec.ofNat 64 info.length) (srcBs := info) (n := info.length)
    (by simp [envGetList, envGet]) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    ⟨rfl, by omega, hinfoNw⟩
    (Entails.trans (by dsimp only [ExpandCallerFrame]; sep_perm : _ ⊢ ptsTo (ab 0 + 64#64) .full bufPad0 ∗ _)
      (Entails.trans (sepConj_mono_left _ hdemInfo) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm)))))
    fun _ => ?_
  prog_steps_block 30
  have htrI : (BitVec.ofNat 64 info.length).truncate 32 &&& 255#32 = BitVec.ofNat 32 info.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have htr8I : (BitVec.zeroExtend 64 ((BitVec.ofNat 64 info.length).truncate 32)).truncate 8 =
      BitVec.ofNat 8 info.length := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  have hzxI : BitVec.zeroExtend 64 (BitVec.ofNat 32 info.length) = BitVec.ofNat 64 info.length := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega
  have hdiv0 : info.length / 64 = 0 := Nat.div_eq_of_lt hlt64
  have hmod0 : info.length % 64 = info.length := Nat.mod_eq_of_lt hlt64
  rw [ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w8, htrI, htr8I, hzxI, hsubOkm]
  split_ifs with heq63_br
  · have heq63 : info.length = 63 := by
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq63_br)
      simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at ht; omega
    have heq63m : info.length % 64 = 63 := by rw [hmod0, heq63]
    rw [show BitVec.ofNat 64 info.length = 63#64 by rw [heq63]]
    refine Entails.trans ?_ (expand_iter1_blk8 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop info.length) okmLen tp ab hab h400
      hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 heq63m (by simp [hpad0, hmod0]))
    dsimp only [ExpandCallerFrame]
    rw [hdiv0, Nat.mul_zero, List.drop_zero, List.take_zero, chunks64_of_length_lt (by simp), List.foldl_nil,
        heq63, show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl]
    unfold ptsToU8; sep_perm
  · have hlt63 : info.length % 64 < 63 := by
      rw [hmod0]; by_contra hge; apply heq63_br
      rw [show info.length = 63 by omega]; rfl
    rw [← hmod0]
    refine Entails.trans ?_ (expand_iter1_blk2 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 (bufPad0.drop info.length) okmLen tp ab hab h400
      hhkdfAl hhkdfNw hokm1 hokmMax hokmNw hinfoNw hinfoMax hpad0 hlt63 (by simp [hpad0, hmod0]))
    dsimp only [ExpandCallerFrame]
    rw [hdiv0, Nat.mul_zero, List.drop_zero, List.take_zero, chunks64_of_length_lt (by simp), List.foldl_nil,
        hmod0, show BitVec.ofNat 64 (1 + 0) = 1#64 from rfl]
    unfold ptsToU8; sep_perm

private theorem ptsTo_hkdf_copy_chunks0 (bs : List (BitVec 8)) (h : bs.length = 144) :
    ∃ (d0 d1 d2 d3 d4 d5 d7 d8 e6 e7 e8 : List (BitVec 8)) (d6 d6hi d9 : List (BitVec 8)),
      d0.length = 16 ∧ d1.length = 16 ∧ d2.length = 16 ∧ d3.length = 16 ∧ d4.length = 16 ∧ d5.length = 16 ∧
      d6.length = 8 ∧ d6hi.length = 8 ∧ d7.length = 16 ∧ d8.length = 16 ∧ d9.length = 8 ∧
      e6.length = 16 ∧ e7.length = 16 ∧ e8.length = 16 ∧
      d3 = (bs.drop 48).take 16 ∧
      (∀ p dq, ptsTo p dq bs =
        (ptsTo p dq d0 ∗ ptsTo (p + 16#64) dq d1 ∗ ptsTo (p + 32#64) dq d2 ∗ ptsTo (p + 48#64) dq d3 ∗
         ptsTo (p + 64#64) dq d4 ∗ ptsTo (p + 80#64) dq d5 ∗ ptsTo (p + 96#64) dq d6 ∗
         ptsTo (p + 104#64) dq d7 ∗ ptsTo (p + 120#64) dq d8 ∗ ptsTo (p + 136#64) dq d9)) ∧
      (∀ p, (ptsTo p .full d7 ∗ ptsTo (p + 16#64) .full d8 ∗ ptsTo (p + 32#64) .full d9) =
        (ptsTo p .full d6hi ∗ ptsTo (p + 8#64) .full e7 ∗ ptsTo (p + 24#64) .full e8)) ∧
      (∀ p, (ptsTo p .full d6 ∗ ptsTo (p + 8#64) .full d6hi) = ptsTo p .full e6) ∧
      (∀ p, (ptsTo p .full d0 ∗ ptsTo (p + 16#64) .full d1 ∗ ptsTo (p + 32#64) .full d2 ∗ ptsTo (p + 48#64) .full d3 ∗
         ptsTo (p + 64#64) .full d4 ∗ ptsTo (p + 80#64) .full d5 ∗ ptsTo (p + 96#64) .full e6 ∗
         ptsTo (p + 112#64) .full e7 ∗ ptsTo (p + 128#64) .full e8) = ptsTo p .full bs) := by
  refine ⟨(bs.drop 0).take 16, (bs.drop 16).take 16, (bs.drop 32).take 16, (bs.drop 48).take 16,
    (bs.drop 64).take 16, (bs.drop 80).take 16, (bs.drop 104).take 16, (bs.drop 120).take 16,
    (bs.drop 96).take 16, (bs.drop 112).take 16, (bs.drop 128).take 16,
    (bs.drop 96).take 8, (bs.drop 104).take 8, (bs.drop 136).take 8,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega,
    by simp; omega, by simp; omega, by simp; omega, rfl,
    fun p dq => ptsTo_split_144_10 p dq bs h, ?_, ?_, fun p => ptsTo_merge_144_chunks p bs h⟩
  · intro p
    have h1 : (bs.drop 104).take 16 ++ ((bs.drop 120).take 16 ++ (bs.drop 136).take 8) =
        (bs.drop 104).take 8 ++ ((bs.drop 112).take 16 ++ (bs.drop 128).take 16) := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi _; simp only [List.getElem_append, List.getElem_take, List.getElem_drop,
          List.length_take, List.length_drop, h]; split_ifs <;> congr 1 <;> omega
    have hL : ptsTo p .full ((bs.drop 104).take 16 ++ ((bs.drop 120).take 16 ++ (bs.drop 136).take 8)) =
        (ptsTo p .full ((bs.drop 104).take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 120).take 16) ∗
          ptsTo (p + 32#64) .full ((bs.drop 136).take 8)) := by
      rw [ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega),
          ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega)]
      simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    have hR : ptsTo p .full ((bs.drop 104).take 8 ++ ((bs.drop 112).take 16 ++ (bs.drop 128).take 16)) =
        (ptsTo p .full ((bs.drop 104).take 8) ∗ ptsTo (p + 8#64) .full ((bs.drop 112).take 16) ∗
          ptsTo (p + 24#64) .full ((bs.drop 128).take 16)) := by
      rw [ptsTo_append_fixed (n := 8) (by simp; omega) (by simp; omega),
          ptsTo_append_fixed (n := 16) (by simp; omega) (by simp; omega)]
      simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
    rw [← hL, h1, hR]
  · intro p
    have h1 : (bs.drop 96).take 8 ++ (bs.drop 104).take 8 = (bs.drop 96).take 16 := by
      rw [← show ((bs.drop 96).take 16).take 8 = (bs.drop 96).take 8 by rw [List.take_take]; rfl,
          ← show ((bs.drop 96).take 16).drop 8 = (bs.drop 104).take 8 by rw [List.drop_take, List.drop_drop],
          List.take_append_drop]
    rw [← h1, ptsTo_append_fixed (n := 8) (by simp; omega) (by simp; omega)]

private theorem ptsToUninit_split_blk0 (p : BitVec 64) :
    ptsToUninit p 400 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗
        ptsToUninit (p + 32#64) 32 ∗
        ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗
        ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16 ∗
        ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗ ptsToUninit (p + 192#64) 16 ∗
        ptsToUninit (p + 208#64) 32 ∗
        ptsToUninit (p + 240#64) 16 ∗ ptsToUninit (p + 256#64) 16 ∗ ptsToUninit (p + 272#64) 8 ∗
        ptsToUninit (p + 280#64) 16 ∗ ptsToUninit (p + 296#64) 16 ∗ ptsToUninit (p + 312#64) 8 ∗
        ptsToUninit (p + 320#64) 64 ∗ ptsToUninit (p + 384#64) 16) := by
  rw [show (400 : Nat) = 8 + 392 from rfl, ptsToUninit_add (by decide +kernel),
      show (392 : Nat) = 8 + 384 from rfl, ptsToUninit_add (by decide +kernel),
      show (384 : Nat) = 8 + 376 from rfl, ptsToUninit_add (by decide +kernel),
      show (376 : Nat) = 8 + 368 from rfl, ptsToUninit_add (by decide +kernel),
      show (368 : Nat) = 32 + 336 from rfl, ptsToUninit_add (by decide +kernel),
      show (336 : Nat) = 16 + 320 from rfl, ptsToUninit_add (by decide +kernel),
      show (320 : Nat) = 16 + 304 from rfl, ptsToUninit_add (by decide +kernel),
      show (304 : Nat) = 16 + 288 from rfl, ptsToUninit_add (by decide +kernel),
      show (288 : Nat) = 16 + 272 from rfl, ptsToUninit_add (by decide +kernel),
      show (272 : Nat) = 16 + 256 from rfl, ptsToUninit_add (by decide +kernel),
      show (256 : Nat) = 16 + 240 from rfl, ptsToUninit_add (by decide +kernel),
      show (240 : Nat) = 16 + 224 from rfl, ptsToUninit_add (by decide +kernel),
      show (224 : Nat) = 16 + 208 from rfl, ptsToUninit_add (by decide +kernel),
      show (208 : Nat) = 16 + 192 from rfl, ptsToUninit_add (by decide +kernel),
      show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide +kernel),
      show (160 : Nat) = 16 + 144 from rfl, ptsToUninit_add (by decide +kernel),
      show (144 : Nat) = 16 + 128 from rfl, ptsToUninit_add (by decide +kernel),
      show (128 : Nat) = 8 + 120 from rfl, ptsToUninit_add (by decide +kernel),
      show (120 : Nat) = 16 + 104 from rfl, ptsToUninit_add (by decide +kernel),
      show (104 : Nat) = 16 + 88 from rfl, ptsToUninit_add (by decide +kernel),
      show (88 : Nat) = 8 + 80 from rfl, ptsToUninit_add (by decide +kernel),
      show (80 : Nat) = 64 + 16 from rfl, ptsToUninit_add (by decide +kernel)]
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd]

private theorem expand_blk0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info bufPad0 : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoHkdfExpandMulti_hints.frameSize protoHkdfExpandMulti_hints.chunks ab)
    (h400 : (ab 0).toNat + 400 ≤ 2 ^ 64)
    (hhkdfAl : hkdfPtr.toNat % 4 = 0) (hhkdfNw : hkdfPtr.toNat + 144 ≤ 2 ^ 64)
    (hokm1 : 1 ≤ okmLen) (hokmMax : okmLen ≤ 8160) (hokmNw : okmPtr.toNat + okmLen ≤ 2 ^ 64)
    (hinfoNw : infoPtr.toNat + info.length ≤ 2 ^ 64) (hinfoMax : info.length < 2 ^ 59)
    (hpad0 : bufPad0.length = 63) :
    (ExpandCallerFrame F hkdfPtr infoCellPtr infoPtr dqHkdf dqCell dqInfo prk info bufPad0 ∗
      ptsToUninit okmPtr okmLen ∗ shaInv ∗ ptsToUninit (ab 0) 400) ⊢
    (hkdfCtx (onExit := onExit) pl F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info okmLen tp ab).wpBlk 0
      [.int .w64 hkdfPtr, .int .w64 infoCellPtr, .int .w64 okmPtr, .int .w64 (BitVec.ofNat 64 okmLen)] := by
  have hbs0 : (hmacSha256Bytes F prk [] bufPad0).length = 144 :=
    hmacSha256Bytes_length F prk [] bufPad0 (by simpa using hpad0)
  generalize hbs0_eq : hmacSha256Bytes F prk [] bufPad0 = bs0 at hbs0
  obtain ⟨d0, d1, d2, d3, d4, d5, d7, d8, e6, e7, e8, d6, d6hi, d9,
      hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd6hi, hd7, hd8, hd9, he6, he7, he8,
      hd3_eq, hspHkdf, hrc40, hrc16, hm144⟩ := ptsTo_hkdf_copy_chunks0 bs0 hbs0
  have hspH := hspHkdf hkdfPtr dqHkdf
  have hrc40' := hrc40 (ab 0 + 280#64)
  have hrc16' := hrc16 (ab 0 + 272#64)
  have hmWork := hm144 (ab 0 + 64#64)
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hrc40' hrc16' hmWork
  dsimp only [ExpandCallerFrame, hkdfCtx, MidBlockCtx.wpBlk]
  rw [hbs0_eq, hspH, ptsToUninit_split_blk0 (ab 0)]
  prog_enter; prog_steps_block 21
  simp only [encodeLE_decodeLE_16 hd7, encodeLE_decodeLE_16 hd8, encodeLE_decodeLE_8 hd9]
  refine entails_sub (by sep_perm) (Entails.of_eq hrc40') ?_
  prog_steps_block 10
  simp only [encodeLE_decodeLE_8 hd6, encodeLE_decodeLE_16 hd4, encodeLE_decodeLE_16 hd5]
  refine entails_sub (by sep_perm) (Entails.of_eq hrc16') ?_
  prog_steps_block 21
  simp only [encodeLE_decodeLE_16 hd3, encodeLE_decodeLE_16 hd4, encodeLE_decodeLE_16 hd5,
    encodeLE_decodeLE_16 he6, encodeLE_decodeLE_16 he7, encodeLE_decodeLE_16 he8]
  have hd3_sp := ptsTo_split_15_1 (ab 0 + 112#64) d3 hd3
  have hd3_byte : d3[15]'(by omega) = 0#8 := by
    simp only [hd3_eq, ← hbs0_eq]; exact bs0_byte_63 F prk bufPad0 hpad0
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd, hd3_byte] at hd3_sp
  rw [hd3_sp]
  prog_steps_block 20
  rw [show BitVec.zeroExtend 64 ([0#8] : List (BitVec 8))[0] = 0#64 from rfl]
  simp only [encodeLE_decodeLE_16 hd0, encodeLE_decodeLE_16 hd1, encodeLE_decodeLE_16 hd2,
    ProofLib.V4.Tactics.val_encodeLE_w64]
  refine entails_sub (by sep_perm) (Entails.of_eq hd3_sp.symm) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hmWork) ?_
  refine entails_sub (by sep_perm) (Entails.of_eq hspH.symm) ?_
  have hspBs0 : ptsTo (ab 0 + 64#64) .full bs0 =
      (ptsTo (ab 0 + 64#64) .full bufPad0 ∗ ptsToU8 (ab 0 + 127#64) .full 0#8 ∗
        ptsTo (ab 0 + 128#64) .full (shaStateBytes (F sha256IV (hmacIpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 160#64) .full 1#64 ∗
        ptsTo (ab 0 + 168#64) .full (shaStateBytes (F sha256IV (hmacOpadBlock F prk))) ∗
        ptsToU64 (ab 0 + 200#64) .full 1#64) := by
    rw [← hbs0_eq, hmacBytes_split F (ab 0 + 64#64) .full prk [] bufPad0
        (by have := (alloca400_facts hab h400).2.2 64 (by decide +kernel); omega) (by simpa using hpad0)]
    simp only [List.length_nil, Nat.zero_div, Nat.zero_mod, Nat.mul_zero, List.drop_nil, List.take_nil,
      chunks64_of_length_lt (by simp : ([] : List (BitVec 8)).length < 64), List.foldl_nil,
      ptsTo_nil, AtomSep.emp_sepConj, BitVec.add_zero, AtomSep.atomAddr_add_off_add, Nat.reduceAdd]
  rw [hspBs0, select_min32 hokmMax]
  have hdem240 := demote_scratch5_144 (ab 0 + 240#64) d4 d5 e6 e7 e8 hd4 hd5 he6 he7 he8
  simp only [AtomSep.atomAddr_add_off_add, Nat.reduceAdd] at hdem240
  split_ifs with hge
  · have hge64 : 64 ≤ info.length := by
      revert hge; simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
    refine Entails.trans ?_ (expand_iter1_blk3 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 okmLen tp ab hab h400 hhkdfAl hhkdfNw hokm1 hokmMax hokmNw
      hinfoNw hinfoMax hpad0 hge64)
    dsimp only [ExpandCallerFrame, SpillSlots]; rw [hbs0_eq]; unfold ptsToU64; sep_perm
  · have hlt64 : info.length < 64 := by
      revert hge; simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    refine wpBlk_bupd_sub (by sep_perm) hdem240 ?_
    refine Entails.trans ?_ (expand_iter1_blk1 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
      dqHkdf dqCell dqInfo prk info bufPad0 okmLen tp ab hab h400 hhkdfAl hhkdfNw hokm1 hokmMax hokmNw
      hinfoNw hinfoMax hpad0 hlt64)
    dsimp only [ExpandCallerFrame, SpillSlots]; rw [hbs0_eq]; unfold ptsToU64; sep_perm

private theorem hkdf_expand_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64) (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat) (tp : BitVec 64)
    (xs : List (BitVec 64)) (hLen : xs.length = 4) :
    hkdfPreFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen xs ⊢
    wpProgCall arm64V4Arch .erased hkdfProg (hkdfExt pl F shaInv) { tlsBase := tp } (fun o _ => onExit o)
      5 0 (xs.map (.int .w64))
      (fun rets => matchGprList 1 rets (hkdfPostFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen xs)) := by
  rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> simp at hLen
  dsimp only [hkdfPreFn]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hokm1, hokmMax, hhkdfAl, hhkdfNw,
      _, hinfoNw, hinfoMax, hokmNw⟩ => ?_
  subst a0 a1 a2 a3
  dsimp only [HmacSha256At]
  simp only [sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun bufPad0 => ?_
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨_, _, hpad0'⟩ => ?_
  have hpad0 : bufPad0.length = 63 := by simpa using hpad0'
  prog_inline
  intro ab hab
  dsimp only at hab
  have halloca : midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoHkdfExpandMulti_l1.allocas ab =
      (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 400) := by
    rw [show protoHkdfExpandMulti_l1.allocas = [{ size := 400, align := 16 }] from rfl]
    dsimp only [midAllocaRes, ProofLib.Core.V5.midAllocaResAux]
    exact congrArg (⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝ ∗ ·) (AtomSep.sepConj_emp _)
  conv_lhs => rw [halloca]
  refine entails_sub (A := ⌜(ab 0).toNat + 400 ≤ 2 ^ 64⌝) (by sep_perm) Entails.rfl ?_
  refine AtomSep.pure_sepConj_elim_left fun h400 => ?_
  refine Entails.trans ?_ (expand_blk0 (pl := pl) F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
    dqHkdf dqCell dqInfo prk info bufPad0 okmLen tp ab hab h400 hhkdfAl hhkdfNw hokm1 hokmMax
    hokmNw hinfoNw hinfoMax hpad0)
  dsimp only [ExpandCallerFrame]; sep_perm

/-- `GenericHkdf<Hmac<Sha256>>::expand_multi_info` satisfies `hkdfExpandMultiInfoSpec` (`0-sorry`). -/
theorem hkdf_expand_multi_info_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (shaInv : SepProp)
    (hkdfPtr infoCellPtr infoPtr okmPtr : BitVec 64)
    (dqHkdf dqCell dqInfo : Dfrac)
    (prk info : List (BitVec 8)) (okmLen : Nat)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsha256 : ∀ stPtr blkPtr dqBlk st n bs,
      AbiCallOk onExit (pl.symAddr sha256CompressSym) ctx
        (sha256CompressBlocksCallSpec F 4096 shaInv stPtr blkPtr dqBlk st n bs))
    (hmemcpy : ∀ dq srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr hkdfExpandMultiInfoAtom.id) ctx
      (hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr
        dqHkdf dqCell dqInfo prk info okmLen) := by
  refine abiCallOk_of_wpProgCall_gpr (sym := 5) (ccId := 0) (nArgs := 4) (nRets := 1) (tp := 0#64)
    (abiSpec := hkdfExpandMultiInfoSpec F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)
    (hkdfLinked F shaInv hcrypto hven hsha256 hmemcpy hmemset)
    (by dsimp [hkdfExt, Arm64EnvCtx.withCallFam, Arm64EnvCtx.empty]; rfl)
    (by show 4736 ≤ 5120; decide +kernel)
    (hkdfPreFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)
    (hkdfPostFn F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun xs hLen => Entails.trans (by sep_cancel)
      (hkdf_expand_wp F shaInv hkdfPtr infoCellPtr infoPtr okmPtr dqHkdf dqCell dqInfo prk info okmLen 0#64 xs hLen))

end LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
