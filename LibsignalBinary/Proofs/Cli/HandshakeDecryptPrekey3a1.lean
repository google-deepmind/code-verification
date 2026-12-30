/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `message_decrypt_prekey` Stage B Part 2a1: SPE Helpers & `b560..b564` Tail (`Cli.HandshakeDecryptPrekey3a1`)

ProofLib V5 `MdpPkoValid`, `SpeSliceOwn`, `SignalProtocolError` relocation/packing helpers, and
shared `RawVec<SPE>` deallocation (`b560..b561`) and error return (`b562..b564 -> b565`) bridges
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append emp_sepConj sepConj_emp sepConj_mono_left
  sepConj_mono_right pure_sepConj_elim_left sepExists_mono sepImp_intro sepImp_mp bupd_intro)
open AtomSep.IPM (ElimBupd ptsTo_to_uninit)
open VerifiedLibraries.Mallocng (MallocngIface)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsMsgDecryptPrekeyDecomp (cliHsMsgDecryptPrekey_hints)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_f338034f43cf1bed19add95adef97012_20Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord vecNoneNicheWord resultOkNeg2Word
  isSpeCopyTag isSpeStringTag SpeRuntimeVal SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn
  RustVecU8Own ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HandshakeBase (pack_rustVecU8Own_full_exact)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp ofNat64_toNat ofNat64_eq_zero_iff
  RelocAt reloc_pair reloc_congr reloc_vecU8)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (split_ptsTo_word128 RelocHead reloc_u64
  reloc_ptsTo_len relocHead_of_word_tail relocHead_exists relocHead_frame_r relocHead_pair IsNonReadyPollWord)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_withString_own)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpEnv MdpArgs
  mdpMcs mdpSymAddr mdpEnvCtx mdpWpBlock mdpWpOps mdpCheckCalleeGpr mdpRegsOfGprs
  mdp_wp_abi_0 mdp_envs_rhs mdp_wpBlock_elimBupd_of_pures_load mdp_blk565_drop_record_and_exit
  ofNat64_ne_zero split_ptsTo_word32 sepImp_mp_swap u_split_ab u_reclaim8)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2b (u_reclaim16 u_reclaim4)

/-! ## 1. `MdpPkoValid`, `SpeSliceOwn`, & Pure Spatial Helpers -/

/-- `20`-byte `Option<PreKeyOutcome>` payload at `a.futPtr + 0x258` (`+0x298` after `b243`). -/
@[expose] def MdpPkoValid
    (kyberUsedOpt : Option (BitVec 32 × BitVec 32))
    (opkUsedOpt : Option (BitVec 32))
    (pko20 : List (BitVec 8)) : Prop :=
  pko20.length = 20 ∧
  match kyberUsedOpt with
  | none => word32OfBytesLE pko20 0 = 2#32
  | some (kpkId, spkId) =>
    (match opkUsedOpt with
     | none => word32OfBytesLE pko20 0 = 0#32
     | some opkId =>
       word32OfBytesLE pko20 0 = 1#32 ∧ word32OfBytesLE (pko20.drop 4) 0 = opkId) ∧
    word32OfBytesLE (pko20.drop 8) 0 = 1#32 ∧
    word32OfBytesLE (pko20.drop 12) 0 = kpkId ∧
    word32OfBytesLE (pko20.drop 16) 0 = spkId

/-- Contiguous slice of `n` `48`-byte `SignalProtocolError` values in the `errors` `Vec` buffer. -/
@[expose] def SpeSliceOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => SignalProtocolErrorAnyOwn block ptr .full ∗ SpeSliceOwn block (ptr + 48#64) k

theorem forget_argsBlock (pl : LinkPlacement) (p : BitVec 64) (a : MdpArgs) :
    MdpArgsBlock pl p a ⊢ |==> ptsToUninit p 0x70 := by
  dsimp only [MdpArgsBlock]
  ipm enter as [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  ipm update u0 consuming [h0] by u_reclaim8 _ _
  ipm update u1 consuming [h1] by u_reclaim8 _ _
  ipm update u2 consuming [h2] by u_reclaim8 _ _
  ipm update u3 consuming [h3] by u_reclaim8 _ _
  ipm update u4 consuming [h4] by u_reclaim8 _ _
  ipm update u5 consuming [h5] by u_reclaim8 _ _
  ipm update u6 consuming [h6] by u_reclaim8 _ _
  ipm update u7 consuming [h7] by u_reclaim8 _ _
  ipm update u8 consuming [h8] by u_reclaim8 _ _
  ipm update u9 consuming [h9] by u_reclaim8 _ _
  ipm update u10 consuming [h10] by u_reclaim8 _ _
  ipm update u11 consuming [h11] by u_reclaim8 _ _
  ipm update u12 consuming [h12] by u_reclaim8 _ _
  ipm update u13 consuming [h13] by u_reclaim8 _ _
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  sep_rw [uninit_merge p 8 8 16, uninit_merge p 16 8 24, uninit_merge p 24 8 32,
    uninit_merge p 32 8 40, uninit_merge p 40 8 48, uninit_merge p 48 8 56,
    uninit_merge p 56 8 64, uninit_merge p 64 8 72, uninit_merge p 72 8 80,
    uninit_merge p 80 8 88, uninit_merge p 88 8 96, uninit_merge p 96 8 104,
    uninit_merge p 104 8 0x70]
  sep_cancel

theorem forget_stack_hdr (spF : BitVec 64) (a : MdpArgs) (msgVer32 : BitVec 32) :
    (ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
      ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
      ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
      ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
      ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗ ptsToU32 (spF + 0xb8#64) .full msgVer32 ∗
      ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
      ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
      ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
      ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
      ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64)) ⊢
    |==> (ptsToUninit spF 0xc8 ∗ ptsToUninit (spF + 0x3b0#64) 0x28) := by
  have hu8 : ptsToU8 (spF + 0x3bc#64) .full 3#8 ⊢ |==> ptsToUninit (spF + 0x3bc#64) 1 :=
    ptsTo_to_uninit (spF + 0x3bc#64) [3#8]
  ipm enter as [u0, h58, h60, h68, u70, h88, u90, ha8, hb0, hb8, ubc, hc0,
    h3b0, u3b8, h3bc, u3bd, h3c0, h3c8, h3d0]
  ipm update u58 consuming [h58] by u_reclaim8 _ _
  ipm update u60 consuming [h60] by u_reclaim8 _ _
  ipm update u68 consuming [h68] by u_reclaim8 _ _
  ipm update u88 consuming [h88] by u_reclaim8 _ _
  ipm update ua8 consuming [ha8] by u_reclaim8 _ _
  ipm update ub0 consuming [hb0] by u_reclaim8 _ _
  ipm update ub8 consuming [hb8] by u_reclaim4 _ _
  ipm update uc0 consuming [hc0] by u_reclaim8 _ _
  ipm update u3b0 consuming [h3b0] by u_reclaim8 _ _
  ipm update u3bc consuming [h3bc] by hu8
  ipm update u3c0 consuming [h3c0] by u_reclaim8 _ _
  ipm update u3c8 consuming [h3c8] by u_reclaim8 _ _
  ipm update u3d0 consuming [h3d0] by u_reclaim8 _ _
  ipm exit
  refine Entails.trans ?_ (bupd_intro _)
  sep_rw [uninit_merge spF 0x58 8 0x60, uninit_merge spF 0x60 8 0x68, uninit_merge spF 0x68 8 0x70,
    uninit_merge spF 0x70 0x18 0x88, uninit_merge spF 0x88 8 0x90, uninit_merge spF 0x90 0x18 0xa8,
    uninit_merge spF 0xa8 8 0xb0, uninit_merge spF 0xb0 8 0xb8, uninit_merge spF 0xb8 4 0xbc,
    uninit_merge spF 0xbc 4 0xc0, uninit_merge spF 0xc0 8 0xc8,
    uninit_merge (spF + 0x3b0#64) 8 4 12, uninit_merge (spF + 0x3b0#64) 12 1 13,
    uninit_merge (spF + 0x3b0#64) 13 3 16, uninit_merge (spF + 0x3b0#64) 16 8 24,
    uninit_merge (spF + 0x3b0#64) 24 8 32, uninit_merge (spF + 0x3b0#64) 32 8 0x28]
  sep_cancel

theorem split_tail40_34ec (p : BitVec 64) {tail40 : List (BitVec 8)} (h : tail40.length = 40) :
    ptsTo p .full tail40 = (ptsToU32 p .full (word32OfBytesLE tail40 0) ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU32 (p + 20#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU128 (p + 24#64) .full (word128OfBytesLE (tail40.drop 24) 0)) := by
  rw [split_ptsTo_word32 p (n := 36) h, split_ptsTo_word128 (p + 4#64) (n := 20) (by simp [h]),
      split_ptsTo_word32 ((p + 4#64) + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 (((p + 4#64) + 16#64) + 4#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 4 (List.drop 16 (List.drop 4 tail40))) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem tail36_eq_16_4_16 (p : BitVec 64) {tail40 : List (BitVec 8)} (h : tail40.length = 40) :
    (ptsToU128 p .full (word128OfBytesLE (tail40.drop 4) 0) ∗
      ptsToU32 (p + 16#64) .full (word32OfBytesLE (tail40.drop 20) 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (tail40.drop 24) 0)) =
    ptsTo p .full (tail40.drop 4) := by
  rw [split_ptsTo_word128 p (n := 20) (by simp [h]),
      split_ptsTo_word32 (p + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 4#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 4 (List.drop 16 (tail40.drop 4))) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem split_ptsTo_48_q3 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs = (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bs.drop 32) 0)) := by
  rw [split_ptsTo_word128 p (n := 32) h, split_ptsTo_word128 (p + 16#64) (n := 16) (by simp [h]),
      split_ptsTo_word128 ((p + 16#64) + 16#64) (n := 0) (by simp [h])]
  have hnil : List.drop 16 (List.drop 16 (List.drop 16 bs)) = [] := by simp [h]
  rw [hnil, AtomSep.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

theorem pack_dec_failed_spe_wand (block : BitVec 64 → Nat → SepProp)
    (sretPtr buf17 : BitVec 64) (tail15 : List (BitVec 8))
    (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hbuf_nz : buf17 ≠ 0#64)
    (hbuf_bnd : buf17.toNat + 17 ≤ 2 ^ 64) (ht15 : tail15.length = 15) :
    let tail40 := leBytes64 17#64 ++ leBytes64 buf17 ++ leBytes64 17#64 ++ ([3#8] ++ tail15)
    (ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ⊢
      ((ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
        PollReadyVecResultOwn block sretPtr none) := by
  intro tail40; refine sepImp_intro ?_
  have hsret24 : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hl_str : lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes.length = 17 := by decide
  have hl8_17 : (leBytes64 17#64).length = 8 := rfl
  have hl8_buf : (leBytes64 buf17).length = 8 := rfl
  have hsplit : ptsTo (sretPtr + 8#64) .full tail40 =
      (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 (sretPtr + 16#64) .full buf17 ∗
        ptsToU64 (sretPtr + 24#64) .full 17#64 ∗ ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) := by
    dsimp only [tail40, ptsToU64]; simp only [List.append_assoc]
    rw [ptsTo_append (addr := sretPtr + 8#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_17, show (sretPtr + 8#64) + BitVec.ofNat 64 8 = sretPtr + 16#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 16#64) (by simp [hl8_17, hl8_buf, ht15]),
        hl8_buf, show (sretPtr + 16#64) + BitVec.ofNat 64 8 = sretPtr + 24#64 by bv_omega,
        ptsTo_append (addr := sretPtr + 24#64) (by simp [hl8_17, ht15]),
        hl8_17, show (sretPtr + 24#64) + BitVec.ofNat 64 8 = sretPtr + 32#64 by bv_omega]
  rw [hsplit]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 ((sretPtr + 8#64) + 8#64) .full buf17 ∗
      ptsToU64 ((sretPtr + 8#64) + 16#64) .full 17#64 ∗
      ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by
    have hp := pack_rustVecU8Own_full_exact (block := block) (hdrPtr := sretPtr + 8#64) (bufPtr := buf17)
      (bs := lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes)
      ⟨hsret24, Nat.le_refl _, by rw [hl_str]; decide, hbuf_nz, by rwa [hl_str]⟩ (by rw [hl_str]; decide)
    rwa [hl_str] at hp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec
  have hspe := spe_withString_own block sretPtr 24
    lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ([3#8] ++ tail15) hsret_48 rfl (by simp [ht15])
  rw [show speTagBaseWord + BitVec.ofNat 64 24 = 0x8000000000000018#64 from rfl] at hspe
  dsimp only [PollReadyVecResultOwn]
  have hp1 : ((ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ∗
      ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsToU64 (sretPtr + 8#64) .full 17#64 ∗
      ptsToU64 (sretPtr + 16#64) .full buf17 ∗ ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
      ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) ⊢
      (ptsToU64 (sretPtr + 8#64) .full 17#64 ∗ ptsToU64 (sretPtr + 16#64) .full buf17 ∗
        ptsToU64 (sretPtr + 24#64) .full 17#64 ∗
        ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes ∗ block buf17 17) ∗
      (ptsToU64 sretPtr .full 0x8000000000000018#64 ∗ ptsTo (sretPtr + 32#64) .full ([3#8] ++ tail15)) := by sep_perm
  exact Entails.trans hp1 (Entails.trans (sepConj_mono_left _ hvec) (Entails.trans (by sep_perm) hspe))

private theorem speTag_not_dup23 {tag : Nat} (hle : tag ≤ 34) (hne : tag ≠ 23) :
    IsNonReadyPollWord (speTagBaseWord + BitVec.ofNat 64 tag) ∧
      speTagBaseWord + BitVec.ofNat 64 tag ≠ 0x8000000000000017#64 := by
  have ht : (speTagBaseWord + BitVec.ofNat 64 tag).toNat = 2 ^ 63 + tag := by
    rw [BitVec.toNat_add, show speTagBaseWord.toNat = 2 ^ 63 by decide,
      ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> have h := congrArg BitVec.toNat heq <;> rw [ht] at h
  · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at h; omega
  · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at h; omega
  · rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at h; omega

private theorem relocHead_vecU8_not_dup23 (block : BitVec 64 → Nat → SepProp) (bs : List (BitVec 8)) :
    RelocHead (fun p => RustVecU8Own block p .full bs) 16
      (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) := by
  dsimp only [RustVecU8Own]; refine relocHead_exists fun cap => relocHead_exists fun bufPtr => ?_
  intro src dst hdst; dsimp only
  refine pure_sepConj_elim_left fun ⟨_, hle, hc63, hne, hbnd⟩ => ?_
  have hw_pred : IsNonReadyPollWord (BitVec.ofNat 64 cap) ∧
      BitVec.ofNat 64 cap ≠ 0x8000000000000017#64 := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro heq <;> have ht := congrArg BitVec.toNat heq <;>
      rw [ofNat64_toNat (by omega)] at ht
    · rw [show resultOkNeg2Word.toNat = 2 ^ 64 - 2 by decide] at ht; omega
    · rw [show (-3#64 : BitVec 64).toNat = 2 ^ 64 - 3 by decide] at ht; omega
    · rw [show (0x8000000000000017#64 : BitVec 64).toNat = 2 ^ 63 + 23 by decide] at ht; omega
  have hwt : RelocHead _ 16 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
    relocHead_of_word_tail hw_pred
      (reloc_congr (fun q => by rw [show (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 from rfl])
        (reloc_pair (reloc_u64 .full bufPtr) (reloc_u64 .full (BitVec.ofNat 64 bs.length))))
  have hsub := relocHead_frame_r
    (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
      if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
    hwt src dst hdst
  dsimp only at hsub
  rw [show (src + 8#64) + 8#64 = src + 16#64 by bv_omega,
    show (dst + 8#64) + 8#64 = dst + 16#64 by bv_omega] at hsub
  have hp_in : (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full bufPtr ∗
      ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) =
      ((ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ (ptsToU64 (src + 8#64) .full bufPtr ∗
        ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 bs.length))) ∗
      if cap = 0 then emp else ptsTo bufPtr .full bs ∗
        if AtomSep.Dfrac.full = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by sep_perm
  rw [hp_in]; refine Entails.trans hsub (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [pure_eq_emp ⟨hdst, hle, hc63, hne, hbnd⟩, emp_sepConj]
  exact Entails.trans (sepImp_mp _ _) (by sep_perm)

theorem relocHead_speVal_not_dup23 (block : BitVec 64 → Nat → SepProp) (rv : SpeRuntimeVal)
    (hnot : ∀ pl40, rv ≠ .copy 23 pl40) :
    RelocHead (fun p => SignalProtocolErrorValOwn block p .full rv) 40
      (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) := by
  cases rv with
  | copy tag payload40 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl40⟩ => ?_
    have hle34 : tag ≤ 34 := by
      dsimp only [isSpeCopyTag] at htag; simp only [Bool.and_eq_true, decide_eq_true_eq] at htag; exact htag.1.1.1
    have hne23 : tag ≠ 23 := fun h => by subst h; exact hnot payload40 rfl
    have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
      relocHead_of_word_tail (speTag_not_dup23 hle34 hne23) (reloc_ptsTo_len .full payload40 40 hl40)
    refine Entails.trans (hwt src dst hdst) (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
  | withString tag strBytes tail16 =>
    dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
    refine pure_sepConj_elim_left fun ⟨_, htag, hl16⟩ => ?_
    have hle34 : tag ≤ 34 ∧ tag ≠ 23 := by
      dsimp only [isSpeStringTag] at htag; simp only [Bool.or_eq_true, beq_iff_eq] at htag; omega
    have htail : RelocAt (fun q => RustVecU8Own block q .full strBytes ∗ ptsTo (q + 24#64) .full tail16) .full 40 :=
      reloc_pair (reloc_vecU8 block .full strBytes) (reloc_ptsTo_len .full tail16 16 hl16)
    have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
      relocHead_of_word_tail (speTag_not_dup23 hle34.1 hle34.2) htail
    have hp := hwt src dst hdst; dsimp only at hp
    rw [show (src + 8#64) + 24#64 = src + 32#64 by bv_omega,
        show (dst + 8#64) + 24#64 = dst + 32#64 by bv_omega] at hp
    refine Entails.trans (by sep_perm) (Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
    dsimp only; rw [pure_eq_emp ⟨hdst, htag, hl16⟩, emp_sepConj]; exact Entails.trans (sepImp_mp _ _) (by sep_perm)
  | sessionNotFound addrOpt tail =>
    cases addrOpt with
    | none =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl40⟩ => ?_
      have hnw : IsNonReadyPollWord vecNoneNicheWord ∧ vecNoneNicheWord ≠ 0x8000000000000017#64 :=
        ⟨⟨by decide, by decide⟩, by decide⟩
      have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
        relocHead_of_word_tail hnw (reloc_ptsTo_len .full tail 40 hl40)
      have hp := hwt src dst hdst
      refine Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl40⟩, emp_sepConj]; exact sepImp_mp _ _
    | some nameBytes =>
      dsimp only [SignalProtocolErrorValOwn]; intro src dst hdst
      refine pure_sepConj_elim_left fun ⟨_, hl24⟩ => ?_
      have hwt : RelocHead _ 40 (fun w => IsNonReadyPollWord w ∧ w ≠ 0x8000000000000017#64) :=
        relocHead_pair (relocHead_vecU8_not_dup23 block nameBytes) (reloc_ptsTo_len .full tail 24 hl24)
      have hp := hwt src dst hdst; dsimp only at hp
      refine Entails.trans hp (sepExists_mono fun _ => sepExists_mono fun _ => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_)))
      dsimp only; rw [pure_eq_emp ⟨hdst, hl24⟩, emp_sepConj]; exact sepImp_mp _ _

theorem lanon20_bytes_q0_b16 (buf17 : BitVec 64) (hbnd : buf17.toNat + 17 ≤ 2 ^ 64) :
    (ptsToU128 buf17 .full (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ∗
      ptsToU8 (buf17 + 16#64) .full 0x64#8) =
    ptsTo buf17 .full lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by
  have _ := hbnd
  have heq : leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0) ++ [0x64#8] =
      lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes := by decide
  have hl16 : (leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0)).length = 16 := rfl
  have happ := ptsTo_append (addr := buf17) (dq := .full)
    (bs1 := leBytes128 (word128OfBytesLE lanon_f338034f43cf1bed19add95adef97012_20Atom.bytes 0))
    (bs2 := [0x64#8]) (by rw [hl16]; decide)
  dsimp only [ptsToU128, ptsToU8]
  rw [hl16, show buf17 + BitVec.ofNat 64 16 = buf17 + 16#64 from rfl, heq] at happ
  exact happ.symm

/-! ## 2. Shared Error Return Tail (`b560 → b561/b562 → b564 → b565`) -/

local instance instMdpElimBupdBlk562 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 562 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 108#64, []), (.bin .add .w64, [3, 0])] .w128 0 _ (by rfl) (by rfl)

local instance instMdpElimBupdBlk565 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {ab : AllocaId → BitVec 64} {retPost tailPost : List Val → SepProp} {args : List Val} :
    AtomSep.IPM.ElimBupd (mdpWpBlock pl ctx m pops sops ab retPost tailPost 565 args) :=
  mdp_wpBlock_elimBupd_of_pures_load
    [(.const .w64 0#64, []), (.bin .or .w64, [0, 5]), (.const .w64 248#64, []), (.bin .add .w64, [1, 0])]
    .w64 0 _ (by rfl) (by rfl)

/-- Bridges `b562 → b564 → b565` (`+0x34ec..+0x3558`) when `x23 = w0 ≠ -2#64`. -/
theorem mdp_err_tail_from_b562 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa : Nat} {w0 v28 : BitVec 64} {tail40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (hw0_ne : w0 ≠ resultOkNeg2Word) (ht40 : tail40.length = 40) :
    (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsTo (ab 0 + 0x288#64) .full tail40 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     m.Heap pa sa ∗
     ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
       PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗
     ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
       PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (ab 0 + 0x260#64) 20 ∗
       ptsToUninit (ab 0 + 0x288#64) 40 ∗
       ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
       m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 562
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 w0] := by
  have hne_neg2 : (w0 + 2#64 == 0#64) = false :=
    beq_eq_false_iff_ne.mpr fun h => hw0_ne (by unfold resultOkNeg2Word; bv_omega)
  ipm enter as [hrec, hsret, hst, hu260, ht, hu380, hheap, hwand, hret]
  ipm have [hu260a, hu270] consuming [hu260] by u_split_ab (ab 0) 0x260 16 4 0x270
  ipm have [hu380a, hu390_20] consuming [hu380] by u_split_ab (ab 0) 0x380 16 20 0x390
  ipm have [hu390, hu394] consuming [hu390_20] by u_split_ab (ab 0) 0x390 4 16 0x394
  have hsp := split_tail40_34ec (ab 0 + 0x288#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp
  ipm have [ht0, ht1, ht2, ht3] consuming [ht] by Entails.of_eq hsp
  v5_ipm_do prog_steps_block
  have hnot_neg2 : (!(w0 + 2#64 == 0#64)) = true := by rw [hne_neg2]; rfl
  simp only [hnot_neg2, ↓reduceIte]
  v5_ipm_do prog_steps_block
  -- Reclaim dead scratch at 0x260..0x274 and 0x288..0x2b0 on b565 (ElimBupd)
  ipm update hu260a' consuming [H11111] by
    Entails.trans (by dsimp only [Val.encodeLE, Val.as128, ptsToU128]; exact Entails.rfl) (u_reclaim16 _ _)
  ipm update hu270' consuming [H111] by
    Entails.trans (by dsimp only [Val.encodeLE, Val.asInt, ptsToU32]; exact Entails.rfl) (u_reclaim4 _ _)
  ipm update hu288 consuming [ht0] by u_reclaim4 _ _
  ipm update hu28c consuming [ht1] by u_reclaim16 _ _
  ipm update hu29c consuming [ht2] by u_reclaim4 _ _
  ipm update hu2a0 consuming [ht3] by u_reclaim16 _ _
  have hm260 := uninit_merge (ab 0 + 0x260#64) 16 4 20
  have hm288a := uninit_merge (ab 0 + 0x288#64) 4 16 20
  have hm288b := uninit_merge (ab 0 + 0x288#64) 20 4 24
  have hm288c := uninit_merge (ab 0 + 0x288#64) 24 16 40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hm260 hm288a hm288b hm288c
  ipm have hu260_20 consuming [hu260a', hu270'] by Entails.of_eq hm260
  ipm have hu288_20 consuming [hu288, hu28c] by Entails.of_eq hm288a
  ipm have hu288_24 consuming [hu288_20, hu29c] by Entails.of_eq hm288b
  ipm have hu288_40 consuming [hu288_24, hu2a0] by Entails.of_eq hm288c
  have hrep := tail36_eq_16_4_16 (ab 0 + 0x380#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrep
  ipm have h380_tail consuming [H11, H1, H] by
    Entails.of_eq (show (ptsTo (ab 0 + 896#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (tail40.drop 4) 0))) ∗
        ptsTo (ab 0 + 912#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE (tail40.drop 20) 0))) ∗
        ptsTo (ab 0 + 916#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (tail40.drop 24) 0)))) =
        ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) by
      dsimp only [Val.encodeLE, Val.asInt, Val.as128]; exact hrep)
  have hw22 : (BitVec.zeroExtend 64 (word32OfBytesLE tail40 0)).truncate 32 = word32OfBytesLE tail40 0 := by
    bv_solve
  ipm goal apply by
    mdp_blk565_drop_record_and_exit E ab retPost tailPost a.futPtr a.pollSretPtr w0
      (BitVec.zeroExtend 64 (word32OfBytesLE tail40 0)) prev curr pa sa ht40 hw22
  ipm goal split left [hrec]; · ipm goal exact hrec
  ipm goal split left [hsret]; · ipm goal exact hsret
  ipm goal split left [hst]; · ipm goal exact hst
  ipm goal split left [h380_tail]; · ipm goal exact h380_tail
  ipm goal split left [hheap]; · ipm goal exact hheap
  ipm intro hfin
  ipm have [hurec, hsret0, hsret8, hst1, h380_back, hheap'] from hyp hfin
  ipm have hsretPair consuming [hsret0, hsret8] by Entails.rfl
  ipm have hpoll consuming [hsretPair, hwand] by sepImp_mp_swap _ _
  ipm goal apply hyp hret
  ipm frame

/-- Deallocates `RawVec<SPE>` at `b560..b561` (`+0x34d0..+0x34ec`: `x22 = errBuf`, `[sp + 0x3d8] = errCap`)
and exits via `b562 -> b564 -> b565`. -/
theorem mdp_rawvec_dealloc_and_err_b560 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP : SepProp} (E : MdpEnv ctx m F K pops sops abortP)
    (ab : AllocaId → BitVec 64) (retPost tailPost : List Val → SepProp)
    (a : MdpArgs) {pa sa errCap : Nat} {errBuf w0 v28 : BitVec 64} {tail40 : List (BitVec 8)}
    {prev : List (List (BitVec 8))} {curr : Option ProtoSessionData}
    (hcap48 : 48 * errCap < 2 ^ 63) (hbuf_nz : errCap ≠ 0 → errBuf ≠ 0#64)
    (hw0_ne : w0 ≠ resultOkNeg2Word) (ht40 : tail40.length = 40) :
    (SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prev curr ∗
     ptsToUninit a.pollSretPtr 48 ∗
     ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
     ptsToUninit (ab 0 + 0x260#64) 20 ∗
     ptsTo (ab 0 + 0x288#64) .full tail40 ∗
     ptsToUninit (ab 0 + 0x380#64) 36 ∗
     ptsToU64 (ab 0 + 0x3d8#64) .full (BitVec.ofNat 64 errCap) ∗
     (if errCap = 0 then emp else ptsToUninit errBuf (48 * errCap) ∗ m.Block errBuf (48 * errCap)) ∗
     m.Heap pa sa ∗
     ((ptsToU64 a.pollSretPtr .full w0 ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
       PollReadyVecResultOwn m.Block a.pollSretPtr none) ∗
     ((ptsToUninit (a.futPtr + 0xe0#64) 368 ∗
       PollReadyVecResultOwn m.Block a.pollSretPtr none ∗
       ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (ab 0 + 0x260#64) 20 ∗
       ptsToUninit (ab 0 + 0x288#64) 40 ∗
       ptsTo (ab 0 + 0x380#64) .full (tail40.drop 4) ∗
       ptsToUninit (ab 0 + 0x3d8#64) 8 ∗
       m.Heap pa sa) -∗ retPost [])) ⊢
    mdpWpBlock pl ctx m pops sops ab retPost tailPost 560
      [.int .w64 a.futPtr, .int .w64 a.pollSretPtr, .int .w64 (ab 0 + 0x380#64),
       .int .w64 (ab 0 + 0x220#64), .int .w64 v28, .int .w64 errBuf, .int .w64 w0] := by
  ipm enter as [hrec, hsret, hst, hu260, ht, hu380, hcap, hbuf, hheap, hwand, hret]
  v5_ipm_do prog_steps_block
  by_cases hc0 : errCap = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hu3d8 consuming [hcap] by u_reclaim8 _ _
    ipm goal apply by mdp_err_tail_from_b562 E ab retPost tailPost a (pa := pa) (sa := sa) (v28 := v28) (prev := prev) (curr := curr) hw0_ne ht40
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [hu260]; · ipm goal exact hu260
    ipm goal split left [ht]; · ipm goal exact ht
    ipm goal split left [hu380]; · ipm goal exact hu380
    ipm goal split left [hheap]; · ipm goal exact hheap
    ipm goal split left [hwand]; · ipm goal exact hwand
    ipm intro htail
    ipm have [hurec, hpoll, hst1, hu260', hu288', h380', hheap'] from hyp htail
    ipm goal apply hyp hret
    ipm frame
  · have hcap_nz : BitVec.ofNat 64 errCap ≠ 0#64 := ofNat64_ne_zero hc0 (by omega)
    have hbnz := hbuf_nz hc0
    rw [beq_eq_false_iff_ne.mpr hcap_nz]
    simp only [Bool.false_eq_true, hc0, ↓reduceIte]
    ipm have [hbuf_u, hbuf_blk] from hyp hbuf
    v5_ipm_do (prog_enter; prog_steps)
    have hmul48 : ((BitVec.ofNat 64 errCap + BitVec.ofNat 64 errCap <<< 1) <<< 4) =
        BitVec.ofNat 64 (48 * errCap) := by
      have hbv : ∀ x : BitVec 64, ((x + x <<< 1) <<< 4) = 48#64 * x := fun _ => by bv_solve
      rw [hbv, show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_mul]
    rw [hmul48]
    mdp_exec 1, 5, 3, 0, E.deallocOk errBuf (48 * errCap) pa sa, freeBlockNoRefundSpec, [hbuf_u, hbuf_blk, hheap] by
      ipm goal split left []
      · ipm goal pure; exact ⟨rfl, hbnz⟩
      · ipm frame
    ipm intro hheap'
    v5_ipm_do (dsimp only [wpOps]; prog_term)
    ipm update hu3d8 consuming [hcap] by u_reclaim8 _ _
    ipm goal apply by mdp_err_tail_from_b562 E ab retPost tailPost a (pa := pa) (sa := sa) (v28 := v28) (prev := prev) (curr := curr) hw0_ne ht40
    ipm goal split left [hrec]; · ipm goal exact hrec
    ipm goal split left [hsret]; · ipm goal exact hsret
    ipm goal split left [hst]; · ipm goal exact hst
    ipm goal split left [hu260]; · ipm goal exact hu260
    ipm goal split left [ht]; · ipm goal exact ht
    ipm goal split left [hu380]; · ipm goal exact hu380
    ipm goal split left [hheap']; · ipm goal exact hheap'
    ipm goal split left [hwand]; · ipm goal exact hwand
    ipm intro htail
    ipm have [hurec, hpoll, hst1, hu260', hu288', h380', hheap''] from hyp htail
    ipm goal apply hyp hret
    ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
