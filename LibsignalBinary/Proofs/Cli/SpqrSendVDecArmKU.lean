/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib.Arm64.V5 -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import GeneratedLean.CliAtoms
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import LibsignalBinary.Proofs.Common.FastSep

/-!
# VDec `States::KeysUnsampled` Arm (`B7..B12`, `B41..B49`, `B508`) (`Cli.SpqrSendVDecArmKU`)

Proves the `States::KeysUnsampled` arm in `GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp.cliSpqrSendCoins_l2`
parametrically over any CPS continuation at `B51`, so one theorem serves both `spqr_send_coins_ok`
and `spqr_send_coins_panic`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro bupd_mono bupd_trans bupd_sepConj bupd_frame_r bupd_frame_l
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.RustStd.Pure (rawVecGrowCap)
open CryptoGames.MLKEM (Mlkem768FromSeedTerminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Generated.Cli (libsignal_cli_ratchet_cst16_off20Atom)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice (mlkemPk1Spec mlkemPk2Spec)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn AuthenticatorOwn PolyEncoderOwn PolyEncoderEncodeResOwn ChunkOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderSentOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  authMacHdrCallSpec polyEncoderEncodeBytesCallSpec polyEncoderNextChunkPtrSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost mlkemFromSeedCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (MsgSlotAt0c00 OptEsSlotAt0c00)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendRawVec (
  RustVecU8CapOwn ratchetRawVecSubStackNeed ratchetDoReserveSpec
  RatchetGrowBudgetOk ratchetGrowPhysAfter ratchetGrowSlotsAfter
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  StatesBodyOwn relocatable_unchunkedHeaderSentOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (
  AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks
  authenticatorOwn_of_chunks authenticatorOwn_half_split authenticatorOwn_half_rejoin
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (
  keysUnsampledArmPhys keysUnsampledArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  SpqrSendAbOk hab_off hab_al8 cliSpqrSendSymAddr cliSpqrSendSymAddr_dataRefs cliSpqrSendSymAddr_27
  cliSpqrSendEnvCtx listAt regsOfGpr frame_pure_pre wp_reloc_open
  call_sret call_sret_bupd call_gpr1 call_gpr1_bupd call_void call_void_bupd
  v4_w128_rt v4_w64_rt
  ptsTo_split2 ptsTo_join2 ptsToUninit_split2
  ptsToU64_pair_eq_ptsTo16 ptsTo16_eq_ptsToU64_pair ncExtraPre_intro
  optEs_none_intro pack_spqrByteVecOwn_exact ptsTo_full_to_uninit_len ptsToU64_to_uninit byteVec_buf_to_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 v4_w16_rt ptsToU16_to_uninit bupd_merge2
  b49_keys_sampled_join_ok
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem cliSpqrSendSymAddr_13 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 13 = pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id := by
  have h := cliSpqrSendSymAddr_dataRefs pl
    ⟨13, .atom libsignal_cli_ratchet_cst16_off20Atom.id 0, 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

private theorem join_w64_pair (p : BitVec 64) (v0 v1 : BitVec 64) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 v0)) ∗
     ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 v1))) =
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  have h0 : Val.encodeLE .w64 (.int .w64 v0) = leBytes64 v0 := rfl
  have h1 : Val.encodeLE .w64 (.int .w64 v1) = leBytes64 v1 := rfl
  rw [h0, h1]
  exact ptsTo_join2 p (p + 8#64) (leBytes64 v0) (leBytes64 v1) 8 8 rfl
    (by simp [leBytes64]) (by simp [leBytes64]) hbnd

private theorem elim_memcpy_post {dst src : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {r0 : BitVec 64} {Frame Q : SepProp}
    (h : (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ Frame) ⊢ Q) :
    ((ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝) ∗ Frame) ⊢ Q := by
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = dst⌝ ∗ (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ Frame)) ?_
  exact pure_sepConj_elim_left fun _ => h

private theorem elim_pure_left_assoc {P : Prop} {A Frame Q : SepProp}
    (h : P → (A ∗ Frame) ⊢ Q) : ((⌜P⌝ ∗ A) ∗ Frame) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem pull_5th {A B C D E F Q : SepProp} (h : (E ∗ A ∗ B ∗ C ∗ D ∗ F) ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem pull_7th {A B C D E F G H Q : SepProp}
    (h : (G ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ H) ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ G ∗ H) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem elim_nc_post {A B C : SepProp} {pl : LinkPlacement}
    {H : Nat → Nat → SepProp} {Bud : CliSpqrSendBudgets} {pa sa : Nat} {Q : SepProp}
    (h : ∀ pa' sa', pa - Bud.nextChunkPhys ≤ pa' → sa - Bud.nextChunkSlots ≤ sa' →
      (A ∗ B ∗ SpqrOnceStorageInv pl ∗ H pa' sa' ∗ C) ⊢ Q) :
    ((A ∗ B ∗ NextChunkExtraPost pl H Bud pa sa) ∗ C) ⊢ Q := by
  dsimp only [NextChunkExtraPost]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ pa' sa', ⌜pa - Bud.nextChunkPhys ≤ pa' ∧ sa - Bud.nextChunkSlots ≤ sa'⌝ ∗
      SpqrOnceStorageInv pl ∗ H pa' sa') ∗ (A ∗ B ∗ C)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
  exact Entails.trans (by sep_perm) (h pa' sa' h1 h2)

private theorem elim_uninit_frame {a : BitVec 64} {n : Nat} {Pre Frame Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (hSplit : Pre ⊢ ptsToUninit a n ∗ Frame)
    (hCont : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo a .full bs ∗ Frame) ⊢ Q) :
    Pre ⊢ Q :=
  Entails.trans hSplit (AtomSep.IPM.ElimUninit.elim_uninit a n Frame hCont)

private theorem elim_void_emp {Frame Q : SepProp} (h : Frame ⊢ Q) : (emp ∗ Frame) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem bupd_merge3 {A B C : SepProp} {a1 a2 a3 : BitVec 64} {n1 n2 n3 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (hsum : n1 + n2 + n3 = tot) :
    (A ∗ B ∗ C) ⊢ |==> ptsToUninit a1 tot := by
  rw [← sepConj_assoc]
  exact bupd_merge2 (bupd_merge2 h1 h2 ha2 rfl) h3 ha3 hsum

private theorem bupd_merge4 {A B C D : SepProp} {a1 a2 a3 a4 : BitVec 64} {n1 n2 n3 n4 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3) (h4 : D ⊢ |==> ptsToUninit a4 n4)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (ha4 : a1 + BitVec.ofNat 64 (n1 + n2 + n3) = a4) (hsum : n1 + n2 + n3 + n4 = tot) :
    (A ∗ B ∗ C ∗ D) ⊢ |==> ptsToUninit a1 tot := by
  have h123 := bupd_merge3 h1 h2 h3 ha2 ha3 rfl
  refine Entails.trans (by sep_perm) (bupd_merge2 h123 h4 ha4 hsum)

private theorem bupd_merge5 {A B C D E : SepProp} {a1 a2 a3 a4 a5 : BitVec 64}
    {n1 n2 n3 n4 n5 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3) (h4 : D ⊢ |==> ptsToUninit a4 n4)
    (h5 : E ⊢ |==> ptsToUninit a5 n5)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (ha4 : a1 + BitVec.ofNat 64 (n1 + n2 + n3) = a4)
    (ha5 : a1 + BitVec.ofNat 64 (n1 + n2 + n3 + n4) = a5)
    (hsum : n1 + n2 + n3 + n4 + n5 = tot) :
    (A ∗ B ∗ C ∗ D ∗ E) ⊢ |==> ptsToUninit a1 tot := by
  have h1234 := bupd_merge4 h1 h2 h3 h4 ha2 ha3 ha4 rfl
  refine Entails.trans (by sep_perm) (bupd_merge2 h1234 h5 ha5 hsum)

private theorem z64_v4_join (p : BitVec 64) :
    (ptsTo p .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (p + 16#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (p + 32#64) .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (p + 48#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
    ptsTo p .full (List.replicate 64 0#8) := by
  have hz : (Val.encodeLE .w128 (.v128 0#128)).length = 16 := by decide
  have hcat : List.replicate 64 (0#8 : BitVec 8) =
      Val.encodeLE .w128 (.v128 0#128) ++ (Val.encodeLE .w128 (.v128 0#128) ++
        (Val.encodeLE .w128 (.v128 0#128) ++ Val.encodeLE .w128 (.v128 0#128))) := by decide
  rw [hcat, AtomSep.ptsTo_append (by simp [hz]), hz,
      AtomSep.ptsTo_append (by simp [hz]), hz,
      AtomSep.ptsTo_append (by simp [hz]), hz]
  simp only [BitVec.add_assoc]; rfl

private theorem split_64_4x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hbnd : p.toNat + 64 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full (bs.drop 48)) := by
  have h1 := ptsTo_split2 p bs 16 48 (by omega) hbnd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 32 (by simp [hlen]) (by bv_omega)
  have h3 := ptsTo_split2 (p + 32#64) (bs.drop 32) 16 16 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop, h3,
      show p + 32#64 + 16#64 = p + 48#64 by bv_omega, List.drop_drop]

private theorem join_64_4x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 64)
    (hbnd : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗
     ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
     ptsTo (p + 48#64) .full (bs.drop 48)) = ptsTo p .full bs :=
  (split_64_4x16 p bs hlen hbnd).symm

private theorem split_104_6x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 104) (hbd : p.toNat + 104 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 := ptsTo_split2 p bs 16 88 hlen hbd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 72 (by simp [hlen]) (by bv_omega)
  have h3 := ptsTo_split2 (p + 32#64) (bs.drop 32) 16 56 (by simp [hlen]) (by bv_omega)
  have h4 := ptsTo_split2 (p + 48#64) (bs.drop 48) 16 40 (by simp [hlen]) (by bv_omega)
  have h5 := ptsTo_split2 (p + 64#64) (bs.drop 64) 16 24 (by simp [hlen]) (by bv_omega)
  have h6 := ptsTo_split2 (p + 80#64) (bs.drop 80) 16 8 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop,
      h3, show p + 32#64 + 16#64 = p + 48#64 by bv_omega, List.drop_drop,
      h4, show p + 48#64 + 16#64 = p + 64#64 by bv_omega, List.drop_drop,
      h5, show p + 64#64 + 16#64 = p + 80#64 by bv_omega, List.drop_drop,
      h6, show p + 80#64 + 16#64 = p + 96#64 by bv_omega, List.drop_drop]

private theorem join_104_6x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 104) (hbd : p.toNat + 104 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗
     ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
     ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
     ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
     ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
     ptsTo (p + 96#64) .full (bs.drop 96)) = ptsTo p .full bs :=
  (split_104_6x16_8 p bs hlen hbd).symm

private theorem kp_split_parts (K : MlKem) (seed : List.Vector (BitVec 8) 64) (p : BitVec 64)
    (hbnd : p.toNat + 2400 ≤ 2 ^ 64) :
    ptsTo p .full (K.keyPair seed).toList =
      (ptsTo p .full ((K.keyPair seed).toList.take 1152) ∗
       ptsTo (p + 0x480#64) .full (K.fromSeed seed).2.1.toList ∗
       ptsTo (p + 0x900#64) .full (K.fromSeed seed).1.toList ∗
       ptsTo (p + 0x940#64) .full ((K.keyPair seed).toList.drop 2368)) := by
  let kp := (K.keyPair seed).toList
  have hkp : kp.length = 2400 := (K.keyPair seed).2
  have hek : (K.fromSeed seed).2.1.toList = (kp.drop 1152).take 1152 := MlKem.fromSeed_ek K seed
  have hhdr : (K.fromSeed seed).1.toList = (kp.drop 2304).take 64 := MlKem.fromSeed_hdr K seed
  have h1 := ptsTo_split2 p kp 1152 1248 (by omega) hbnd
  have h2 := ptsTo_split2 (p + 0x480#64) (kp.drop 1152) 1152 96 (by simp [hkp]) (by bv_omega)
  have h3 := ptsTo_split2 (p + 0x900#64) (kp.drop 2304) 64 32 (by simp [hkp]) (by bv_omega)
  rw [h1, show BitVec.ofNat 64 1152 = 0x480#64 from rfl, h2,
      show p + 0x480#64 + BitVec.ofNat 64 1152 = p + 0x900#64 by bv_omega, List.drop_drop, h3,
      show p + 0x900#64 + BitVec.ofNat 64 64 = p + 0x940#64 by bv_omega, List.drop_drop, ← hek, ← hhdr]

private theorem polyEncoderOwn_split_tag64 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderOwn block ptr .full enc ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 ≠ 2#64 ∧
          ((ptsToU64 ptr .full tag64 ∗ rest) ⊢ PolyEncoderOwn block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
  have htag32_ne2 : ∀ (tag32 : BitVec 32) (pad0 : List (BitVec 8)),
      (tag32 = 0#32 ∨ tag32 = 1#32) → pad0.length = 4 →
      word64OfBytesLE (leBytes32 tag32 ++ pad0) 0 ≠ 2#64 := by
    intro tag32 pad0 ht hpad heq
    have htr := congrArg (BitVec.truncate 32) heq
    have hlo : BitVec.truncate 32 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0) = tag32 := by
      have hrt : leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0) = leBytes32 tag32 ++ pad0 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32, hpad])]; simp [leBytes32, hpad]
      have htk : (leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)).take 4 = leBytes32 tag32 := by
        rw [hrt, List.take_left' (by simp [leBytes32])]
      have hle : leBytes32 (BitVec.truncate 32 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)) =
          (leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)).take 4 := by
        have htr_ext : ∀ (x : BitVec 64) (k : Nat), k + 8 ≤ 32 →
            BitVec.extractLsb' k 8 (BitVec.truncate 32 x) = BitVec.extractLsb' k 8 x := by
          intro x k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth]
          have : k + i < 32 := by omega
          simp [hi, this]
        simp only [leBytes32, leBytes64, List.take]
        rw [htr_ext _ 0 (by decide), htr_ext _ 8 (by decide), htr_ext _ 16 (by decide), htr_ext _ 24 (by decide)]
      simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using congrArg (fun bs => word32OfBytesLE bs 0) (hle.trans htk)
    rw [hlo] at htr; rcases ht with rfl | rfl <;> revert htr <;> decide
  have step : ∀ (tag32 : BitVec 32) (ht : tag32 = 0#32 ∨ tag32 = 1#32)
      (pad0 pad1 : List (BitVec 8)) (sliceP : SepProp) (lenP : Prop)
      (hbnd : ptr.toNat + 0x190 ≤ 2 ^ 64) (hpad0 : pad0.length = 4) (hpad1 : pad1.length = 4),
      (ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗ (⌜lenP⌝ ∗ ptsToU32 ptr .full tag32 ∗ sliceP)) ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 ≠ 2#64 ∧
          ((ptsToU64 ptr .full tag64 ∗ rest) ⊢
            ∃ₛ p0 p1 : List (BitVec 8),
              ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ p0.length = 4 ∧ p1.length = 4⌝ ∗
              ptsTo (ptr + 4#64) .full p0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
              ptsTo (ptr + 0x18c#64) .full p1 ∗ (⌜lenP⌝ ∗ ptsToU32 ptr .full tag32 ∗ sliceP))⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
    intro tag32 ht pad0 pad1 sliceP lenP hbnd hpad0 hpad1
    refine Entails.trans (by sep_perm : _ ⊢ ⌜lenP⌝ ∗ _) (pure_sepConj_elim_left fun hlen => ?_)
    let w := word64OfBytesLE (leBytes32 tag32 ++ pad0) 0
    have hw_eq : (ptsToU32 ptr .full tag32 ∗ ptsTo (ptr + 4#64) .full pad0) = ptsToU64 ptr .full w := by
      unfold ptsToU32 ptsToU64
      have hj := ptsTo_join2 ptr (ptr + 4#64) (leBytes32 tag32) pad0 4 4 rfl (by simp [leBytes32]) hpad0 (by omega)
      have hrt : leBytes64 w = leBytes32 tag32 ++ pad0 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32, hpad0])]; simp [leBytes32, hpad0]
      rw [hrt]; exact hj
    refine Entails.trans ?_ (sepExists_intro _ w)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗ sliceP))
    refine pure_sepConj_intro_left ⟨htag32_ne2 tag32 pad0 ht hpad0, ?_⟩ ?_
    · refine Entails.trans ?_ (sepExists_intro _ pad0)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hbnd, hpad0, hpad1⟩ ?_
      rw [← hw_eq]
      exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hlen Entails.rfl))))
    · refine Entails.trans (by sep_perm : _ ⊢ (ptsToU32 ptr .full tag32 ∗ ptsTo (ptr + 4#64) .full pad0) ∗ _) ?_
      rw [hw_eq]
      sep_perm
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad0, hpad1⟩
  cases hs : enc.s with
  | points pts => exact step 0#32 (Or.inl rfl) pad0 pad1 _ _ hbnd hpad0 hpad1
  | polys polys => exact step 1#32 (Or.inr rfl) pad0 pad1 _ _ hbnd hpad0 hpad1

private theorem pack_uc_headerSent_0ff0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (ek dk : List (BitVec 8)) (ekPtr dkPtr epoch : BitVec 64)
    (hek_len : ek.length = 1152) (hdk_len : dk.length = 2400)
    (hek_nz : ekPtr ≠ 0#64) (hek_bd : ekPtr.toNat + 1152 ≤ 2 ^ 64)
    (hdk_nz : dkPtr ≠ 0#64) (hdk_bd : dkPtr.toNat + 2400 ≤ 2 ^ 64) :
    let a0 := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0
    let a1 := leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)
    let a2 := leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)
    (ptsTo (ab0 + 0xff0#64) .full a0 ∗
     ptsTo (ab0 + 0x1000#64) .full a1 ∗
     ptsTo (ab0 + 0x1010#64) .full a2 ∗ AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 ∗
     ptsTo (ab0 + 0x1020#64) .full (leBytes64 0x480#64 ++ leBytes64 ekPtr) ∗
     ptsTo (ab0 + 0x1030#64) .full (leBytes64 0x480#64 ++ leBytes64 0x960#64) ∗
     ptsTo (ab0 + 0x1040#64) .full (leBytes64 dkPtr ++ leBytes64 0x960#64) ∗
     ptsTo (ab0 + 0x1050#64) .full (leBytes64 epoch) ∗
     ptsTo ekPtr .full ek ∗ block ekPtr 1152 ∗
     ptsTo dkPtr .full dk ∗ block dkPtr 2400) ⊢
    UnchunkedHeaderSentOwn (F := F) block (ab0 + 0xff0#64) .full
      { epoch := epoch, auth := auth, ek := ek, dk := dk } := by
  intro a0 a1 a2
  rw [ptsTo16_eq_ptsToU64_pair (ab0 + 0x1020#64) (ab0 + 0x1028#64) 0x480#64 ekPtr (by bv_omega) (by bv_omega),
      ptsTo16_eq_ptsToU64_pair (ab0 + 0x1030#64) (ab0 + 0x1038#64) 0x480#64 0x960#64 (by bv_omega) (by bv_omega),
      ptsTo16_eq_ptsToU64_pair (ab0 + 0x1040#64) (ab0 + 0x1048#64) dkPtr 0x960#64 (by bv_omega) (by bv_omega)]
  have hauth := authenticatorOwn_of_chunks block (ab0 + 0xff0#64) auth cap0 ptr0 cap1 ptr1 (by bv_omega)
  dsimp only [AuthHdrChunks] at hauth
  have hek_v := pack_spqrByteVecOwn_exact block (ab0 + 0xff0#64 + 0x30#64) ekPtr 1152 ek hek_len
    (by decide) (by decide) (by bv_omega) hek_nz hek_bd
  have hdk_v := pack_spqrByteVecOwn_exact block (ab0 + 0xff0#64 + 0x48#64) dkPtr 2400 dk hdk_len
    (by decide) (by decide) (by bv_omega) hdk_nz hdk_bd
  simp only [show ab0 + 0xff0#64 + 16#64 = ab0 + 0x1000#64 by bv_omega,
    show ab0 + 0xff0#64 + 32#64 = ab0 + 0x1010#64 by bv_omega,
    show ab0 + 0xff0#64 + 0x30#64 = ab0 + 0x1020#64 by bv_omega,
    show ab0 + 0x1020#64 + 8#64 = ab0 + 0x1028#64 by bv_omega,
    show ab0 + 0x1020#64 + 16#64 = ab0 + 0x1030#64 by bv_omega,
    show ab0 + 0xff0#64 + 0x48#64 = ab0 + 0x1038#64 by bv_omega,
    show ab0 + 0x1038#64 + 8#64 = ab0 + 0x1040#64 by bv_omega,
    show ab0 + 0x1038#64 + 16#64 = ab0 + 0x1048#64 by bv_omega] at hauth hek_v hdk_v
  unfold UnchunkedHeaderSentOwn
  rw [show ab0 + 0xff0#64 + 0x30#64 = ab0 + 0x1020#64 by bv_omega,
      show ab0 + 0xff0#64 + 0x48#64 = ab0 + 0x1038#64 by bv_omega,
      show ab0 + 0xff0#64 + 0x60#64 = ab0 + 0x1050#64 by bv_omega]
  refine pure_sepConj_intro_left (by bv_omega) ?_
  change _ ⊢ AuthenticatorOwn block (ab0 + 0xff0#64) .full auth ∗
    SpqrByteVecOwn block (ab0 + 0x1020#64) .full ek ∗
    SpqrByteVecOwn block (ab0 + 0x1038#64) .full dk ∗
    ptsTo (ab0 + 0x1050#64) .full (leBytes64 epoch)
  exact Entails.trans (by sep_perm)
    (sepConj_mono hauth (sepConj_mono hek_v (sepConj_mono hdk_v Entails.rfl)))

/-! ## 2. Second Half of `States::KeysUnsampled` (`B42 -> B49 -> B51`) -/

section ArmKU

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (cfg : Arm64CallCfg)
  (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)

local macro "spqrWPMl" bid:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) cfg cliSpqrSendCoins_l2 ab retQ tailQ
      (fun out _ => onExit out) $bid $args)

/-- Tail of `States::KeysUnsampled` (`B42 -> B43 -> B44 -> B45 -> B46 -> B48 -> B49 -> B51`). -/
private theorem b42_to_b51 (dqLog : Dfrac)
    (uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc_wf : ∃ len, len ≤ 1152 ∧ CryptoVerification.SpqrV1Sync.SendTotal.EncWF len enc0)
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (macCap : Nat) (macPtr newHdrPtr sretPtr : BitVec 64)
    (hmacCap_nz : macCap ≠ 0) (hmacCap_lt : macCap < 2 ^ 63) (hmacPtr_nz : macPtr ≠ 0#64)
    (hnew_nz : newHdrPtr ≠ 0#64)
    (pa6 sa6 : Nat) (hpa_nc : B.nextChunkPhys ≤ pa6) (hsa_nc : B.nextChunkSlots ≤ sa6)
    (hab : SpqrSendAbOk ab)
    (P_mac P_new P_1060 P_1260 P_1458 P_1d70 R : SepProp)
    (hP_mac : P_mac ⊢ |==> ptsToUninit macPtr macCap)
    (hP_new : P_new ⊢ |==> ptsToUninit newHdrPtr 128)
    (hP_1060 : P_1060 ⊢ |==> ptsToUninit (ab 0 + 0x1060#64) 0x190)
    (hP_1260 : P_1260 ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x1f8)
    (hP_1458 : P_1458 ⊢ |==> ptsToUninit (ab 0 + 0x1458#64) 0x22)
    (hP_1d70 : P_1d70 ⊢ |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190)
    (hk : ∀ pa7 sa7, pa6 - B.nextChunkPhys ≤ pa7 → sa6 - B.nextChunkSlots ≤ sa7 →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := uc', sending_hdr := enc1 }
      (|==> (MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } ∗
       OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord 64#64 none ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
       ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x21a ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa7 sa7 ∗ R)) ⊢
      spqrWPMl 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 3#64, .int .w64 1#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 uc'.epoch, .int .w64 64#64]) :
    (PolyEncoderOwn m.Block (ab 0 + 0x1be0#64) .full enc0 ∗
     UnchunkedHeaderSentOwn m.Block (ab 0 + 0xff0#64) .full uc' ∗
     P_mac ∗ m.Block macPtr macCap ∗
     P_new ∗ m.Block newHdrPtr 128 ∗
     ptsToU64 (ab 0 + 0x1bc0#64) .full 128#64 ∗
     ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
     P_1060 ∗ ptsToUninit (ab 0 + 0x11f0#64) 0x70 ∗
     P_1260 ∗ P_1458 ∗ P_1d70 ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa6 sa6 ∗ R) ⊢
    spqrWPMl 42, [.int .w64 sretPtr, .int .w64 macPtr, .int .w64 newHdrPtr,
      .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1f20#64),
      .int .w64 (BitVec.ofNat 64 macCap), .int .w64 (ab 0 + 0x1060#64),
      .int .w64 uc'.epoch, .int .w64 64#64] := by
  refine wp_reloc_open (relocatable_polyEncoderOwn m.Block enc0) (hab_off hab 0x1be0 0x190 (by decide))
    fun enc0Bs enc0H henc0Len henc0Rec => ?_
  prog_steps 10
  apply call_gpr1_bupd (xs := [ab 0 + 0x1d70#64, ab 0 + 0x1be0#64, 400#64])
    (Pre1 := P_1d70 ∗ ptsTo (ab 0 + 0x1be0#64) .full enc0Bs)
    (abi := memcpyUninitSpec .full enc0Bs)
  · sep_frame; exact Entails.rfl
  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    refine Entails.trans (sepConj_mono hP_1d70 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact pure_sepConj_intro_left ⟨by simp [henc0Len], hab_off hab 0x1d70 400 (by decide),
      hab_off hab 0x1be0 400 (by decide)⟩ Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc0Bs, rfl⟩
  · rfl
  · intro _
    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    refine elim_memcpy_post ?_
    sep_rw [henc0Rec (ab 0 + 0x1d70#64) (hab_off hab 0x1d70 0x190 (by decide))]
    sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
    prog_steps 15
    apply call_sret_bupd (xs := [ab 0 + 0x1d70#64]) (x8 := ab 0 + 0x1458#64)
      (Pre1 := PolyEncoderOwn m.Block (ab 0 + 0x1d70#64) .full enc0 ∗ P_1458 ∗
        NextChunkExtraPre pl m.Heap B pa6 sa6)
      (abi := polyEncoderNextChunkPtrSpec m.Block
        (ab 0 + 0x1d70#64) (ab 0 + 0x1458#64) enc0 enc1 chunk
        (NextChunkExtraPre pl m.Heap B pa6 sa6) (NextChunkExtraPost pl m.Heap B pa6 sa6) B.nextChunkStack)
    · sep_frame; exact Entails.rfl
    · dsimp only [polyEncoderNextChunkPtrSpec, regsOfGpr, listAt]
      refine Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono hP_1458 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
      exact pure_sepConj_intro_left ⟨rfl, rfl, hab_al8 hab 0x1d70 (by decide) (by decide),
        hab_off hab 0x1d70 0x190 (by decide), hab_off hab 0x1458 0x22 (by decide)⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact Or.inl ⟨ab 0 + 0x1d70#64, ab 0 + 0x1458#64, enc0, enc1, chunk, pa6, sa6, henc_wf, hnc, rfl⟩
    · rfl
    · dsimp only [polyEncoderNextChunkPtrSpec]
      refine elim_nc_post fun pa7 sa7 hpa7 hsa7 => ?_
      refine wp_reloc_open (relocatable_polyEncoderOwn m.Block enc1) (hab_off hab 0x1d70 0x190 (by decide))
        fun enc1Bs enc1H henc1Len henc1Rec => ?_
      refine pull_7th ?_
      refine wp_reloc_open (relocatable_unchunkedHeaderSentOwn m.Block uc') (hab_off hab 0xff0 0x68 (by decide))
        fun ucBs ucH hucLen hucRec => ?_
      have huc_sp := split_104_6x16_8 (ab 0 + 0xff0#64) ucBs hucLen (hab_off hab 0xff0 104 (by decide))
      rw [show ab 0 + 0xff0#64 + 16#64 = ab 0 + 0x1000#64 by simp only [BitVec.add_assoc]; rfl,
          show ab 0 + 0xff0#64 + 32#64 = ab 0 + 0x1010#64 by simp only [BitVec.add_assoc]; rfl,
          show ab 0 + 0xff0#64 + 48#64 = ab 0 + 0x1020#64 by simp only [BitVec.add_assoc]; rfl,
          show ab 0 + 0xff0#64 + 64#64 = ab 0 + 0x1030#64 by simp only [BitVec.add_assoc]; rfl,
          show ab 0 + 0xff0#64 + 80#64 = ab 0 + 0x1040#64 by simp only [BitVec.add_assoc]; rfl,
          show ab 0 + 0xff0#64 + 96#64 = ab 0 + 0x1050#64 by simp only [BitVec.add_assoc]; rfl] at huc_sp
      sep_rw [huc_sp]
      have hu0 : (ucBs.take 16).length = 16 := by simp [hucLen]
      have hu1 : ((ucBs.drop 16).take 16).length = 16 := by simp [hucLen]
      have hu2 : ((ucBs.drop 32).take 16).length = 16 := by simp [hucLen]
      have hu3 : ((ucBs.drop 48).take 16).length = 16 := by simp [hucLen]
      have hu4 : ((ucBs.drop 64).take 16).length = 16 := by simp [hucLen]
      have hu5 : ((ucBs.drop 80).take 16).length = 16 := by simp [hucLen]
      have hu6 : (ucBs.drop 96).length = 8 := by simp [hucLen]
      prog_alloca_split (ab 0 + 0x11f0#64) into [16, 16, 16, 16, 16, 16, 8, 8]
      simp only [BitVec.add_assoc]
      rw [show (0x11f0#64 : BitVec 64) + 16#64 = 0x1200#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 32#64 = 0x1210#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 48#64 = 0x1220#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 64#64 = 0x1230#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 80#64 = 0x1240#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 96#64 = 0x1250#64 from rfl,
          show (0x11f0#64 : BitVec 64) + 104#64 = 0x1258#64 from rfl]
      prog_steps 12
      apply call_gpr1_bupd (xs := [ab 0 + 0x1060#64, ab 0 + 0x1d70#64, 400#64])
        (Pre1 := P_1060 ∗ ptsTo (ab 0 + 0x1d70#64) .full enc1Bs)
        (abi := memcpyUninitSpec .full enc1Bs)
      · sep_frame; exact Entails.rfl
      · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono hP_1060 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨by simp [henc1Len], hab_off hab 0x1060 400 (by decide),
          hab_off hab 0x1d70 400 (by decide)⟩ Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc1Bs, rfl⟩
      · rfl
      · intro _
        dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        refine elim_memcpy_post ?_
        prog_steps 35
        rw [v4_w128_rt hu0, v4_w128_rt hu1, v4_w128_rt hu2, v4_w128_rt hu3,
            v4_w128_rt hu4, v4_w128_rt hu5, v4_w64_rt hu6]
        have huc_jn := join_104_6x16_8 (ab 0 + 0x11f0#64) ucBs hucLen (hab_off hab 0x11f0 104 (by decide))
        rw [show ab 0 + 0x11f0#64 + 16#64 = ab 0 + 0x1200#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 0x11f0#64 + 32#64 = ab 0 + 0x1210#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 0x11f0#64 + 48#64 = ab 0 + 0x1220#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 0x11f0#64 + 64#64 = ab 0 + 0x1230#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 0x11f0#64 + 80#64 = ab 0 + 0x1240#64 by simp only [BitVec.add_assoc]; rfl,
            show ab 0 + 0x11f0#64 + 96#64 = ab 0 + 0x1250#64 by simp only [BitVec.add_assoc]; rfl] at huc_jn
        sep_rw [huc_jn]
        sep_rw [ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs ucBs 0x190 0x68
          (by simp only [BitVec.add_assoc]; rfl) henc1Len hucLen (hab_off hab 0x1060 0x1f8 (by decide))]
        apply call_gpr1_bupd (xs := [ab 0 + 0x1260#64, ab 0 + 0x1060#64, 504#64])
          (Pre1 := P_1260 ∗ ptsTo (ab 0 + 0x1060#64) .full (enc1Bs ++ ucBs))
          (abi := memcpyUninitSpec .full (enc1Bs ++ ucBs))
        · sep_frame; exact Entails.rfl
        · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          refine Entails.trans (sepConj_mono hP_1260 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          exact pure_sepConj_intro_left ⟨by simp [henc1Len, hucLen], hab_off hab 0x1260 504 (by decide),
            hab_off hab 0x1060 504 (by decide)⟩ Entails.rfl
        · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
        · rfl
        · intro _
          dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          refine elim_memcpy_post ?_
          prog_steps 10
          have hmac_b_ne : (BitVec.ofNat 64 macCap == 0#64) = false := by
            apply beq_false_of_ne
            intro h
            have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : macCap < 2 ^ 64)] at htn
            exact hmacCap_nz htn
          rw [ite_eq_right (by intro h; simp [hmac_b_ne] at h)]
          -- B43: free macPtr
          prog_steps 10
          apply call_void_bupd (xs := [macPtr, BitVec.ofNat 64 macCap, 1#64])
            (Pre1 := P_mac ∗ m.Block macPtr macCap ∗ m.Heap pa7 sa7)
            (abi := freeBlockNoRefundSpec m.Heap m.Block macPtr macCap pa7 sa7 m.freeStackNeed)
          · sep_frame; exact Entails.rfl
          · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
            refine Entails.trans (sepConj_mono hP_mac Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            exact pure_sepConj_intro_left ⟨rfl, hmacPtr_nz⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨macPtr, macCap, pa7, sa7, rfl⟩
          · rfl
          · dsimp only [freeBlockNoRefundSpec]
            -- B44 -> B45: free newHdrPtr (prog_steps auto-folds 128 == 0 to false!)
            prog_steps 15
            apply call_void_bupd (xs := [newHdrPtr, 128#64, 1#64])
              (Pre1 := P_new ∗ m.Block newHdrPtr 128 ∗ m.Heap pa7 sa7)
              (abi := freeBlockNoRefundSpec m.Heap m.Block newHdrPtr 128 pa7 sa7 m.freeStackNeed)
            · sep_frame; exact Entails.rfl
            · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
              refine Entails.trans (sepConj_mono hP_new Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
              exact pure_sepConj_intro_left ⟨rfl, hnew_nz⟩ (by sep_perm)
            · dsimp only [cliSpqrSendEnvCtx]; exact ⟨newHdrPtr, 128, pa7, sa7, rfl⟩
            · rfl
            · dsimp only [freeBlockNoRefundSpec]
              -- B46: memcpy to 0xde0, load chunk to 0x1060, check MAX_LOG_LEVEL_FILTER
              prog_steps 10
              apply call_gpr1 (xs := [ab 0 + 0xde0#64, ab 0 + 0x1260#64, 504#64])
                (abi := memcpyUninitSpec .full (enc1Bs ++ ucBs))
              · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                apply frame_pure_pre ⟨by simp [henc1Len, hucLen], hab_off hab 0xde0 504 (by decide),
                  hab_off hab 0x1260 504 (by decide)⟩
                sep_frame; exact Entails.rfl
              · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
              · rfl
              · intro _
                dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                refine elim_memcpy_post ?_
                -- Split ab0 + 0x1060 (0x1f8B) into [16, 16, 2, 0x1d6] in-place via ptsTo_split2
                have h1060_len : (enc1Bs ++ ucBs).length = 504 := by simp [henc1Len, hucLen]
                have hsp1 := ptsTo_split2 (ab 0 + 0x1060#64) (enc1Bs ++ ucBs) 16 488 h1060_len
                  (hab_off hab 0x1060 504 (by decide))
                have hsp2 := ptsTo_split2 (ab 0 + 0x1070#64) ((enc1Bs ++ ucBs).drop 16) 16 472 (by simp [h1060_len])
                  (hab_off hab 0x1070 488 (by decide))
                have hsp3 := ptsTo_split2 (ab 0 + 0x1080#64) ((enc1Bs ++ ucBs).drop 32) 2 470 (by simp [h1060_len])
                  (hab_off hab 0x1080 472 (by decide))
                rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by simp only [BitVec.add_assoc]; rfl] at hsp1
                rw [show ab 0 + 0x1070#64 + 16#64 = ab 0 + 0x1080#64 by simp only [BitVec.add_assoc]; rfl,
                    List.drop_drop] at hsp2
                rw [show ab 0 + 0x1080#64 + 2#64 = ab 0 + 0x1082#64 by simp only [BitVec.add_assoc]; rfl,
                    List.drop_drop, show (32 : Nat) + 2 = 34 from rfl] at hsp3
                sep_rw [hsp1]; sep_rw [hsp2]; sep_rw [hsp3]
                have hm0 : ((enc1Bs ++ ucBs).take 16).length = 16 := by simp [h1060_len]
                have hm1 : (((enc1Bs ++ ucBs).drop 16).take 16).length = 16 := by simp [h1060_len]
                have hm2 : (((enc1Bs ++ ucBs).drop 32).take 2).length = 2 := by simp [h1060_len]
                -- Materialize pad416 at ab0 + 0x590 + 0x1f8 before B46's first load!
                prog_alloca_split (ab 0 + 0x590#64) into [0x1f8, 416]
                prog_alloca_split (ab 0 + 0x550#64) into [16, 16, 2, 4]
                simp only [BitVec.add_assoc]
                rw [show (0x550#64 : BitVec 64) + 16#64 = 0x560#64 from rfl,
                    show (0x550#64 : BitVec 64) + 32#64 = 0x570#64 from rfl,
                    show (0x550#64 : BitVec 64) + 34#64 = 0x572#64 from rfl,
                    show (0x590#64 : BitVec 64) + 0x1f8#64 = 0x788#64 from rfl]
                -- Materialize pad416 at ab0 + 0x788 right at B46's first load!
                refine elim_uninit_frame (a := ab 0 + 0x788#64) (n := 416)
                  (by sep_frame; exact Entails.rfl) fun pad416 hpad416 => ?_
                sep_rw [chunkOwn_split16_at (ab 0 + 0x1458#64) (ab 0 + 0x1458#64) (ab 0 + 0x1468#64) (ab 0 + 0x1478#64)
                  chunk rfl (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)]
                rw [sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
                rw [sepExists_sepConj_left]; refine sepExists_elim fun c1 => ?_
                rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc0, hc1, hcat⟩ => ?_
                prog_steps 20
                have hsym27 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) 27 =
                    pl.symAddr maxLogLevelFilterSym := cliSpqrSendSymAddr_27 pl
                rw [hsym27]
                prog_steps 20
                -- B48: prog_steps already evaluated 0 <= 2 to true and stepped into B48 right up to memcpy!
                apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 0xde0#64, 504#64])
                  (abi := memcpyUninitSpec .full (enc1Bs ++ ucBs))
                · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                  apply frame_pure_pre ⟨by simp [henc1Len, hucLen], hab_off hab 0x590 504 (by decide),
                    hab_off hab 0xde0 504 (by decide)⟩
                  sep_frame; exact Entails.rfl
                · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
                · rfl
                · intro _
                  dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                  refine elim_memcpy_post ?_
                  prog_steps 3
                  rw [v4_w128_rt hc0, v4_w128_rt hc1,
                      ProofLib.V4.Val.encodeLE_decodeLE .w128 hc0,
                      ProofLib.V4.Val.encodeLE_decodeLE .w128 hc1]
                  sep_rw [show ptsTo (ab 0 + 0x570#64) .full (Val.encodeLE .w16 (.int .w16 chunk.index)) =
                      ptsToU16 (ab 0 + 0x570#64) .full chunk.index from rfl]
                  have hch_pack := chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1
                    (hab_off hab 0x550 0x22 (by decide)) hc0 hc1 hcat
                  rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by simp only [BitVec.add_assoc]; rfl,
                      show ab 0 + 0x550#64 + 32#64 = ab 0 + 0x570#64 by simp only [BitVec.add_assoc]; rfl] at hch_pack
                  sep_rw [hch_pack]
                  have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x572#64) 4) ⊢
                      MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } := by
                    dsimp only [MsgSlotAt0c00]
                    exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                  sep_rw [hmsg]
                  sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (enc1Bs ++ ucBs) 0x190 0x68
                    (by simp [henc1Len, hucLen]) (hab_off hab 0x590 0x1f8 (by decide))]
                  rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                  sep_rw [henc1Rec (ab 0 + 0x590#64) (hab_off hab 0x590 0x190 (by decide))]
                  rw [show ab 0 + 0x590#64 + 0x190#64 = ab 0 + 0x720#64 by simp only [BitVec.add_assoc]; rfl]
                  sep_rw [hucRec (ab 0 + 0x720#64) (hab_off hab 0x720 0x68 (by decide))]
                  let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
                    { uc := uc', sending_hdr := enc1 }
                  have hbody : (PolyEncoderOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                      UnchunkedHeaderSentOwn m.Block (ab 0 + 0x720#64) .full uc' ∗
                      ptsTo (ab 0 + 0x788#64) .full pad416) ⊢
                      StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') := by
                    dsimp only [StatesBodyOwn]
                    refine Entails.trans ?_ (sepExists_intro _ pad416)
                    refine pure_sepConj_intro_left ⟨hab_off hab 0x590 0x398 (by decide), hpad416⟩ ?_
                    rw [show ab 0 + 0x590#64 + 0x190#64 = ab 0 + 0x720#64 by simp only [BitVec.add_assoc]; rfl,
                        show ab 0 + 0x590#64 + 0x1f8#64 = ab 0 + 0x788#64 by simp only [BitVec.add_assoc]; rfl]
                    sep_perm
                  sep_rw [hbody]
                  sep_rw [optEs_none_intro m.Block (ab 0) 64#64]
                  -- Build |==> reclamation of dead stack buffers for B49 -> B51
                  have hr_de0 : ptsTo (ab 0 + 0xde0#64) .full (enc1Bs ++ ucBs) ⊢
                      |==> ptsToUninit (ab 0 + 0xde0#64) 0x1f8 :=
                    ptsTo_full_to_uninit_len _ _ 0x1f8 (by simp [henc1Len, hucLen])
                  have hr_ff0 : (ptsTo (ab 0 + 0xff0#64) .full (ucBs.take 16) ∗
                      ptsTo (ab 0 + 0x1000#64) .full ((ucBs.drop 16).take 16) ∗
                      ptsTo (ab 0 + 0x1010#64) .full ((ucBs.drop 32).take 16) ∗
                      ptsTo (ab 0 + 0x1020#64) .full ((ucBs.drop 48).take 16) ∗
                      ptsTo (ab 0 + 0x1030#64) .full ((ucBs.drop 64).take 16) ∗
                      ptsTo (ab 0 + 0x1040#64) .full ((ucBs.drop 80).take 16) ∗
                      ptsTo (ab 0 + 0x1050#64) .full (ucBs.drop 96)) ⊢
                      |==> ptsToUninit (ab 0 + 0xff0#64) 0x68 := by
                    rw [huc_sp.symm]; exact ptsTo_full_to_uninit_len _ _ 0x68 hucLen
                  have hr_1060 : (ptsTo (ab 0 + 0x1060#64) .full c0 ∗
                      ptsTo (ab 0 + 0x1070#64) .full c1 ∗
                      ptsTo (ab 0 + 0x1080#64) .full (leBytes16 chunk.index) ∗
                      ptsTo (ab 0 + 0x1082#64) .full ((enc1Bs ++ ucBs).drop 34) ∗
                      ptsToUninit (ab 0 + 0x1258#64) 8) ⊢
                      |==> ptsToUninit (ab 0 + 0x1060#64) 0x200 :=
                    bupd_merge5 (ptsTo_full_to_uninit_len _ _ 16 hc0) (ptsTo_full_to_uninit_len _ _ 16 hc1)
                      (ptsTo_full_to_uninit_len _ _ 2 (by simp [leBytes16]))
                      (ptsTo_full_to_uninit_len _ _ 470 (by simp [h1060_len]))
                      (bupd_intro _)
                      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
                  have hr_1260 : (ptsTo (ab 0 + 0x1260#64) .full (enc1Bs ++ ucBs) ∗
                      ptsTo (ab 0 + 0x1458#64) .full c0 ∗
                      ptsTo (ab 0 + 0x1468#64) .full c1 ∗
                      ptsToU16 (ab 0 + 0x1478#64) .full chunk.index) ⊢
                      |==> ptsToUninit (ab 0 + 0x1260#64) 0x21a :=
                    bupd_merge4 (ptsTo_full_to_uninit_len _ _ 0x1f8 (by simp [henc1Len, hucLen]))
                      (ptsTo_full_to_uninit_len _ _ 16 hc0) (ptsTo_full_to_uninit_len _ _ 16 hc1)
                      (ptsToU16_to_uninit _ _)
                      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                      (by simp only [BitVec.add_assoc]; rfl) (by decide)
                  have hr_1bc0 : ptsToU64 (ab 0 + 0x1bc0#64) .full 128#64 ⊢
                      |==> ptsToUninit (ab 0 + 0x1bc0#64) 8 := ptsToU64_to_uninit _ _
                  have hr_1be0 : ptsTo (ab 0 + 0x1be0#64) .full enc0Bs ⊢
                      |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190 := ptsTo_full_to_uninit_len _ _ 0x190 henc0Len
                  have hr_1d70 : ptsTo (ab 0 + 0x1d70#64) .full enc1Bs ⊢
                      |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190 := ptsTo_full_to_uninit_len _ _ 0x190 henc1Len
                  have hr_all :
                      (ptsTo (ab 0 + 0xde0#64) .full (enc1Bs ++ ucBs) ∗
                       (ptsTo (ab 0 + 0xff0#64) .full (ucBs.take 16) ∗
                        ptsTo (ab 0 + 0x1000#64) .full ((ucBs.drop 16).take 16) ∗
                        ptsTo (ab 0 + 0x1010#64) .full ((ucBs.drop 32).take 16) ∗
                        ptsTo (ab 0 + 0x1020#64) .full ((ucBs.drop 48).take 16) ∗
                        ptsTo (ab 0 + 0x1030#64) .full ((ucBs.drop 64).take 16) ∗
                        ptsTo (ab 0 + 0x1040#64) .full ((ucBs.drop 80).take 16) ∗
                        ptsTo (ab 0 + 0x1050#64) .full (ucBs.drop 96)) ∗
                       (ptsTo (ab 0 + 0x1060#64) .full c0 ∗
                        ptsTo (ab 0 + 0x1070#64) .full c1 ∗
                        ptsTo (ab 0 + 0x1080#64) .full (leBytes16 chunk.index) ∗
                        ptsTo (ab 0 + 0x1082#64) .full ((enc1Bs ++ ucBs).drop 34) ∗
                        ptsToUninit (ab 0 + 0x1258#64) 8) ∗
                       (ptsTo (ab 0 + 0x1260#64) .full (enc1Bs ++ ucBs) ∗
                        ptsTo (ab 0 + 0x1458#64) .full c0 ∗
                        ptsTo (ab 0 + 0x1468#64) .full c1 ∗
                        ptsToU16 (ab 0 + 0x1478#64) .full chunk.index) ∗
                       ptsToU64 (ab 0 + 0x1bc0#64) .full 128#64 ∗
                       ptsTo (ab 0 + 0x1be0#64) .full enc0Bs ∗
                       ptsTo (ab 0 + 0x1d70#64) .full enc1Bs) ⊢
                      |==> (ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
                        ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x21a ∗
                        ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                        ptsToUninit (ab 0 + 0x1d70#64) 0x190) := by
                    refine Entails.trans (sepConj_mono hr_de0
                      (sepConj_mono hr_ff0 (sepConj_mono hr_1060 (sepConj_mono hr_1260
                        (sepConj_mono hr_1bc0 (sepConj_mono hr_1be0 hr_1d70)))))) ?_
                    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                        (sepConj_mono Entails.rfl (bupd_sepConj _ _)))))) ?_
                    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))))) ?_
                    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                      (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
                    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
                    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
                    exact bupd_sepConj _ _
                  prog_steps 5
                  let R_live : SepProp :=
                    MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } ∗
                    OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord 64#64 none ∗
                    StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
                    ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
                    SpqrOnceStorageInv pl ∗ m.Heap pa7 sa7 ∗ R
                  have hto51 := Entails.trans
                    (Entails.trans (sepConj_mono hr_all (Entails.rfl : R_live ⊢ R_live)) (bupd_frame_r _ _))
                    (Entails.trans (bupd_mono (by dsimp only [R_live]; sep_perm)) (hk pa7 sa7 hpa7 hsa7))
                  exact Entails.trans (by dsimp only [R_live]; sep_perm) hto51

/-! ## 3. Middle of `States::KeysUnsampled` (`B508 -> B12 -> B41 -> B42`) -/

private theorem b508_to_b51 (dqLog : Dfrac)
    (uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F))
    (hdr mac : List (BitVec 8)) (hhdr_len : hdr.length = 64) (hmac_len : mac.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk)
    (henc : PolyEncoder.encodeBytes (hdr ++ mac) = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (macCap : Nat) (macPtr sretPtr : BitVec 64)
    (hmacVec : mac.length ≤ macCap ∧ macCap < 2 ^ 63 ∧ macPtr ≠ 0#64 ∧ macPtr.toNat + macCap ≤ 2 ^ 64)
    (pa4 sa4 : Nat)
    (hpa4_ok : reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys ≤ pa4)
    (hsa4_ok : reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots ≤ sa4)
    (hab : SpqrSendAbOk ab)
    (P_1060 P_1260 P_1458 P_1be0 P_1d70 R : SepProp)
    (hP_1060 : P_1060 ⊢ |==> ptsToUninit (ab 0 + 0x1060#64) 0x190)
    (hP_1260 : P_1260 ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 0x1f8)
    (hP_1458 : P_1458 ⊢ |==> ptsToUninit (ab 0 + 0x1458#64) 0x22)
    (hP_1be0 : P_1be0 ⊢ |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190)
    (hP_1d70 : P_1d70 ⊢ |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190)
    (hk : ∀ pa7 sa7,
      pa4 - (reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys) ≤ pa7 →
      sa4 - (reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots) ≤ sa7 →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := uc', sending_hdr := enc1 }
      (|==> (MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } ∗
       OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord 64#64 none ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
       ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x21a ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 24 ∗
       ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗ ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa7 sa7 ∗ R)) ⊢
      spqrWPMl 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 3#64, .int .w64 1#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 uc'.epoch, .int .w64 64#64]) :
    (RustVecU8CapOwn m.Block (ab 0 + 0x1bc0#64) .full 64 hdr ∗
     ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32) ∗
     m.Block macPtr macCap ∗
     UnchunkedHeaderSentOwn (F := F) m.Block (ab 0 + 0xff0#64) .full uc' ∗
     ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
     P_1060 ∗ ptsToUninit (ab 0 + 0x11f0#64) 0x70 ∗
     P_1260 ∗ P_1458 ∗ P_1be0 ∗ P_1d70 ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa4 sa4 ∗ R) ⊢
    spqrWPMl 508, [.int .w64 sretPtr, .int .w64 macPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1f20#64), .int .w64 (BitVec.ofNat 64 macCap),
      .int .w64 64#64, .int .w64 (ab 0 + 0x1060#64), .int .w64 32#64,
      .int .w64 uc'.epoch, .int .w64 64#64] := by
  have hgrow96 : rawVecGrowCap 64 96 = 128 := by decide
  have hgrow_ok : RatchetGrowBudgetOk 64 128 pa4 sa4 := by
    unfold RatchetGrowBudgetOk; simp only [show (64 : Nat) ≠ 0 by decide, ite_false]
    exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by omega, by omega⟩
  prog_steps 10
  apply call_gpr1 (xs := [ab 0 + 0x1bc0#64, 64#64, 32#64])
    (abi := ratchetDoReserveSpec m.Heap m.Block (ab 0 + 0x1bc0#64) 64 hdr pa4 sa4 (ratchetRawVecSubStackNeed m))
  · dsimp only [ratchetDoReserveSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, by rw [show (64#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat = 96 from rfl, hgrow96]; exact hgrow_ok⟩
    sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨ab 0 + 0x1bc0#64, 64, hdr, pa4, sa4, rfl⟩
  · rfl
  · intro _
    dsimp only [ratchetDoReserveSpec, regsOfGpr, listAt]
    rw [show (64#64 : BitVec 64).toNat + (32#64 : BitVec 64).toNat = 96 from rfl, hgrow96]
    dsimp only [RustVecU8CapOwn]
    rw [sepConj_assoc, sepExists_sepConj_left]; refine sepExists_elim fun newHdrPtr => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, _, _, hnew_nz, hnew_bd⟩ => ?_
    rw [ite_eq_right (by decide : ¬((128 : Nat) = 0)), ite_eq_left_iff.mpr (fun h => absurd rfl h), hhdr_len]
    rw [show ab 0 + 0x1bc0#64 + 16#64 = ab 0 + 0x1bd0#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by simp only [BitVec.add_assoc]; rfl]
    prog_alloca_split (newHdrPtr + 64#64) into [32, 32]
    prog_steps 15
    apply call_gpr1 (xs := [newHdrPtr + 64#64, macPtr, 32#64])
      (abi := memcpyUninitSpec .full mac)
    · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨by rw [hmac_len]; rfl, by bv_omega,
        by have := hmacVec.2.2.2; have := hmacVec.1; rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, mac, rfl⟩
    · rfl
    · intro _
      dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      refine elim_memcpy_post ?_
      sep_rw [ptsTo_join2 newHdrPtr (newHdrPtr + 64#64) hdr mac 64 32 rfl hhdr_len hmac_len (by omega)]
      let pa5 := ratchetGrowPhysAfter 64 128 pa4
      let sa5 := ratchetGrowSlotsAfter 64 128 sa4
      have hpa5_ge : pa4 - reallocPhysCost 128 ≤ pa5 := by dsimp [pa5, ratchetGrowPhysAfter]; omega
      have hsa5_ge : sa4 - reallocSlotsCost 128 ≤ sa5 := by dsimp [sa5, ratchetGrowSlotsAfter]; omega
      have hhm_len : (hdr ++ mac).length = 96 := by simp [hhdr_len, hmac_len]
      have hpa_enc : B.encodeBytesPhys (hdr ++ mac).length ≤ pa5 := by rw [hhm_len]; omega
      have hsa_enc : B.encodeBytesSlots (hdr ++ mac).length ≤ sa5 := by rw [hhm_len]; omega
      prog_steps 15
      apply call_sret_bupd (xs := [newHdrPtr, 96#64]) (x8 := ab 0 + 0x1be0#64)
        (Pre1 := P_1be0 ∗ ptsTo newHdrPtr .full (hdr ++ mac) ∗ m.Heap pa5 sa5)
        (abi := polyEncoderEncodeBytesCallSpec m.Heap m.Block
          (ab 0 + 0x1be0#64) newHdrPtr .full (hdr ++ mac) (.ok enc0)
          pa5 sa5 (B.encodeBytesPhys (hdr ++ mac).length) (B.encodeBytesSlots (hdr ++ mac).length) B.encodeBytesStack)
      · sep_frame; exact Entails.rfl
      · dsimp only [polyEncoderEncodeBytesCallSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono hP_1be0 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, rfl, by rw [hhm_len], henc,
          hab_al8 hab 0x1be0 (by decide) (by decide), hab_off hab 0x1be0 400 (by decide),
          by rw [hhm_len]; decide, by rw [hhm_len]; omega, hpa_enc, hsa_enc⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inl ⟨ab 0 + 0x1be0#64, newHdrPtr, .full, hdr ++ mac, .ok enc0, pa5, sa5, rfl⟩
      · rfl
      · dsimp only [polyEncoderEncodeBytesCallSpec, PolyEncoderEncodeResOwn]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun pa6 => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa6 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa6, hsa6⟩ => ?_
        sep_rw [polyEncoderOwn_split_tag64 m.Block (ab 0 + 0x1be0#64) enc0]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tag64 => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun encRest => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag_ne2, henc_back⟩ => ?_
        prog_steps 10
        rw [ite_eq_right (by intro h; simp [htag_ne2] at h)]
        sep_rw [henc_back]
        have hmac_nz : macCap ≠ 0 := by intro h; have := hmacVec.1; rw [hmac_len, h] at this; omega
        have hmac_u : (ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32)) ⊢
            |==> ptsToUninit macPtr macCap := by
          have h := byteVec_buf_to_uninit macPtr mac macCap hmacVec.1 (by have := hmacVec.2.1; omega)
          rwa [hmac_len] at h
        have hnew_u : (ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 64#64 + 32#64) 32) ⊢
            |==> ptsToUninit newHdrPtr 128 := by
          have h := byteVec_buf_to_uninit newHdrPtr (hdr ++ mac) 128 (by omega) (by decide)
          rwa [hhm_len, show newHdrPtr + 96#64 = newHdrPtr + 64#64 + 32#64 by bv_omega] at h
        have hpa_nc : B.nextChunkPhys ≤ pa6 := by rw [hhm_len] at hpa6; omega
        have hsa_nc : B.nextChunkSlots ≤ sa6 := by rw [hhm_len] at hsa6; omega
        have hwf_enc0 : ∃ len, len ≤ 1152 ∧ CryptoVerification.SpqrV1Sync.SendTotal.EncWF len enc0 :=
          encWF_of_encodeBytes_ok henc (by omega) (by omega)
        refine Entails.trans (by sep_perm)
          (b42_to_b51 pl m F K B abortPre callocStack cfg ab retQ tailQ dqLog
            uc' enc0 enc1 chunk hwf_enc0 hnc
            macCap macPtr newHdrPtr sretPtr hmac_nz hmacVec.2.1 hmacVec.2.2.1 hnew_nz
            pa6 sa6 hpa_nc hsa_nc hab
            (ptsTo macPtr .full mac ∗ ptsToUninit (macPtr + 32#64) (macCap - 32))
            (ptsTo newHdrPtr .full (hdr ++ mac) ∗ ptsToUninit (newHdrPtr + 64#64 + 32#64) 32)
            P_1060 P_1260 P_1458 P_1d70
            (ptsToU64 (ab 0 + 0x1bc8#64) .full newHdrPtr ∗ ptsToU64 (ab 0 + 0x1bd0#64) .full 64#64 ∗ R)
            hmac_u hnew_u hP_1060 hP_1260 hP_1458 hP_1d70
            fun pa7 sa7 hpa7 hsa7 => ?_)
        have hpa7_le : pa4 - (reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys) ≤ pa7 := by
          rw [hhm_len] at hpa6; omega
        have hsa7_le : sa4 - (reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots) ≤ sa7 := by
          rw [hhm_len] at hsa6; omega
        have hr_1bc0_24 : (ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗
            ptsToU64 (ab 0 + 0x1bc8#64) .full newHdrPtr ∗
            ptsToU64 (ab 0 + 0x1bd0#64) .full 64#64) ⊢
            |==> ptsToUninit (ab 0 + 0x1bc0#64) 24 :=
          bupd_merge3 (bupd_intro _) (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
            (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
        refine Entails.trans (bupd_mono ?_) (Entails.trans (Entails.of_eq (bupd_trans _)) (hk pa7 sa7 hpa7_le hsa7_le))
        exact Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hr_1bc0_24 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-! ## 4. Complete `States::KeysUnsampled` Arm (`B7 -> B51`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
/-- Complete V5 VDec proof of the `States::KeysUnsampled` arm (`B7 -> B51`), parametric over `hk`. -/
theorem b7_arm_keysUnsampled_ok
    (dqTape dqC16 dqLog : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (letSeed : List.Vector (BitVec 8) 64 := ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩)
    (hletSeed : letSeed = ⟨(coinsDraw tape 64).1, coinsDraw_fst_length tape 64⟩ := by rfl)
    (hterm : Mlkem768FromSeedTerminates letSeed)
    (mac : List (BitVec 8)) (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (hmac : s.uc.auth.macHdr F s.uc.epoch (K.fromSeed letSeed).1.toList = .ok mac)
    (hmac_len : mac.length = 32)
    (henc : PolyEncoder.encodeBytes ((K.fromSeed letSeed).1.toList ++ mac) = .ok (.ok enc0))
    (hnc : PolyEncoder.nextChunk enc0 = .ok (enc1, chunk))
    (pa sa : Nat) (hpa : keysUnsampledArmPhys B ≤ pa) (hsa : keysUnsampledArmSlots B ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - keysUnsampledArmPhys B ≤ pa' → sa - keysUnsampledArmSlots B ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth,
                  ek := (K.fromSeed letSeed).2.1.toList, dk := (K.fromSeed letSeed).2.2.toList },
          sending_hdr := enc1 }
      (|==> (MsgSlotAt0c00 (ab 0) s.uc.epoch 1#64 { epoch := s.uc.epoch, payload := .hdr chunk } ∗
       OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord x27 none ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
       ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
       ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
       ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) ⊢
      spqrWPMl 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 3#64, .int .w64 1#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
     StatesOwn m.Block (ab 0 + 0x950#64) .full (.keysUnsampled s) ∗
     ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
     CoinsState pl dqTape nextPtr tape ∗
     ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) ⊢
    spqrWPMl 7, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1f20#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64)] := by
  let hdr := (K.fromSeed letSeed).1.toList
  let ek := (K.fromSeed letSeed).2.1.toList
  let dk := (K.fromSeed letSeed).2.2.toList
  have hhdr_len : hdr.length = 64 := (K.fromSeed letSeed).1.2
  have hek_len : ek.length = 1152 := (K.fromSeed letSeed).2.1.2
  have hdk_len : dk.length = 2400 := (K.fromSeed letSeed).2.2.2
  have hdk_eq : dk = (K.keyPair letSeed).toList := congrArg List.Vector.toList (MlKem.fromSeed_dk K letSeed)
  have h_950 : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
  have h_988 : ab 0 + 0x958#64 + 0x30#64 = ab 0 + 0x988#64 := by simp only [BitVec.add_assoc]; rfl
  rcases s with ⟨⟨epoch, auth⟩⟩
  change CryptoVerification.LibsignalSpqrV1.Authenticator at auth
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail864, ⌜(ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail864.length = 864⌝ ∗
      ptsToU64 (ab 0 + 0x950#64) .full 2#64 ∗
      (⌜(ab 0 + 0x950#64 + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
       AuthenticatorOwn m.Block (ab 0 + 0x950#64 + 8#64) .full auth ∗
       ptsToU64 (ab 0 + 0x950#64 + 8#64 + 0x30#64) .full epoch) ∗
      ptsTo (ab 0 + 0x950#64 + 0x40#64) .full tail864) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail864 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail864⟩ => ?_
  rw [h_950, h_988]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0 + 0x958#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
    AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full auth ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  sep_rw [authenticatorOwn_to_chunks m.Block (ab 0 + 0x958#64) auth]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ptr0 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap1 => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun ptr1 => ?_
  dsimp only [AuthHdrChunks]
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, ha0, ha1, ha2⟩ => ?_
  rw [show ab 0 + 0x958#64 + 16#64 = ab 0 + 0x968#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x958#64 + 32#64 = ab 0 + 0x978#64 by simp only [BitVec.add_assoc]; rfl]
  prog_alloca_split (ab 0 + 0xcf0#64) into
    [0xf0, 0x1f8, 8, 16, 0x68, 8, 16, 16, 16, 16, 0x150, 0x70, 2400, 32, 16, 16, 16, 8, 0x158, 16, 16, 16, 16, 0x150, 0x20]
  simp only [BitVec.add_assoc]
  rw [show (0xcf0#64 : BitVec 64) + 0xf0#64 = 0xde0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x2e8#64 = 0xfd8#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x2f0#64 = 0xfe0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x300#64 = 0xff0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x368#64 = 0x1058#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x370#64 = 0x1060#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x380#64 = 0x1070#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x390#64 = 0x1080#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x3a0#64 = 0x1090#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x3b0#64 = 0x10a0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x500#64 = 0x11f0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x570#64 = 0x1260#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xed0#64 = 0x1bc0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xef0#64 = 0x1be0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf00#64 = 0x1bf0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf10#64 = 0x1c00#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf20#64 = 0x1c10#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf28#64 = 0x1c18#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1080#64 = 0x1d70#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1090#64 = 0x1d80#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x10a0#64 = 0x1d90#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x10b0#64 = 0x1da0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x10c0#64 = 0x1db0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1210#64 = 0x1f00#64 from rfl]
  prog_steps 30
  have hz64 := z64_v4_join (ab 0 + 0x1d70#64)
  rw [show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x1d70#64 + 32#64 = ab 0 + 0x1d90#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x1d70#64 + 48#64 = ab 0 + 0x1da0#64 by simp only [BitVec.add_assoc]; rfl] at hz64
  sep_rw [hz64]
  apply call_gpr1 (xs := [ab 0 + 0x1d70#64, 64#64])
    (abi := coinsFillSpec pl dqTape (ab 0 + 0x1d70#64) nextPtr (List.replicate 64 0#8) tape)
  · dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, rfl, hab_off hab 0x1d70 64 (by decide)⟩
    sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]
    exact Or.inr ⟨dqTape, ab 0 + 0x1d70#64, nextPtr, List.replicate 64 0#8, tape, rfl⟩
  · rfl
  · intro _
    dsimp only [coinsFillSpec, regsOfGpr, listAt]
    have hseed_len : (coinsDraw tape 64).1.length = 64 := coinsDraw_fst_length tape 64
    have hsp := split_64_4x16 (ab 0 + 0x1d70#64) (coinsDraw tape 64).1 hseed_len (hab_off hab 0x1d70 64 (by decide))
    rw [show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1d70#64 + 32#64 = ab 0 + 0x1d90#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1d70#64 + 48#64 = ab 0 + 0x1da0#64 by simp only [BitVec.add_assoc]; rfl] at hsp
    sep_rw [hsp]
    have hs0 : ((coinsDraw tape 64).1.take 16).length = 16 := by simp [hseed_len]
    have hs1 : (((coinsDraw tape 64).1.drop 16).take 16).length = 16 := by simp [hseed_len]
    have hs2 : (((coinsDraw tape 64).1.drop 32).take 16).length = 16 := by simp [hseed_len]
    have hs3 : ((coinsDraw tape 64).1.drop 48).length = 16 := by simp [hseed_len]
    prog_steps 25
    rw [v4_w128_rt hs0, v4_w128_rt hs1, v4_w128_rt hs2, v4_w128_rt hs3]
    have hjn := join_64_4x16 (ab 0 + 0x1060#64) (coinsDraw tape 64).1 hseed_len (hab_off hab 0x1060 64 (by decide))
    rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1060#64 + 32#64 = ab 0 + 0x1080#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1060#64 + 48#64 = ab 0 + 0x1090#64 by simp only [BitVec.add_assoc]; rfl] at hjn
    sep_rw [hjn]
    sep_rw [show ptsTo (ab 0 + 0x1060#64) .full (coinsDraw tape 64).1 =
      ptsTo (ab 0 + 0x1060#64) .full letSeed.toList by rw [hletSeed]; rfl]
    apply call_sret (xs := [ab 0 + 0x1060#64]) (x8 := ab 0 + 0x1260#64)
      (abi := mlkemFromSeedCallSpec K (ab 0 + 0x1060#64) (ab 0 + 0x1260#64) .full letSeed B.mlkemFromSeedStack)
    · dsimp only [mlkemFromSeedCallSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨rfl, rfl, hterm, hab_off hab 0x1060 64 (by decide), hab_off hab 0x1260 2400 (by decide)⟩
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨rfl, ab 0 + 0x1060#64, ab 0 + 0x1260#64, .full, letSeed, rfl⟩
    · rfl
    · dsimp only [mlkemFromSeedCallSpec]
      prog_steps 10
      apply call_gpr1 (xs := [ab 0 + 0x1260#64]) (abi := mlkemPk1Spec)
      · dsimp only [mlkemPk1Spec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨rfl, rfl⟩
      · rfl
      · intro rpk1
        dsimp only [mlkemPk1Spec, regsOfGpr, listAt]
        refine pure_sepConj_elim_left fun hpk1 => ?_
        prog_steps 5
        apply call_void (xs := []) (abi := rustNoAllocShimSpec)
        · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
        · dsimp only [cliSpqrSendEnvCtx]; rfl
        · rfl
        · dsimp only [rustNoAllocShimSpec]
          refine elim_void_emp ?_
          prog_steps 10
          have hpa1_ok : mallocPhysCost 64 ≤ pa := by unfold keysUnsampledArmPhys at hpa; omega
          have hsa1_ok : mallocSlotsCost 64 ≤ sa := by unfold keysUnsampledArmSlots at hsa; omega
          apply call_gpr1 (xs := [64#64, 1#64])
            (abi := rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
          · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
            apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
            sep_frame; exact Entails.rfl
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa, sa, rfl⟩
          · rfl
          · intro hdrPtr
            dsimp only [rdlAllocSpec, regsOfGpr, listAt]
            refine elim_pure_left_assoc fun ⟨hhdr_nz, _, _, hhdr_bd⟩ => ?_
            rw [show (64#64 : BitVec 64).toNat = 64 from rfl] at hhdr_bd ⊢
            prog_steps 10
            rw [ite_eq_right (by intro h; simp [hhdr_nz] at h)]
            -- B8
            have hkp_sp := kp_split_parts K letSeed (ab 0 + 0x1260#64) (hab_off hab 0x1260 2400 (by decide))
            have hhdr_sp := split_64_4x16 (ab 0 + 0x1260#64 + 0x900#64) hdr hhdr_len (by have := hab.2; bv_omega)
            rw [hkp_sp]
            sep_rw [hhdr_sp]
            rw [show ab 0 + 0x1260#64 + 0x900#64 = ab 0 + 0x1b60#64 by simp only [BitVec.add_assoc]; rfl,
                show ab 0 + 0x1b60#64 + 16#64 = ab 0 + 0x1b70#64 by simp only [BitVec.add_assoc]; rfl,
                show ab 0 + 0x1b60#64 + 32#64 = ab 0 + 0x1b80#64 by simp only [BitVec.add_assoc]; rfl,
                show ab 0 + 0x1b60#64 + 48#64 = ab 0 + 0x1b90#64 by simp only [BitVec.add_assoc]; rfl]
            prog_alloca_split hdrPtr into [16, 16, 16, 16]
            rw [hpk1, show ab 0 + 0x1260#64 + 2304#64 = ab 0 + 0x1b60#64 by simp only [BitVec.add_assoc]; rfl]
            have hh0 : (hdr.take 16).length = 16 := by simp [hhdr_len]
            have hh1 : ((hdr.drop 16).take 16).length = 16 := by simp [hhdr_len]
            have hh2 : ((hdr.drop 32).take 16).length = 16 := by simp [hhdr_len]
            have hh3 : (hdr.drop 48).length = 16 := by simp [hhdr_len]
            prog_steps 30
            rw [v4_w128_rt hh0, v4_w128_rt hh1, v4_w128_rt hh2, v4_w128_rt hh3]
            sep_rw [join_64_4x16 hdrPtr hdr hhdr_len (by simpa using hhdr_bd)]
            have hhdr_jn := join_64_4x16 (ab 0 + 0x1b60#64) hdr hhdr_len (hab_off hab 0x1b60 64 (by decide))
            rw [show ab 0 + 0x1b60#64 + 16#64 = ab 0 + 0x1b70#64 by simp only [BitVec.add_assoc]; rfl,
                show ab 0 + 0x1b60#64 + 32#64 = ab 0 + 0x1b80#64 by simp only [BitVec.add_assoc]; rfl,
                show ab 0 + 0x1b60#64 + 48#64 = ab 0 + 0x1b90#64 by simp only [BitVec.add_assoc]; rfl] at hhdr_jn
            sep_rw [hhdr_jn]
            apply call_gpr1 (xs := [ab 0 + 0x1260#64]) (abi := mlkemPk2Spec)
            · dsimp only [mlkemPk2Spec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
            · dsimp only [cliSpqrSendEnvCtx]; exact ⟨rfl, rfl⟩
            · rfl
            · intro rpk2
              dsimp only [mlkemPk2Spec, regsOfGpr, listAt]
              refine pure_sepConj_elim_left fun hpk2 => ?_
              prog_steps 5
              apply call_void (xs := []) (abi := rustNoAllocShimSpec)
              · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
              · dsimp only [cliSpqrSendEnvCtx]; rfl
              · rfl
              · dsimp only [rustNoAllocShimSpec]
                refine elim_void_emp ?_
                prog_steps 10
                have hpa2_ok : mallocPhysCost 1152 ≤ pa - mallocPhysCost 64 := by unfold keysUnsampledArmPhys at hpa; omega
                have hsa2_ok : mallocSlotsCost 1152 ≤ sa - mallocSlotsCost 64 := by unfold keysUnsampledArmSlots at hsa; omega
                apply call_gpr1 (xs := [1152#64, 1#64])
                  (abi := rdlAllocSpec m.Heap m.Block (pa - mallocPhysCost 64) (sa - mallocSlotsCost 64) m.mallocStackNeed)
                · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                  apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
                  sep_frame; exact Entails.rfl
                · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa - mallocPhysCost 64, sa - mallocSlotsCost 64, rfl⟩
                · rfl
                · intro ekPtr
                  dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                  refine elim_pure_left_assoc fun ⟨hek_nz, _, _, hek_bd⟩ => ?_
                  rw [show (1152#64 : BitVec 64).toNat = 1152 from rfl] at hek_bd ⊢
                  prog_steps 10
                  rw [ite_eq_right (by intro h; simp [hek_nz] at h)]
                  -- B9
                  rw [hpk2, show ab 0 + 0x1260#64 + 1152#64 = ab 0 + 0x1260#64 + 0x480#64 from rfl]
                  prog_steps 10
                  apply call_gpr1 (xs := [ekPtr, ab 0 + 0x1260#64 + 0x480#64, 1152#64])
                    (abi := memcpyUninitSpec .full ek)
                  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    apply frame_pure_pre ⟨by rw [hek_len]; rfl, by simpa using hek_bd,
                      by have := hab.2; bv_omega⟩
                    sep_frame; exact Entails.rfl
                  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, ek, rfl⟩
                  · rfl
                  · intro _
                    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    refine elim_memcpy_post ?_
                    rw [show ab 0 + 0x1b60#64 = ab 0 + 0x1260#64 + 0x900#64 by simp only [BitVec.add_assoc]; rfl]
                    sep_rw [hkp_sp.symm]
                    apply call_void (xs := []) (abi := rustNoAllocShimSpec)
                    · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
                    · dsimp only [cliSpqrSendEnvCtx]; rfl
                    · rfl
                    · dsimp only [rustNoAllocShimSpec]
                      refine elim_void_emp ?_
                      prog_steps 10
                      have hpa3_ok : mallocPhysCost 2400 ≤ pa - mallocPhysCost 64 - mallocPhysCost 1152 := by
                        unfold keysUnsampledArmPhys at hpa; omega
                      have hsa3_ok : mallocSlotsCost 2400 ≤ sa - mallocSlotsCost 64 - mallocSlotsCost 1152 := by
                        unfold keysUnsampledArmSlots at hsa; omega
                      apply call_gpr1 (xs := [2400#64, 1#64])
                        (abi := rdlAllocSpec m.Heap m.Block
                          (pa - mallocPhysCost 64 - mallocPhysCost 1152)
                          (sa - mallocSlotsCost 64 - mallocSlotsCost 1152) m.mallocStackNeed)
                      · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                        apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                        sep_frame; exact Entails.rfl
                      · dsimp only [cliSpqrSendEnvCtx]
                        exact ⟨pa - mallocPhysCost 64 - mallocPhysCost 1152,
                               sa - mallocSlotsCost 64 - mallocSlotsCost 1152, rfl⟩
                      · rfl
                      · intro dkPtr
                        dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                        refine elim_pure_left_assoc fun ⟨hdk_nz, _, _, hdk_bd⟩ => ?_
                        rw [show (2400#64 : BitVec 64).toNat = 2400 from rfl] at hdk_bd ⊢
                        prog_steps 10
                        rw [ite_eq_right (by intro h; simp [hdk_nz] at h)]
                        -- B10
                        prog_steps 15
                        apply call_gpr1 (xs := [dkPtr, ab 0 + 0x1260#64, 2400#64])
                          (abi := memcpyUninitSpec .full (K.keyPair letSeed).toList)
                        · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                          apply frame_pure_pre ⟨by rw [← hdk_eq, hdk_len]; rfl,
                            by simpa using hdk_bd, hab_off hab 0x1260 2400 (by decide)⟩
                          sep_frame; exact Entails.rfl
                        · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, (K.keyPair letSeed).toList, rfl⟩
                        · rfl
                        · intro _
                          dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                          refine elim_memcpy_post ?_
                          have hkp_len : (K.keyPair letSeed).toList.length = 2400 := by rw [← hdk_eq, hdk_len]
                          have hkp1 := ptsTo_split2 (ab 0 + 0x1260#64) (K.keyPair letSeed).toList 128 2272
                            (by omega) (hab_off hab 0x1260 2400 (by decide))
                          have hkp2 := ptsTo_split2 (ab 0 + 0x12e0#64) ((K.keyPair letSeed).toList.drop 128) 24 2248
                            (by simp [hkp_len]) (hab_off hab 0x12e0 2272 (by decide))
                          rw [show ab 0 + 0x1260#64 + 128#64 = ab 0 + 0x12e0#64 by simp only [BitVec.add_assoc]; rfl] at hkp1
                          rw [show ab 0 + 0x12e0#64 + 24#64 = ab 0 + 0x12f8#64 by simp only [BitVec.add_assoc]; rfl] at hkp2
                          sep_rw [hkp1]; sep_rw [hkp2]
                          rw [v4_w128_rt ha0, v4_w128_rt ha1, v4_w128_rt ha2]
                          have hauth_1be0 := authenticatorOwn_half_split m.Block (ab 0 + 0x1be0#64) auth cap0 ptr0 cap1 ptr1
                            (hab_off hab 0x1be0 48 (by decide))
                          dsimp only [AuthHdrChunks] at hauth_1be0
                          rw [show ab 0 + 0x1be0#64 + 16#64 = ab 0 + 0x1bf0#64 by simp only [BitVec.add_assoc]; rfl,
                              show ab 0 + 0x1be0#64 + 32#64 = ab 0 + 0x1c00#64 by simp only [BitVec.add_assoc]; rfl] at hauth_1be0
                          sep_rw [hauth_1be0]
                          prog_steps 15
                          let pa3 := pa - mallocPhysCost 64 - mallocPhysCost 1152 - mallocPhysCost 2400
                          let sa3 := sa - mallocSlotsCost 64 - mallocSlotsCost 1152 - mallocSlotsCost 2400
                          have hpa_mac : B.authMacHdrPhys ≤ pa3 := by unfold keysUnsampledArmPhys at hpa; dsimp [pa3]; omega
                          have hsa_mac : B.authMacHdrSlots ≤ sa3 := by unfold keysUnsampledArmSlots at hsa; dsimp [sa3]; omega
                          apply call_sret_bupd (xs := [ab 0 + 0x1be0#64, epoch, hdrPtr, 64#64]) (x8 := ab 0 + 0x12e0#64)
                            (Pre1 := AuthenticatorOwn m.Block (ab 0 + 0x1be0#64) (.own AtomSep.Qp.full.div2) auth ∗
                              ptsTo hdrPtr .full hdr ∗
                              ptsTo (ab 0 + 0x12e0#64) .full (((K.keyPair letSeed).toList.drop 128).take 24) ∗
                              m.Heap pa3 sa3)
                            (abi := authMacHdrCallSpec F m.Heap m.Block
                              (ab 0 + 0x1be0#64) hdrPtr (ab 0 + 0x12e0#64) (.own AtomSep.Qp.full.div2) .full
                              auth epoch hdr mac pa3 sa3 B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack)
                          · sep_frame; exact Entails.rfl
                          · dsimp only [authMacHdrCallSpec, regsOfGpr, listAt]
                            have h24 : ptsTo (ab 0 + 0x12e0#64) .full (((K.keyPair letSeed).toList.drop 128).take 24) ⊢
                                |==> ptsToUninit (ab 0 + 0x12e0#64) 24 :=
                              ptsTo_full_to_uninit_len _ _ 24 (by simp [hkp_len])
                            refine Entails.trans (by sep_perm)
                              (Entails.trans (sepConj_mono h24 Entails.rfl)
                                (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                            exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, by rw [hhdr_len], rfl, hmac,
                              hab_al8 hab 0x1be0 (by decide) (by decide), hab_off hab 0x1be0 48 (by decide),
                              by rw [hhdr_len]; exact hhdr_bd,
                              hab_al8 hab 0x12e0 (by decide) (by decide), hab_off hab 0x12e0 24 (by decide),
                              by rw [hhdr_len]; unfold MAX_MALLOC_REQ; decide, hpa_mac, hsa_mac⟩
                              (by sep_perm)
                          · dsimp only [cliSpqrSendEnvCtx]
                            exact ⟨ab 0 + 0x1be0#64, hdrPtr, ab 0 + 0x12e0#64, .own AtomSep.Qp.full.div2, .full,
                              auth, epoch, hdr, mac, pa3, sa3, hhdr_len, rfl⟩
                          · rfl
                          · dsimp only [authMacHdrCallSpec]
                            rw [sepExists_sepConj_left]; refine sepExists_elim fun pa4 => ?_
                            rw [sepExists_sepConj_left]; refine sepExists_elim fun sa4 => ?_
                            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa4, hsa4⟩ => ?_
                            have hrejoin := authenticatorOwn_half_rejoin m.Block (ab 0 + 0x1be0#64) auth cap0 ptr0 cap1 ptr1
                            dsimp only [AuthHdrChunks] at hrejoin
                            rw [show ab 0 + 0x1be0#64 + 16#64 = ab 0 + 0x1bf0#64 by simp only [BitVec.add_assoc]; rfl,
                                show ab 0 + 0x1be0#64 + 32#64 = ab 0 + 0x1c00#64 by simp only [BitVec.add_assoc]; rfl] at hrejoin
                            sep_rw [hrejoin]
                            refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0x12e0#64) .full mac ∗ _) ?_
                            dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                            rw [sepExists_sepConj_left]; refine sepExists_elim fun macCap => ?_
                            rw [sepExists_sepConj_left]; refine sepExists_elim fun macPtr => ?_
                            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hmacVec => ?_
                            have hmac_nz : macCap ≠ 0 := by intro h; have := hmacVec.2.1; rw [hmac_len, h] at this; omega
                            rw [ite_eq_right (by intro h; exact hmac_nz h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                            rw [show ab 0 + 0x12e0#64 + 8#64 = ab 0 + 0x12e8#64 by simp only [BitVec.add_assoc]; rfl,
                                show ab 0 + 0x12e0#64 + 16#64 = ab 0 + 0x12f0#64 by simp only [BitVec.add_assoc]; rfl,
                                hmac_len]
                            prog_alloca_split (ab 0 + 0xff0#64) into [16, 16, 16, 16, 16, 16, 8]
                            prog_alloca_split (ab 0 + 0x1bc0#64) into [16, 8, 8]
                            simp only [BitVec.add_assoc]
                            rw [show (0xff0#64 : BitVec 64) + 16#64 = 0x1000#64 from rfl,
                                show (0xff0#64 : BitVec 64) + 32#64 = 0x1010#64 from rfl,
                                show (0xff0#64 : BitVec 64) + 48#64 = 0x1020#64 from rfl,
                                show (0xff0#64 : BitVec 64) + 64#64 = 0x1030#64 from rfl,
                                show (0xff0#64 : BitVec 64) + 80#64 = 0x1040#64 from rfl,
                                show (0xff0#64 : BitVec 64) + 96#64 = 0x1050#64 from rfl,
                                show (0x1bc0#64 : BitVec 64) + 16#64 = 0x1bd0#64 from rfl,
                                show (0x1bc0#64 : BitVec 64) + 24#64 = 0x1bd8#64 from rfl]
                            have hc16_bytes : libsignal_cli_ratchet_cst16_off20Atom.bytes =
                                leBytes64 0x480#64 ++ leBytes64 0x960#64 := by decide
                            have hc16_len : (leBytes64 0x480#64 ++ leBytes64 0x960#64).length = 16 := by decide
                            sep_rw [show ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes =
                              ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 (leBytes64 0x480#64 ++ leBytes64 0x960#64) by rw [hc16_bytes]]
                            -- Split kp0 (128B @0x1260) into [16, 16, 16, 8, 8, 16, 8, 8, 8, 8, 8, 8] for in-place stores
                            have hkp0_len : ((K.keyPair letSeed).toList.take 128).length = 128 := by simp [hkp_len]
                            have hsplit_kp0 : ptsTo (ab 0 + 0x1260#64) .full ((K.keyPair letSeed).toList.take 128) ⊢
                                ∃ₛ (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : List (BitVec 8)),
                                  ⌜w0.length = 16 ∧ w1.length = 16 ∧ w2.length = 16 ∧ w3.length = 8 ∧
                                   w4.length = 8 ∧ w5.length = 16 ∧ w6.length = 8 ∧ w7.length = 8 ∧
                                   w8.length = 8 ∧ w9.length = 8 ∧ w10.length = 8 ∧ w11.length = 8⌝ ∗
                                  ptsTo (ab 0 + 0x1260#64) .full w0 ∗
                                  ptsTo (ab 0 + 0x1270#64) .full w1 ∗
                                  ptsTo (ab 0 + 0x1280#64) .full w2 ∗
                                  ptsTo (ab 0 + 0x1290#64) .full w3 ∗
                                  ptsTo (ab 0 + 0x1298#64) .full w4 ∗
                                  ptsTo (ab 0 + 0x12a0#64) .full w5 ∗
                                  ptsTo (ab 0 + 0x12b0#64) .full w6 ∗
                                  ptsTo (ab 0 + 0x12b8#64) .full w7 ∗
                                  ptsTo (ab 0 + 0x12c0#64) .full w8 ∗
                                  ptsTo (ab 0 + 0x12c8#64) .full w9 ∗
                                  ptsTo (ab 0 + 0x12d0#64) .full w10 ∗
                                  ptsTo (ab 0 + 0x12d8#64) .full w11 := by
                              let bs := (K.keyPair letSeed).toList.take 128
                              have h0 := ptsTo_split2 (ab 0 + 0x1260#64) bs 16 112 hkp0_len (hab_off hab 0x1260 128 (by decide))
                              have h1 := ptsTo_split2 (ab 0 + 0x1270#64) (bs.drop 16) 16 96 (by simp [bs, hkp0_len]) (hab_off hab 0x1270 112 (by decide))
                              have h2 := ptsTo_split2 (ab 0 + 0x1280#64) (bs.drop 32) 16 80 (by simp [bs, hkp0_len]) (hab_off hab 0x1280 96 (by decide))
                              have h3 := ptsTo_split2 (ab 0 + 0x1290#64) (bs.drop 48) 8 72 (by simp [bs, hkp0_len]) (hab_off hab 0x1290 80 (by decide))
                              have h4 := ptsTo_split2 (ab 0 + 0x1298#64) (bs.drop 56) 8 64 (by simp [bs, hkp0_len]) (hab_off hab 0x1298 72 (by decide))
                              have h5 := ptsTo_split2 (ab 0 + 0x12a0#64) (bs.drop 64) 16 48 (by simp [bs, hkp0_len]) (hab_off hab 0x12a0 64 (by decide))
                              have h6 := ptsTo_split2 (ab 0 + 0x12b0#64) (bs.drop 80) 8 40 (by simp [bs, hkp0_len]) (hab_off hab 0x12b0 48 (by decide))
                              have h7 := ptsTo_split2 (ab 0 + 0x12b8#64) (bs.drop 88) 8 32 (by simp [bs, hkp0_len]) (hab_off hab 0x12b8 40 (by decide))
                              have h8 := ptsTo_split2 (ab 0 + 0x12c0#64) (bs.drop 96) 8 24 (by simp [bs, hkp0_len]) (hab_off hab 0x12c0 32 (by decide))
                              have h9 := ptsTo_split2 (ab 0 + 0x12c8#64) (bs.drop 104) 8 16 (by simp [bs, hkp0_len]) (hab_off hab 0x12c8 24 (by decide))
                              have h10 := ptsTo_split2 (ab 0 + 0x12d0#64) (bs.drop 112) 8 8 (by simp [bs, hkp0_len]) (hab_off hab 0x12d0 16 (by decide))
                              change ptsTo (ab 0 + 0x1260#64) .full bs ⊢ _
                              rw [h0, show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by simp only [BitVec.add_assoc]; rfl,
                                  h1, List.drop_drop, show ab 0 + 0x1270#64 + 16#64 = ab 0 + 0x1280#64 by simp only [BitVec.add_assoc]; rfl,
                                  h2, List.drop_drop, show ab 0 + 0x1280#64 + 16#64 = ab 0 + 0x1290#64 by simp only [BitVec.add_assoc]; rfl,
                                  h3, List.drop_drop, show ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 by simp only [BitVec.add_assoc]; rfl,
                                  h4, List.drop_drop, show ab 0 + 0x1298#64 + 8#64 = ab 0 + 0x12a0#64 by simp only [BitVec.add_assoc]; rfl,
                                  h5, List.drop_drop, show ab 0 + 0x12a0#64 + 16#64 = ab 0 + 0x12b0#64 by simp only [BitVec.add_assoc]; rfl,
                                  h6, List.drop_drop, show ab 0 + 0x12b0#64 + 8#64 = ab 0 + 0x12b8#64 by simp only [BitVec.add_assoc]; rfl,
                                  h7, List.drop_drop, show ab 0 + 0x12b8#64 + 8#64 = ab 0 + 0x12c0#64 by simp only [BitVec.add_assoc]; rfl,
                                  h8, List.drop_drop, show ab 0 + 0x12c0#64 + 8#64 = ab 0 + 0x12c8#64 by simp only [BitVec.add_assoc]; rfl,
                                  h9, List.drop_drop, show ab 0 + 0x12c8#64 + 8#64 = ab 0 + 0x12d0#64 by simp only [BitVec.add_assoc]; rfl,
                                  h10, List.drop_drop, show ab 0 + 0x12d0#64 + 8#64 = ab 0 + 0x12d8#64 by simp only [BitVec.add_assoc]; rfl]
                              refine Entails.trans ?_ (sepExists_intro _ (bs.take 16))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 16).take 16))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 32).take 16))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 48).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 56).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 64).take 16))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 80).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 88).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 96).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 104).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ ((bs.drop 112).take 8))
                              refine Entails.trans ?_ (sepExists_intro _ (bs.drop 120))
                              exact pure_sepConj_intro_left ⟨by simp [bs, hkp0_len], by simp [bs, hkp0_len],
                                by simp [bs, hkp0_len], by simp [bs, hkp0_len], by simp [bs, hkp0_len],
                                by simp [bs, hkp0_len], by simp [bs, hkp0_len], by simp [bs, hkp0_len],
                                by simp [bs, hkp0_len], by simp [bs, hkp0_len], by simp [bs, hkp0_len],
                                by simp [bs, hkp0_len]⟩ Entails.rfl
                            sep_rw [hsplit_kp0]
                            iterate 12 (rw [sepExists_sepConj_left]; refine sepExists_elim fun _ => ?_)
                            rw [sepConj_assoc]
                            refine pure_sepConj_elim_left fun ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8, hw9, hw10, hw11⟩ => ?_
                            prog_steps 20
                            have hsym13 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) 13 =
                                pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id := cliSpqrSendSymAddr_13 pl
                            rw [hsym13]
                            prog_steps 12
                            have hj4752 := join_w64_pair (ab 0 + 0x1290#64) 1152#64 ekPtr (hab_off hab 0x1290 16 (by decide))
                            rw [show ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 by simp only [BitVec.add_assoc]; rfl] at hj4752
                            sep_rw [hj4752]
                            have h4752_len : (leBytes64 1152#64 ++ leBytes64 ekPtr).length = 16 := by simp [leBytes64]
                            prog_steps 11
                            have hj4784 := join_w64_pair (ab 0 + 0x12b0#64) dkPtr 2400#64 (hab_off hab 0x12b0 16 (by decide))
                            rw [show ab 0 + 0x12b0#64 + 8#64 = ab 0 + 0x12b8#64 by simp only [BitVec.add_assoc]; rfl] at hj4784
                            sep_rw [hj4784]
                            have h4784_len : (leBytes64 dkPtr ++ leBytes64 2400#64).length = 16 := by simp [leBytes64]
                            prog_steps 12
                            have hj4808 := join_w64_pair (ab 0 + 0x12c8#64) 64#64 hdrPtr (hab_off hab 0x12c8 16 (by decide))
                            rw [show ab 0 + 0x12c8#64 + 8#64 = ab 0 + 0x12d0#64 by simp only [BitVec.add_assoc]; rfl] at hj4808
                            sep_rw [hj4808]
                            have h4808_len : (leBytes64 64#64 ++ leBytes64 hdrPtr).length = 16 := by simp [leBytes64]
                            prog_steps 8
                            rw [v4_w128_rt h4808_len]
                            have hsp7104 := ptsTo_split2 (ab 0 + 0x1bc0#64) (leBytes64 64#64 ++ leBytes64 hdrPtr) 8 8
                              h4808_len (hab_off hab 0x1bc0 16 (by decide))
                            rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64]),
                                show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by simp only [BitVec.add_assoc]; rfl] at hsp7104
                            sep_rw [hsp7104]
                            have h64_len : (leBytes64 64#64).length = 8 := by simp [leBytes64]
                            prog_steps 30
                            rw [ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]
                            -- Clean up Val.encodeLE/decodeLE roundtrips at 0xff0..0x1050 and 0x1260..0x12e0
                            rw [v4_w128_rt ha0, v4_w128_rt ha1, v4_w128_rt ha2,
                                v4_w128_rt h4752_len, v4_w128_rt hc16_len, v4_w128_rt h4784_len]
                            sep_rw [show ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 (leBytes64 0x480#64 ++ leBytes64 0x960#64) =
                              ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes by rw [hc16_bytes]]
                            -- Pack RustVecU8CapOwn at 0x1bc0
                            have hhdr_vec : (ptsTo (ab 0 + 0x1bc0#64) .full (leBytes64 64#64) ∗
                                ptsTo (ab 0 + 0x1bc8#64) .full (leBytes64 hdrPtr) ∗
                                ptsTo (ab 0 + 0x1bd0#64) .full (leBytes64 64#64) ∗
                                ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr 64) ⊢
                                RustVecU8CapOwn m.Block (ab 0 + 0x1bc0#64) .full 64 hdr := by
                              unfold RustVecU8CapOwn
                              refine Entails.trans ?_ (sepExists_intro _ hdrPtr)
                              refine pure_sepConj_intro_left ⟨hab_off hab 0x1bc0 24 (by decide), by omega, by decide, hhdr_nz, by bv_omega⟩ ?_
                              simp only [show (64 : Nat) ≠ 0 by decide, ite_false, ite_true, hhdr_len, Nat.sub_self,
                                AtomSep.ptsToUninit_zero,
                                show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by simp only [BitVec.add_assoc]; rfl,
                                show ab 0 + 0x1bc0#64 + 16#64 = ab 0 + 0x1bd0#64 by simp only [BitVec.add_assoc]; rfl]
                              change _ ⊢ ptsTo (ab 0 + 0x1bc0#64) .full (leBytes64 64#64) ∗
                                ptsTo (ab 0 + 0x1bc8#64) .full (leBytes64 hdrPtr) ∗
                                ptsTo (ab 0 + 0x1bd0#64) .full (leBytes64 64#64) ∗
                                ptsTo hdrPtr .full hdr ∗ emp ∗ m.Block hdrPtr 64
                              sep_perm
                            sep_rw [hhdr_vec]
                            -- Pack UnchunkedHeaderSentOwn at 0xff0
                            have huc_0ff0 := pack_uc_headerSent_0ff0 (F := F) m.Block (ab 0) hab.2
                              auth cap0 ptr0 cap1 ptr1 ek dk ekPtr dkPtr epoch
                              hek_len hdk_len hek_nz hek_bd hdk_nz hdk_bd
                            rw [hdk_eq] at huc_0ff0; dsimp only at huc_0ff0
                            sep_rw [huc_0ff0]
                            -- Split kp2 (2248B @0x12f8) into [0x160 (352B @0x12f8..0x1458), 0x22 (34B @0x1458..0x147a), 0x746 (1862B @0x147a..0x1bc0)]
                            have hkp2_len : ((K.keyPair letSeed).toList.drop 128 |>.drop 24).length = 2248 := by simp [hkp_len]
                            have hkp2_a := ptsTo_split2 (ab 0 + 0x12f8#64) (((K.keyPair letSeed).toList.drop 128).drop 24)
                              352 1896 hkp2_len (hab_off hab 0x12f8 2248 (by decide))
                            have hkp2_b := ptsTo_split2 (ab 0 + 0x1458#64) ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 352)
                              34 1862 (by simp [hkp_len]) (hab_off hab 0x1458 1896 (by decide))
                            rw [show ab 0 + 0x12f8#64 + 352#64 = ab 0 + 0x1458#64 by simp only [BitVec.add_assoc]; rfl] at hkp2_a
                            have hdrop386 : ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 352).drop 34 =
                                (((K.keyPair letSeed).toList.drop 128).drop 24).drop 386 := by
                              rw [List.drop_drop]
                            rw [show ab 0 + 0x1458#64 + 34#64 = ab 0 + 0x147a#64 by simp only [BitVec.add_assoc]; rfl,
                                hdrop386] at hkp2_b
                            sep_rw [hkp2_a]; sep_rw [hkp2_b]
                            -- Build reclamation helpers for B508 -> B42
                            have hP_1060 : (ptsTo (ab 0 + 0x1060#64) .full letSeed.toList ∗
                                ptsToUninit (ab 0 + 0x10a0#64) 0x150) ⊢
                                |==> ptsToUninit (ab 0 + 0x1060#64) 0x190 :=
                              bupd_merge2 (ptsTo_full_to_uninit_len _ _ 64 letSeed.2) (bupd_intro _)
                                (by simp only [BitVec.add_assoc]; rfl) (by decide)
                            have hP_1458 : ptsTo (ab 0 + 0x1458#64) .full
                                (((((K.keyPair letSeed).toList.drop 128).drop 24).drop 352).take 34) ⊢
                                |==> ptsToUninit (ab 0 + 0x1458#64) 0x22 :=
                              ptsTo_full_to_uninit_len _ _ 34 (by simp [hkp_len])
                            have hP_1be0 : (ptsTo (ab 0 + 0x1be0#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                ptsTo (ab 0 + 0x1bf0#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                ptsTo (ab 0 + 0x1c00#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                ptsTo (ab 0 + 0x1c10#64) .full (leBytes64 epoch) ∗
                                ptsToUninit (ab 0 + 0x1c18#64) 0x158) ⊢
                                |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190 :=
                              bupd_merge5 (ptsTo_full_to_uninit_len _ _ 16 ha0) (ptsTo_full_to_uninit_len _ _ 16 ha1)
                                (ptsTo_full_to_uninit_len _ _ 16 ha2)
                                (ptsTo_full_to_uninit_len _ _ 8 (by simp [leBytes64]))
                                (bupd_intro _)
                                (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by decide)
                            have hP_1d70 : (ptsTo (ab 0 + 0x1d70#64) .full ((coinsDraw tape 64).1.take 16) ∗
                                ptsTo (ab 0 + 0x1d80#64) .full (((coinsDraw tape 64).1.drop 16).take 16) ∗
                                ptsTo (ab 0 + 0x1d90#64) .full (((coinsDraw tape 64).1.drop 32).take 16) ∗
                                ptsTo (ab 0 + 0x1da0#64) .full ((coinsDraw tape 64).1.drop 48) ∗
                                ptsToUninit (ab 0 + 0x1db0#64) 0x150) ⊢
                                |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190 :=
                              bupd_merge5 (ptsTo_full_to_uninit_len _ _ 16 hs0) (ptsTo_full_to_uninit_len _ _ 16 hs1)
                                (ptsTo_full_to_uninit_len _ _ 16 hs2) (ptsTo_full_to_uninit_len _ _ 16 hs3)
                                (bupd_intro _)
                                (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by decide)
                            have hP_1260 :
                                (ptsTo (ab 0 + 0x1260#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                 ptsTo (ab 0 + 0x1270#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                 ptsTo (ab 0 + 0x1280#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                 ptsTo (ab 0 + 0x1290#64) .full (leBytes64 1152#64 ++ leBytes64 ekPtr) ∗
                                 ptsTo (ab 0 + 0x12a0#64) .full (leBytes64 1152#64 ++ leBytes64 2400#64) ∗
                                 ptsTo (ab 0 + 0x12b0#64) .full (leBytes64 dkPtr ++ leBytes64 2400#64) ∗
                                 ptsTo (ab 0 + 0x12c0#64) .full (leBytes64 epoch) ∗
                                 ptsTo (ab 0 + 0x12c8#64) .full (leBytes64 64#64 ++ leBytes64 hdrPtr) ∗
                                 ptsTo (ab 0 + 0x12d8#64) .full (leBytes64 64#64) ∗
                                 ptsToU64 (ab 0 + 0x12e0#64) .full (BitVec.ofNat 64 macCap) ∗
                                 ptsToU64 (ab 0 + 0x12e8#64) .full macPtr ∗
                                 ptsToU64 (ab 0 + 0x12f0#64) .full 32#64 ∗
                                 ptsTo (ab 0 + 0x12f8#64) .full ((((K.keyPair letSeed).toList.drop 128).drop 24).take 352)) ⊢
                                |==> ptsToUninit (ab 0 + 0x1260#64) 0x1f8 := by
                              have ha := bupd_merge5
                                (ptsTo_full_to_uninit_len (ab 0 + 0x1260#64) _ 16 ha0)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x1270#64) _ 16 ha1)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x1280#64) _ 16 ha2)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x1290#64) _ 16 h4752_len)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12a0#64) _ 16 hc16_len)
                                (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 16 + 16 + 16 + 16 + 16 = 80)
                              have hb := bupd_merge5
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12b0#64) _ 16 h4784_len)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12c0#64) (leBytes64 epoch) 8 (by simp [leBytes64]))
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12c8#64) _ 16 h4808_len)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12d8#64) _ 8 h64_len)
                                (ptsToU64_to_uninit (ab 0 + 0x12e0#64) (BitVec.ofNat 64 macCap))
                                (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 16 + 8 + 16 + 8 + 8 = 56)
                              have hc := bupd_merge3
                                (ptsToU64_to_uninit (ab 0 + 0x12e8#64) macPtr)
                                (ptsToU64_to_uninit (ab 0 + 0x12f0#64) 32#64)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x12f8#64) ((((K.keyPair letSeed).toList.drop 128).drop 24).take 352) 352 (by simp [hkp_len]))
                                (by bv_omega) (by bv_omega)
                                (rfl : 8 + 8 + 352 = 368)
                              exact Entails.trans (by sep_perm)
                                (bupd_merge3 ha hb hc (by bv_omega) (by bv_omega) (by decide))
                            have hpa4_b508 : reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys ≤ pa4 := by
                              unfold keysUnsampledArmPhys at hpa; dsimp [pa3] at hpa4; omega
                            have hsa4_b508 : reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots ≤ sa4 := by
                              unfold keysUnsampledArmSlots at hsa; dsimp [sa3] at hsa4; omega
                            refine Entails.trans (by rw [← hdk_eq]; sep_perm)
                              (b508_to_b51 pl m F K B abortPre callocStack cfg ab retQ tailQ dqLog
                                { epoch := epoch, auth := auth, ek := ek, dk := dk }
                                hdr mac hhdr_len hmac_len enc0 enc1 chunk henc hnc
                                macCap macPtr sretPtr hmacVec.2 pa4 sa4 hpa4_b508 hsa4_b508 hab
                                _ _ _ _ _
                                (ptsToU64 (ab 0 + 0x950#64) .full 2#64 ∗
                                 ptsTo (ab 0 + 0x958#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                 ptsTo (ab 0 + 0x968#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                 ptsTo (ab 0 + 0x978#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                 ptsToU64 (ab 0 + 0x988#64) .full epoch ∗
                                 ptsTo (ab 0 + 0x950#64 + 0x40#64) .full tail864 ∗
                                 ptsToUninit (ab 0 + 0xcf0#64) 0xf0 ∗
                                 ptsTo (ab 0 + 0xfd8#64) .full (leBytes64 epoch) ∗
                                 ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                 ptsToUninit (ab 0 + 0x1058#64) 8 ∗
                                 ptsTo (ab 0 + 0x147a#64) .full ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 386) ∗
                                 ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
                                 ptsToUninit (ab 0 + 0x1f00#64) 0x20 ∗
                                 ptsTo nextPtr dqTape (tape.take (min tape.length (List.replicate 64 0#8).length)) ∗
                                 CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length (List.replicate 64 0#8).length))
                                   (tape.drop (min tape.length (List.replicate 64 0#8).length)) ∗
                                 ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
                                 R)
                                hP_1060 hP_1260 hP_1458 hP_1be0 hP_1d70
                                fun pa7 sa7 hpa7 hsa7 => ?_)
                            have hpa7_le : pa - keysUnsampledArmPhys B ≤ pa7 := by
                              unfold keysUnsampledArmPhys; dsimp [pa3] at hpa4; omega
                            have hsa7_le : sa - keysUnsampledArmSlots B ≤ sa7 := by
                              unfold keysUnsampledArmSlots; dsimp [sa3] at hsa4; omega
                            -- Reclaim all remaining stack buffers in [0x950..0x1f20) into one contiguous ptsToUninit
                            have hr_950_cf0 :
                                (ptsToU64 (ab 0 + 0x950#64) .full 2#64 ∗
                                 ptsTo (ab 0 + 0x958#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                 ptsTo (ab 0 + 0x968#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                 ptsTo (ab 0 + 0x978#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                 ptsToU64 (ab 0 + 0x988#64) .full epoch ∗
                                 ptsTo (ab 0 + 0x950#64 + 0x40#64) .full tail864) ⊢
                                |==> ptsToUninit (ab 0 + 0x950#64) 0x3a0 := by
                              have h5 := bupd_merge5
                                (ptsToU64_to_uninit (ab 0 + 0x950#64) 2#64)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x958#64) _ 16 ha0)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x968#64) _ 16 ha1)
                                (ptsTo_full_to_uninit_len (ab 0 + 0x978#64) _ 16 ha2)
                                (ptsToU64_to_uninit (ab 0 + 0x988#64) epoch)
                                (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 8 + 16 + 16 + 16 + 8 = 64)
                              exact Entails.trans (by sep_perm)
                                (bupd_merge2 h5 (ptsTo_full_to_uninit_len (ab 0 + 0x950#64 + 0x40#64) _ 864 htail864)
                                  (by bv_omega) (by decide))
                            have hr_950_1060 :
                                (ptsToU64 (ab 0 + 0x950#64) .full 2#64 ∗
                                 ptsTo (ab 0 + 0x958#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                 ptsTo (ab 0 + 0x968#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                 ptsTo (ab 0 + 0x978#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                 ptsToU64 (ab 0 + 0x988#64) .full epoch ∗
                                 ptsTo (ab 0 + 0x950#64 + 0x40#64) .full tail864 ∗
                                 ptsToUninit (ab 0 + 0xcf0#64) 0xf0 ∗
                                 ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
                                 ptsTo (ab 0 + 0xfd8#64) .full (leBytes64 epoch) ∗
                                 ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                 ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
                                 ptsToUninit (ab 0 + 0x1058#64) 8) ⊢
                                |==> ptsToUninit (ab 0 + 0x950#64) 0x710 := by
                              have ha := bupd_merge4 hr_950_cf0
                                (bupd_intro (ptsToUninit (ab 0 + 0xcf0#64) 0xf0))
                                (bupd_intro (ptsToUninit (ab 0 + 0xde0#64) 0x1f8))
                                (ptsTo_full_to_uninit_len (ab 0 + 0xfd8#64) (leBytes64 epoch) 8 (by simp [leBytes64]))
                                (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 0x3a0 + 0xf0 + 0x1f8 + 8 = 0x690)
                              have hb := bupd_merge3
                                (bupd_intro (ptsToUninit (ab 0 + 0xfe0#64) 16))
                                (bupd_intro (ptsToUninit (ab 0 + 0xff0#64) 0x68))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1058#64) 8))
                                (by bv_omega) (by bv_omega)
                                (rfl : 16 + 0x68 + 8 = 0x80)
                              exact Entails.trans (by sep_perm)
                                (bupd_merge2 ha hb (by bv_omega) (by decide))
                            have hr_1060_1f20 :
                                (ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                 ptsToUninit (ab 0 + 0x1260#64) 0x21a ∗
                                 ptsTo (ab 0 + 0x147a#64) .full ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 386) ∗
                                 ptsToUninit (ab 0 + 0x1bc0#64) 24 ∗
                                 ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
                                 ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                 ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
                                 ptsToUninit (ab 0 + 0x1f00#64) 0x20) ⊢
                                |==> ptsToUninit (ab 0 + 0x1060#64) 0xec0 := by
                              have ha := bupd_merge4
                                (bupd_intro (ptsToUninit (ab 0 + 0x1060#64) 0x200))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1260#64) 0x21a))
                                (ptsTo_full_to_uninit_len (ab 0 + 0x147a#64) ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 386) 1862 (by simp [hkp_len]))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1bc0#64) 24))
                                (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 0x200 + 0x21a + 1862 + 24 = 0xb78)
                              have hb := bupd_merge4
                                (bupd_intro (ptsToUninit (ab 0 + 0x1bd8#64) 8))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1be0#64) 0x190))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1d70#64) 0x190))
                                (bupd_intro (ptsToUninit (ab 0 + 0x1f00#64) 0x20))
                                (by bv_omega) (by bv_omega) (by bv_omega)
                                (rfl : 8 + 0x190 + 0x190 + 0x20 = 0x348)
                              exact Entails.trans (by sep_perm)
                                (bupd_merge2 ha hb (by bv_omega) (by decide))
                            have hr_full :
                                ((ptsToU64 (ab 0 + 0x950#64) .full 2#64 ∗
                                  ptsTo (ab 0 + 0x958#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0) ∗
                                  ptsTo (ab 0 + 0x968#64) .full (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)) ∗
                                  ptsTo (ab 0 + 0x978#64) .full (leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)) ∗
                                  ptsToU64 (ab 0 + 0x988#64) .full epoch ∗
                                  ptsTo (ab 0 + 0x950#64 + 0x40#64) .full tail864 ∗
                                  ptsToUninit (ab 0 + 0xcf0#64) 0xf0 ∗
                                  ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
                                  ptsTo (ab 0 + 0xfd8#64) .full (leBytes64 epoch) ∗
                                  ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                  ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
                                  ptsToUninit (ab 0 + 0x1058#64) 8) ∗
                                 (ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                  ptsToUninit (ab 0 + 0x1260#64) 0x21a ∗
                                  ptsTo (ab 0 + 0x147a#64) .full ((((K.keyPair letSeed).toList.drop 128).drop 24).drop 386) ∗
                                  ptsToUninit (ab 0 + 0x1bc0#64) 24 ∗
                                  ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
                                  ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                  ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
                                  ptsToUninit (ab 0 + 0x1f00#64) 0x20)) ⊢
                                |==> ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) :=
                              bupd_merge2 hr_950_1060 hr_1060_1f20 (by bv_omega) (by decide)
                            refine Entails.trans (bupd_mono ?_) (Entails.trans (Entails.of_eq (bupd_trans _)) (hk pa7 sa7 64#64 hpa7_le hsa7_le))
                            rw [show (List.replicate 64 (0#8 : BitVec 8)).length = 64 from rfl]
                            exact Entails.trans (by sep_perm)
                              (Entails.trans (sepConj_mono hr_full Entails.rfl)
                                (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

end ArmKU

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU
