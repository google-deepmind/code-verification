/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import ProofLib.VDec -- proof-setup: allow-public-import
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
import GeneratedLean.VDec.CliSpqrSendDecomp
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Crypto.MlKem.KeyPairSlice
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendRawVec
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple

/-!
# VDec `States::KeysUnsampled` Arm (`B7..B12`, `B40..B47`, `B507`) (`Cli.SpqrSendVDecArmKU`)

Proves the `States::KeysUnsampled` arm in `GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`
parametrically over any CPS continuation at `B50`, so one theorem serves both `spqr_send_coins_ok`
and `spqr_send_coins_panic`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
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
  AuthHdrChunks AuthHeapOwn VecU8HalfFrame authenticatorOwn_to_chunks
  authenticatorOwn_of_chunks authenticatorOwn_half_split authenticatorOwn_half_rejoin
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmKeysUnsampled1 (
  keysUnsampledArmPhys keysUnsampledArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees cliSpqrSendCalleesWithMlKem irReaches_cliSpqrSend_to_withMlKem
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 b48_keys_sampled_join_ok
)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

private theorem ptsToUninit_split_at (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit q n) := by
  subst hq; exact ptsToUninit_add h

private theorem ptsToUninit_join2 (p q : BitVec 64) (m n : Nat)
    (hq : p + BitVec.ofNat 64 m = q) (h : m + n ≤ 2 ^ 64) :
    (ptsToUninit p m ∗ ptsToUninit q n) = ptsToUninit p (m + n) := by
  subst hq; exact (ptsToUninit_add h).symm

private theorem ptsTo_split2 (p : BitVec 64) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) := by
  conv_lhs => rw [← List.take_append_drop n0 bs]
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

private theorem ptsTo_join2 (p q : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo q .full b1) = ptsTo p .full (b0 ++ b1) := by
  subst hq
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

private theorem ptsToU64_pair_eq_ptsTo16 (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) = ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  unfold ptsToU64
  exact ptsTo_join2 p q (leBytes64 v0) (leBytes64 v1) 8 8 hq (by simp [leBytes64]) (by simp [leBytes64]) hbnd

private theorem ptsTo16_eq_ptsToU64_pair (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) = (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) :=
  (ptsToU64_pair_eq_ptsTo16 p q v0 v1 hq hbnd).symm

private theorem q16_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

private theorem w64_append_word128 (v0 v1 : BitVec 64) :
    leBytes128 (word128OfBytesLE (leBytes64 v0 ++ leBytes64 v1) 0) = leBytes64 v0 ++ leBytes64 v1 :=
  q16_roundtrip (by simp [leBytes64])

private theorem z64_join (p : BitVec 64) (hbnd : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (leBytes128 0#128)) =
    ptsTo p .full (List.replicate 64 0#8) := by
  have j1 := ptsTo_join2 p (p + 16#64) (leBytes128 0#128) (leBytes128 0#128) 16 16 rfl (by decide) (by decide) (by omega)
  have j2 := ptsTo_join2 p (p + 32#64) (leBytes128 0#128 ++ leBytes128 0#128) (leBytes128 0#128) 32 16 rfl (by decide) (by decide) (by omega)
  have j3 := ptsTo_join2 p (p + 48#64) (leBytes128 0#128 ++ leBytes128 0#128 ++ leBytes128 0#128) (leBytes128 0#128) 48 16 rfl (by decide) (by decide) (by omega)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, j3]
  rfl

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
      show p + 0x900#64 + BitVec.ofNat 64 64 = p + 0x940#64 by bv_omega, List.drop_drop,
      ← hek, ← hhdr]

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
      have hlen : (leBytes32 tag32 ++ pad0).length = 8 := by simp [leBytes32, hpad]
      have hrt : leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0) = leBytes32 tag32 ++ pad0 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [hlen]
      have htk : (leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)).take 4 = leBytes32 tag32 := by
        rw [hrt, List.take_left' (by simp [leBytes32])]
      have hle : leBytes32 (BitVec.truncate 32 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)) =
          (leBytes64 (word64OfBytesLE (leBytes32 tag32 ++ pad0) 0)).take 4 := by
        have htr_ext : ∀ (x : BitVec 64) (k : Nat), k + 8 ≤ 32 →
            BitVec.extractLsb' k 8 (BitVec.truncate 32 x) = BitVec.extractLsb' k 8 x := by
          intro x k hk
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.truncate, BitVec.getLsbD_setWidth]
          have : k + i < 32 := by omega
          simp [hi, this]
        simp only [leBytes32, leBytes64, List.take]
        rw [htr_ext _ 0 (by decide), htr_ext _ 8 (by decide), htr_ext _ 16 (by decide), htr_ext _ 24 (by decide)]
      have h32 := congrArg (fun bs => word32OfBytesLE bs 0) (hle.trans htk)
      simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using h32
    rw [hlo] at htr
    rcases ht with rfl | rfl <;> revert htr <;> decide
  unfold PolyEncoderOwn
  apply sepExists_elim; intro pad0; apply sepExists_elim; intro pad1
  apply pure_sepConj_elim_left; rintro ⟨hbnd, hpad0, hpad1⟩
  cases hs : enc.s with
  | points pts =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; intro hpts
    let w := word64OfBytesLE (leBytes32 0#32 ++ pad0) 0
    have hw_eq : (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full pad0) = ptsToU64 ptr .full w := by
      unfold ptsToU32 ptsToU64
      have hj := ptsTo_join2 ptr (ptr + 4#64) (leBytes32 0#32) pad0 4 4 rfl (by decide) hpad0 (by omega)
      have hrt : leBytes64 w = leBytes32 0#32 ++ pad0 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32, hpad0])]; simp [leBytes32, hpad0]
      rw [hrt]; exact hj
    refine Entails.trans ?_ (sepExists_intro _ w)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
       SpqrSendDefs.PointSliceOwn block (ptr + 8#64) .full pts))
    refine pure_sepConj_intro_left ⟨htag32_ne2 0#32 pad0 (Or.inl rfl) hpad0, ?_⟩ ?_
    · refine Entails.trans ?_ (sepExists_intro _ pad0)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hbnd, hpad0, hpad1⟩ ?_
      rw [← hw_eq]; refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗
        (ptsToU32 ptr .full 0#32 ∗ SpqrSendDefs.PointSliceOwn block (ptr + 8#64) .full pts)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left hpts Entails.rfl
    · refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 ptr .full 0#32 ∗ ptsTo (ptr + 4#64) .full pad0) ∗
        (ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
         SpqrSendDefs.PointSliceOwn block (ptr + 8#64) .full pts)) ?_
      rw [hw_eq]; exact Entails.rfl
  | polys polys =>
    dsimp only; refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) ?_
    apply pure_sepConj_elim_left; intro hpolys
    let w := word64OfBytesLE (leBytes32 1#32 ++ pad0) 0
    have hw_eq : (ptsToU32 ptr .full 1#32 ∗ ptsTo (ptr + 4#64) .full pad0) = ptsToU64 ptr .full w := by
      unfold ptsToU32 ptsToU64
      have hj := ptsTo_join2 ptr (ptr + 4#64) (leBytes32 1#32) pad0 4 4 rfl (by decide) hpad0 (by omega)
      have hrt : leBytes64 w = leBytes32 1#32 ++ pad0 := by
        rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [leBytes32, hpad0])]; simp [leBytes32, hpad0]
      rw [hrt]; exact hj
    refine Entails.trans ?_ (sepExists_intro _ w)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
       SpqrSendDefs.PolySliceOwn block (ptr + 8#64) .full polys))
    refine pure_sepConj_intro_left ⟨htag32_ne2 1#32 pad0 (Or.inr rfl) hpad0, ?_⟩ ?_
    · refine Entails.trans ?_ (sepExists_intro _ pad0)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine pure_sepConj_intro_left ⟨hbnd, hpad0, hpad1⟩ ?_
      rw [← hw_eq]; refine Entails.trans (by sep_perm : _ ⊢
        ptsTo (ptr + 4#64) .full pad0 ∗ ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1 ∗
        (ptsToU32 ptr .full 1#32 ∗ SpqrSendDefs.PolySliceOwn block (ptr + 8#64) .full polys)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact pure_sepConj_intro_left hpolys Entails.rfl
    · refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU32 ptr .full 1#32 ∗ ptsTo (ptr + 4#64) .full pad0) ∗
        (ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
         SpqrSendDefs.PolySliceOwn block (ptr + 8#64) .full polys)) ?_
      rw [hw_eq]; exact Entails.rfl

private theorem chunk_idx_ext (idx : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 idx) = idx := by bv_omega

private theorem ncExtraPre_intro (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) {pa sa : Nat}
    (hp : B.nextChunkPhys ≤ pa) (hs : B.nextChunkSlots ≤ sa) :
    (SpqrOnceStorageInv pl ∗ heap pa sa) ⊢ NextChunkExtraPre pl heap B pa sa :=
  pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl

private theorem optEs_none_intro (block : BitVec 64 → Nat → SepProp) (sp x27 : BitVec 64) :
    ptsToUninit (sp + 0x580#64) 16 ⊢ OptEsSlotAt0c00 block sp vecNoneNicheWord x27 none :=
  pure_sepConj_intro_left rfl Entails.rfl

private theorem cliSpqrSendCallees_symAddr_63 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 63 =
      pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG,
    libsignal_cli_ratchet_cst16_off20Atom]

private theorem cliSpqrSendCallees_symAddr_66 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 66 =
      pl.symAddr maxLogLevelFilterSym := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG,
    maxLogLevelFilterSym]

private theorem w64_roundtrip {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

private theorem pack_uc_headerSent_0ff0 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64)
    (ek dk : List (BitVec 8)) (ekPtr dkPtr epoch : BitVec 64)
    (hek_len : ek.length = 1152) (hdk_len : dk.length = 2400)
    (hek_nz : ekPtr ≠ 0#64) (hek_bd : ekPtr.toNat + 1152 ≤ 2 ^ 64)
    (hdk_nz : dkPtr ≠ 0#64) (hdk_bd : dkPtr.toNat + 2400 ≤ 2 ^ 64) :
    let a0 := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0
    let a1 := leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)
    let a2 := leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 auth.macKey.length)
    (ptsTo (ab0 + 0xff0#64) .full (leBytes128 (word128OfBytesLE a0 0)) ∗
     ptsTo (ab0 + 0x1000#64) .full (leBytes128 (word128OfBytesLE a1 0)) ∗
     ptsTo (ab0 + 0x1010#64) .full a2 ∗
     AuthHeapOwn block auth cap0 ptr0 cap1 ptr1 ∗
     ptsTo (ab0 + 0x1020#64) .full (leBytes128 (ekPtr ++ BitVec.zeroExtend 64 0x480#32)) ∗
     ptsTo (ab0 + 0x1030#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 0x480#64 ++ leBytes64 0x960#64) 0)) 0)) ∗
     ptsTo (ab0 + 0x1040#64) .full (leBytes128 (BitVec.zeroExtend 64 0x960#32 ++ dkPtr)) ∗
     ptsToU64 (ab0 + 0x1050#64) .full epoch ∗
     ptsTo ekPtr .full ek ∗ block ekPtr (BitVec.zeroExtend 64 0x480#32).toNat ∗
     ptsTo dkPtr .full dk ∗ block dkPtr (BitVec.zeroExtend 64 0x960#32).toNat) ⊢
    UnchunkedHeaderSentOwn (F := F) block (ab0 + 0xff0#64) .full
      { epoch := epoch, auth := auth, ek := ek, dk := dk } := by
  intro a0 a1 a2
  have ha0 : a0.length = 16 := by simp [a0, leBytes64]
  have ha1 : a1.length = 16 := by simp [a1, leBytes64]
  have hz1 : BitVec.zeroExtend 64 0x480#32 = 0x480#64 := rfl
  have hz2 : BitVec.zeroExtend 64 0x960#32 = 0x960#64 := rfl
  rw [hz1, hz2, show (0x480#64 : BitVec 64).toNat = 1152 from rfl,
      show (0x960#64 : BitVec 64).toNat = 2400 from rfl,
      q16_roundtrip ha0, q16_roundtrip ha1,
      w64_append_word128, w64_append_word128,
      AtomSep.Pure.leBytes128_append, AtomSep.Pure.leBytes128_append]
  have h1020 := ptsTo16_eq_ptsToU64_pair (ab0 + 0x1020#64) (ab0 + 0x1028#64) 0x480#64 ekPtr (by bv_omega) (by bv_omega)
  have h1030 := ptsTo16_eq_ptsToU64_pair (ab0 + 0x1030#64) (ab0 + 0x1038#64) 0x480#64 0x960#64 (by bv_omega) (by bv_omega)
  have h1040 := ptsTo16_eq_ptsToU64_pair (ab0 + 0x1040#64) (ab0 + 0x1048#64) dkPtr 0x960#64 (by bv_omega) (by bv_omega)
  rw [h1020, h1030, h1040]
  unfold UnchunkedHeaderSentOwn
  refine pure_sepConj_intro_left (by bv_omega) ?_
  have hauth : (ptsTo (ab0 + 0xff0#64) .full a0 ∗ ptsTo (ab0 + 0x1000#64) .full a1 ∗
      ptsTo (ab0 + 0x1010#64) .full a2 ∗ AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ⊢
      AuthenticatorOwn block (ab0 + 0xff0#64) .full auth := by
    have h1 := authenticatorOwn_of_chunks block (ab0 + 0xff0#64) auth cap0 ptr0 cap1 ptr1 (by bv_omega)
    dsimp only [AuthHdrChunks] at h1
    rw [show ab0 + 0xff0#64 + 16#64 = ab0 + 0x1000#64 by bv_omega,
        show ab0 + 0xff0#64 + 32#64 = ab0 + 0x1010#64 by bv_omega] at h1
    exact h1
  have hek_v : (ptsToU64 (ab0 + 0x1020#64) .full 0x480#64 ∗ ptsToU64 (ab0 + 0x1028#64) .full ekPtr ∗
      ptsToU64 (ab0 + 0x1030#64) .full 0x480#64 ∗ ptsTo ekPtr .full ek ∗ block ekPtr 1152) ⊢
      SpqrByteVecOwn block (ab0 + 0xff0#64 + 0x30#64) .full ek := by
    unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 1152)
    refine Entails.trans ?_ (sepExists_intro _ ekPtr)
    refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hek_nz, hek_bd⟩ ?_
    simp only [show (1152 : Nat) ≠ 0 by decide, ite_false, ite_true, hek_len, Nat.sub_self,
      AtomSep.ptsToUninit_zero,
      show ab0 + 0xff0#64 + 0x30#64 = ab0 + 0x1020#64 by bv_omega,
      show ab0 + 0x1020#64 + 8#64 = ab0 + 0x1028#64 by bv_omega,
      show ab0 + 0x1020#64 + 16#64 = ab0 + 0x1030#64 by bv_omega]
    sep_perm
  have hdk_v : (ptsToU64 (ab0 + 0x1038#64) .full 0x960#64 ∗ ptsToU64 (ab0 + 0x1040#64) .full dkPtr ∗
      ptsToU64 (ab0 + 0x1048#64) .full 0x960#64 ∗ ptsTo dkPtr .full dk ∗ block dkPtr 2400) ⊢
      SpqrByteVecOwn block (ab0 + 0xff0#64 + 0x48#64) .full dk := by
    unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 2400)
    refine Entails.trans ?_ (sepExists_intro _ dkPtr)
    refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hdk_nz, hdk_bd⟩ ?_
    simp only [show (2400 : Nat) ≠ 0 by decide, ite_false, ite_true, hdk_len, Nat.sub_self,
      AtomSep.ptsToUninit_zero,
      show ab0 + 0xff0#64 + 0x48#64 = ab0 + 0x1038#64 by bv_omega,
      show ab0 + 0x1038#64 + 8#64 = ab0 + 0x1040#64 by bv_omega,
      show ab0 + 0x1038#64 + 16#64 = ab0 + 0x1048#64 by bv_omega]
    sep_perm
  have hep_eq : ab0 + 0xff0#64 + 0x60#64 = ab0 + 0x1050#64 := by bv_omega
  rw [hep_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab0 + 0xff0#64) .full a0 ∗ ptsTo (ab0 + 0x1000#64) .full a1 ∗
     ptsTo (ab0 + 0x1010#64) .full a2 ∗ AuthHeapOwn block auth cap0 ptr0 cap1 ptr1) ∗
    (ptsToU64 (ab0 + 0x1020#64) .full 0x480#64 ∗ ptsToU64 (ab0 + 0x1028#64) .full ekPtr ∗
     ptsToU64 (ab0 + 0x1030#64) .full 0x480#64 ∗ ptsTo ekPtr .full ek ∗ block ekPtr 1152) ∗
    (ptsToU64 (ab0 + 0x1038#64) .full 0x960#64 ∗ ptsToU64 (ab0 + 0x1040#64) .full dkPtr ∗
     ptsToU64 (ab0 + 0x1048#64) .full 0x960#64 ∗ ptsTo dkPtr .full dk ∗ block dkPtr 2400) ∗
    ptsToU64 (ab0 + 0x1050#64) .full epoch) ?_
  exact sepConj_mono hauth (sepConj_mono hek_v (sepConj_mono hdk_v Entails.rfl))

private theorem merge_ku_scratch (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 0x950#64) (64 + 864) ∗
     ptsToUninit (ab0 + 0xcf0#64) (0xde0 - 0xcf0) ∗
     ptsToUninit (ab0 + 0xde0#64) 0x1f8 ∗
     ptsToUninit (ab0 + 0xfd8#64) 8 ∗
     ptsToUninit (ab0 + 0xfe0#64) 16 ∗
     ptsToUninit (ab0 + 0xff0#64) 0x68 ∗
     ptsToUninit (ab0 + 0x1058#64) 8 ∗
     ptsToUninit (ab0 + 0x1060#64) 0x200 ∗
     ptsToUninit (ab0 + 0x1260#64) 2400 ∗
     ptsToUninit (ab0 + 0x1bc0#64) 8 ∗
     ptsToUninit (ab0 + 0x1bc8#64) 8 ∗
     ptsToUninit (ab0 + 0x1bd0#64) 8 ∗
     ptsToUninit (ab0 + 0x1bd8#64) 8 ∗
     ptsToUninit (ab0 + 0x1be0#64) 0x190 ∗
     ptsToUninit (ab0 + 0x1d70#64) 0x190 ∗
     ptsToUninit (ab0 + 0x1f00#64) (0x1f20 - 0x1f00)) ⊢
    ptsToUninit (ab0 + 0x950#64) (0x1f20 - 0x950) := by
  have j1 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xcf0#64) (64 + 864) (0xde0 - 0xcf0) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j2 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xde0#64) (0xde0 - 0x950) 0x1f8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j3 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xfd8#64) (0xfd8 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j4 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xfe0#64) (0xfe0 - 0x950) 16 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j5 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xff0#64) (0xff0 - 0x950) 0x68 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j6 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1058#64) (0x1058 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j7 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1060#64) (0x1060 - 0x950) 0x200 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j8 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1260#64) (0x1260 - 0x950) 2400 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j9 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1bc0#64) (0x1bc0 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j10 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1bc8#64) (0x1bc8 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j11 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1bd0#64) (0x1bd0 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j12 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1bd8#64) (0x1bd8 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j13 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1be0#64) (0x1be0 - 0x950) 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j14 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1d70#64) (0x1d70 - 0x950) 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j15 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1f00#64) (0x1f00 - 0x950) (0x1f20 - 0x1f00) (by rw [BitVec.add_assoc]; rfl) (by decide)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
      ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8,
      ← sepConj_assoc, j9, ← sepConj_assoc, j10, ← sepConj_assoc, j11, ← sepConj_assoc, j12,
      ← sepConj_assoc, j13, ← sepConj_assoc, j14, j15]
  exact Entails.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
/-- Second half of the `States::KeysUnsampled` arm (`B41 -> B48 -> B50`). -/
private theorem b41_to_b50 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqLog : Dfrac)
    (uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc_wf : ∃ len, len ≤ 1152 ∧ CryptoVerification.SpqrV1Sync.SendTotal.EncWF len enc0)
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (macCap : Nat) (macPtr newHdrPtr sretPtr x27 : BitVec 64)
    (hmacCap_nz : macCap ≠ 0) (hmacCap_lt : macCap < 2 ^ 63) (hmacPtr_nz : macPtr ≠ 0#64)
    (hnew_nz : newHdrPtr ≠ 0#64)
    (pa6 sa6 : Nat) (hpa_nc : B.nextChunkPhys ≤ pa6) (hsa_nc : B.nextChunkSlots ≤ sa6)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ pa7 sa7, pa6 - B.nextChunkPhys ≤ pa7 → sa6 - B.nextChunkSlots ≤ sa7 →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := uc', sending_hdr := enc1 }
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 uc'.epoch, .i64 1#64, .i64 3#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27]
        (MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord x27 none ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
         ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
         ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
         ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
         ptsToUninit (ab 0 + 0x1260#64) 2400 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗
         ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
         ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa7 sa7 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ 41
      [.i64 (BitVec.ofNat 64 macCap), .i64 macPtr, .i64 newHdrPtr, .i64 uc'.epoch, .i64 sretPtr, .i64 x27]
      (PolyEncoderOwn m.Block (ab 0 + 0x1be0#64) .full enc0 ∗
       UnchunkedHeaderSentOwn m.Block (ab 0 + 0xff0#64) .full uc' ∗
       ptsToUninit macPtr macCap ∗ m.Block macPtr macCap ∗
       ptsToUninit newHdrPtr 128 ∗ m.Block newHdrPtr 128 ∗
       ptsToU64 (ab 0 + 0x1bc0#64) .full 128#64 ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗
       ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       ptsToUninit (ab 0 + 0x1260#64) 2400 ∗
       ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa6 sa6 ∗ R) := by
  ir_sep_rw [relocatable_polyEncoderOwn m.Block enc0 (ab 0 + 0x1be0#64) (by bv_omega)]
  ir_exists enc0Bs; ir_exists enc0H; ir_pure_left ⟨henc0Len, henc0Rec⟩
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full enc0Bs)
  · ir_sep_rw [henc0Rec (ab 0 + 0x1d70#64) (by bv_omega)]
    ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1458#64) 0x1f8 (2400 - 0x1f8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1458#64) (ab 0 + 0x147a#64) 0x22 (2400 - 0x21a) (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
    ir_steps
    ir_call (VDec.Lift.abiCallSpecSret 1 0 (polyEncoderNextChunkPtrSpec m.Block
      (ab 0 + 0x1d70#64) (ab 0 + 0x1458#64) enc0 enc1 chunk
      (NextChunkExtraPre pl m.Heap B pa6 sa6) (NextChunkExtraPost pl m.Heap B pa6 sa6) B.nextChunkStack))
    · dsimp only [NextChunkExtraPost]
      ir_exists pa7; ir_exists sa7; ir_pure_left ⟨hpa7, hsa7⟩
      ir_sep_rw [relocatable_polyEncoderOwn m.Block enc1 (ab 0 + 0x1d70#64) (by bv_omega)]
      ir_exists enc1Bs; ir_exists enc1H; ir_pure_left ⟨henc1Len, henc1Rec⟩
      ir_sep_rw [relocatable_unchunkedHeaderSentOwn m.Block uc' (ab 0 + 0xff0#64) (by bv_omega)]
      ir_exists ucBs; ir_exists ucH; ir_pure_left ⟨hucLen, hucRec⟩
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64) ucBs 16 88 hucLen (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64 + 16#64) (ucBs.drop 16) 16 72 (by simp [hucLen]) (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64 + 16#64 + 16#64) ((ucBs.drop 16).drop 16) 16 56 (by simp [hucLen]) (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64) (((ucBs.drop 16).drop 16).drop 16) 16 40 (by simp [hucLen]) (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64) ((((ucBs.drop 16).drop 16).drop 16).drop 16) 16 24 (by simp [hucLen]) (by bv_omega)]
      ir_sep_rw [ptsTo_split2 (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 8 (by simp [hucLen]) (by bv_omega)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) 0x190 0x70 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x11f0#64) (ab 0 + 0x1258#64) 0x68 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64) 16 0x58 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1200#64) (ab 0 + 0x1210#64) 16 0x48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1210#64) (ab 0 + 0x1220#64) 16 0x38 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1220#64) (ab 0 + 0x1230#64) 16 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1230#64) (ab 0 + 0x1240#64) 16 0x18 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1240#64) (ab 0 + 0x1250#64) 16 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
      ir_steps
      ir_call (memcpyUninitSpec .full enc1Bs)
      · ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190
        ir_steps
        ir_alloca_reclaim (ab 0 + 0xff0#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64 + 16#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64), 16
        ir_alloca_reclaim (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64), 8
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64) 16 16 rfl (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64 + 16#64) 32 16 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64) 48 16 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64) 64 16 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 80 16 (by bv_omega) (by decide)]
        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0xff0#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 96 8 (by bv_omega) (by decide)]
        have huc_rejoin : (ptsTo (ab 0 + 0x11f0#64) .full (leBytes128 (word128OfBytesLE (ucBs.take 16) 0)) ∗
            ptsTo (ab 0 + 0x1200#64) .full (leBytes128 (word128OfBytesLE ((ucBs.drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 0x1210#64) .full (leBytes128 (word128OfBytesLE (((ucBs.drop 16).drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 0x1220#64) .full (leBytes128 (word128OfBytesLE ((((ucBs.drop 16).drop 16).drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 0x1230#64) .full (leBytes128 (word128OfBytesLE (((((ucBs.drop 16).drop 16).drop 16).drop 16).take 16) 0)) ∗
            ptsTo (ab 0 + 0x1240#64) .full (leBytes128 (word128OfBytesLE ((((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16).take 16) 0)) ∗
            ptsToU64 (ab 0 + 0x1250#64) .full (word64OfBytesLE ((((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) 0)) =
            ptsTo (ab 0 + 0x11f0#64) .full ucBs := by
          unfold ptsToU64
          rw [q16_roundtrip (by simp [hucLen]), q16_roundtrip (by simp [hucLen]), q16_roundtrip (by simp [hucLen]),
              q16_roundtrip (by simp [hucLen]), q16_roundtrip (by simp [hucLen]), q16_roundtrip (by simp [hucLen]),
              w64_roundtrip (by simp [hucLen])]
          have j1 := ptsTo_join2 (ab 0 + 0x1240#64) (ab 0 + 0x1250#64)
            ((((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16).take 16)
            ((((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16)
            16 8 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j1
          have j2 := ptsTo_join2 (ab 0 + 0x1230#64) (ab 0 + 0x1240#64)
            (((((ucBs.drop 16).drop 16).drop 16).drop 16).take 16)
            (((((ucBs.drop 16).drop 16).drop 16).drop 16).drop 16)
            16 24 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j2
          have j3 := ptsTo_join2 (ab 0 + 0x1220#64) (ab 0 + 0x1230#64)
            ((((ucBs.drop 16).drop 16).drop 16).take 16)
            ((((ucBs.drop 16).drop 16).drop 16).drop 16)
            16 40 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j3
          have j4 := ptsTo_join2 (ab 0 + 0x1210#64) (ab 0 + 0x1220#64)
            (((ucBs.drop 16).drop 16).take 16)
            (((ucBs.drop 16).drop 16).drop 16)
            16 56 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j4
          have j5 := ptsTo_join2 (ab 0 + 0x1200#64) (ab 0 + 0x1210#64)
            ((ucBs.drop 16).take 16) ((ucBs.drop 16).drop 16)
            16 72 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j5
          have j6 := ptsTo_join2 (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64)
            (ucBs.take 16) (ucBs.drop 16)
            16 88 (by bv_omega) (by simp [hucLen]) (by simp [hucLen]) (by bv_omega)
          rw [List.take_append_drop] at j6
          rw [j1, j2, j3, j4, j5, j6]
        ir_sep_rw [huc_rejoin]
        have hj504 := ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs ucBs 0x190 0x68
          (by bv_omega) henc1Len hucLen (by bv_omega)
        ir_sep_rw [hj504]
        ir_call (memcpyUninitSpec .full (enc1Bs ++ ucBs))
        · ir_alloca_reclaim (ab 0 + 0x1060#64), 0x1f8
          ir_steps
          ir_branch_bv hmac0
          · exfalso
            have h0 : macCap = 0 := by
              have : (BitVec.ofNat 64 macCap).toNat = 0 := by rw [of_decide_eq_true hmac0]; rfl
              rw [BitVec.toNat_ofNat] at this; omega
            exact hmacCap_nz h0
          · ir_enter
            ir_call (freeBlockNoRefundSpec m.Heap m.Block macPtr macCap pa7 sa7 m.freeStackNeed)
            · ir_steps; ir_enter; ir_steps
              ir_branch_bv hcap128_0
              · exfalso; revert hcap128_0; decide
              · ir_alloca_reclaim (ab 0 + 0x1bc0#64), 8
                ir_enter
                ir_call (freeBlockNoRefundSpec m.Heap m.Block newHdrPtr 128 pa7 sa7 m.freeStackNeed)
                · ir_steps; ir_enter
                  ir_call (memcpyUninitSpec .full (enc1Bs ++ ucBs))
                  · ir_alloca_reclaim (ab 0 + 0x1260#64), 0x1f8
                    ir_sep_rw [chunkOwn_split16_at (ab 0 + 0x1458#64) (ab 0 + 0x1458#64) (ab 0 + 0x1468#64) (ab 0 + 0x1478#64) chunk rfl (by bv_omega) (by bv_omega)]
                    ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1, hcat⟩
                    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 (0x1f8 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) 16 (0x1f8 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1080#64) (ab 0 + 0x1082#64) 2 (0x1f8 - 34) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                    ir_steps
                    rw [cliSpqrSendCallees_symAddr_66]
                    ir_steps
                    ir_branch_bv hlog
                    · ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x550#64) (ab 0 + 0x560#64) 16 22 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x560#64) (ab 0 + 0x570#64) 16 6 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x570#64) (ab 0 + 0x572#64) 2 4 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x590#64) (ab 0 + 0x788#64) 0x1f8 416 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_enter; ir_steps
                      ir_call (memcpyUninitSpec .full (enc1Bs ++ ucBs))
                      · rw [q16_roundtrip hc0, q16_roundtrip hc1, q16_roundtrip hc0, q16_roundtrip hc1, chunk_idx_ext, chunk_idx_ext]
                        ir_sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1 (by bv_omega) hc0 hc1 hcat]
                        have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x572#64) 4) ⊢
                            MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } := by
                          dsimp only [MsgSlotAt0c00]
                          exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                        ir_sep_rw [hmsg]
                        ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (enc1Bs ++ ucBs) 0x190 0x68 (by simp [henc1Len, hucLen]) (by bv_omega)]
                        rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                        ir_sep_rw [henc1Rec (ab 0 + 0x590#64) (by bv_omega)]
                        ir_sep_rw [show ptsTo (ab 0 + 0x590#64 + 0x190#64) .full ucBs = ptsTo (ab 0 + 0x720#64) .full ucBs by rw [BitVec.add_assoc]; rfl]
                        ir_sep_rw [hucRec (ab 0 + 0x720#64) (by bv_omega)]
                        ir_materialize_uninit (ab 0 + 0x788#64), pad416, hpad416
                        let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
                          { uc := uc', sending_hdr := enc1 }
                        have hbody : (PolyEncoderOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                            UnchunkedHeaderSentOwn m.Block (ab 0 + 0x720#64) .full uc' ∗
                            ptsTo (ab 0 + 0x788#64) .full pad416) ⊢
                            StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') := by
                          dsimp only [StatesBodyOwn]
                          refine Entails.trans ?_ (sepExists_intro _ pad416)
                          refine pure_sepConj_intro_left ⟨by bv_omega, hpad416⟩ ?_
                          rw [show ab 0 + 0x590#64 + 0x190#64 = ab 0 + 0x720#64 by bv_omega,
                              show ab 0 + 0x590#64 + 0x1f8#64 = ab 0 + 0x788#64 by bv_omega]
                          sep_perm
                        ir_sep_rw [hbody]
                        ir_sep_rw [optEs_none_intro m.Block (ab 0) x27]
                        ir_alloca_reclaim (ab 0 + 0xde0#64), 0x1f8
                        ir_alloca_reclaim (ab 0 + 0x1060#64), 16
                        ir_alloca_reclaim (ab 0 + 0x1070#64), 16
                        ir_alloca_reclaim (ab 0 + 0x1080#64), 2
                        ir_alloca_reclaim (ab 0 + 0x1458#64), 16
                        ir_alloca_reclaim (ab 0 + 0x1468#64), 16
                        ir_alloca_reclaim (ab 0 + 0x1478#64), 2
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 16 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1080#64) 32 2 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1082#64) 34 (0x1f8 - 34) (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1258#64) 0x1f8 8 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1458#64) 0x1f8 16 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1468#64) (0x1f8 + 16) 16 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1478#64) (0x1f8 + 32) 2 (by bv_omega) (by decide)]
                        ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x147a#64) 0x21a (2400 - 0x21a) (by bv_omega) (by decide)]
                        ir_steps
                        exact irReaches_cliSpqrSend_to_withMlKem pl m F K B abortPre callocStack
                          (b48_keys_sampled_join_ok pl m F K B abortPre callocStack ab retQ
                            uc'.epoch sretPtr x27 _
                            (VDec.IR.IRReaches.conseq (by sep_perm) (hk pa7 sa7 hpa7 hsa7)))
                      · exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
                      · exact ⟨by simp [henc1Len, hucLen], by bv_omega, by bv_omega⟩
                    · exfalso; revert hlog; decide
                  · exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
                  · exact ⟨by simp [henc1Len, hucLen], by bv_omega, by bv_omega⟩
                · exact ⟨newHdrPtr, 128, pa7, sa7, rfl⟩
            · exact ⟨macPtr, macCap, pa7, sa7, rfl⟩
        · exact ⟨.full, enc1Bs ++ ucBs, rfl⟩
        · exact ⟨by simp [henc1Len, hucLen], by bv_omega, by bv_omega⟩
      · exact ⟨.full, enc1Bs, rfl⟩
      · exact ⟨by simp [henc1Len], by bv_omega, by bv_omega⟩
    · exact Or.inl ⟨ab 0 + 0x1d70#64, ab 0 + 0x1458#64, enc0, enc1, chunk, pa6, sa6, henc_wf, hnc, rfl⟩
    · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega⟩
  · exact ⟨.full, enc0Bs, rfl⟩
  · exact ⟨by simp [henc0Len], by bv_omega, by bv_omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
private theorem b507_to_b50 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqLog : Dfrac)
    (uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent (spqrAuthApi F))
    (hdr mac : List (BitVec 8))
    (hhdr_len : hdr.length = 64) (hmac_len : mac.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : spqrPolyApi.Chunk)
    (henc : PolyEncoder.encodeBytes (hdr ++ mac) = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (macCap : Nat) (macPtr sretPtr : BitVec 64)
    (hmacVec : mac.length ≤ macCap ∧ macCap < 2 ^ 63 ∧ macPtr ≠ 0#64 ∧ macPtr.toNat + macCap ≤ 2 ^ 64)
    (pa4 sa4 : Nat)
    (hpa4_ok : reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys ≤ pa4)
    (hsa4_ok : reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots ≤ sa4)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ pa7 sa7,
      pa4 - (reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys) ≤ pa7 →
      sa4 - (reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots) ≤ sa7 →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := uc', sending_hdr := enc1 }
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 uc'.epoch, .i64 1#64, .i64 3#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 (BitVec.zeroExtend 64 64#32)]
        (MsgSlotAt0c00 (ab 0) uc'.epoch 1#64 { epoch := uc'.epoch, payload := .hdr chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord (BitVec.zeroExtend 64 64#32) none ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
         ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
         ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
         ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
         ptsToUninit (ab 0 + 0x1260#64) 2400 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗
         ptsToUninit (ab 0 + 0x1bc8#64) 8 ∗
         ptsToUninit (ab 0 + 0x1bd0#64) 8 ∗
         ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
         ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
         ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa7 sa7 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ 507
      [.i64 (BitVec.zeroExtend 64 64#32), .i64 (BitVec.ofNat 64 32), .i64 macPtr,
       .i64 (BitVec.ofNat 64 macCap), .i64 uc'.epoch, .i64 sretPtr, .i64 (BitVec.zeroExtend 64 64#32)]
      (RustVecU8CapOwn m.Block (ab 0 + 0x1bc0#64) .full 64 hdr ∗
       ptsTo macPtr .full mac ∗
       ptsToUninit (macPtr + BitVec.ofNat 64 32) (macCap - 32) ∗
       m.Block macPtr macCap ∗
       UnchunkedHeaderSentOwn (F := F) m.Block (ab 0 + 0xff0#64) .full uc' ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       ptsToUninit (ab 0 + 0x1260#64) 2400 ∗
       ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
       ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa4 sa4 ∗ R) := by
  have hab_1be0_al : (ab 0 + 0x1be0#64).toNat % 8 = 0 := by bv_omega
  have hab_1be0_400 : (ab 0 + 0x1be0#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  have hgrow96 : rawVecGrowCap 64 96 = 128 := by decide
  have hgrow_ok : RatchetGrowBudgetOk 64 128 pa4 sa4 := by
    unfold RatchetGrowBudgetOk; simp only [show (64 : Nat) ≠ 0 by decide, ite_false]
    exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by omega, by omega⟩
  ir_enter
  ir_call (ratchetDoReserveSpec m.Heap m.Block (ab 0 + 0x1bc0#64) 64 hdr pa4 sa4 (ratchetRawVecSubStackNeed m))
  · rw [show rawVecGrowCap 64 ((BitVec.zeroExtend 64 64#32).toNat + (BitVec.ofNat 64 32).toNat) = 128 from hgrow96]
    dsimp only [RustVecU8CapOwn]
    ir_exists newHdrPtr; ir_pure_left ⟨_, _, _, hnew_nz, hnew_bd⟩
    simp only [show (128 : Nat) ≠ 0 by decide, ite_false, ite_true, hhdr_len]
    rw [show ab 0 + 0x1bc0#64 + 16#64 = ab 0 + 0x1bd0#64 by bv_omega,
        show ab 0 + 0x1bc0#64 + 8#64 = ab 0 + 0x1bc8#64 by bv_omega]
    ir_steps
    have hmac_nz : macCap ≠ 0 := by intro h; have := hmacVec.1; rw [hmac_len, h] at this; omega
    ir_sep_rw [ptsToUninit_split_at (newHdrPtr + 64#64) (newHdrPtr + 96#64) 32 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_enter; ir_steps
    ir_call (memcpyUninitSpec .full mac)
    · have hhm_join := ptsTo_join2 newHdrPtr (newHdrPtr + 64#64) hdr mac 64 32 rfl hhdr_len hmac_len (by omega)
      ir_sep_rw [hhm_join]
      let pa5 := ratchetGrowPhysAfter 64 128 pa4
      let sa5 := ratchetGrowSlotsAfter 64 128 sa4
      have hpa5_ge : pa4 - reallocPhysCost 128 ≤ pa5 := by dsimp [pa5, ratchetGrowPhysAfter]; omega
      have hsa5_ge : sa4 - reallocSlotsCost 128 ≤ sa5 := by dsimp [sa5, ratchetGrowSlotsAfter]; omega
      have hpa_enc : B.encodeBytesPhys (hdr ++ mac).length ≤ pa5 := by
        rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]]; omega
      have hsa_enc : B.encodeBytesSlots (hdr ++ mac).length ≤ sa5 := by
        rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]]; omega
      ir_steps; ir_enter
      ir_call (VDec.Lift.abiCallSpecSret 2 0 (polyEncoderEncodeBytesCallSpec m.Heap m.Block
        (ab 0 + 0x1be0#64) newHdrPtr .full (hdr ++ mac) (.ok enc0)
        pa5 sa5 (B.encodeBytesPhys (hdr ++ mac).length) (B.encodeBytesSlots (hdr ++ mac).length) B.encodeBytesStack))
      · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
        dsimp only [PolyEncoderEncodeResOwn]
        ir_sep_rw [polyEncoderOwn_split_tag64 m.Block (ab 0 + 0x1be0#64) enc0]
        ir_exists tag64; ir_exists encRest; ir_pure_left ⟨htag_ne2, henc_back⟩
        ir_steps
        ir_branch_bv htag_eq2
        · exfalso; exact htag_ne2 (by simpa using htag_eq2)
        · ir_sep_rw [henc_back]
          have hmac_uninit : (ptsTo macPtr .full mac ∗
              ptsToUninit (macPtr + BitVec.ofNat 64 32) (macCap - 32)) ⊢
              |==> ptsToUninit macPtr macCap := by
            have h1 : ptsTo macPtr .full mac ⊢ |==> ptsToUninit macPtr 32 := by
              have h := AtomSep.ptsTo_uninit_of_full macPtr mac; rwa [hmac_len] at h
            have hm := ptsToUninit_join2 macPtr (macPtr + BitVec.ofNat 64 32) 32 (macCap - 32) rfl (by have := hmacVec.2.1; omega)
            have heq : 32 + (macCap - 32) = macCap := by have := hmacVec.1; rw [hmac_len] at this; omega
            rw [heq] at hm
            exact Entails.trans (AtomSep.sepConj_mono_left _ h1)
              (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (Entails.of_eq hm)))
          have hnew_uninit : (ptsTo newHdrPtr .full (hdr ++ mac) ∗
              ptsToUninit (newHdrPtr + 96#64) 32) ⊢
              |==> ptsToUninit newHdrPtr 128 := by
            have h1 : ptsTo newHdrPtr .full (hdr ++ mac) ⊢ |==> ptsToUninit newHdrPtr 96 := by
              have h := AtomSep.ptsTo_uninit_of_full newHdrPtr (hdr ++ mac)
              rwa [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]] at h
            have hm := ptsToUninit_join2 newHdrPtr (newHdrPtr + 96#64) 96 32 rfl (by decide)
            exact Entails.trans (AtomSep.sepConj_mono_left _ h1)
              (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (Entails.of_eq hm)))
          ir_sep_rw [hmac_uninit, hnew_uninit]
          ir_alloca_reclaim (ab 0 + 0x1bc8#64), 8
          ir_alloca_reclaim (ab 0 + 0x1bd0#64), 8
          have hpa_nc : B.nextChunkPhys ≤ pa6 := by
            rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]] at hpa6; omega
          have hsa_nc : B.nextChunkSlots ≤ sa6 := by
            rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]] at hsa6; omega
          have hwf_enc0 : ∃ len, len ≤ 1152 ∧ CryptoVerification.SpqrV1Sync.SendTotal.EncWF len enc0 :=
            encWF_of_encodeBytes_ok henc (by simp [hhdr_len, hmac_len]) (by simp [hhdr_len, hmac_len])
          refine VDec.IR.IRReaches.conseq (by sep_perm)
            (b41_to_b50 pl m F K B abortPre callocStack ab retQ dqLog
              uc' enc0 enc1 chunk hwf_enc0 hnc
              macCap macPtr newHdrPtr sretPtr (BitVec.zeroExtend 64 64#32)
              hmac_nz hmacVec.2.1 hmacVec.2.2.1 hnew_nz
              pa6 sa6 hpa_nc hsa_nc hab_al hab_bnd _ fun pa7 sa7 hpa7 hsa7 => ?_)
          have hpa7_le : pa4 - (reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys) ≤ pa7 := by
            rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]] at hpa6; omega
          have hsa7_le : sa4 - (reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots) ≤ sa7 := by
            rw [show (hdr ++ mac).length = 96 by simp [hhdr_len, hmac_len]] at hsa6; omega
          exact VDec.IR.IRReaches.conseq (by sep_perm) (hk pa7 sa7 hpa7_le hsa7_le)
      · exact Or.inl ⟨ab 0 + 0x1be0#64, newHdrPtr, .full, hdr ++ mac, .ok enc0, pa5, sa5, rfl⟩
      · exact ⟨rfl, rfl, by simp [hhdr_len, hmac_len], henc, hab_1be0_al, hab_1be0_400,
          by simp [hhdr_len, hmac_len], by simp [hhdr_len, hmac_len]; omega, hpa_enc, hsa_enc⟩
    · exact ⟨.full, mac, rfl⟩
    · exact ⟨by rw [hmac_len]; rfl, by bv_omega, by have := hmacVec.2.2.2; have := hmacVec.1; rw [show (32#64 : BitVec 64).toNat = 32 from rfl]; omega⟩
  · exact ⟨ab 0 + 0x1bc0#64, 64, hdr, pa4, sa4, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Complete VDec proof of the `States::KeysUnsampled` arm (`B7 -> B50`), parametric over `hk`. -/
theorem b7_arm_keysUnsampled_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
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
    (sretPtr : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0)
    (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - keysUnsampledArmPhys B ≤ pa' → sa - keysUnsampledArmSlots B ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := s.uc.auth,
                  ek := (K.fromSeed letSeed).2.1.toList, dk := (K.fromSeed letSeed).2.2.toList },
          sending_hdr := enc1 }
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 s.uc.epoch, .i64 1#64, .i64 3#64, .i64 sretPtr, .i64 vecNoneNicheWord, .i64 x27]
        (MsgSlotAt0c00 (ab 0) s.uc.epoch 1#64 { epoch := s.uc.epoch, payload := .hdr chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord x27 none ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.keysSampled s') ∗
         ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
         ptsTo nextPtr dqTape (tape.take (min tape.length 64)) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 64)) (tape.drop (min tape.length 64)) ∗
         ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ 7
      [.i64 sretPtr]
      (ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       StatesOwn m.Block (ab 0 + 0x950#64) .full (.keysUnsampled s) ∗
       ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗
       ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) := by
  let hdr := (K.fromSeed letSeed).1.toList
  let ek := (K.fromSeed letSeed).2.1.toList
  let dk := (K.fromSeed letSeed).2.2.toList
  have hhdr_len : hdr.length = 64 := (K.fromSeed letSeed).1.2
  have hek_len : ek.length = 1152 := (K.fromSeed letSeed).2.1.2
  have hdk_len : dk.length = 2400 := (K.fromSeed letSeed).2.2.2
  have hdk_eq : dk = (K.keyPair letSeed).toList := congrArg List.Vector.toList (MlKem.fromSeed_dk K letSeed)
  have hab_1d70_64 : (ab 0 + 0x1d70#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hab_1060_64 : (ab 0 + 0x1060#64).toNat + 64 ≤ 2 ^ 64 := by bv_omega
  have hab_1260_1152 : (ab 0 + 0x1260#64 + 1152#64).toNat + 1152 ≤ 2 ^ 64 := by bv_omega
  have hab_1260_2400 : (ab 0 + 0x1260#64).toNat + 2400 ≤ 2 ^ 64 := by bv_omega
  have hab_12e0_24 : (ab 0 + 0x12e0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hab_12e0_al : (ab 0 + 0x12e0#64).toNat % 8 = 0 := by bv_omega
  have hab_1be0_48 : (ab 0 + 0x1be0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hab_1be0_al : (ab 0 + 0x1be0#64).toNat % 8 = 0 := by bv_omega
  have hab_1be0_400 : (ab 0 + 0x1be0#64).toNat + 400 ≤ 2 ^ 64 := by bv_omega
  -- Unpack StatesOwn (.keysUnsampled s) at 0x950
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn]
  ir_exists tail864; ir_pure_left ⟨_, htail864⟩; ir_pure_left huc_bd
  ir_sep_rw [show ptsToU64 (ab 0 + 0x950#64 + 8#64 + 0x30#64) .full s.uc.epoch =
    ptsToU64 (ab 0 + 0x988#64) .full s.uc.epoch by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]
  ir_sep_rw [authenticatorOwn_to_chunks m.Block (ab 0 + 0x950#64 + 8#64) s.uc.auth]
  ir_exists cap0; ir_exists ptr0; ir_exists cap1; ir_exists ptr1
  dsimp only [AuthHdrChunks]
  ir_pure_left ⟨_, ha0, ha1, ha2⟩
  let a0 := leBytes64 (BitVec.ofNat 64 cap0) ++ leBytes64 ptr0
  let a1 := leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++ leBytes64 (BitVec.ofNat 64 cap1)
  let a2 := leBytes64 ptr1 ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)
  -- Split scratch 0xcf0..0x1f20 into needed regions
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xcf0#64) (ab 0 + 0xde0#64) (0xde0 - 0xcf0) (0x1f20 - 0xde0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xde0#64) (ab 0 + 0xfd8#64) 0x1f8 (0x1f20 - 0xfd8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xfd8#64) (ab 0 + 0xfe0#64) 8 (0x1f20 - 0xfe0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xfe0#64) (ab 0 + 0xff0#64) 16 (0x1f20 - 0xff0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1058#64) 0x68 (0x1f20 - 0x1058) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1058#64) (ab 0 + 0x1060#64) 8 (0x1f20 - 0x1060) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x10a0#64) 64 (0x1f20 - 0x10a0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x10a0#64) (ab 0 + 0x1260#64) (0x1260 - 0x10a0) (0x1f20 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1bc0#64) 2400 (0x1f20 - 0x1bc0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bc0#64) (ab 0 + 0x1be0#64) 32 (0x1f20 - 0x1be0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1c18#64) 56 (0x1f20 - 0x1c18) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1c18#64) (ab 0 + 0x1d70#64) (0x1d70 - 0x1c18) (0x1f20 - 0x1d70) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d70#64) (ab 0 + 0x1db0#64) 64 (0x1f20 - 0x1db0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1db0#64) (ab 0 + 0x1f00#64) (0x190 - 64) (0x1f20 - 0x1f00) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  -- Sub-split 0x1be0 (56B) -> 16+16+16+8, 0x1d70 (64B) -> 4x16, 0x1060 (64B) -> 4x16
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1bf0#64) 16 40 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bf0#64) (ab 0 + 0x1c00#64) 16 24 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1c00#64) (ab 0 + 0x1c10#64) 16 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d70#64) (ab 0 + 0x1d80#64) 16 48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d80#64) (ab 0 + 0x1d90#64) 16 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d90#64) (ab 0 + 0x1da0#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) 16 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1080#64) (ab 0 + 0x1090#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  -- B7: copy auth/epoch, zero 0x1d70..0x1db0, call coins_fill (30)
  ir_enter; ir_steps
  ir_sep_rw [z64_join (ab 0 + 0x1d70#64) (by bv_omega)]
  ir_call (coinsFillSpec pl dqTape (ab 0 + 0x1d70#64) nextPtr (List.replicate 64 0#8) tape)
  · -- Copy 64B seed 0x1d70 -> 0x1060, call from_seed (10), pk1 (8), shim (3), alloc(64) (0)
    have hseed_len : (coinsDraw tape 64).1.length = 64 := coinsDraw_fst_length tape 64
    ir_sep_rw [split_64_4x16 (ab 0 + 0x1d70#64) (coinsDraw tape 64).1 hseed_len (by bv_omega)]
    ir_steps
    rw [q16_roundtrip (by simp [hseed_len]), q16_roundtrip (by simp [hseed_len]),
        q16_roundtrip (by simp [hseed_len]), q16_roundtrip (by simp [hseed_len])]
    ir_sep_rw [join_64_4x16 (ab 0 + 0x1060#64) (coinsDraw tape 64).1 hseed_len (by bv_omega)]
    ir_sep_rw [show ptsTo (ab 0 + 0x1060#64) .full (coinsDraw tape 64).1 =
      ptsTo (ab 0 + 0x1060#64) .full letSeed.toList by rw [hletSeed]; rfl]
    ir_alloca_reclaim (ab 0 + 0x1d70#64), 16
    ir_alloca_reclaim (ab 0 + 0x1d80#64), 16
    ir_alloca_reclaim (ab 0 + 0x1d90#64), 16
    ir_alloca_reclaim (ab 0 + 0x1da0#64), 16
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1d80#64) 16 16 (by bv_omega) (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1d90#64) 32 16 (by bv_omega) (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1da0#64) 48 16 (by bv_omega) (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1db0#64) 64 (0x190 - 64) (by bv_omega) (by decide)]
    ir_call (VDec.Lift.abiCallSpecSret 1 0 (mlkemFromSeedCallSpec K (ab 0 + 0x1060#64) (ab 0 + 0x1260#64) .full letSeed B.mlkemFromSeedStack))
    · ir_sep_rw [show ptsTo (ab 0 + 0x1060#64) .full letSeed.toList =
        ptsTo (ab 0 + 0x1060#64) .full (coinsDraw tape 64).1 by rw [hletSeed]; rfl]
      ir_alloca_reclaim (ab 0 + 0x1060#64), 64
      ir_steps
      ir_call mlkemPk1Spec
      · ir_pure_left hpk1; ir_steps
        ir_call rustNoAllocShimSpec
        · ir_steps
          have hpa1_ok : mallocPhysCost 64 ≤ pa := by unfold keysUnsampledArmPhys at hpa; omega
          have hsa1_ok : mallocSlotsCost 64 ≤ sa := by unfold keysUnsampledArmSlots at hsa; omega
          ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
          · revert r0; intro hdrPtr; ir_pure_left ⟨hhdr_nz, hhdr_al, _, hhdr_bd⟩
            ir_steps; ir_branch_bv hhdr_z
            · exfalso; exact hhdr_nz (of_decide_eq_true hhdr_z)
            · -- B8: copy 64B hdr -> hdrPtr, call pk2 (9), shim (3), alloc(0x480) (0)
              ir_sep_rw [kp_split_parts K letSeed (ab 0 + 0x1260#64) (by bv_omega)]
              ir_sep_rw [split_64_4x16 (ab 0 + 0x1260#64 + 0x900#64) hdr hhdr_len (by bv_omega)]
              ir_sep_rw [ptsToUninit_split_at hdrPtr (hdrPtr + 16#64) 16 48 rfl (by decide)]
              ir_sep_rw [ptsToUninit_split_at (hdrPtr + 16#64) (hdrPtr + 32#64) 16 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              ir_sep_rw [ptsToUninit_split_at (hdrPtr + 32#64) (hdrPtr + 48#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              rw [hpk1]; ir_enter; ir_steps
              rw [q16_roundtrip (by simp [hhdr_len]), q16_roundtrip (by simp [hhdr_len]),
                  q16_roundtrip (by simp [hhdr_len]), q16_roundtrip (by simp [hhdr_len])]
              ir_sep_rw [join_64_4x16 hdrPtr hdr hhdr_len (by bv_omega)]
              ir_sep_rw [join_64_4x16 (ab 0 + 0x1260#64 + 0x900#64) hdr hhdr_len (by bv_omega)]
              ir_call mlkemPk2Spec
              · ir_pure_left hpk2; ir_steps
                ir_call rustNoAllocShimSpec
                · ir_steps
                  have hpa2_ok : mallocPhysCost 1152 ≤ pa - mallocPhysCost 64 := by unfold keysUnsampledArmPhys at hpa; omega
                  have hsa2_ok : mallocSlotsCost 1152 ≤ sa - mallocSlotsCost 64 := by unfold keysUnsampledArmSlots at hsa; omega
                  ir_call (rdlAllocSpec m.Heap m.Block (pa - mallocPhysCost 64) (sa - mallocSlotsCost 64) m.mallocStackNeed)
                  · revert r0; intro ekPtr; ir_pure_left ⟨hek_nz, hek_al, _, hek_bd⟩
                    ir_steps; ir_branch_bv hek_z
                    · exfalso; exact hek_nz (of_decide_eq_true hek_z)
                    · -- B9: memcpy ek (0x480), shim (3), alloc(0x960) (0)
                      rw [hpk2]; ir_enter
                      ir_call (memcpyUninitSpec .full ek)
                      · ir_sep_rw [(kp_split_parts K letSeed (ab 0 + 0x1260#64) (by bv_omega)).symm]
                        ir_call rustNoAllocShimSpec
                        · ir_steps
                          have hpa3_ok : mallocPhysCost 2400 ≤ pa - mallocPhysCost 64 - mallocPhysCost 1152 := by
                            unfold keysUnsampledArmPhys at hpa; omega
                          have hsa3_ok : mallocSlotsCost 2400 ≤ sa - mallocSlotsCost 64 - mallocSlotsCost 1152 := by
                            unfold keysUnsampledArmSlots at hsa; omega
                          ir_call (rdlAllocSpec m.Heap m.Block (pa - mallocPhysCost 64 - mallocPhysCost 1152)
                            (sa - mallocSlotsCost 64 - mallocSlotsCost 1152) m.mallocStackNeed)
                          · revert r0; intro dkPtr; ir_pure_left ⟨hdk_nz, hdk_al, _, hdk_bd⟩
                            ir_steps; ir_branch_bv hdk_z
                            · exfalso; exact hdk_nz (of_decide_eq_true hdk_z)
                            · -- B10: memcpy dk (0x960), mac_hdr (14), pack UnchunkedHeaderSentOwn + hdr Vec -> B507
                              ir_enter; ir_steps
                              ir_call (memcpyUninitSpec .full (K.keyPair letSeed).toList)
                              · ir_sep_rw [show ptsTo (ab 0 + 0x1260#64) .full (K.keyPair letSeed).toList ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 2400 by
                                  have h := AtomSep.ptsTo_uninit_of_full (ab 0 + 0x1260#64) (K.keyPair letSeed).toList
                                  have hlen : (K.keyPair letSeed).toList.length = 2400 := by rw [← hdk_eq, hdk_len]
                                  rwa [hlen] at h]
                                -- Split 0x1260 (2400B) for B10 scratch + mac_hdr sret (0x12e0..0x12f8) + B41 chunk sret (0x1458)
                                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x12e0#64) 0x80 (2400 - 0x80) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12e0#64) (ab 0 + 0x12f8#64) 24 (2400 - 0x98) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                -- Split AuthHeapOwn into 2 half-shares; assemble AuthenticatorOwn (dq/2) at 0x1be0 for mac_hdr
                                rw [q16_roundtrip ha0, q16_roundtrip ha1, q16_roundtrip ha2]
                                have hauth_1be0 : (ptsTo (ab 0 + 0x1be0#64) .full a0 ∗ ptsTo (ab 0 + 0x1bf0#64) .full a1 ∗
                                    ptsTo (ab 0 + 0x1c00#64) .full a2 ∗ AuthHeapOwn m.Block s.uc.auth cap0 ptr0 cap1 ptr1) ⊢
                                    AuthenticatorOwn m.Block (ab 0 + 0x1be0#64) (.own AtomSep.Qp.full.div2) s.uc.auth ∗
                                    (VecU8HalfFrame m.Block (ab 0 + 0x1be0#64) cap0 ptr0 s.uc.auth.rootKey ∗
                                     VecU8HalfFrame m.Block (ab 0 + 0x1be0#64 + 24#64) cap1 ptr1 s.uc.auth.macKey) := by
                                  have h1 := authenticatorOwn_half_split m.Block (ab 0 + 0x1be0#64) s.uc.auth cap0 ptr0 cap1 ptr1 (by bv_omega)
                                  dsimp only [AuthHdrChunks] at h1
                                  rw [show ab 0 + 0x1be0#64 + 16#64 = ab 0 + 0x1bf0#64 by bv_omega,
                                      show ab 0 + 0x1be0#64 + 32#64 = ab 0 + 0x1c00#64 by bv_omega] at h1
                                  exact h1
                                ir_sep_rw [hauth_1be0]
                                ir_steps
                                let pa3 := pa - mallocPhysCost 64 - mallocPhysCost 1152 - mallocPhysCost 2400
                                let sa3 := sa - mallocSlotsCost 64 - mallocSlotsCost 1152 - mallocSlotsCost 2400
                                have hpa_mac : B.authMacHdrPhys ≤ pa3 := by unfold keysUnsampledArmPhys at hpa; dsimp [pa3]; omega
                                have hsa_mac : B.authMacHdrSlots ≤ sa3 := by unfold keysUnsampledArmSlots at hsa; dsimp [sa3]; omega
                                ir_call (VDec.Lift.abiCallSpecSret 4 0 (authMacHdrCallSpec F m.Heap m.Block
                                  (ab 0 + 0x1be0#64) hdrPtr (ab 0 + 0x12e0#64) (.own AtomSep.Qp.full.div2) .full
                                  s.uc.auth s.uc.epoch hdr mac pa3 sa3 B.authMacHdrPhys B.authMacHdrSlots B.authMacHdrStack))
                                · ir_exists pa4; ir_exists sa4; ir_pure_left ⟨hpa4, hsa4⟩
                                  -- Rejoin AuthHeapOwn at 0x1be0 and reclaim 0x1be0..0x1c18
                                  have hrejoin := authenticatorOwn_half_rejoin m.Block (ab 0 + 0x1be0#64) s.uc.auth cap0 ptr0 cap1 ptr1
                                  dsimp only [AuthHdrChunks] at hrejoin
                                  ir_sep_rw [hrejoin]
                                  ir_alloca_reclaim (ab 0 + 0x1be0#64), 16
                                  ir_alloca_reclaim (ab 0 + 0x1be0#64 + 16#64), 16
                                  ir_alloca_reclaim (ab 0 + 0x1be0#64 + 32#64), 16
                                  ir_alloca_reclaim (ab 0 + 0x1c10#64), 8
                                  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1be0#64 + 16#64) 16 16 rfl (by decide)]
                                  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1be0#64 + 32#64) 32 16 rfl (by decide)]
                                  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1c10#64) 48 8 (by bv_omega) (by decide)]
                                  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1c18#64) 56 (0x1d70 - 0x1c18) (by bv_omega) (by decide)]
                                  -- Unpack SpqrByteVecOwn mac at 0x12e0..0x12f8
                                  dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                                  ir_exists macCap; ir_exists macPtr; ir_pure_left hmacVec
                                  -- Split 0x1260..0x12e0, 0xff0..0x1058, 0x1bc0..0x1be0 for B10 stores
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) 16 112 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1270#64) (ab 0 + 0x1280#64) 16 96 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1280#64) (ab 0 + 0x1290#64) 16 80 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1290#64) (ab 0 + 0x1298#64) 8 72 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1298#64) (ab 0 + 0x12a0#64) 8 64 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12a0#64) (ab 0 + 0x12b0#64) 16 48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12b0#64) (ab 0 + 0x12b8#64) 8 40 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12b8#64) (ab 0 + 0x12c0#64) 8 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12c0#64) (ab 0 + 0x12c8#64) 8 24 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12c8#64) (ab 0 + 0x12d0#64) 8 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x12d0#64) (ab 0 + 0x12d8#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1000#64) 16 0x58 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1000#64) (ab 0 + 0x1010#64) 16 0x48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1010#64) (ab 0 + 0x1020#64) 16 0x38 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1020#64) (ab 0 + 0x1030#64) 16 0x28 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1030#64) (ab 0 + 0x1040#64) 16 0x18 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1040#64) (ab 0 + 0x1050#64) 16 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bc0#64) (ab 0 + 0x1bd0#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bd0#64) (ab 0 + 0x1bd8#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  have hc16_bytes : libsignal_cli_ratchet_cst16_off20Atom.bytes =
                                      leBytes64 0x480#64 ++ leBytes64 0x960#64 := by decide
                                  ir_sep_rw [show ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes =
                                    ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 (leBytes64 0x480#64 ++ leBytes64 0x960#64) by rw [hc16_bytes]]
                                  -- Step through B10 stores and pairs
                                  ir_steps
                                  rw [cliSpqrSendCallees_symAddr_63]
                                  ir_steps
                                  -- B10 branch: mac.length (= 32) > 64 - 64 (= 0), .HI = true -> B507
                                  rw [hmac_len, w64_append_word128]
                                  ir_branch_bv hhi
                                  · -- B507: call ratchetDoReserveAtom (44) on 0x1bc0 (oldCap=64, len=64, add=32 -> newCap=128)
                                    ir_sep_rw [show ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 (leBytes64 0x480#64 ++ leBytes64 0x960#64) =
                                      ptsTo (pl.atomAddr libsignal_cli_ratchet_cst16_off20Atom.id) dqC16 libsignal_cli_ratchet_cst16_off20Atom.bytes by rw [hc16_bytes]]
                                    -- First reclaim dead 0x950..0xcf0, 0x1260..0x12f8
                                    ir_alloca_reclaim (ab 0 + 0x950#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64 + 16#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64 + 32#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x988#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x950#64 + 0x40#64), 864
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64) 8 16 rfl (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64 + 16#64) 24 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64 + 32#64) 40 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x988#64) 56 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 0x40#64) 0x40 864 rfl (by decide)]
                                    ir_alloca_reclaim (ab 0 + 0x1260#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x1270#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x1280#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x1290#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x12a0#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x12b0#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x12c0#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x12c8#64), 16
                                    ir_alloca_reclaim (ab 0 + 0x12d8#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x12e0#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x12e0#64 + 8#64), 8
                                    ir_alloca_reclaim (ab 0 + 0x12e0#64 + 16#64), 8
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) 16 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1280#64) 32 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1290#64) 48 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12a0#64) 64 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12b0#64) 80 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12c0#64) 96 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12c8#64) 104 16 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12d8#64) 120 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12e0#64) 0x80 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12e0#64 + 8#64) 0x88 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12e0#64 + 16#64) 0x90 8 (by bv_omega) (by decide)]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12f8#64) 0x98 (2400 - 0x98) (by bv_omega) (by decide)]
                                    -- Pack RustVecU8CapOwn at 0x1bc0 for hdr (cap=64, len=64)
                                    have hhdr_vec : (ptsTo (ab 0 + 0x1bc0#64) .full (leBytes128 (hdrPtr ++ BitVec.zeroExtend 64 64#32)) ∗
                                        ptsToU64 (ab 0 + 0x1bd0#64) .full (BitVec.zeroExtend 64 64#32) ∗
                                        ptsTo hdrPtr .full hdr ∗ m.Block hdrPtr (BitVec.zeroExtend 64 64#32).toNat) ⊢
                                        RustVecU8CapOwn m.Block (ab 0 + 0x1bc0#64) .full 64 hdr := by
                                      have hpair := ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bc0#64 + 8#64) 64#64 hdrPtr rfl (by bv_omega)
                                      have hz64 : BitVec.zeroExtend 64 64#32 = 64#64 := rfl
                                      rw [hz64, show (64#64 : BitVec 64).toNat = 64 from rfl, AtomSep.Pure.leBytes128_append, ← hpair]
                                      unfold RustVecU8CapOwn
                                      refine Entails.trans ?_ (sepExists_intro _ hdrPtr)
                                      refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hhdr_nz, by bv_omega⟩ ?_
                                      simp only [show (64 : Nat) ≠ 0 by decide, ite_false, ite_true, hhdr_len, Nat.sub_self,
                                        AtomSep.ptsToUninit_zero, show ab 0 + 0x1bc0#64 + 16#64 = ab 0 + 0x1bd0#64 by bv_omega]
                                      sep_perm
                                    ir_sep_rw [hhdr_vec]
                                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x10a0#64) 64 (0x1260 - 0x10a0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                    have huc_0ff0 := pack_uc_headerSent_0ff0 (F := F) m.Block (ab 0) hab_bnd
                                      s.uc.auth cap0 ptr0 cap1 ptr1 ek dk ekPtr dkPtr s.uc.epoch
                                      hek_len hdk_len hek_nz (by simpa [BitVec.zeroExtend] using hek_bd)
                                      hdk_nz (by simpa [BitVec.zeroExtend] using hdk_bd)
                                    rw [hdk_eq] at huc_0ff0
                                    dsimp only at huc_0ff0
                                    ir_sep_rw [huc_0ff0]
                                    ir_alloca_reclaim (ab 0 + 0xfd8#64), 8
                                    have hmac_nz : macCap ≠ 0 := by intro h; have := hmacVec.2.1; rw [hmac_len, h] at this; omega
                                    simp only [hmac_nz, ite_false]
                                    have hpa4_b507 : reallocPhysCost 128 + B.encodeBytesPhys 96 + B.nextChunkPhys ≤ pa4 := by
                                      unfold keysUnsampledArmPhys at hpa; dsimp [pa3] at hpa4; omega
                                    have hsa4_b507 : reallocSlotsCost 128 + B.encodeBytesSlots 96 + B.nextChunkSlots ≤ sa4 := by
                                      unfold keysUnsampledArmSlots at hsa; dsimp [sa3] at hsa4; omega
                                    refine VDec.IR.IRReaches.conseq (by simp only [ite_true]; rw [← hdk_eq]; sep_perm)
                                      (b507_to_b50 pl m F K B abortPre callocStack ab retQ dqLog
                                        { epoch := s.uc.epoch, auth := s.uc.auth, ek := ek, dk := dk }
                                        hdr mac hhdr_len hmac_len enc0 enc1 chunk henc hnc
                                        macCap macPtr sretPtr hmacVec.2 pa4 sa4 hpa4_b507 hsa4_b507
                                        hab_al hab_bnd _ fun pa7 sa7 hpa7 hsa7 => ?_)
                                    have hpa7_le : pa - keysUnsampledArmPhys B ≤ pa7 := by
                                      unfold keysUnsampledArmPhys; dsimp [pa3] at hpa4; omega
                                    have hsa7_le : sa - keysUnsampledArmSlots B ≤ sa7 := by
                                      unfold keysUnsampledArmSlots; dsimp [sa3] at hsa4; omega
                                    refine VDec.IR.IRReaches.conseq ?_ (hk pa7 sa7 (BitVec.zeroExtend 64 64#32) hpa7_le hsa7_le)
                                    refine Entails.trans (by sep_perm : _ ⊢
                                      (ptsToUninit (ab 0 + 0x950#64) (64 + 864) ∗
                                       ptsToUninit (ab 0 + 0xcf0#64) (0xde0 - 0xcf0) ∗
                                       ptsToUninit (ab 0 + 0xde0#64) 0x1f8 ∗
                                       ptsToUninit (ab 0 + 0xfd8#64) 8 ∗
                                       ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                       ptsToUninit (ab 0 + 0xff0#64) 0x68 ∗
                                       ptsToUninit (ab 0 + 0x1058#64) 8 ∗
                                       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                       ptsToUninit (ab 0 + 0x1260#64) 2400 ∗
                                       ptsToUninit (ab 0 + 0x1bc0#64) 8 ∗
                                       ptsToUninit (ab 0 + 0x1bc8#64) 8 ∗
                                       ptsToUninit (ab 0 + 0x1bd0#64) 8 ∗
                                       ptsToUninit (ab 0 + 0x1bd8#64) 8 ∗
                                       ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                       ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
                                       ptsToUninit (ab 0 + 0x1f00#64) (0x1f20 - 0x1f00)) ∗ _) ?_
                                    refine Entails.trans (sepConj_mono_left _ (merge_ku_scratch (ab 0))) ?_
                                    simp only [List.length_replicate]; sep_cancel
                                  · exfalso
                                    rw [AtomSep.Pure.leBytes128_append, List.take_left' (by decide),
                                      AtomSep.Pure.word64OfBytesLE_leBytes64] at hhi
                                    revert hhi; decide
                                · exact ⟨ab 0 + 0x1be0#64, hdrPtr, ab 0 + 0x12e0#64, .own AtomSep.Qp.full.div2, .full,
                                    s.uc.auth, s.uc.epoch, hdr, mac, pa3, sa3, hhdr_len, rfl⟩
                                · exact ⟨rfl, rfl, rfl, by rw [hhdr_len]; rfl, rfl, hmac, hab_1be0_al, hab_1be0_48,
                                    by rw [hhdr_len]; simpa [BitVec.zeroExtend] using hhdr_bd, hab_12e0_al, hab_12e0_24, by rw [hhdr_len]; unfold MAX_MALLOC_REQ; decide,
                                    hpa_mac, hsa_mac⟩
                              · exact ⟨.full, (K.keyPair letSeed).toList, rfl⟩
                              · exact ⟨by rw [← hdk_eq, hdk_len]; rfl, by simpa [BitVec.zeroExtend] using hdk_bd, hab_1260_2400⟩
                          · exact ⟨pa - mallocPhysCost 64 - mallocPhysCost 1152, sa - mallocSlotsCost 64 - mallocSlotsCost 1152, rfl⟩
                          · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                        · rfl
                      · exact ⟨.full, ek, rfl⟩
                  · exact ⟨pa - mallocPhysCost 64, sa - mallocSlotsCost 64, rfl⟩
                  · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
                · rfl
              · rfl
          · exact ⟨pa, sa, rfl⟩
          · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
        · rfl
      · rfl
    · exact ⟨ab 0 + 0x1060#64, ab 0 + 0x1260#64, .full, letSeed, rfl⟩
    · exact ⟨rfl, rfl, hterm, hab_1060_64, hab_1260_2400⟩
  · exact Or.inr ⟨dqTape, ab 0 + 0x1d70#64, nextPtr, List.replicate 64 0#8, tape, rfl⟩
  · exact ⟨rfl, by decide, by simpa [List.length_replicate] using hab_1d70_64⟩

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmKU
