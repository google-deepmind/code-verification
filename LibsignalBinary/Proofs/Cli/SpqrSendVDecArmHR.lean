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
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Spqr.Gf16Accel
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers
import LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
import GeneratedLean.VDec.CliSpqrSendDecomp

/-!
# VDec `States::HeaderReceived` Arm (`B23..B32 -> B33 -> B50`) (`Cli.SpqrSendVDecArmHR`)

Proves the `States::HeaderReceived` arm (`B23 -> B33 -> B50`) of
`GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendIR`, parametric over the `B50` continuation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Authenticator EpochSecret States
  sckaKeyInfoPrefix u64ToBeBytes spqrPolyApi spqrAuthApi spqrHkdfWith
)
open LibsignalBinary.Generated.Cli (cst32_off0Atom)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length coinsFillSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn ChunkOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn PolyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  hkdfToVecCallSpec authUpdateCallSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost mlkemEncaps1CallSpec MlkemEncaps1OutOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sckaKeyInfoAtom
  PolyEncoderEncodeResTag64Own
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec
  relocatable_polyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyDecoderOwn relocatable_authenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn PolyEncoderBodyOwn relocatable_polyEncoderBodyOwn
  relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (
  AuthHdrChunks AuthHeapOwn authenticatorOwn_to_chunks authenticatorOwn_of_chunks
  leBytes64_rev64_eq_u64ToBeBytes
)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedArmPhys headerReceivedArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendCallees cliSpqrSendCalleesWithMlKem irReaches_cliSpqrSend_to_withMlKem
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 b33_ct1_sampled_join_ok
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
    ptsTo p .full bs = (ptsTo p .full (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) .full (bs.drop n0)) := by
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rw [List.take_append_drop] at h
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

private theorem ptsTo_split2_dq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n0 n1 : Nat)
    (hlen : bs.length = n0 + n1) (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    ptsTo p dq bs = (ptsTo p dq (bs.take n0) ∗ ptsTo (p + BitVec.ofNat 64 n0) dq (bs.drop n0)) := by
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n0) (bs2 := bs.drop n0)
    (by simp [hlen]; omega)
  rw [List.take_append_drop] at h
  rwa [show (bs.take n0).length = n0 by simp [hlen]] at h

private theorem ptsTo_join2 (p q : BitVec 64) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p .full b0 ∗ ptsTo q .full b1) = ptsTo p .full (b0 ++ b1) := by
  subst hq
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

private theorem ptsTo_join2_dq (p q : BitVec 64) (dq : Dfrac) (b0 b1 : List (BitVec 8)) (n0 n1 : Nat)
    (hq : p + BitVec.ofNat 64 n0 = q) (h0 : b0.length = n0) (h1 : b1.length = n1)
    (hbnd : p.toNat + (n0 + n1) ≤ 2 ^ 64) :
    (ptsTo p dq b0 ∗ ptsTo q dq b1) = ptsTo p dq (b0 ++ b1) := by
  subst hq
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; omega)
  rw [h0] at h; exact h.symm

private theorem q16_roundtrip {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp [h]

private theorem w64_roundtrip {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]; simp [h]

private theorem ptsToU64_pair_eq_ptsTo16 (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) = ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) := by
  unfold ptsToU64
  exact ptsTo_join2 p q (leBytes64 v0) (leBytes64 v1) 8 8 hq (by simp [leBytes64]) (by simp [leBytes64]) hbnd

private theorem ptsTo16_eq_ptsToU64_pair (p q : BitVec 64) (v0 v1 : BitVec 64)
    (hq : p + 8#64 = q) (hbnd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (leBytes64 v0 ++ leBytes64 v1) = (ptsToU64 p .full v0 ∗ ptsToU64 q .full v1) :=
  (ptsToU64_pair_eq_ptsTo16 p q v0 v1 hq hbnd).symm

private theorem z32_join (p : BitVec 64) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128)) =
    ptsTo p .full (List.replicate 32 0#8) := by
  have j1 := ptsTo_join2 p (p + 16#64) (leBytes128 0#128) (leBytes128 0#128) 16 16 rfl (by decide) (by decide) (by omega)
  rw [j1]; rfl

private theorem split_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 p bs 16 16 (by omega) hbnd

private theorem join_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs := by
  have h := ptsTo_join2 p (p + 16#64) (bs.take 16) (bs.drop 16) 16 16 rfl (by simp [hlen]) (by simp [hlen]) hbnd
  rwa [List.take_append_drop] at h

private theorem chunk_idx_ext (idx : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 idx) = idx := by bv_omega

private theorem ncExtraPre_intro (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (B : CliSpqrSendBudgets) {pa sa : Nat}
    (hp : B.nextChunkPhys ≤ pa) (hs : B.nextChunkSlots ≤ sa) :
    (SpqrOnceStorageInv pl ∗ heap pa sa) ⊢ NextChunkExtraPre pl heap B pa sa :=
  pure_sepConj_intro_left ⟨hp, hs⟩ Entails.rfl

private theorem cliSpqrSendCallees_symAddr_64 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 64 =
      pl.atomAddr sckaKeyInfoAtom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, sckaKeyInfoAtom,
    LibsignalBinary.Generated.Cli.lanon_0e93aae8a0e82aa84a1b3de7af9ca450_29Atom]

private theorem even_or_one (x : BitVec 64) (heven : x.toNat % 2 = 0) :
    (x ||| 1#64) = x + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add]
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  have hlt : x.toNat < 2 ^ 64 := x.isLt
  have hlt1 : x.toNat + 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1]
  have hx2 : x.toNat = 2 * (x.toNat / 2) := by omega
  rw [hx2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    rw [show 2 * (x.toNat / 2) % 2 = 0 by omega, show (2 * (x.toNat / 2) + 1) % 2 = 1 by omega]
    decide
  | succ k =>
    simp only [Nat.testBit_succ, show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega,
      show (2 * (x.toNat / 2) + 1) / 2 = x.toNat / 2 by omega,
      show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]

private theorem cliSpqrSendCallees_symAddr_65 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 65 =
      pl.atomAddr cst32_off0Atom.id := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, cst32_off0Atom]

private theorem cliSpqrSendCallees_symAddr_66 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack).symAddr 66 =
      pl.symAddr maxLogLevelFilterSym := by
  simp [cliSpqrSendCalleesWithMlKem, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    GeneratedLean.VDec.CliSpqrSendDecomp.cliSpqrSendMachCFG, maxLogLevelFilterSym]

private theorem scka_prefix_eq : sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by
  decide

private theorem cst32_0_eq : cst32_off0Atom.bytes = List.replicate 32 0#8 := by
  decide

private theorem scka_len_eq : sckaKeyInfoAtom.bytes.length = 33 := by
  decide

private theorem polyEncoderTag64Own_split_tag (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (ptsToU64 ptr .full tag64 ∗ rest ⊢ PolyEncoderTag64Own block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
  cases hs : enc.s with
  | points pts =>
    unfold PolyEncoderTag64Own; simp only [hs]
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine Entails.trans ?_ (sepExists_intro _
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ pts.length = 16⌝ ∗
        SpqrSendDefs.PointSliceOwn block (ptr + 8#64) .full pts ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1))
    refine pure_sepConj_intro_left ⟨rfl, ?_⟩ ?_
    · rw [sepExists_sepConj_right]; apply sepExists_elim; intro pad1
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ pts.length = 16⌝ ∗ _) (pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_)
      refine pure_sepConj_intro_left ⟨h1, h2⟩ ?_
      sep_cancel
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜pts.length = 16⌝ ∗ _) (pure_sepConj_elim_left fun h3 => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full 0#64 ∗ _) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ (by sep_perm)
  | polys polys =>
    unfold PolyEncoderTag64Own; simp only [hs]
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    refine Entails.trans ?_ (sepExists_intro _
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ polys.length = 16⌝ ∗
        SpqrSendDefs.PolySliceOwn block (ptr + 8#64) .full polys ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗
        ptsTo (ptr + 0x18c#64) .full pad1))
    refine pure_sepConj_intro_left ⟨rfl, ?_⟩ ?_
    · rw [sepExists_sepConj_right]; apply sepExists_elim; intro pad1
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4 ∧ polys.length = 16⌝ ∗ _) (pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_)
      refine pure_sepConj_intro_left ⟨h1, h2⟩ ?_
      sep_cancel
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩
      refine Entails.trans (by sep_perm : _ ⊢ ⌜polys.length = 16⌝ ∗ _) (pure_sepConj_elim_left fun h3 => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full 1#64 ∗ _) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ (by sep_perm)

private theorem polyEncoderTag64Own_eq_tag_and_body (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ptsToU64 ptr .full (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
      PolyEncoderBodyOwn block (ptr + 8#64) .full enc := by
  cases hs : enc.s <;> {
    unfold PolyEncoderTag64Own PolyEncoderBodyOwn
    simp only [hs]
    apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; rintro ⟨h1, h2⟩
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full _ ∗ _) (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ pad1)
    refine pure_sepConj_intro_left ⟨by bv_omega, h2⟩ ?_
    rw [show ptr + 8#64 + 0x180#64 = ptr + 0x188#64 by bv_omega,
        show ptr + 8#64 + 0x184#64 = ptr + 0x18c#64 by bv_omega]
    sep_perm
  }

private theorem ct1Sampled_tagWord_eq {F : ShaCompress}
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    statesTagWord (.ct1Sampled s') = (match s'.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) := by
  dsimp only [statesTagWord]; rfl

private theorem ct1Sampled_tag_cmn1_false (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) + 1#64 == 0#64) = false := by
  cases enc.s <;> simp

private theorem tag01_ne_two (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = false := by
  cases enc.s <;> rfl

private theorem repack_3x16_q16 (p p1 p2 : BitVec 64) (bs : List (BitVec 8))
    (h1 : p + 16#64 = p1) (h2 : p + 32#64 = p2) (hlen : bs.length = 48) (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (bs.take 16) 0)) ∗
     ptsTo p1 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
     ptsTo p2 .full (leBytes128 (word128OfBytesLE ((bs.drop 16).drop 16) 0))) =
    ptsTo p .full bs := by
  rw [q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen]), q16_roundtrip (by simp [hlen])]
  have j1 := ptsTo_join2 p1 p2 ((bs.drop 16).take 16) ((bs.drop 16).drop 16) 16 16
    (by rw [← h1, ← h2, BitVec.add_assoc]; rfl) (by simp [hlen]) (by simp [hlen]) (by rw [← h1]; bv_omega)
  rw [List.take_append_drop] at j1
  have j2 := ptsTo_join2 p p1 (bs.take 16) (bs.drop 16) 16 32 h1 (by simp [hlen]) (by simp [hlen]) hbd
  rw [List.take_append_drop] at j2
  rw [j1, j2]

private theorem pack_uc_ct1Sent_1420 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64)
    (auth' : Authenticator)
    (hdr es ct1 : List (BitVec 8))
    (hdrCap : Nat) (hdrPtr esPtr ct1Ptr epoch : BitVec 64)
    (_hhdr_len : hdr.length = 64) (hes_len : es.length = 2080) (hct1_len : ct1.length = 960)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (hct1_nz : ct1Ptr ≠ 0#64) (hct1_bd : ct1Ptr.toNat + 960 ≤ 2 ^ 64) :
    (AuthenticatorOwn block (ab0 + 0x13f0#64) .full auth' ∗
     ptsToU64 (ab0 + 0x1420#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (ab0 + 0x1428#64) .full hdrPtr ∗
     ptsToU64 (ab0 + 0x1430#64) .full (BitVec.ofNat 64 hdr.length) ∗
     (if hdrCap = 0 then emp else
       ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
       block hdrPtr hdrCap) ∗
     ptsToU64 (ab0 + 0x1438#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
     ptsToU64 (ab0 + 0x1448#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗
     ptsToU64 (ab0 + 0x1450#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
     ptsToU64 (ab0 + 0x1460#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960 ∗
     ptsToU64 (ab0 + 0x1468#64) .full epoch) ⊢
    UnchunkedCt1SentOwn (F := F) block (ab0 + 0x13f0#64) .full
      { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 } := by
  unfold UnchunkedCt1SentOwn
  refine pure_sepConj_intro_left (by bv_omega) ?_
  have hhdr_v :
      (ptsToU64 (ab0 + 0x1420#64) .full (BitVec.ofNat 64 hdrCap) ∗
       ptsToU64 (ab0 + 0x1428#64) .full hdrPtr ∗
       ptsToU64 (ab0 + 0x1430#64) .full (BitVec.ofNat 64 hdr.length) ∗
       (if hdrCap = 0 then emp else
         ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
         block hdrPtr hdrCap)) ⊢
      SpqrByteVecOwn block (ab0 + 0x13f0#64 + 0x30#64) .full hdr := by
    unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ hdrCap)
    refine Entails.trans ?_ (sepExists_intro _ hdrPtr)
    refine pure_sepConj_intro_left ⟨by bv_omega, hhdr_vec⟩ ?_
    simp only [ite_true, show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by bv_omega,
      show ab0 + 0x1420#64 + 8#64 = ab0 + 0x1428#64 by bv_omega,
      show ab0 + 0x1420#64 + 16#64 = ab0 + 0x1430#64 by bv_omega]
    sep_perm
  have hes_v :
      (ptsToU64 (ab0 + 0x1438#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
       ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
       ptsToU64 (ab0 + 0x1448#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
       ptsTo esPtr .full es ∗ block esPtr 2080) ⊢
      SpqrByteVecOwn block (ab0 + 0x13f0#64 + 0x48#64) .full es := by
    unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 2080)
    refine Entails.trans ?_ (sepExists_intro _ esPtr)
    refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hes_nz, hes_bd⟩ ?_
    simp only [show (2080 : Nat) ≠ 0 by decide, ite_false, ite_true, hes_len, Nat.sub_self,
      AtomSep.ptsToUninit_zero, show BitVec.zeroExtend 64 0x820#32 = BitVec.ofNat 64 2080 from rfl,
      show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by bv_omega,
      show ab0 + 0x1438#64 + 8#64 = ab0 + 0x1440#64 by bv_omega,
      show ab0 + 0x1438#64 + 16#64 = ab0 + 0x1448#64 by bv_omega]
    sep_perm
  have hct1_v :
      (ptsToU64 (ab0 + 0x1450#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
       ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
       ptsToU64 (ab0 + 0x1460#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
       ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ⊢
      SpqrByteVecOwn block (ab0 + 0x13f0#64 + 0x60#64) .full ct1 := by
    unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 960)
    refine Entails.trans ?_ (sepExists_intro _ ct1Ptr)
    refine pure_sepConj_intro_left ⟨by bv_omega, by omega, by decide, hct1_nz, hct1_bd⟩ ?_
    simp only [show (960 : Nat) ≠ 0 by decide, ite_false, ite_true, hct1_len, Nat.sub_self,
      AtomSep.ptsToUninit_zero, show BitVec.zeroExtend 64 0x3c0#32 = BitVec.ofNat 64 960 from rfl,
      show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by bv_omega,
      show ab0 + 0x1450#64 + 8#64 = ab0 + 0x1458#64 by bv_omega,
      show ab0 + 0x1450#64 + 16#64 = ab0 + 0x1460#64 by bv_omega]
    sep_perm
  have hep_eq : ab0 + 0x13f0#64 + 0x78#64 = ab0 + 0x1468#64 := by bv_omega
  rw [hep_eq]
  refine Entails.trans (by sep_perm : _ ⊢
    AuthenticatorOwn block (ab0 + 0x13f0#64) .full auth' ∗
    (ptsToU64 (ab0 + 0x1420#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToU64 (ab0 + 0x1428#64) .full hdrPtr ∗
     ptsToU64 (ab0 + 0x1430#64) .full (BitVec.ofNat 64 hdr.length) ∗
     (if hdrCap = 0 then emp else
       ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
       block hdrPtr hdrCap)) ∗
    (ptsToU64 (ab0 + 0x1438#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
     ptsToU64 (ab0 + 0x1448#64) .full (BitVec.zeroExtend 64 0x820#32) ∗
     ptsTo esPtr .full es ∗ block esPtr 2080) ∗
    (ptsToU64 (ab0 + 0x1450#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
     ptsToU64 (ab0 + 0x1460#64) .full (BitVec.zeroExtend 64 0x3c0#32) ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960) ∗
    ptsToU64 (ab0 + 0x1468#64) .full epoch) ?_
  exact sepConj_mono Entails.rfl (sepConj_mono hhdr_v (sepConj_mono hes_v (sepConj_mono hct1_v Entails.rfl)))

private theorem merge_hr_scratch (ab0 : BitVec 64) :
    (ptsToUninit (ab0 + 0x950#64) 0x58 ∗
     ptsToUninit (ab0 + 0x9a8#64) 0x190 ∗
     ptsToUninit (ab0 + 0xb38#64) (0xcf0 - 0xb38) ∗
     ptsToUninit (ab0 + 0xcf0#64) (0xfd8 - 0xcf0) ∗
     ptsToUninit (ab0 + 0xfd8#64) 8 ∗
     ptsToUninit (ab0 + 0xfe0#64) 16 ∗
     ptsToUninit (ab0 + 0xff0#64) 0x30 ∗
     ptsToUninit (ab0 + 0x1020#64) 0x40 ∗
     ptsToUninit (ab0 + 0x1060#64) 0x200 ∗
     ptsToUninit (ab0 + 0x1260#64) 0x3a0 ∗
     ptsToUninit (ab0 + 0x1600#64) 0x48 ∗
     ptsToUninit (ab0 + 0x1648#64) (0x1bc0 - 0x1648) ∗
     ptsToUninit (ab0 + 0x1bc0#64) 0x20 ∗
     ptsToUninit (ab0 + 0x1be0#64) 0x190 ∗
     ptsToUninit (ab0 + 0x1d70#64) 0x190 ∗
     ptsToUninit (ab0 + 0x1f00#64) (0x1f20 - 0x1f00)) ⊢
    ptsToUninit (ab0 + 0x950#64) (0x1f20 - 0x950) := by
  have j1 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x9a8#64) 0x58 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j2 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xb38#64) (0xb38 - 0x950) (0xcf0 - 0xb38) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j3 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xcf0#64) (0xcf0 - 0x950) (0xfd8 - 0xcf0) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j4 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xfd8#64) (0xfd8 - 0x950) 8 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j5 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xfe0#64) (0xfe0 - 0x950) 16 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j6 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0xff0#64) (0xff0 - 0x950) 0x30 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j7 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1020#64) (0x1020 - 0x950) 0x40 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j8 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1060#64) (0x1060 - 0x950) 0x200 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j9 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1260#64) (0x1260 - 0x950) 0x3a0 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j10 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1600#64) (0x1600 - 0x950) 0x48 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j11 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1648#64) (0x1648 - 0x950) (0x1bc0 - 0x1648) (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j12 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1bc0#64) (0x1bc0 - 0x950) 0x20 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j13 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1be0#64) (0x1be0 - 0x950) 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j14 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1d70#64) (0x1d70 - 0x950) 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)
  have j15 := ptsToUninit_join2 (ab0 + 0x950#64) (ab0 + 0x1f00#64) (0x1f00 - 0x950) (0x1f20 - 0x1f00) (by rw [BitVec.add_assoc]; rfl) (by decide)
  rw [← sepConj_assoc, j1, ← sepConj_assoc, j2, ← sepConj_assoc, j3, ← sepConj_assoc, j4,
      ← sepConj_assoc, j5, ← sepConj_assoc, j6, ← sepConj_assoc, j7, ← sepConj_assoc, j8,
      ← sepConj_assoc, j9, ← sepConj_assoc, j10, ← sepConj_assoc, j11, ← sepConj_assoc, j12,
      ← sepConj_assoc, j13, ← sepConj_assoc, j14, j15]
  exact Entails.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Second half of the `States::HeaderReceived` arm (`B29 -> B30 -> B32 -> B33 -> B50`). -/
private theorem b29_to_b50 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqLog : Dfrac)
    (auth' : Authenticator) (receiving_ek : PolyDecoder)
    (hdr es ct1 secret : List (BitVec 8)) (epoch : BitVec 64)
    (hhdr_len : hdr.length = 64) (hes_len : es.length = 2080)
    (hct1_len : ct1.length = 960) (_hsec_len : secret.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 : BitVec 64)
    (hdrCap : Nat)
    (hct1Buf1_nz : ct1Buf1 ≠ 0#64) (hct1Buf1_bd : ct1Buf1.toNat + 960 ≤ 2 ^ 64)
    (hct1Buf2_nz : ct1Buf2 ≠ 0#64) (hct1Buf2_bd : ct1Buf2.toNat + 960 ≤ 2 ^ 64)
    (hinfo_nz : infoPtr ≠ 0#64) (hss_nz : ssPtr ≠ 0#64)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (pa_in sa_in : Nat)
    (hpa_in : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa_in)
    (hsa_in : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa_in)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa' →
      sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := receiving_ek }
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
         .i64 sretPtr, .i64 esCap, .i64 esPtr']
        (MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗
         ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗
         ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
         ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
         ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
         ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗
         ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
         ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗
         ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
         ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ 29
      [.i64 ct1Buf1, .i64 ct1Buf2, .i64 infoPtr, .i64 ssPtr, .i64 hdrPtr, .i64 esPtr,
       .i64 epoch, .i64 sretPtr, .i64 x23]
      (ptsTo ct1Buf1 .full ct1 ∗ m.Block ct1Buf1 960 ∗
       ptsToUninit ct1Buf2 960 ∗ m.Block ct1Buf2 960 ∗
       ptsToUninit infoPtr 41 ∗ m.Block infoPtr 41 ∗
       ptsToUninit ssPtr 32 ∗ m.Block ssPtr 32 ∗
       (if hdrCap = 0 then emp else
         ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
         m.Block hdrPtr hdrCap) ∗
       ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗
       ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
       ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
       ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗
       ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗
       ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
       ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
       ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       AuthenticatorOwn m.Block (ab 0 + 0x1260#64) .full auth' ∗
       ptsToUninit (ab 0 + 0x1290#64) (0x3a0 - 0x30) ∗
       ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗
       ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret ∗
       ptsToUninit (ab 0 + 0x1d88#64) (0x190 - 24) ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa_in sa_in ∗ R) := by
  ir_enter; ir_steps
  ir_call (memcpyUninitSpec .full ct1)
  · -- Unpack auth' at 0x1260 (48B -> 3x16B) and secret Vec at 0x1d70
    ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1260#64) (by bv_omega)]
    ir_exists authBs; ir_exists authH; ir_pure_left ⟨hauthLen, hauthRec⟩
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) authBs 16 32 hauthLen (by bv_omega)]
    ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64 + 16#64) (authBs.drop 16) 16 16 (by simp [hauthLen]) (by bv_omega)]
    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec
    simp only [ite_true]
    ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1d70#64) (ab 0 + 0x1d70#64 + 8#64) (BitVec.ofNat 64 secCap) secPtr rfl (by bv_omega)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1000#64) 16 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1000#64) (ab 0 + 0x1010#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bc0#64) (ab 0 + 0x1bd0#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bd0#64) (ab 0 + 0x1bd8#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
    ir_steps
    ir_alloca_reclaim (ab 0 + 0x1260#64), 16
    ir_alloca_reclaim (ab 0 + 0x1260#64 + 16#64), 16
    ir_alloca_reclaim (ab 0 + 0x1260#64 + 16#64 + 16#64), 16
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 16#64) 16 16 rfl (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 16#64 + 16#64) 32 16 (by bv_omega) (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1290#64) 0x30 (0x3a0 - 0x30) (by bv_omega) (by decide)]
    ir_alloca_reclaim (ab 0 + 0x1d70#64), 16
    ir_alloca_reclaim (ab 0 + 0x1d70#64 + 16#64), 8
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1d70#64 + 16#64) 16 8 rfl (by decide)]
    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1d88#64) 24 (0x190 - 24) (by bv_omega) (by decide)]
    -- Free infoPtr (41B) and ssPtr (32B)
    ir_call (freeBlockNoRefundSpec m.Heap m.Block infoPtr 41 pa_in sa_in m.freeStackNeed)
    · ir_steps
      ir_call (freeBlockNoRefundSpec m.Heap m.Block ssPtr 32 pa_in sa_in m.freeStackNeed)
      · ir_steps
        -- Call PolyEncoder::encode_bytes (28, Or.inr = Tag64) on ct1Buf1 (960B)
        have hpa_enc : B.encodeBytesPhys ct1.length ≤ pa_in := by rw [hct1_len]; omega
        have hsa_enc : B.encodeBytesSlots ct1.length ≤ sa_in := by rw [hct1_len]; omega
        ir_call (VDec.Lift.abiCallSpecSret 2 0 (polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block
          (ab 0 + 0x1be0#64) ct1Buf1 .full ct1 (.ok enc0)
          pa_in sa_in (B.encodeBytesPhys ct1.length) (B.encodeBytesSlots ct1.length) B.encodeBytesStack))
        · ir_exists pa1; ir_exists sa1; ir_pure_left ⟨hpa1, hsa1⟩
          dsimp only [PolyEncoderEncodeResTag64Own]
          ir_sep_rw [polyEncoderTag64Own_split_tag m.Block (ab 0 + 0x1be0#64) enc0]
          ir_exists tag64; ir_exists encRest; ir_pure_left ⟨htag64, henc_back⟩
          ir_steps
          ir_branch_bv htag_eq2
          · exfalso; subst htag64
            change ((match enc0.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = true at htag_eq2
            rw [tag01_ne_two enc0] at htag_eq2; exact absurd htag_eq2 (by decide)
          · -- B30: memcpy enc0 (0x1be0->0x1d70), next_chunk (27, Or.inr), memcpy enc1, copy auth',
            -- memcpy receiving_ek, memcpy enc1+auth' -> 0x1260, store UnchunkedCt1Sent + EpochSecret,
            -- dealloc ct1Buf1, memcpy 0x398 (0x1268->0x190), copy chunk + es -> B32
            ir_sep_rw [henc_back]
            ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc0 (ab 0 + 0x1be0#64) (by bv_omega)]
            ir_exists enc0Bs; ir_exists enc0H; ir_pure_left ⟨henc0Len, henc0Rec⟩
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full enc0Bs)
            · ir_sep_rw [henc0Rec (ab 0 + 0x1d70#64) (by bv_omega)]
              ir_alloca_reclaim (ab 0 + 0x1be0#64), 0x190
              ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1600#64) (ab 0 + 0x1622#64) 0x22 0x26 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1622#64) (ab 0 + 0x1628#64) 6 0x20 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1628#64) (ab 0 + 0x1638#64) 16 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1638#64) (ab 0 + 0x1640#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
              have hpa_nc : B.nextChunkPhys ≤ pa1 := by rw [hct1_len] at hpa1; omega
              have hsa_nc : B.nextChunkSlots ≤ sa1 := by rw [hct1_len] at hsa1; omega
              ir_sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
              ir_steps
              ir_call (VDec.Lift.abiCallSpecSret 1 0 (polyEncoderNextChunkTag64PtrSpec m.Block
                (ab 0 + 0x1d70#64) (ab 0 + 0x1600#64) enc0 enc1 chunk
                (NextChunkExtraPre pl m.Heap B pa1 sa1) (NextChunkExtraPost pl m.Heap B pa1 sa1) B.nextChunkStack))
              · dsimp only [NextChunkExtraPost]
                ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa2, hsa2⟩
                ir_sep_rw [relocatable_polyEncoderTag64Own m.Block enc1 (ab 0 + 0x1d70#64) (by bv_omega)]
                ir_exists enc1Bs; ir_exists enc1H; ir_pure_left ⟨henc1Len, henc1Rec⟩
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) 0x190 0x70 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64) 16 0x60 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1200#64) (ab 0 + 0x1210#64) 16 0x50 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1210#64) (ab 0 + 0x1220#64) 16 0x40 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_steps
                ir_call (memcpyUninitSpec .full enc1Bs)
                · ir_alloca_reclaim (ab 0 + 0x1d70#64), 0x190
                  ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x9a8#64) (by bv_omega)]
                  ir_exists decBs; ir_exists decH; ir_pure_left ⟨hdecLen, hdecRec⟩
                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1420#64) 0x1c0 0x1e0 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1420#64) (ab 0 + 0x1470#64) 0x50 0x190 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                  ir_steps
                  ir_call (memcpyUninitSpec .full decBs)
                  · ir_alloca_reclaim (ab 0 + 0x9a8#64), 0x190
                    ir_alloca_reclaim (ab 0 + 0xff0#64), 16
                    ir_alloca_reclaim (ab 0 + 0x1000#64), 16
                    ir_alloca_reclaim (ab 0 + 0x1010#64), 16
                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0x1000#64) 16 16 (by bv_omega) (by decide)]
                    ir_sep_rw [ptsToUninit_join2 (ab 0 + 0xff0#64) (ab 0 + 0x1010#64) 32 16 (by bv_omega) (by decide)]
                    have hauth_re : (ptsTo (ab 0 + 0x11f0#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (authBs.take 16) 0)) 0)) ∗
                        ptsTo (ab 0 + 0x1200#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ((authBs.drop 16).take 16) 0)) 0)) ∗
                        ptsTo (ab 0 + 0x1210#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE ((authBs.drop 16).drop 16) 0)) 0))) =
                        ptsTo (ab 0 + 0x11f0#64) .full authBs := by
                      rw [q16_roundtrip (by simp), q16_roundtrip (by simp [hauthLen]),
                          q16_roundtrip (by simp), q16_roundtrip (by simp [hauthLen]),
                          q16_roundtrip (by simp), q16_roundtrip (by simp [hauthLen])]
                      have j1 := ptsTo_join2 (ab 0 + 0x1200#64) (ab 0 + 0x1210#64)
                        ((authBs.drop 16).take 16) ((authBs.drop 16).drop 16) 16 16
                        (by bv_omega) (by simp [hauthLen]) (by simp [hauthLen]) (by bv_omega)
                      rw [List.take_append_drop] at j1
                      have j2 := ptsTo_join2 (ab 0 + 0x11f0#64) (ab 0 + 0x1200#64)
                        (authBs.take 16) (authBs.drop 16) 16 32
                        (by bv_omega) (by simp [hauthLen]) (by simp [hauthLen]) (by bv_omega)
                      rw [List.take_append_drop] at j2
                      rw [j1, j2]
                    ir_sep_rw [hauth_re]
                    have hj448 := ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs authBs 0x190 0x30
                      (by bv_omega) henc1Len hauthLen (by bv_omega)
                    ir_sep_rw [hj448]
                    ir_steps
                    ir_call (memcpyUninitSpec .full (enc1Bs ++ authBs))
                    · ir_alloca_reclaim (ab 0 + 0x1060#64), 0x1c0
                      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1220#64) 0x1c0 0x40 (by bv_omega) (by decide)]
                      -- Split 0x1420 (0x50 = 80B) into 10 x 8B for UnchunkedCt1Sent stores
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1420#64) (ab 0 + 0x1428#64) 8 72 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1428#64) (ab 0 + 0x1430#64) 8 64 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1430#64) (ab 0 + 0x1438#64) 8 56 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1438#64) (ab 0 + 0x1440#64) 8 48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1440#64) (ab 0 + 0x1448#64) 8 40 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1448#64) (ab 0 + 0x1450#64) 8 32 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1450#64) (ab 0 + 0x1458#64) 8 24 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1458#64) (ab 0 + 0x1460#64) 8 16 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1460#64) (ab 0 + 0x1468#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                      ir_steps
                      -- Reclaim dead 0x20..0x30, 0x1bc0..0x1be0, and ct1Buf1 -> uninit for free
                      ir_alloca_reclaim (ab 0 + 0x20#64), 8
                      ir_alloca_reclaim (ab 0 + 0x28#64), 8
                      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x20#64) (ab 0 + 0x28#64) 8 8 (by bv_omega) (by decide)]
                      ir_alloca_reclaim (ab 0 + 0x1bc0#64), 16
                      ir_alloca_reclaim (ab 0 + 0x1bd0#64), 8
                      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bd0#64) 16 8 (by bv_omega) (by decide)]
                      ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1bc0#64) (ab 0 + 0x1bd8#64) 24 8 (by bv_omega) (by decide)]
                      have hct1_uninit : ptsTo ct1Buf1 .full ct1 ⊢ |==> ptsToUninit ct1Buf1 960 := by
                        have h := ptsTo_uninit_of_full ct1Buf1 ct1; rwa [hct1_len] at h
                      ir_sep_rw [hct1_uninit]
                      ir_call (freeBlockNoRefundSpec m.Heap m.Block ct1Buf1 960 pa2 sa2 m.freeStackNeed)
                      · -- Reconstruct StatesBodyOwn (.ct1Sampled s') at 0x1268..0x1600 and load tag from 0x1260
                        ir_sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (enc1Bs ++ authBs) 0x190 0x30 (by simp [henc1Len, hauthLen]) (by bv_omega)]
                        rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                        ir_sep_rw [henc1Rec (ab 0 + 0x1260#64) (by bv_omega)]
                        ir_sep_rw [polyEncoderTag64Own_eq_tag_and_body m.Block (ab 0 + 0x1260#64) enc1]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + BitVec.ofNat 64 0x190) .full authBs =
                          ptsTo (ab 0 + 0x13f0#64) .full authBs by rw [BitVec.add_assoc]; rfl]
                        ir_sep_rw [hauthRec (ab 0 + 0x13f0#64) (by bv_omega)]
                        have huc_ct1 := pack_uc_ct1Sent_1420 (F := F) m.Block (ab 0) hab_bnd auth' hdr es ct1
                          hdrCap hdrPtr esPtr ct1Buf2 epoch hhdr_len hes_len hct1_len hhdr_vec
                          hes_nz hes_bd hct1Buf2_nz hct1Buf2_bd
                        ir_sep_rw [huc_ct1]
                        ir_sep_rw [hdecRec (ab 0 + 0x1470#64) (by bv_omega)]
                        let uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
                          { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 }
                        let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
                          { uc := uc', sending_ct1 := enc1, receiving_ek := receiving_ek }
                        ir_sep_rw [relocatable_polyEncoderBodyOwn m.Block enc1 (ab 0 + 0x1260#64 + 8#64) (by bv_omega)]
                        ir_exists pbBs; ir_exists pbH; ir_pure_left ⟨hpbLen, hpbRec⟩
                        ir_sep_rw [relocatable_unchunkedCt1SentOwn m.Block uc' (ab 0 + 0x13f0#64) (by bv_omega)]
                        ir_exists ucBs; ir_exists ucH; ir_pure_left ⟨hucLen, hucRec⟩
                        ir_sep_rw [relocatable_polyDecoderOwn m.Block receiving_ek (ab 0 + 0x1470#64) (by bv_omega)]
                        ir_exists dec2Bs; ir_exists dec2H; ir_pure_left ⟨hdec2Len, hdec2Rec⟩
                        have hj_body1 := ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x13f0#64) pbBs ucBs 0x188 0x80
                          (by bv_omega) hpbLen hucLen (by bv_omega)
                        have hj_body2 := ptsTo_join2 (ab 0 + 0x1260#64 + 8#64) (ab 0 + 0x1470#64) (pbBs ++ ucBs) dec2Bs 0x208 0x190
                          (by bv_omega) (by simp [hpbLen, hucLen]) hdec2Len (by bv_omega)
                        ir_sep_rw [hj_body1, hj_body2]
                        ir_sep_rw [show ptsTo (ab 0 + 0x1260#64 + 8#64) .full ((pbBs ++ ucBs) ++ dec2Bs) =
                          ptsTo (ab 0 + 0x1268#64) .full ((pbBs ++ ucBs) ++ dec2Bs) by rw [BitVec.add_assoc]; rfl]
                        ir_steps
                        ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                        · ir_alloca_reclaim (ab 0 + 0x1260#64), 8
                          ir_alloca_reclaim (ab 0 + 0x1268#64), 0x398
                          ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1268#64) 8 0x398 (by bv_omega) (by decide)]
                          -- Split chunk at 0x1600, secCap/secPtr at 0x1628, secLen/epoch at 0x1638
                          ir_sep_rw [chunkOwn_split16_at (ab 0 + 0x1600#64) (ab 0 + 0x1600#64) (ab 0 + 0x1610#64) (ab 0 + 0x1620#64) chunk rfl (by bv_omega) (by bv_omega)]
                          ir_exists c0; ir_exists c1; ir_pure_left ⟨hc0, hc1, hcat⟩
                          have h1628_q : ptsTo (ab 0 + 0x1628#64) .full
                              (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) 0)) 0)) =
                              (ptsToU64 (ab 0 + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗ ptsToU64 (ab 0 + 0x1630#64) .full secPtr) := by
                            rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64])]
                            exact ptsTo16_eq_ptsToU64_pair (ab 0 + 0x1628#64) (ab 0 + 0x1630#64) (BitVec.ofNat 64 secCap) secPtr (by bv_omega) (by bv_omega)
                          ir_sep_rw [h1628_q]
                          ir_sep_rw [ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1638#64) (ab 0 + 0x1640#64) (BitVec.ofNat 64 secret.length) epoch (by bv_omega) (by bv_omega)]
                          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 (0x200 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) 16 (0x200 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                          ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1080#64) (ab 0 + 0x1082#64) 2 (0x200 - 34) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                          ir_steps
                          rw [cliSpqrSendCallees_symAddr_66]
                          ir_steps
                          ir_branch_bv hlog
                          · -- B32: copy 34B chunk (0x1060->0x550), 16B es tail (0xfe0->0x580), memcpy 0x398 (0x190->0x590) -> B33
                            ir_alloca_reclaim (ab 0 + 0x1600#64), 16
                            ir_alloca_reclaim (ab 0 + 0x1610#64), 16
                            ir_alloca_reclaim (ab 0 + 0x1620#64), 2
                            ir_alloca_reclaim (ab 0 + 0x1628#64), 8
                            ir_alloca_reclaim (ab 0 + 0x1630#64), 8
                            ir_alloca_reclaim (ab 0 + 0x1638#64), 16
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1610#64) 16 16 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1620#64) 32 2 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1622#64) 34 6 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1628#64) 40 8 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1630#64) 48 8 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1600#64) (ab 0 + 0x1638#64) 56 16 (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x550#64) (ab 0 + 0x560#64) 16 22 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                            ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x560#64) (ab 0 + 0x570#64) 16 6 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                            ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x570#64) (ab 0 + 0x572#64) 2 4 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                            ir_enter; ir_steps
                            ir_call (memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                            · ir_alloca_reclaim (ab 0 + 0x190#64), 0x398
                              ir_alloca_reclaim (ab 0 + 0xfe0#64), 16
                              ir_alloca_reclaim (ab 0 + 0x1060#64), 16
                              ir_alloca_reclaim (ab 0 + 0x1070#64), 16
                              ir_alloca_reclaim (ab 0 + 0x1080#64), 2
                              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 16 (by bv_omega) (by decide)]
                              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1080#64) 32 2 (by bv_omega) (by decide)]
                              ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1082#64) 34 (0x200 - 34) (by bv_omega) (by decide)]
                              -- Pack MsgSlotAt0c00, OptEsSlotAt0c00, StatesBodyOwn (.ct1Sampled s')
                              rw [q16_roundtrip hc0, q16_roundtrip hc1, q16_roundtrip hc0, q16_roundtrip hc1,
                                  chunk_idx_ext, chunk_idx_ext]
                              ir_sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1 (by bv_omega) hc0 hc1 hcat]
                              have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x572#64) 4) ⊢
                                  MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } := by
                                dsimp only [MsgSlotAt0c00]
                                exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                              ir_sep_rw [hmsg]
                              have hes_slot :
                                  (ptsTo (ab 0 + 0x580#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) 0)) 0)) ∗
                                   (if secCap = 0 then emp else
                                     ptsTo secPtr .full secret ∗
                                     ptsToUninit (secPtr + BitVec.ofNat 64 secret.length) (secCap - secret.length) ∗
                                     m.Block secPtr secCap)) ⊢
                                  OptEsSlotAt0c00 m.Block (ab 0) (BitVec.ofNat 64 secCap) secPtr
                                    (some { epoch := epoch, secret := secret }) := by
                                rw [q16_roundtrip (by simp [leBytes64]), q16_roundtrip (by simp [leBytes64]),
                                    ptsTo16_eq_ptsToU64_pair (ab 0 + 0x580#64) (ab 0 + 0x588#64) (BitVec.ofNat 64 secret.length) epoch (by bv_omega) (by bv_omega)]
                                unfold OptEsSlotAt0c00
                                refine Entails.trans ?_ (sepExists_intro _ secCap)
                                refine pure_sepConj_intro_left ⟨rfl, hsecVec.2.1, hsecVec.2.2.1, hsecVec.2.2.2.1, hsecVec.2.2.2.2⟩ ?_
                                sep_perm
                              ir_sep_rw [hes_slot]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) ((pbBs ++ ucBs) ++ dec2Bs) 0x208 0x190
                                (by simp [hpbLen, hucLen, hdec2Len]) (by bv_omega)]
                              rw [List.take_left' (by simp [hpbLen, hucLen]), List.drop_left' (by simp [hpbLen, hucLen])]
                              ir_sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (pbBs ++ ucBs) 0x188 0x80
                                (by simp [hpbLen, hucLen]) (by bv_omega)]
                              rw [List.take_left' hpbLen, List.drop_left' hpbLen]
                              ir_sep_rw [hpbRec (ab 0 + 0x590#64) (by bv_omega)]
                              ir_sep_rw [hucRec (ab 0 + 0x590#64 + 0x188#64) (by bv_omega)]
                              ir_sep_rw [hdec2Rec (ab 0 + 0x590#64 + 0x208#64) (by bv_omega)]
                              have hbody :
                                  (PolyEncoderBodyOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                                   UnchunkedCt1SentOwn m.Block (ab 0 + 0x590#64 + 0x188#64) .full uc' ∗
                                   PolyDecoderOwn m.Block (ab 0 + 0x590#64 + 0x208#64) .full receiving_ek) ⊢
                                  StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') := by
                                dsimp only [StatesBodyOwn]
                                exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
                              ir_sep_rw [hbody]
                              ir_steps
                              have hpa2_le : pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa2 := by
                                rw [hct1_len] at hpa1; omega
                              have hsa2_le : sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa2 := by
                                rw [hct1_len] at hsa1; omega
                              have htag_s' := ct1Sampled_tagWord_eq s'
                              have hk' := hk pa2 sa2 (BitVec.ofNat 64 secCap) secPtr hpa2_le hsa2_le
                              dsimp only at hk'
                              rw [htag_s'] at hk'
                              exact irReaches_cliSpqrSend_to_withMlKem pl m F K B abortPre callocStack
                                (b33_ct1_sampled_join_ok pl m F K B abortPre callocStack ab retQ
                                  (match enc1.s with | .points _ => 0#64 | .polys _ => 1#64)
                                  sretPtr x23 epoch (BitVec.ofNat 64 secCap) secPtr
                                  (ct1Sampled_tag_cmn1_false enc1) _
                                  (VDec.IR.IRReaches.conseq (by sep_perm) hk'))
                            · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                            · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by bv_omega, by bv_omega⟩
                          · exfalso; revert hlog; decide
                        · exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                        · exact ⟨by simp [hpbLen, hucLen, hdec2Len], by bv_omega, by bv_omega⟩
                      · exact ⟨ct1Buf1, 960, pa2, sa2, rfl⟩
                    · exact ⟨.full, enc1Bs ++ authBs, rfl⟩
                    · exact ⟨by simp [henc1Len, hauthLen], by bv_omega, by bv_omega⟩
                  · exact ⟨.full, decBs, rfl⟩
                  · exact ⟨by rw [hdecLen]; rfl, by bv_omega, by bv_omega⟩
                · exact ⟨.full, enc1Bs, rfl⟩
                · exact ⟨by rw [henc1Len]; rfl, by bv_omega, by bv_omega⟩
              · exact Or.inr ⟨ab 0 + 0x1d70#64, ab 0 + 0x1600#64, enc0, enc1, chunk, pa1, sa1,
                  encWF_of_encodeBytes_ok henc (by omega) (by omega), hnc, rfl⟩
              · exact ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega⟩
            · exact ⟨.full, enc0Bs, rfl⟩
            · exact ⟨by rw [henc0Len]; rfl, by bv_omega, by bv_omega⟩
        · exact Or.inr ⟨ab 0 + 0x1be0#64, ct1Buf1, .full, ct1, .ok enc0, pa_in, sa_in, rfl⟩
        · exact ⟨rfl, rfl, by rw [hct1_len]; rfl, henc, by bv_omega, by bv_omega, by omega, by omega, hpa_enc, hsa_enc⟩
      · exact ⟨ssPtr, 32, pa_in, sa_in, rfl⟩
    · exact ⟨infoPtr, 41, pa_in, sa_in, rfl⟩
  · exact ⟨.full, ct1, rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1200000 in
/-- Complete VDec proof of the `States::HeaderReceived` arm (`B23 -> B33 -> B50`), parametric over `hk`. -/
theorem b23_arm_headerReceived_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (dqTape dqScka dqZ32 dqLog : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hhdr_len : s.uc.hdr.length = 64)
    (hauth_rk : s.uc.auth.rootKey.length = 32)
    (letRand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩)
    (hletRand : letRand = ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩ := by rfl)
    (hterm : Mlkem768Encaps1Terminates s.uc.hdr)
    (ct1Vec : List.Vector (BitVec 8) 960) (esVec : List.Vector (BitVec 8) 2080)
    (ssVec : List.Vector (BitVec 8) 32)
    (henc1 : K.encaps1 s.uc.hdr letRand = some (ct1Vec, esVec, ssVec))
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1Vec.toList = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (hscka_bd : (pl.atomAddr sckaKeyInfoAtom.id).toNat + sckaKeyInfoAtom.bytes.length ≤ 2 ^ 64)
    (hz32_bd : (pl.atomAddr cst32_off0Atom.id).toNat + 32 ≤ 2 ^ 64)
    (pa sa : Nat) (hpa : headerReceivedArmPhys B ≤ pa) (hsa : headerReceivedArmSlots B ≤ sa)
    (sretPtr x23 : BitVec 64)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa - headerReceivedArmPhys B ≤ pa' → sa - headerReceivedArmSlots B ≤ sa' →
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr,
                  es := esVec.toList, ct1 := ct1Vec.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 50
        [.i64 s.uc.epoch, .i64 5#64, .i64 (statesTagWord (.ct1Sampled s')),
         .i64 sretPtr, .i64 esCap, .i64 esPtr']
        (MsgSlotAt0c00 (ab 0) s.uc.epoch 5#64 { epoch := s.uc.epoch, payload := .ct1 chunk } ∗
         OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := s.uc.epoch, secret := secret }) ∗
         StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
         ptsToUninit (ab 0 + 0x20#64) 16 ∗
         ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
         ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
         ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ∗
         ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
         ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
         ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
         SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCalleesWithMlKem pl m F K B abortPre callocStack) ab retQ 23
      [.i64 sretPtr, .i64 x23]
      (ptsToUninit (ab 0 + 0x20#64) 16 ∗
       ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x550#64) 38 ∗
       ptsToUninit (ab 0 + 0x580#64) 16 ∗
       ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
       StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerReceived s) ∗
       ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) := by
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  let auth' := s.uc.auth.update F s.uc.epoch secret
  have hinfo_len : info.length = 41 := by
    simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
  have hsec_len : secret.length = 32 :=
    SpqrSendKemHelpers.spqrHkdfWith_length_32 F (List.replicate 32 0#8) ssVec.toList info
  have hab_1260_even : (ab 0 + 0x1260#64).toNat % 2 = 0 := by bv_omega
  have hab_1be0_32 : (ab 0 + 0x1be0#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_32 : (ab 0 + 0x1d70#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_24 : (ab 0 + 0x1d70#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hab_1d70_al : (ab 0 + 0x1d70#64).toNat % 8 = 0 := by bv_omega
  have hab_1260_961 : (ab 0 + 0x1260#64).toNat + 961 ≤ 2 ^ 64 := by bv_omega
  have hab_1261_960 : (ab 0 + 0x1260#64 + 1#64).toNat + 960 ≤ 2 ^ 64 := by bv_omega
  have hab_1060_48 : (ab 0 + 0x1060#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hab_1060_al : (ab 0 + 0x1060#64).toNat % 8 = 0 := by bv_omega
  -- Unpack StatesOwn (.headerReceived s) at 0x950
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn]
  ir_exists tail440; ir_pure_left ⟨_, htail440⟩; ir_pure_left huc_bd
  rw [show ab 0 + 0x950#64 + 8#64 + 0x30#64 = ab 0 + 0x988#64 by bv_omega,
      show ab 0 + 0x950#64 + 8#64 + 0x48#64 = ab 0 + 0x9a0#64 by bv_omega,
      show ab 0 + 0x950#64 + 0x58#64 = ab 0 + 0x9a8#64 by bv_omega,
      show ab 0 + 0x950#64 + 0x1e8#64 = ab 0 + 0xb38#64 by bv_omega]
  ir_sep_rw [relocatable_authenticatorOwn m.Block s.uc.auth (ab 0 + 0x950#64 + 8#64) (by bv_omega)]
  ir_exists auth0Bs; ir_exists auth0H; ir_pure_left ⟨hauth0Len, hauth0Rec⟩
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64) auth0Bs 16 32 hauth0Len (by bv_omega)]
  ir_sep_rw [ptsTo_split2 (ab 0 + 0x950#64 + 8#64 + 16#64) (auth0Bs.drop 16) 16 16 (by simp [hauth0Len]) (by bv_omega)]
  dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
  ir_exists hdrCap; ir_exists hdrPtr; ir_pure_left hhdrVec
  simp only [ite_true]
  -- Split scratch 0xcf0..0x1f20
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x20#64) (ab 0 + 0x28#64) 8 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xcf0#64) (ab 0 + 0xfd8#64) (0xfd8 - 0xcf0) (0x1f20 - 0xfd8) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xfd8#64) (ab 0 + 0xfe0#64) 8 (0x1f20 - 0xfe0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xfe0#64) (ab 0 + 0xff0#64) 16 (0x1f20 - 0xff0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0xff0#64) (ab 0 + 0x1020#64) 0x30 (0x1f20 - 0x1020) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1020#64) (ab 0 + 0x1060#64) 0x40 (0x1f20 - 0x1060) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1260#64) 0x200 (0x1f20 - 0x1260) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1600#64) 0x3a0 (0x1f20 - 0x1600) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1600#64) (ab 0 + 0x1648#64) 0x48 (0x1f20 - 0x1648) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1648#64) (ab 0 + 0x1bc0#64) (0x1bc0 - 0x1648) (0x1f20 - 0x1bc0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bc0#64) (ab 0 + 0x1be0#64) 0x20 (0x1f20 - 0x1be0) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1d70#64) 0x190 (0x1f20 - 0x1d70) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d70#64) (ab 0 + 0x1f00#64) 0x190 (0x1f20 - 0x1f00) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  -- Sub-split 0x1060 (0x200) -> 3x16 + rest, 0x1be0 (0x190) -> 2x16 + rest
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) 16 (0x200 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) 16 (0x200 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1080#64) (ab 0 + 0x1090#64) 16 (0x200 - 48) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1be0#64) (ab 0 + 0x1bf0#64) 16 (0x190 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1bf0#64) (ab 0 + 0x1c00#64) 16 (0x190 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
  -- B23: copy auth -> 0x1060, zero 0x1be0..0x1c00, coins_fill(0x1be0, 32), shim, alloc_zeroed(0x820, 1)
  ir_enter; ir_steps
  ir_sep_rw [z32_join (ab 0 + 0x1be0#64) (by bv_omega)]
  ir_call (coinsFillSpec pl dqTape (ab 0 + 0x1be0#64) nextPtr (List.replicate 32 0#8) tape)
  · ir_call rustNoAllocShimSpec
    · ir_steps
      have hpa1_ok : mallocPhysCost 2080 ≤ pa := by unfold headerReceivedArmPhys at hpa; omega
      have hsa1_ok : mallocSlotsCost 2080 ≤ sa := by unfold headerReceivedArmSlots at hsa; omega
      ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
      · revert r0; intro esPtr; ir_pure_left ⟨hes_nz, hes_al, _, hes_bd⟩
        ir_steps; ir_branch_bv hes_z
        · exfalso; exact hes_nz (of_decide_eq_true hes_z)
        · -- B24: shim, alloc_zeroed(0x20, 1)
          ir_enter
          ir_call rustNoAllocShimSpec
          · ir_steps
            have hpa2_ok : mallocPhysCost 32 ≤ pa - mallocPhysCost 2080 := by unfold headerReceivedArmPhys at hpa; omega
            have hsa2_ok : mallocSlotsCost 32 ≤ sa - mallocSlotsCost 2080 := by unfold headerReceivedArmSlots at hsa; omega
            ir_call (rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX
              (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) (Nat.max 48 callocStack))
            · revert r0; intro ssPtr; ir_pure_left ⟨hss_nz, hss_al, _, hss_bd⟩
              ir_steps; ir_branch_bv hss_z
              · exfalso; exact hss_nz (of_decide_eq_true hss_z)
              · -- B25: copy 32B rand (0x1be0->0x1d70), call mlkem::encapsulate1 (25), check tag byte != 1
                have hrand_len : (coinsDraw tape 32).1.length = 32 := coinsDraw_fst_length tape 32
                ir_sep_rw [split_32_2x16 (ab 0 + 0x1be0#64) (coinsDraw tape 32).1 hrand_len (by bv_omega)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d70#64) (ab 0 + 0x1d80#64) 16 (0x190 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d80#64) (ab 0 + 0x1d90#64) 16 (0x190 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_enter; ir_steps
                rw [q16_roundtrip (by simp [hrand_len]), q16_roundtrip (by simp [hrand_len])]
                ir_sep_rw [join_32_2x16 (ab 0 + 0x1d70#64) (coinsDraw tape 32).1 hrand_len (by bv_omega)]
                ir_sep_rw [show ptsTo (ab 0 + 0x1d70#64) .full (coinsDraw tape 32).1 =
                  ptsTo (ab 0 + 0x1d70#64) .full letRand.toList by rw [hletRand]; rfl]
                ir_alloca_reclaim (ab 0 + 0x1be0#64), 16
                ir_alloca_reclaim (ab 0 + 0x1bf0#64), 16
                ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1bf0#64) 16 16 (by bv_omega) (by decide)]
                ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1be0#64) (ab 0 + 0x1c00#64) 32 (0x190 - 32) (by bv_omega) (by decide)]
                -- Reclaim esPtr (2080B) and ssPtr (32B) zeroed bytes -> uninit for encaps1; also split 0x1260 -> 961 + rest
                have hes_uninit : ptsTo esPtr .full (List.replicate (BitVec.zeroExtend 64 0x820#32).toNat 0#8) ⊢
                    |==> ptsToUninit esPtr 2080 := by
                  have h := ptsTo_uninit_of_full esPtr (List.replicate 2080 0#8)
                  simpa [BitVec.zeroExtend] using h
                have hss_uninit : ptsTo ssPtr .full (List.replicate (BitVec.zeroExtend 64 0x20#32).toNat 0#8) ⊢
                    |==> ptsToUninit ssPtr 32 := by
                  have h := ptsTo_uninit_of_full ssPtr (List.replicate 32 0#8)
                  simpa [BitVec.zeroExtend] using h
                ir_sep_rw [hes_uninit, hss_uninit]
                -- Note hdrCap ≠ 0 since hdr.length = 64
                have hhdr_nz : hdrCap ≠ 0 := by intro h; have := hhdrVec.2.1; rw [hhdr_len, h] at this; omega
                simp only [hhdr_nz, ite_false]
                -- Note 0x1260 has 0x3a0 = 928B, wait: encaps1 sret is 961B = 0x3c1! Join 0x1260 (0x3a0) + 0x1600 (0x48) -> 961 + rest
                ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1600#64) 0x3a0 0x48 (by bv_omega) (by decide)]
                ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1621#64) 961 (0x3a0 + 0x48 - 961) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                ir_call (VDec.Lift.abiCallSpecSret 7 0 (mlkemEncaps1CallSpec K hdrPtr (ab 0 + 0x1d70#64) esPtr ssPtr
                  (ab 0 + 0x1260#64) .full .full s.uc.hdr letRand B.mlkemEncaps1Stack))
                · rw [henc1]; dsimp only [MlkemEncaps1OutOwn]
                  -- Reclaim letRand at 0x1d70..0x1d90 -> uninit
                  have hrand_uninit : ptsTo (ab 0 + 0x1d70#64) .full letRand.toList ⊢
                      |==> ptsToUninit (ab 0 + 0x1d70#64) 32 := by
                    have h := ptsTo_uninit_of_full (ab 0 + 0x1d70#64) letRand.toList
                    rwa [show letRand.toList.length = 32 from letRand.2] at h
                  ir_sep_rw [hrand_uninit]
                  ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1d70#64) (ab 0 + 0x1d90#64) 32 (0x190 - 32) (by bv_omega) (by decide)]
                  ir_steps
                  ir_branch_bv htag1
                  · exfalso; revert htag1; decide
                  · -- B26: store hdrCap -> 0x28, shim, alloc(0x3c0, 1) -> ct1Buf1
                    ir_enter; ir_steps
                    ir_call rustNoAllocShimSpec
                    · ir_steps
                      let pa2 := pa - mallocPhysCost 2080 - mallocPhysCost 32
                      let sa2 := sa - mallocSlotsCost 2080 - mallocSlotsCost 32
                      have hpa3_ok : mallocPhysCost 960 ≤ pa2 := by unfold headerReceivedArmPhys at hpa; dsimp [pa2]; omega
                      have hsa3_ok : mallocSlotsCost 960 ≤ sa2 := by unfold headerReceivedArmSlots at hsa; dsimp [sa2]; omega
                      ir_call (rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
                      · revert r0; intro ct1Buf1; ir_pure_left ⟨hct1_nz, hct1_al, _, hct1_bd⟩
                        ir_steps; ir_branch_bv hct1_z
                        · exfalso; exact hct1_nz (of_decide_eq_true hct1_z)
                        · -- B27: store hdrLen -> 0x20, memcpy(ct1Buf1, 0x1260 ||| 1, 960), shim, alloc(41, 1) -> infoPtr
                          ir_enter; ir_steps
                          have hor1 : (ab 0 + BitVec.ofInt 64 4704) ||| 1#64 = ab 0 + 0x1260#64 + 1#64 := by
                            change (ab 0 + 0x1260#64) ||| 1#64 = ab 0 + 0x1260#64 + 1#64
                            exact even_or_one (ab 0 + 0x1260#64) hab_1260_even
                          rw [hor1]
                          ir_call (memcpyUninitSpec .full ct1Vec.toList)
                          · -- Reclaim 0x1260 (1B tag + 960B ct1) + 0x1621..0x1648 -> 0x1260..0x1600 + 0x1600..0x1648
                            ir_alloca_reclaim (ab 0 + 0x1260#64), 1
                            have hct1_src_u : ptsTo (ab 0 + 0x1260#64 + 1#64) .full ct1Vec.toList ⊢
                                |==> ptsToUninit (ab 0 + 0x1260#64 + 1#64) 960 := by
                              have h := ptsTo_uninit_of_full (ab 0 + 0x1260#64 + 1#64) ct1Vec.toList
                              rwa [show ct1Vec.toList.length = 960 from ct1Vec.2] at h
                            ir_sep_rw [hct1_src_u]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 1#64) 1 960 rfl (by decide)]
                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1621#64) 961 (0x3a0 + 0x48 - 961) (by bv_omega) (by decide)]
                            ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1600#64) 0x3a0 0x48 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                            ir_call rustNoAllocShimSpec
                            · ir_steps
                              let pa3 := pa2 - mallocPhysCost 960
                              let sa3 := sa2 - mallocSlotsCost 960
                              have hpa4_ok : mallocPhysCost 41 ≤ pa3 := by unfold headerReceivedArmPhys at hpa; dsimp [pa3, pa2]; omega
                              have hsa4_ok : mallocSlotsCost 41 ≤ sa3 := by unfold headerReceivedArmSlots at hsa; dsimp [sa3, sa2]; omega
                              ir_call (rdlAllocSpec m.Heap m.Block pa3 sa3 m.mallocStackNeed)
                              · revert r0; intro infoPtr; ir_pure_left ⟨hinfo_nz, hinfo_al, _, hinfo_bd⟩
                                ir_steps; ir_branch_bv hinfo_z
                                · exfalso; exact hinfo_nz (of_decide_eq_true hinfo_z)
                                · -- B28: fill infoPtr (41B), hkdf_to_vec (24), Authenticator::update (13),
                                  -- copy auth' (0x1060->0x1260), shim, alloc(960, 1) -> ct1Buf2
                                  ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes 32 1 scka_len_eq hscka_bd]
                                  ir_sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka (sckaKeyInfoAtom.bytes.take 32) 16 16 (by decide) (by rw [scka_len_eq] at hscka_bd; omega)]
                                  ir_sep_rw [ptsToUninit_split_at infoPtr (infoPtr + 16#64) 16 25 rfl (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (infoPtr + 16#64) (infoPtr + 32#64) 16 9 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (infoPtr + 32#64) (infoPtr + 33#64) 1 8 (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1d70#64) (ab 0 + 0x1d88#64) 24 (0x190 - 24) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                  ir_enter; ir_steps
                                  rw [cliSpqrSendCallees_symAddr_64]
                                  ir_steps
                                  rw [cliSpqrSendCallees_symAddr_65]
                                  -- Rejoin sckaKeyInfoAtom.bytes and infoPtr (41B = info)
                                  have hscka_re : (ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka ((sckaKeyInfoAtom.bytes.take 32).take 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka ((sckaKeyInfoAtom.bytes.take 32).drop 16) ∗
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka (sckaKeyInfoAtom.bytes.drop 32)) =
                                      ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes := by
                                    have j1 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka
                                      (sckaKeyInfoAtom.bytes.take 32) (sckaKeyInfoAtom.bytes.drop 32) 32 1 rfl (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                                    rw [List.take_append_drop] at j2
                                    rw [← sepConj_assoc, j1, j2]
                                  ir_sep_rw [hscka_re]
                                  have hinfo_re : (ptsTo infoPtr .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).take 16) 0)) ∗
                                      ptsTo (infoPtr + 16#64) .full (leBytes128 (word128OfBytesLE ((sckaKeyInfoAtom.bytes.take 32).drop 16) 0)) ∗
                                      ptsToU8 (infoPtr + 32#64) .full (BitVec.truncate 8 0x79#32) ∗
                                      ptsToU64 (infoPtr + 33#64) .full (rev64 s.uc.epoch)) =
                                      ptsTo infoPtr .full info := by
                                    unfold ptsToU8 ptsToU64
                                    rw [q16_roundtrip (by decide), q16_roundtrip (by decide),
                                        leBytes64_rev64_eq_u64ToBeBytes,
                                        show BitVec.truncate 8 0x79#32 = 0x79#8 from rfl]
                                    have j1 := ptsTo_join2 infoPtr (infoPtr + 16#64)
                                      ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16
                                      rfl (by decide) (by decide) (by bv_omega)
                                    rw [List.take_append_drop] at j1
                                    have j2 := ptsTo_join2 (infoPtr + 32#64) (infoPtr + 33#64) [0x79#8] (u64ToBeBytes s.uc.epoch) 1 8
                                      (by bv_omega) rfl (by simp [u64ToBeBytes]) (by bv_omega)
                                    have j3 := ptsTo_join2 infoPtr (infoPtr + 32#64) (sckaKeyInfoAtom.bytes.take 32) ([0x79#8] ++ u64ToBeBytes s.uc.epoch) 32 9
                                      rfl (by decide) (by simp [u64ToBeBytes]) (by bv_omega)
                                    have hinfo_eq : sckaKeyInfoAtom.bytes.take 32 ++ ([0x79#8] ++ u64ToBeBytes s.uc.epoch) = info := by
                                      rw [← List.append_assoc, scka_prefix_eq]
                                    rw [← sepConj_assoc, j1, j2, j3, hinfo_eq]
                                  ir_sep_rw [hinfo_re]
                                  ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes =
                                    ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) by rw [cst32_0_eq]]
                                  let pa4 := pa3 - mallocPhysCost 41
                                  let sa4 := sa3 - mallocSlotsCost 41
                                  have hpa_hk : B.hkdfToVecPhys ≤ pa4 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2]; omega
                                  have hsa_hk : B.hkdfToVecSlots ≤ sa4 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2]; omega
                                  ir_call (VDec.Lift.abiCallSpecSret 7 0 (hkdfToVecCallSpec F m.Heap m.Block
                                    (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr (ab 0 + 0x1d70#64)
                                    dqZ32 .full .full (List.replicate 32 0#8) ssVec.toList info 32
                                    pa4 sa4 B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack))
                                  · ir_exists pa5; ir_exists sa5; ir_pure_left ⟨hpa5, hsa5⟩
                                    ir_sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) =
                                      ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes by rw [cst32_0_eq]]
                                    -- Reassemble AuthenticatorOwn at 0x1060..0x1090
                                    ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1060#64) (ab 0 + 0x1070#64) (ab 0 + 0x1080#64) auth0Bs
                                      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth0Len hab_1060_48]
                                    ir_sep_rw [hauth0Rec (ab 0 + 0x1060#64) hab_1060_48]
                                    -- Unpack SpqrByteVecOwn secret at 0x1d70 to read secPtr, secLen (32) for authUpdate
                                    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                                    ir_exists secCap; ir_exists secPtr; ir_pure_left hsecVec
                                    have hsec_nz : secCap ≠ 0 := by intro h; have := hsecVec.2.1; rw [hsec_len, h] at this; omega
                                    simp only [hsec_nz, ite_false, ite_true]
                                    ir_steps
                                    have hpa_au : B.authUpdatePhys ≤ pa5 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                    have hsa_au : B.authUpdateSlots ≤ sa5 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                    ir_call (authUpdateCallSpec F m.Heap m.Block (ab 0 + 0x1060#64) secPtr .full
                                      s.uc.auth s.uc.epoch secret pa5 sa5 B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
                                    · ir_exists pa6; ir_exists sa6; ir_pure_left ⟨hpa6, hsa6⟩
                                      -- Repack SpqrByteVecOwn secret at 0x1d70
                                      have hsec_re : (ptsToU64 (ab 0 + 0x1d70#64) .full (BitVec.ofNat 64 secCap) ∗
                                          ptsToU64 (ab 0 + 0x1d70#64 + 8#64) .full secPtr ∗
                                          ptsToU64 (ab 0 + 0x1d70#64 + 16#64) .full (BitVec.ofNat 64 secret.length) ∗
                                          ptsTo secPtr .full secret ∗
                                          ptsToUninit (secPtr + BitVec.ofNat 64 secret.length) (secCap - secret.length) ∗
                                          m.Block secPtr secCap) ⊢
                                          SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret := by
                                        unfold SpqrByteVecOwn Protocol.DefsLayout.RustVecU8Own
                                        refine Entails.trans ?_ (sepExists_intro _ secCap)
                                        refine Entails.trans ?_ (sepExists_intro _ secPtr)
                                        refine pure_sepConj_intro_left hsecVec ?_
                                        simp only [hsec_nz, ite_false, ite_true]; sep_perm
                                      ir_sep_rw [hsec_re]
                                      -- Copy auth' from 0x1060 -> 0x1260
                                      ir_sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1060#64) (by bv_omega)]
                                      ir_exists auth1Bs; ir_exists auth1H; ir_pure_left ⟨hauth1Len, hauth1Rec⟩
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64) auth1Bs 16 32 hauth1Len (by bv_omega)]
                                      ir_sep_rw [ptsTo_split2 (ab 0 + 0x1060#64 + 16#64) (auth1Bs.drop 16) 16 16 (by simp [hauth1Len]) (by bv_omega)]
                                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) 16 (0x3a0 - 16) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1270#64) (ab 0 + 0x1280#64) 16 (0x3a0 - 32) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                      ir_sep_rw [ptsToUninit_split_at (ab 0 + 0x1280#64) (ab 0 + 0x1290#64) 16 (0x3a0 - 48) (by rw [BitVec.add_assoc]; rfl) (by decide)]
                                      ir_steps
                                      ir_call rustNoAllocShimSpec
                                      · ir_steps
                                        have hpa7_ok : mallocPhysCost 960 ≤ pa6 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                        have hsa7_ok : mallocSlotsCost 960 ≤ sa6 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                        ir_call (rdlAllocSpec m.Heap m.Block pa6 sa6 m.mallocStackNeed)
                                        · revert r0; intro ct1Buf2; ir_pure_left ⟨hct12_nz, hct12_al, _, hct12_bd⟩
                                          ir_steps; ir_branch_bv hct12_z
                                          · exfalso; exact hct12_nz (of_decide_eq_true hct12_z)
                                          · -- Reassemble auth' at 0x1260, reclaim 0x950..0x9a8, 0xb38..0xcf0, 0xfd8, 0x1060..0x1090, infoPtr, ssPtr -> b29_to_b50
                                            ir_sep_rw [repack_3x16_q16 (ab 0 + 0x1260#64) (ab 0 + 0x1270#64) (ab 0 + 0x1280#64) auth1Bs
                                              (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) hauth1Len (by omega)]
                                            ir_sep_rw [hauth1Rec (ab 0 + 0x1260#64) (by omega)]
                                            ir_alloca_reclaim (ab 0 + 0x1060#64), 16
                                            ir_alloca_reclaim (ab 0 + 0x1060#64 + 16#64), 16
                                            ir_alloca_reclaim (ab 0 + 0x1060#64 + 16#64 + 16#64), 16
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 16#64) 16 16 rfl (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 16#64 + 16#64) 32 16 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1090#64) 48 (0x200 - 48) (by bv_omega) (by decide)]
                                            ir_alloca_reclaim (ab 0 + 0x950#64), 8
                                            ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64), 16
                                            ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64 + 16#64), 16
                                            ir_alloca_reclaim (ab 0 + 0x950#64 + 8#64 + 16#64 + 16#64), 16
                                            ir_alloca_reclaim (ab 0 + 0x988#64), 8
                                            ir_alloca_reclaim (ab 0 + 0x988#64 + 8#64), 8
                                            ir_alloca_reclaim (ab 0 + 0x988#64 + 16#64), 8
                                            ir_alloca_reclaim (ab 0 + 0x9a0#64), 8
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64) 8 16 rfl (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64 + 16#64) 24 16 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x950#64 + 8#64 + 16#64 + 16#64) 40 16 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x988#64) 56 8 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x988#64 + 8#64) 64 8 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x988#64 + 16#64) 72 8 (by bv_omega) (by decide)]
                                            ir_sep_rw [ptsToUninit_join2 (ab 0 + 0x950#64) (ab 0 + 0x9a0#64) 80 8 (by bv_omega) (by decide)]
                                            ir_alloca_reclaim (ab 0 + 0xb38#64), 440
                                            ir_alloca_reclaim (ab 0 + 0xfd8#64), 8
                                            have hinfo_u : ptsTo infoPtr .full info ⊢ |==> ptsToUninit infoPtr 41 := by
                                              have h := ptsTo_uninit_of_full infoPtr info; rwa [hinfo_len] at h
                                            have hss_u : ptsTo ssPtr .full ssVec.toList ⊢ |==> ptsToUninit ssPtr 32 := by
                                              have h := ptsTo_uninit_of_full ssPtr ssVec.toList
                                              rwa [show ssVec.toList.length = 32 from ssVec.2] at h
                                            ir_sep_rw [hinfo_u, hss_u]
                                            have hpa_b29 : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa6 - mallocPhysCost 960 := by
                                              unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                            have hsa_b29 : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa6 - mallocSlotsCost 960 := by
                                              unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                            refine VDec.IR.IRReaches.conseq (by
                                              simp only [hhdr_nz, ite_false, show (BitVec.zeroExtend 64 0x820#32).toNat = 2080 from rfl,
                                                show (BitVec.zeroExtend 64 0x3c0#32).toNat = 960 from rfl,
                                                show (BitVec.zeroExtend 64 0x20#32).toNat = 32 from rfl,
                                                show (BitVec.zeroExtend 64 0x29#32).toNat = 41 from rfl]
                                              sep_perm)
                                              (b29_to_b50 pl m F K B abortPre callocStack ab retQ dqLog
                                                auth' s.receiving_ek s.uc.hdr esVec.toList ct1Vec.toList secret s.uc.epoch
                                                hhdr_len esVec.2 ct1Vec.2 hsec_len enc0 enc1 chunk henc hnc
                                                ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 hdrCap
                                                hct1_nz (by simpa [BitVec.zeroExtend] using hct1_bd)
                                                hct12_nz (by simpa [BitVec.zeroExtend] using hct12_bd)
                                                hinfo_nz hss_nz hhdrVec.2
                                                hes_nz (by simpa [BitVec.zeroExtend] using hes_bd)
                                                (pa6 - mallocPhysCost 960) (sa6 - mallocSlotsCost 960)
                                                hpa_b29 hsa_b29 hab_al hab_bnd _ fun pa' sa' esCap esPtr' hpa' hsa' => ?_)
                                            have hpa'_le : pa - headerReceivedArmPhys B ≤ pa' := by
                                              unfold headerReceivedArmPhys; dsimp [pa4, pa3, pa2] at hpa5; omega
                                            have hsa'_le : sa - headerReceivedArmSlots B ≤ sa' := by
                                              unfold headerReceivedArmSlots; dsimp [sa4, sa3, sa2] at hsa5; omega
                                            refine VDec.IR.IRReaches.conseq ?_ (hk pa' sa' esCap esPtr' hpa'_le hsa'_le)
                                            refine Entails.trans (by sep_perm : _ ⊢
                                              (ptsToUninit (ab 0 + 0x950#64) 0x58 ∗
                                               ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗
                                               ptsToUninit (ab 0 + 0xb38#64) (0xcf0 - 0xb38) ∗
                                               ptsToUninit (ab 0 + 0xcf0#64) (0xfd8 - 0xcf0) ∗
                                               ptsToUninit (ab 0 + 0xfd8#64) 8 ∗
                                               ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                               ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
                                               ptsToUninit (ab 0 + 0x1020#64) 0x40 ∗
                                               ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                               ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗
                                               ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
                                               ptsToUninit (ab 0 + 0x1648#64) (0x1bc0 - 0x1648) ∗
                                               ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗
                                               ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                               ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
                                               ptsToUninit (ab 0 + 0x1f00#64) (0x1f20 - 0x1f00)) ∗ _) ?_
                                            refine Entails.trans (sepConj_mono_left _ (merge_hr_scratch (ab 0))) ?_
                                            simp only [List.length_replicate]; sep_cancel
                                        · exact ⟨pa6, sa6, rfl⟩
                                        · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa7_ok, hsa7_ok⟩
                                      · rfl
                                    · exact ⟨ab 0 + 0x1060#64, secPtr, .full, s.uc.auth, s.uc.epoch, secret, pa5, sa5,
                                        hauth_rk, hsec_len, rfl⟩
                                    · exact ⟨rfl, rfl, rfl, rfl, hab_1060_al, hab_1060_48,
                                        by have h1 := hsecVec.2.2.2.2; have h2 := hsecVec.2.1; dsimp only [secret] at hsec_len ⊢; omega,
                                        by rw [hauth_rk, hsec_len]; unfold MAX_MALLOC_REQ; decide, hpa_au, hsa_au⟩
                                  · exact ⟨pl.atomAddr cst32_off0Atom.id, ssPtr, infoPtr, ab 0 + 0x1d70#64,
                                      dqZ32, .full, .full, List.replicate 32 0#8, ssVec.toList, info, 32, pa4, sa4,
                                      by decide, rfl⟩
                                  · exact ⟨rfl, rfl, rfl, by rw [List.Vector.toList_length]; rfl, rfl, by rw [hinfo_len]; rfl, rfl, rfl,
                                      by simpa using hz32_bd, by rw [List.Vector.toList_length]; simpa [BitVec.zeroExtend] using hss_bd,
                                      by rw [hinfo_len]; simpa [BitVec.zeroExtend] using hinfo_bd,
                                      hab_1d70_al, hab_1d70_24, by decide, by unfold MAX_MALLOC_REQ; decide, hpa_hk, hsa_hk⟩
                              · exact ⟨pa3, sa3, rfl⟩
                              · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa4_ok, hsa4_ok⟩
                            · rfl
                          · exact ⟨.full, ct1Vec.toList, rfl⟩
                          · exact ⟨by rw [List.Vector.toList_length]; rfl, by simpa [BitVec.zeroExtend] using hct1_bd, hab_1261_960⟩
                      · exact ⟨pa2, sa2, rfl⟩
                      · exact ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                    · rfl
                · exact ⟨hdrPtr, ab 0 + 0x1d70#64, esPtr, ssPtr, ab 0 + 0x1260#64, .full, .full, s.uc.hdr, letRand, rfl⟩
                · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hterm, by omega,
                    by have := hhdrVec.2.2.2.2; have := hhdrVec.2.1; omega,
                    hab_1d70_32, by simpa [BitVec.zeroExtend] using hes_bd, by simpa [BitVec.zeroExtend] using hss_bd, hab_1260_961⟩
            · exact ⟨pa - mallocPhysCost 2080, sa - mallocSlotsCost 2080, rfl⟩
            · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
          · rfl
      · exact ⟨pa, sa, rfl⟩
      · exact ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
    · rfl
  · exact Or.inr ⟨dqTape, ab 0 + 0x1be0#64, nextPtr, List.replicate 32 0#8, tape, rfl⟩
  · exact ⟨rfl, by decide, by simpa [List.length_replicate] using hab_1be0_32⟩

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
