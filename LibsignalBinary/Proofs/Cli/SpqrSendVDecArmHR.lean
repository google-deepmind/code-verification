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
import LibsignalBinary.Proofs.Common.FastSep

/-!
# VDec `States::HeaderReceived` Arm (`B23..B35 -> B51`) (`Cli.SpqrSendVDecArmHR`)

Proves the `States::HeaderReceived` arm (`B23 -> B34 -> B51`) of
`GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp.cliSpqrSendCoins_l2`, parametric over the `B51` continuation.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_right sepExists_intro sepExists_elim
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_trans bupd_sepConj bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface CALLOC_ALLZEROP_ZERO_MAX)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec)
open CryptoGames.MLKEM (Mlkem768Encaps1Terminates)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Authenticator States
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
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (hkdfToVecCallSpec authUpdateCallSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost mlkemEncaps1CallSpec MlkemEncaps1OutOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sckaKeyInfoAtom PolyEncoderEncodeResTag64Own
  polyEncoderEncodeBytesTag64CallSpec polyEncoderNextChunkTag64PtrSpec relocatable_polyEncoderTag64Own
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (encWF_of_encodeBytes_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (relocatable_polyDecoderOwn relocatable_authenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn PolyEncoderBodyOwn relocatable_polyEncoderBodyOwn
  relocatable_unchunkedCt1SentOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (leBytes64_rev64_eq_u64ToBeBytes)
open LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1 (
  headerReceivedArmPhys headerReceivedArmSlots
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  SpqrSendAbOk hab_off hab_al8 cliSpqrSendSymAddr cliSpqrSendSymAddr_syms cliSpqrSendSymAddr_27
  cliSpqrSendEnvCtx listAt regsOfGpr frame_pure_pre wp_reloc_open
  call_sret call_sret_bupd call_gpr1 call_gpr1_bupd call_void call_void_bupd
  v4_w128_rt v4_w64_rt
  ptsTo_split2 ptsTo_split2_dq ptsTo_join2 ptsTo_join2_dq
  ptsToU64_pair_eq_ptsTo16 ptsTo16_eq_ptsToU64_pair
  ncExtraPre_intro pack_spqrByteVecOwn pack_spqrByteVecOwn_exact
  ptsTo_full_to_uninit_len ptsToU64_to_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple (
  chunkOwn_split16_at chunkOwn_pack16 v4_w16_rt ptsToU16_to_uninit bupd_merge2
  b34_ct1_sampled_join_ok
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem cliSpqrSendSymAddr_21 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 21 = pl.atomAddr sckaKeyInfoAtom.id := by
  have h := cliSpqrSendSymAddr_syms pl ⟨21, .atom sckaKeyInfoAtom.id 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

private theorem cliSpqrSendSymAddr_22 (pl : LinkPlacement) :
    cliSpqrSendSymAddr pl 22 = pl.atomAddr cst32_off0Atom.id := by
  have h := cliSpqrSendSymAddr_syms pl ⟨22, .atom cst32_off0Atom.id 0, 0⟩ (by decide +kernel)
  simpa [LinkPlacement.resolveTarget] using h

private theorem elim_memcpy_post {dst src : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {r0 : BitVec 64} {Frame Q : SepProp}
    (h : (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ Frame) ⊢ Q) :
    ((ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜r0 = dst⌝) ∗ Frame) ⊢ Q := by
  refine Entails.trans (by sep_perm : _ ⊢ ⌜r0 = dst⌝ ∗ (ptsTo dst .full bs ∗ ptsTo src dq bs ∗ Frame)) ?_
  exact pure_sepConj_elim_left fun _ => h

private theorem elim_pure_left_assoc {P : Prop} {A Frame Q : SepProp}
    (h : P → (A ∗ Frame) ⊢ Q) : ((⌜P⌝ ∗ A) ∗ Frame) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem elim_exists_assoc {α : Sort*} {P : α → SepProp} {Frame Q : SepProp}
    (h : ∀ x, (P x ∗ Frame) ⊢ Q) : (AtomSep.sepExists P ∗ Frame) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

private theorem elim_void_assoc {P Frame Q : SepProp}
    (h : (P ∗ Frame) ⊢ Q) : ((emp ∗ P) ∗ Frame) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem elim_void_emp {Frame Q : SepProp} (h : Frame ⊢ Q) : (emp ∗ Frame) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem z32_v4_join (p : BitVec 64) :
    (ptsTo p .full (Val.encodeLE .w128 (.v128 0#128)) ∗
     ptsTo (p + 16#64) .full (Val.encodeLE .w128 (.v128 0#128))) =
    ptsTo p .full (List.replicate 32 0#8) := by
  have hz : (Val.encodeLE .w128 (.v128 0#128)).length = 16 := by decide
  have hcat : List.replicate 32 (0#8 : BitVec 8) =
      Val.encodeLE .w128 (.v128 0#128) ++ Val.encodeLE .w128 (.v128 0#128) := by decide
  rw [hcat, AtomSep.ptsTo_append (by simp [hz]), hz]

private theorem split_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) :=
  ptsTo_split2 p bs 16 16 (by omega) hbnd

private theorem join_32_2x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 32)
    (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full (bs.drop 16)) = ptsTo p .full bs := by
  have h := ptsTo_join2 p (p + 16#64) (bs.take 16) (bs.drop 16) 16 16 rfl
    (by simp [hlen]) (by simp [hlen]) hbnd
  rwa [List.take_append_drop] at h

private theorem split_48_3x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 48)
    (hbnd : p.toNat + 48 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full (bs.drop 32)) := by
  have h1 := ptsTo_split2 p bs 16 32 hlen hbnd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 16 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop]

private theorem join_48_3x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 48)
    (hbnd : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (bs.take 16) ∗
     ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 32#64) .full (bs.drop 32)) = ptsTo p .full bs :=
  (split_48_3x16 p bs hlen hbnd).symm

private theorem bvBswap64_eq_rev64 (x : BitVec 64) :
    ProofLib.V4.bvBswap .w64 x = rev64 x := by
  unfold ProofLib.V4.bvBswap rev64; bv_omega

private theorem even_or_one (x : BitVec 64) (heven : x.toNat % 2 = 0) :
    (x ||| 1#64) = x + 1#64 := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_or, BitVec.toNat_add]
  have hlt : x.toNat + 1 < 2 ^ 64 := by have := x.isLt; omega
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hlt,
      show x.toNat = 2 * (x.toNat / 2) by omega]
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero, show 2 * (x.toNat / 2) % 2 = 0 by omega,
      show (2 * (x.toNat / 2) + 1) % 2 = 1 by omega]; decide
  | succ k =>
    simp only [Nat.testBit_succ, show 2 * (x.toNat / 2) / 2 = x.toNat / 2 by omega,
      show (2 * (x.toNat / 2) + 1) / 2 = x.toNat / 2 by omega,
      show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit, Bool.or_false]

private theorem scka_prefix_eq : sckaKeyInfoAtom.bytes.take 32 ++ [0x79#8] = sckaKeyInfoPrefix := by
  decide

private theorem cst32_0_eq : cst32_off0Atom.bytes = List.replicate 32 0#8 := by decide

private theorem scka_len_eq : sckaKeyInfoAtom.bytes.length = 33 := by decide

private theorem polyEncoderTag64Own_split_tag (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∧
          (ptsToU64 ptr .full tag64 ∗ rest ⊢ PolyEncoderTag64Own block ptr .full enc)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
  have step : ∀ (tag : BitVec 64) (sliceP : SepProp) (lenProp : Prop),
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP) ⊢
      ∃ₛ (tag64 : BitVec 64) (rest : SepProp),
        ⌜tag64 = tag ∧ (ptsToU64 ptr .full tag64 ∗ rest ⊢
          ∃ₛ pad1 : List (BitVec 8),
            ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
            ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
            ⌜lenProp⌝ ∗ ptsToU64 ptr .full tag ∗ sliceP)⌝ ∗
        ptsToU64 ptr .full tag64 ∗ rest := by
    intro tag sliceP lenProp
    refine Entails.trans ?_ (sepExists_intro _ tag)
    refine Entails.trans ?_ (sepExists_intro _
      (∃ₛ pad1 : List (BitVec 8),
        ⌜ptr.toNat + 0x190 ≤ 2 ^ 64 ∧ pad1.length = 4⌝ ∗
        ptsToU32 (ptr + 0x188#64) .full enc.idx ∗ ptsTo (ptr + 0x18c#64) .full pad1 ∗
        ⌜lenProp⌝ ∗ sliceP))
    refine pure_sepConj_intro_left ⟨rfl, ?_⟩ ?_
    · rw [sepExists_sepConj_right]; apply sepExists_elim; intro pad1
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      refine Entails.trans (by sep_perm) (pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h (by sep_perm))
    · apply sepExists_elim; intro pad1; apply pure_sepConj_elim_left; intro h
      refine Entails.trans (by sep_perm) (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ pad1)
      exact pure_sepConj_intro_left h (by sep_perm)
  unfold PolyEncoderTag64Own
  cases hs : enc.s with
  | points pts => exact step 0#64 _ _
  | polys polys => exact step 1#64 _ _

private theorem polyEncoderTag64Own_eq_tag_and_body (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (enc : PolyEncoder) :
    PolyEncoderTag64Own block ptr .full enc ⊢
      ptsToU64 ptr .full (match enc.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
      PolyEncoderBodyOwn block (ptr + 8#64) .full enc := by
  cases hs : enc.s <;> {
    unfold PolyEncoderTag64Own PolyEncoderBodyOwn; simp only [hs]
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
    statesTagWord (.ct1Sampled s') = (match s'.sending_ct1.s with | .points _ => 0#64 | .polys _ => 1#64) :=
  rfl

private theorem ct1Sampled_tag_cmn1_false (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) + 1#64 == 0#64) = false := by
  cases enc.s <;> simp

private theorem tag01_ne_two (enc : PolyEncoder) :
    ((match enc.s with | .points _ => 0#64 | .polys _ => 1#64) == 2#64) = false := by
  cases enc.s <;> rfl

private theorem pack_uc_ct1Sent_1420 {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (hab_bnd : ab0.toNat + 0x1f20 ≤ 2 ^ 64) (auth' : Authenticator)
    (hdr es ct1 : List (BitVec 8)) (hdrCap : Nat) (hdrPtr esPtr ct1Ptr epoch : BitVec 64)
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
     ptsToU64 (ab0 + 0x1438#64) .full 0x820#64 ∗
     ptsToU64 (ab0 + 0x1440#64) .full esPtr ∗
     ptsToU64 (ab0 + 0x1448#64) .full 0x820#64 ∗
     ptsTo esPtr .full es ∗ block esPtr 2080 ∗
     ptsToU64 (ab0 + 0x1450#64) .full 0x3c0#64 ∗
     ptsToU64 (ab0 + 0x1458#64) .full ct1Ptr ∗
     ptsToU64 (ab0 + 0x1460#64) .full 0x3c0#64 ∗
     ptsTo ct1Ptr .full ct1 ∗ block ct1Ptr 960 ∗
     ptsToU64 (ab0 + 0x1468#64) .full epoch) ⊢
    UnchunkedCt1SentOwn (F := F) block (ab0 + 0x13f0#64) .full
      { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 } := by
  have h1 := pack_spqrByteVecOwn block (ab0 + 0x13f0#64 + 0x30#64) hdrPtr hdrCap hdr ⟨by bv_omega, hhdr_vec⟩
  have h2 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x48#64) esPtr 2080 es hes_len
    (by decide) (by decide) (by bv_omega) hes_nz hes_bd
  have h3 := pack_spqrByteVecOwn_exact block (ab0 + 0x13f0#64 + 0x60#64) ct1Ptr 960 ct1 hct1_len
    (by decide) (by decide) (by bv_omega) hct1_nz hct1_bd
  simp only [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by bv_omega,
    show ab0 + 0x1420#64 + 8#64 = ab0 + 0x1428#64 by bv_omega,
    show ab0 + 0x1420#64 + 16#64 = ab0 + 0x1430#64 by bv_omega,
    show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by bv_omega,
    show ab0 + 0x1438#64 + 8#64 = ab0 + 0x1440#64 by bv_omega,
    show ab0 + 0x1438#64 + 16#64 = ab0 + 0x1448#64 by bv_omega,
    show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by bv_omega,
    show ab0 + 0x1450#64 + 8#64 = ab0 + 0x1458#64 by bv_omega,
    show ab0 + 0x1450#64 + 16#64 = ab0 + 0x1460#64 by bv_omega] at h1 h2 h3
  unfold UnchunkedCt1SentOwn
  rw [show ab0 + 0x13f0#64 + 0x30#64 = ab0 + 0x1420#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x48#64 = ab0 + 0x1438#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x60#64 = ab0 + 0x1450#64 by bv_omega,
      show ab0 + 0x13f0#64 + 0x78#64 = ab0 + 0x1468#64 by bv_omega]
  refine pure_sepConj_intro_left (by bv_omega) ?_
  exact Entails.trans (by sep_perm)
    (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 Entails.rfl))))

private theorem elim_nc_post {A B C : SepProp} {pl : LinkPlacement} {H : Nat → Nat → SepProp}
    {Bud : CliSpqrSendBudgets} {pa sa : Nat} {Q : SepProp}
    (h : ∀ pa' sa', pa - Bud.nextChunkPhys ≤ pa' → sa - Bud.nextChunkSlots ≤ sa' →
      (A ∗ B ∗ SpqrOnceStorageInv pl ∗ H pa' sa' ∗ C) ⊢ Q) :
    ((A ∗ B ∗ NextChunkExtraPost pl H Bud pa sa) ∗ C) ⊢ Q := by
  dsimp only [NextChunkExtraPost]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ pa' sa', ⌜pa - Bud.nextChunkPhys ≤ pa' ∧ sa - Bud.nextChunkSlots ≤ sa'⌝ ∗
      SpqrOnceStorageInv pl ∗ H pa' sa') ∗ (A ∗ B ∗ C)) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun pa' => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
  exact Entails.trans (by sep_perm) (h pa' sa' hpa' hsa')

private theorem pull_3rd {A B C D Q : SepProp} (h : (C ∗ A ∗ B ∗ D) ⊢ Q) :
    (A ∗ B ∗ C ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm) h

private theorem bupd_merge3 {A B C : SepProp} {a1 a2 a3 : BitVec 64} {n1 n2 n3 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (hsum : n1 + n2 + n3 = tot) :
    (A ∗ B ∗ C) ⊢ |==> ptsToUninit a1 tot :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C) ⊢ (A ∗ B) ∗ C)
    (bupd_merge2 (bupd_merge2 h1 h2 ha2 rfl) h3 ha3 hsum)

private theorem bupd_merge4 {A B C D : SepProp} {a1 a2 a3 a4 : BitVec 64} {n1 n2 n3 n4 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3) (h4 : D ⊢ |==> ptsToUninit a4 n4)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (ha4 : a1 + BitVec.ofNat 64 (n1 + n2 + n3) = a4) (hsum : n1 + n2 + n3 + n4 = tot) :
    (A ∗ B ∗ C ∗ D) ⊢ |==> ptsToUninit a1 tot :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ D) ⊢ (A ∗ B ∗ C) ∗ D)
    (bupd_merge2 (bupd_merge3 h1 h2 h3 ha2 ha3 rfl) h4 ha4 hsum)

private theorem bupd_merge5 {A B C D E : SepProp} {a1 a2 a3 a4 a5 : BitVec 64}
    {n1 n2 n3 n4 n5 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (h3 : C ⊢ |==> ptsToUninit a3 n3) (h4 : D ⊢ |==> ptsToUninit a4 n4)
    (h5 : E ⊢ |==> ptsToUninit a5 n5)
    (ha2 : a1 + BitVec.ofNat 64 n1 = a2) (ha3 : a1 + BitVec.ofNat 64 (n1 + n2) = a3)
    (ha4 : a1 + BitVec.ofNat 64 (n1 + n2 + n3) = a4)
    (ha5 : a1 + BitVec.ofNat 64 (n1 + n2 + n3 + n4) = a5)
    (hsum : n1 + n2 + n3 + n4 + n5 = tot) :
    (A ∗ B ∗ C ∗ D ∗ E) ⊢ |==> ptsToUninit a1 tot :=
  Entails.trans (by sep_perm : (A ∗ B ∗ C ∗ D ∗ E) ⊢ (A ∗ B ∗ C ∗ D) ∗ E)
    (bupd_merge2 (bupd_merge4 h1 h2 h3 h4 ha2 ha3 ha4 rfl) h5 ha5 hsum)

private theorem split_80_10x8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 80)
    (hbnd : p.toNat + 80 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 8) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 8) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 8) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 8) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 8) ∗
       ptsTo (p + 40#64) .full ((bs.drop 40).take 8) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 8) ∗
       ptsTo (p + 56#64) .full ((bs.drop 56).take 8) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 8) ∗
       ptsTo (p + 72#64) .full (bs.drop 72)) := by
  have step : ∀ (q : BitVec 64) (xs : List (BitVec 8)) (k : Nat),
      xs.length = 8 + k → q.toNat + (8 + k) ≤ 2 ^ 64 →
      ptsTo q .full xs = (ptsTo q .full (xs.take 8) ∗ ptsTo (q + 8#64) .full (xs.drop 8)) :=
    fun q xs k hl hb => ptsTo_split2 q xs 8 k hl hb
  rw [step p bs 72 hlen hbnd,
      step (p + 8#64) (bs.drop 8) 64 (by simp [hlen]) (by bv_omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega, List.drop_drop,
      step (p + 16#64) (bs.drop 16) 56 (by simp [hlen]) (by bv_omega),
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega, List.drop_drop,
      step (p + 24#64) (bs.drop 24) 48 (by simp [hlen]) (by bv_omega),
      show p + 24#64 + 8#64 = p + 32#64 by bv_omega, List.drop_drop,
      step (p + 32#64) (bs.drop 32) 40 (by simp [hlen]) (by bv_omega),
      show p + 32#64 + 8#64 = p + 40#64 by bv_omega, List.drop_drop,
      step (p + 40#64) (bs.drop 40) 32 (by simp [hlen]) (by bv_omega),
      show p + 40#64 + 8#64 = p + 48#64 by bv_omega, List.drop_drop,
      step (p + 48#64) (bs.drop 48) 24 (by simp [hlen]) (by bv_omega),
      show p + 48#64 + 8#64 = p + 56#64 by bv_omega, List.drop_drop,
      step (p + 56#64) (bs.drop 56) 16 (by simp [hlen]) (by bv_omega),
      show p + 56#64 + 8#64 = p + 64#64 by bv_omega, List.drop_drop,
      step (p + 64#64) (bs.drop 64) 8 (by simp [hlen]) (by bv_omega),
      show p + 64#64 + 8#64 = p + 72#64 by bv_omega, List.drop_drop]

section ArmHR

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (cfg : Arm64CallCfg)
  (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)

local macro "spqrWPMl" bid:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) cfg cliSpqrSendCoins_l2 ab retQ tailQ
      (fun out _ => onExit out) $bid $args)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
/-- Second half of `States::HeaderReceived` (`B29 -> B30 -> B31 -> B33 -> B34 -> B35 -> B51`). -/
private theorem b29_to_b51 (dqLog : Dfrac)
    (auth' : Authenticator) (receiving_ek : PolyDecoder)
    (hdr es ct1 secret : List (BitVec 8)) (epoch : BitVec 64)
    (hhdr_len : hdr.length = 64) (hes_len : es.length = 2080)
    (hct1_len : ct1.length = 960) (_hsec_len : secret.length = 32)
    (enc0 enc1 : PolyEncoder) (chunk : Chunk)
    (henc : PolyEncoder.encodeBytes ct1 = .ok (.ok enc0))
    (hnc : enc0.nextChunk = .ok (enc1, chunk))
    (ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 : BitVec 64) (hdrCap : Nat)
    (hct1Buf1_nz : ct1Buf1 ≠ 0#64) (hct1Buf1_bd : ct1Buf1.toNat + 960 ≤ 2 ^ 64)
    (hct1Buf2_nz : ct1Buf2 ≠ 0#64) (hct1Buf2_bd : ct1Buf2.toNat + 960 ≤ 2 ^ 64)
    (hinfo_nz : infoPtr ≠ 0#64) (hss_nz : ssPtr ≠ 0#64)
    (hhdr_vec : hdr.length ≤ hdrCap ∧ hdrCap < 2 ^ 63 ∧ hdrPtr ≠ 0#64 ∧ hdrPtr.toNat + hdrCap ≤ 2 ^ 64)
    (hes_nz : esPtr ≠ 0#64) (hes_bd : esPtr.toNat + 2080 ≤ 2 ^ 64)
    (pa_in sa_in : Nat)
    (hpa_in : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa_in)
    (hsa_in : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa_in)
    (hab : SpqrSendAbOk ab)
    (P_info P_ss P_1060 P_1290 P_1470 P_1600 P_1be0 P_1d88 R : SepProp)
    (bs_1420 : List (BitVec 8)) (hbs_1420 : bs_1420.length = 80)
    (hP_info : P_info ⊢ |==> ptsToUninit infoPtr 41)
    (hP_ss : P_ss ⊢ |==> ptsToUninit ssPtr 32)
    (hP_1060 : P_1060 ⊢ |==> ptsToUninit (ab 0 + 0x1060#64) 0x190)
    (hP_1290 : P_1290 ⊢ |==> ptsToUninit (ab 0 + 0x1290#64) 0x190)
    (hP_1470 : P_1470 ⊢ |==> ptsToUninit (ab 0 + 0x1470#64) 0x190)
    (hP_1600 : P_1600 ⊢ |==> ptsToUninit (ab 0 + 0x1600#64) 0x22)
    (hP_1be0 : P_1be0 ⊢ |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190)
    (hP_1d88 : P_1d88 ⊢ |==> ptsToUninit (ab 0 + 0x1d88#64) 0x178)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa' →
      sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 },
          sending_ct1 := enc1, receiving_ek := receiving_ek }
      (|==> (MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := epoch, secret := secret }) ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
       ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗ ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
       ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
       ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
       ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
       ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) ⊢
      spqrWPMl 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord (.ct1Sampled s')), .int .w64 5#64,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 epoch, .int .w64 esPtr']) :
    (ptsTo ct1Buf1 .full ct1 ∗ m.Block ct1Buf1 960 ∗
     ptsToUninit ct1Buf2 960 ∗ m.Block ct1Buf2 960 ∗
     P_info ∗ m.Block infoPtr 41 ∗
     P_ss ∗ m.Block ssPtr 32 ∗
     (if hdrCap = 0 then emp else
       ptsTo hdrPtr .full hdr ∗ ptsToUninit (hdrPtr + BitVec.ofNat 64 hdr.length) (hdrCap - hdr.length) ∗
       m.Block hdrPtr hdrCap) ∗
     ptsTo esPtr .full es ∗ m.Block esPtr 2080 ∗
     ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
     ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap) ∗
     ptsToUninit (ab 0 + 0x190#64) 0x398 ∗ ptsToUninit (ab 0 + 0x550#64) 38 ∗
     ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
     PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗
     ptsToUninit (ab 0 + 0xfe0#64) 16 ∗ ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
     P_1060 ∗ ptsToUninit (ab 0 + 0x11f0#64) 0x70 ∗
     AuthenticatorOwn m.Block (ab 0 + 0x1260#64) .full auth' ∗
     P_1290 ∗ ptsTo (ab 0 + 0x1420#64) .full bs_1420 ∗ P_1470 ∗
     P_1600 ∗ ptsToUninit (ab 0 + 0x1622#64) 0x26 ∗
     ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ P_1be0 ∗
     SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret ∗ P_1d88 ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa_in sa_in ∗ R) ⊢
    spqrWPMl 29, [.int .w64 ct1Buf2, .int .w64 sretPtr, .int .w64 hdrPtr,
      .int .w64 x23, .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1f20#64),
      .int .w64 ssPtr, .int .w64 esPtr, .int .w64 infoPtr,
      .int .w64 ct1Buf1, .int .w64 epoch] := by
  prog_steps 10
  apply call_gpr1 (xs := [ct1Buf2, ct1Buf1, 960#64]) (abi := memcpyUninitSpec .full ct1)
  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨by rw [hct1_len]; rfl, hct1Buf2_bd, hct1Buf1_bd⟩
    sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, ct1, rfl⟩
  · rfl
  · intro _
    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
    refine elim_memcpy_post ?_
    -- Open AuthenticatorOwn at 0x1260 and SpqrByteVecOwn at 0x1d70
    refine Entails.trans (by sep_perm : _ ⊢
      AuthenticatorOwn m.Block (ab 0 + 0x1260#64) .full auth' ∗ _) ?_
    refine wp_reloc_open (relocatable_authenticatorOwn m.Block auth') (hab_off hab 0x1260 48 (by decide))
      fun authBs authH hauthLen hauthRec => ?_
    have ha_sp := split_48_3x16 (ab 0 + 0x1260#64) authBs hauthLen (hab_off hab 0x1260 48 (by decide))
    rw [show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1260#64 + 32#64 = ab 0 + 0x1280#64 by simp only [BitVec.add_assoc]; rfl] at ha_sp
    sep_rw [ha_sp]
    have ha0 : (authBs.take 16).length = 16 := by simp [hauthLen]
    have ha1 : ((authBs.drop 16).take 16).length = 16 := by simp [hauthLen]
    have ha2 : (authBs.drop 32).length = 16 := by simp [hauthLen]
    refine Entails.trans (by sep_perm : _ ⊢
      SpqrByteVecOwn m.Block (ab 0 + 0x1d70#64) .full secret ∗ _) ?_
    dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun secCap => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun secPtr => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hsecVec => ?_
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    have hsec_pair := ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1d70#64) (ab 0 + 0x1d78#64)
      (BitVec.ofNat 64 secCap) secPtr (by simp only [BitVec.add_assoc]; rfl)
      (hab_off hab 0x1d70 16 (by decide))
    rw [show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by simp only [BitVec.add_assoc]; rfl,
        show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by simp only [BitVec.add_assoc]; rfl]
    sep_rw [hsec_pair]
    have hsp16 : (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr).length = 16 := by simp [leBytes64]
    prog_alloca_split (ab 0 + 0xff0#64) into [16, 16, 16]
    prog_alloca_split (ab 0 + 0x1bc0#64) into [16, 8, 8]
    simp only [BitVec.add_assoc]
    rw [show (0xff0#64 : BitVec 64) + 16#64 = 0x1000#64 from rfl,
        show (0xff0#64 : BitVec 64) + 32#64 = 0x1010#64 from rfl,
        show (0x1bc0#64 : BitVec 64) + 16#64 = 0x1bd0#64 from rfl,
        show (0x1bc0#64 : BitVec 64) + 24#64 = 0x1bd8#64 from rfl]
    prog_steps 30
    rw [v4_w128_rt ha0, v4_w128_rt ha1, v4_w128_rt ha2, v4_w128_rt hsp16]
    -- Free infoPtr (41B)
    apply call_void_bupd (xs := [infoPtr, 41#64, 1#64])
      (Pre1 := P_info ∗ m.Block infoPtr 41 ∗ m.Heap pa_in sa_in)
      (abi := freeBlockNoRefundSpec m.Heap m.Block infoPtr 41 pa_in sa_in m.freeStackNeed)
    · sep_frame; exact Entails.rfl
    · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
      refine Entails.trans (sepConj_mono hP_info Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      exact pure_sepConj_intro_left ⟨rfl, hinfo_nz⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨infoPtr, 41, pa_in, sa_in, rfl⟩
    · rfl
    · dsimp only [freeBlockNoRefundSpec]
      prog_steps 10
      -- Free ssPtr (32B)
      apply call_void_bupd (xs := [ssPtr, 32#64, 1#64])
        (Pre1 := P_ss ∗ m.Block ssPtr 32 ∗ m.Heap pa_in sa_in)
        (abi := freeBlockNoRefundSpec m.Heap m.Block ssPtr 32 pa_in sa_in m.freeStackNeed)
      · sep_frame; exact Entails.rfl
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono hP_ss Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, hss_nz⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ssPtr, 32, pa_in, sa_in, rfl⟩
      · rfl
      · dsimp only [freeBlockNoRefundSpec]
        prog_steps 10
        -- encodeBytes(sret = ab0 + 0x1be0, ptr = ct1Buf1, len = 960)
        have hpa_enc : B.encodeBytesPhys ct1.length ≤ pa_in := by rw [hct1_len]; omega
        have hsa_enc : B.encodeBytesSlots ct1.length ≤ sa_in := by rw [hct1_len]; omega
        apply call_sret_bupd (xs := [ct1Buf1, 960#64]) (x8 := ab 0 + 0x1be0#64)
          (Pre1 := P_1be0 ∗ ptsTo ct1Buf1 .full ct1 ∗ m.Heap pa_in sa_in)
          (abi := polyEncoderEncodeBytesTag64CallSpec m.Heap m.Block
            (ab 0 + 0x1be0#64) ct1Buf1 .full ct1 (.ok enc0)
            pa_in sa_in (B.encodeBytesPhys ct1.length) (B.encodeBytesSlots ct1.length) B.encodeBytesStack)
        · sep_frame; exact Entails.rfl
        · dsimp only [polyEncoderEncodeBytesTag64CallSpec, regsOfGpr, listAt]
          refine Entails.trans (sepConj_mono hP_1be0 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          exact pure_sepConj_intro_left ⟨rfl, rfl, by rw [hct1_len], henc,
            hab_al8 hab 0x1be0 (by decide) (by decide), hab_off hab 0x1be0 0x190 (by decide),
            by omega, by omega, hpa_enc, hsa_enc⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact Or.inr ⟨ab 0 + 0x1be0#64, ct1Buf1, .full, ct1, .ok enc0, pa_in, sa_in, rfl⟩
        · rfl
        · dsimp only [polyEncoderEncodeBytesTag64CallSpec]
          refine elim_exists_assoc fun pa1 => elim_exists_assoc fun sa1 =>
            elim_pure_left_assoc fun ⟨hpa1, hsa1⟩ => ?_
          dsimp only [PolyEncoderEncodeResTag64Own]
          sep_rw [polyEncoderTag64Own_split_tag m.Block (ab 0 + 0x1be0#64) enc0]
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tag64 => ?_
          rw [sepExists_sepConj_left]; refine sepExists_elim fun encRest => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨htag64, henc_back⟩ => ?_
          prog_steps 10
          subst htag64
          simp only [tag01_ne_two enc0, Bool.false_eq_true, ite_false]
          sep_rw [henc_back]
          -- B30
          refine wp_reloc_open (relocatable_polyEncoderTag64Own m.Block enc0)
            (hab_off hab 0x1be0 0x190 (by decide)) fun enc0Bs enc0H henc0Len henc0Rec => ?_
          prog_steps 10
          -- memcpy(0x1d70, 0x1be0, 400): reclaim dead secret vec header (24B) + P_1d88 (0x178)
          have hrecl_1d70 :
              (ptsTo (ab 0 + 0x1d70#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
               ptsToU64 (ab 0 + 0x1d80#64) .full (BitVec.ofNat 64 secret.length) ∗ P_1d88) ⊢
              |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190 :=
            bupd_merge3 (ptsTo_full_to_uninit_len _ _ 16 hsp16) (ptsToU64_to_uninit _ _) hP_1d88
              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
          apply call_gpr1_bupd (xs := [ab 0 + 0x1d70#64, ab 0 + 0x1be0#64, 400#64])
            (Pre1 := (ptsTo (ab 0 + 0x1d70#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
               ptsToU64 (ab 0 + 0x1d80#64) .full (BitVec.ofNat 64 secret.length) ∗ P_1d88) ∗
               ptsTo (ab 0 + 0x1be0#64) .full enc0Bs)
            (abi := memcpyUninitSpec .full enc0Bs)
          · sep_frame; exact Entails.rfl
          · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
            refine Entails.trans (sepConj_mono hrecl_1d70 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            exact pure_sepConj_intro_left ⟨by simp [henc0Len], hab_off hab 0x1d70 400 (by decide),
              hab_off hab 0x1be0 400 (by decide)⟩ Entails.rfl
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc0Bs, rfl⟩
          · rfl
          · intro _
            dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
            refine elim_memcpy_post ?_
            sep_rw [henc0Rec (ab 0 + 0x1d70#64) (hab_off hab 0x1d70 0x190 (by decide))]
            have hpa_nc : B.nextChunkPhys ≤ pa1 := by rw [hct1_len] at hpa1; omega
            have hsa_nc : B.nextChunkSlots ≤ sa1 := by rw [hct1_len] at hsa1; omega
            sep_rw [ncExtraPre_intro pl m.Heap B hpa_nc hsa_nc]
            prog_steps 10
            -- nextChunk(0x1d70, sret = 0x1600)
            apply call_sret_bupd (xs := [ab 0 + 0x1d70#64]) (x8 := ab 0 + 0x1600#64)
              (Pre1 := PolyEncoderTag64Own m.Block (ab 0 + 0x1d70#64) .full enc0 ∗ P_1600 ∗
                NextChunkExtraPre pl m.Heap B pa1 sa1)
              (abi := polyEncoderNextChunkTag64PtrSpec m.Block
                (ab 0 + 0x1d70#64) (ab 0 + 0x1600#64) enc0 enc1 chunk
                (NextChunkExtraPre pl m.Heap B pa1 sa1) (NextChunkExtraPost pl m.Heap B pa1 sa1) B.nextChunkStack)
            · sep_frame; exact Entails.rfl
            · dsimp only [polyEncoderNextChunkTag64PtrSpec, regsOfGpr, listAt]
              refine Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono hP_1600 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
              exact pure_sepConj_intro_left ⟨rfl, rfl, hab_al8 hab 0x1d70 (by decide) (by decide),
                hab_off hab 0x1d70 0x190 (by decide), hab_off hab 0x1600 0x22 (by decide)⟩ (by sep_perm)
            · dsimp only [cliSpqrSendEnvCtx]
              exact Or.inr ⟨ab 0 + 0x1d70#64, ab 0 + 0x1600#64, enc0, enc1, chunk, pa1, sa1,
                encWF_of_encodeBytes_ok henc (by omega) (by omega), hnc, rfl⟩
            · rfl
            · dsimp only [polyEncoderNextChunkTag64PtrSpec]
              refine elim_nc_post fun pa2 sa2 hpa2 hsa2 => ?_
              refine wp_reloc_open (relocatable_polyEncoderTag64Own m.Block enc1)
                (hab_off hab 0x1d70 0x190 (by decide)) fun enc1Bs enc1H henc1Len henc1Rec => ?_
              prog_steps 10
              -- memcpy(0x1060, 0x1d70, 400): reclaim P_1060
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
                -- Split 0x11f0 for authBs stores, open PolyDecoderOwn at 0x9a8, memcpy(0x1470, 0x9a8, 400)
                prog_alloca_split (ab 0 + 0x11f0#64) into [16, 16, 16, 0x40]
                simp only [BitVec.add_assoc]
                rw [show (0x11f0#64 : BitVec 64) + 16#64 = 0x1200#64 from rfl,
                    show (0x11f0#64 : BitVec 64) + 32#64 = 0x1210#64 from rfl,
                    show (0x11f0#64 : BitVec 64) + 48#64 = 0x1220#64 from rfl]
                refine Entails.trans (by sep_perm : _ ⊢
                  PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗ _) ?_
                refine wp_reloc_open (relocatable_polyDecoderOwn m.Block receiving_ek)
                  (hab_off hab 0x9a8 0x190 (by decide)) fun decBs decH hdecLen hdecRec => ?_
                prog_steps 25
                apply call_gpr1_bupd (xs := [ab 0 + 0x1470#64, ab 0 + 0x9a8#64, 400#64])
                  (Pre1 := P_1470 ∗ ptsTo (ab 0 + 0x9a8#64) .full decBs)
                  (abi := memcpyUninitSpec .full decBs)
                · sep_frame; exact Entails.rfl
                · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                  refine Entails.trans (sepConj_mono hP_1470 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                  exact pure_sepConj_intro_left ⟨by simp [hdecLen], hab_off hab 0x1470 400 (by decide),
                    hab_off hab 0x9a8 400 (by decide)⟩ Entails.rfl
                · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, decBs, rfl⟩
                · rfl
                · intro _
                  dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                  refine elim_memcpy_post ?_
                  prog_steps 15
                  rw [v4_w128_rt ha0, v4_w128_rt ha1, v4_w128_rt ha2]
                  have ha_jn := join_48_3x16 (ab 0 + 0x11f0#64) authBs hauthLen (hab_off hab 0x11f0 48 (by decide))
                  rw [show ab 0 + 0x11f0#64 + 16#64 = ab 0 + 0x1200#64 by simp only [BitVec.add_assoc]; rfl,
                      show ab 0 + 0x11f0#64 + 32#64 = ab 0 + 0x1210#64 by simp only [BitVec.add_assoc]; rfl] at ha_jn
                  sep_rw [ha_jn]
                  sep_rw [ptsTo_join2 (ab 0 + 0x1060#64) (ab 0 + 0x11f0#64) enc1Bs authBs 0x190 0x30
                    (by simp only [BitVec.add_assoc]; rfl) henc1Len hauthLen (hab_off hab 0x1060 0x1c0 (by decide))]
                  have hrecl_1260 :
                      (ptsTo (ab 0 + 0x1260#64) .full (authBs.take 16) ∗
                       ptsTo (ab 0 + 0x1270#64) .full ((authBs.drop 16).take 16) ∗
                       ptsTo (ab 0 + 0x1280#64) .full (authBs.drop 32) ∗ P_1290) ⊢
                      |==> ptsToUninit (ab 0 + 0x1260#64) 0x1c0 :=
                    bupd_merge4 (ptsTo_full_to_uninit_len _ _ 16 ha0) (ptsTo_full_to_uninit_len _ _ 16 ha1)
                      (ptsTo_full_to_uninit_len _ _ 16 ha2) hP_1290
                      (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                      (by simp only [BitVec.add_assoc]; rfl) (by decide)
                  apply call_gpr1_bupd (xs := [ab 0 + 0x1260#64, ab 0 + 0x1060#64, 448#64])
                    (Pre1 := (ptsTo (ab 0 + 0x1260#64) .full (authBs.take 16) ∗
                       ptsTo (ab 0 + 0x1270#64) .full ((authBs.drop 16).take 16) ∗
                       ptsTo (ab 0 + 0x1280#64) .full (authBs.drop 32) ∗ P_1290) ∗
                       ptsTo (ab 0 + 0x1060#64) .full (enc1Bs ++ authBs))
                    (abi := memcpyUninitSpec .full (enc1Bs ++ authBs))
                  · sep_frame; exact Entails.rfl
                  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    refine Entails.trans (sepConj_mono hrecl_1260 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                    exact pure_sepConj_intro_left ⟨by simp [henc1Len, hauthLen], hab_off hab 0x1260 448 (by decide),
                      hab_off hab 0x1060 448 (by decide)⟩ Entails.rfl
                  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, enc1Bs ++ authBs, rfl⟩
                  · rfl
                  · intro _
                    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    refine elim_memcpy_post ?_
                    -- Split bs_1420 into 10x8B and 0x1622 into [6, 16, 8, 8] for B30 stores
                    have h80_sp := split_80_10x8 (ab 0 + 0x1420#64) bs_1420 hbs_1420 (hab_off hab 0x1420 80 (by decide))
                    simp only [BitVec.add_assoc] at h80_sp
                    rw [show (0x1420#64 : BitVec 64) + 8#64 = 0x1428#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 16#64 = 0x1430#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 24#64 = 0x1438#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 32#64 = 0x1440#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 40#64 = 0x1448#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 48#64 = 0x1450#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 56#64 = 0x1458#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 64#64 = 0x1460#64 from rfl,
                        show (0x1420#64 : BitVec 64) + 72#64 = 0x1468#64 from rfl] at h80_sp
                    sep_rw [h80_sp]
                    have h80_0 : (bs_1420.take 8).length = 8 := by simp [hbs_1420]
                    have h80_1 : ((bs_1420.drop 8).take 8).length = 8 := by simp [hbs_1420]
                    have h80_2 : ((bs_1420.drop 16).take 8).length = 8 := by simp [hbs_1420]
                    have h80_3 : ((bs_1420.drop 24).take 8).length = 8 := by simp [hbs_1420]
                    have h80_4 : ((bs_1420.drop 32).take 8).length = 8 := by simp [hbs_1420]
                    have h80_5 : ((bs_1420.drop 40).take 8).length = 8 := by simp [hbs_1420]
                    have h80_6 : ((bs_1420.drop 48).take 8).length = 8 := by simp [hbs_1420]
                    have h80_7 : ((bs_1420.drop 56).take 8).length = 8 := by simp [hbs_1420]
                    have h80_8 : ((bs_1420.drop 64).take 8).length = 8 := by simp [hbs_1420]
                    have h80_9 : (bs_1420.drop 72).length = 8 := by simp [hbs_1420]
                    prog_alloca_split (ab 0 + 0x1622#64) into [6, 16, 8, 8]
                    simp only [BitVec.add_assoc]
                    rw [show (0x1622#64 : BitVec 64) + 6#64 = 0x1628#64 from rfl,
                        show (0x1622#64 : BitVec 64) + 22#64 = 0x1638#64 from rfl,
                        show (0x1622#64 : BitVec 64) + 30#64 = 0x1640#64 from rfl]
                    prog_steps 50
                    rw [v4_w128_rt hsp16]
                    -- Free ct1Buf1 (960B)
                    apply call_void_bupd (xs := [ct1Buf1, 960#64, 1#64])
                      (Pre1 := ptsTo ct1Buf1 .full ct1 ∗ m.Block ct1Buf1 960 ∗ m.Heap pa2 sa2)
                      (abi := freeBlockNoRefundSpec m.Heap m.Block ct1Buf1 960 pa2 sa2 m.freeStackNeed)
                    · sep_frame; exact Entails.rfl
                    · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
                      refine Entails.trans (sepConj_mono (ptsTo_full_to_uninit_len ct1Buf1 ct1 960 hct1_len) Entails.rfl)
                        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                      exact pure_sepConj_intro_left ⟨rfl, hct1Buf1_nz⟩ (by sep_perm)
                    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ct1Buf1, 960, pa2, sa2, rfl⟩
                    · rfl
                    · dsimp only [freeBlockNoRefundSpec]
                      -- Pack Ct1Sampled body at 0x1268..0x1600 and memcpy to 0x190
                      sep_rw [ptsTo_split2 (ab 0 + 0x1260#64) (enc1Bs ++ authBs) 0x190 0x30
                        (by simp [henc1Len, hauthLen]) (hab_off hab 0x1260 0x1c0 (by decide))]
                      rw [List.take_left' henc1Len, List.drop_left' henc1Len]
                      sep_rw [henc1Rec (ab 0 + 0x1260#64) (hab_off hab 0x1260 0x190 (by decide))]
                      sep_rw [polyEncoderTag64Own_eq_tag_and_body m.Block (ab 0 + 0x1260#64) enc1]
                      rw [show ab 0 + 0x1260#64 + 0x190#64 = ab 0 + 0x13f0#64 by simp only [BitVec.add_assoc]; rfl]
                      sep_rw [hauthRec (ab 0 + 0x13f0#64) (hab_off hab 0x13f0 48 (by decide))]
                      sep_rw [pack_uc_ct1Sent_1420 (F := F) m.Block (ab 0) hab.2 auth' hdr es ct1
                        hdrCap hdrPtr esPtr ct1Buf2 epoch hhdr_len hes_len hct1_len hhdr_vec
                        hes_nz hes_bd hct1Buf2_nz hct1Buf2_bd]
                      sep_rw [hdecRec (ab 0 + 0x1470#64) (hab_off hab 0x1470 0x190 (by decide))]
                      let uc' : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F) :=
                        { epoch := epoch, auth := auth', hdr := hdr, es := es, ct1 := ct1 }
                      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
                        { uc := uc', sending_ct1 := enc1, receiving_ek := receiving_ek }
                      refine Entails.trans (by sep_perm : _ ⊢
                        PolyEncoderBodyOwn m.Block (ab 0 + 0x1260#64 + 8#64) .full enc1 ∗ _) ?_
                      refine wp_reloc_open (relocatable_polyEncoderBodyOwn m.Block enc1)
                        (by rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by simp only [BitVec.add_assoc]; rfl]
                            exact hab_off hab 0x1268 0x188 (by decide))
                        fun pbBs pbH hpbLen hpbRec => ?_
                      refine Entails.trans (by sep_perm : _ ⊢
                        UnchunkedCt1SentOwn m.Block (ab 0 + 0x13f0#64) .full uc' ∗ _) ?_
                      refine wp_reloc_open (relocatable_unchunkedCt1SentOwn m.Block uc')
                        (hab_off hab 0x13f0 0x80 (by decide)) fun ucBs ucH hucLen hucRec => ?_
                      refine Entails.trans (by sep_perm : _ ⊢
                        PolyDecoderOwn m.Block (ab 0 + 0x1470#64) .full receiving_ek ∗ _) ?_
                      refine wp_reloc_open (relocatable_polyDecoderOwn m.Block receiving_ek)
                        (hab_off hab 0x1470 0x190 (by decide)) fun dec2Bs dec2H hdec2Len hdec2Rec => ?_
                      rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by simp only [BitVec.add_assoc]; rfl]
                      sep_rw [ptsTo_join2 (ab 0 + 0x1268#64) (ab 0 + 0x13f0#64) pbBs ucBs 0x188 0x80
                        (by simp only [BitVec.add_assoc]; rfl) hpbLen hucLen (hab_off hab 0x1268 0x208 (by decide))]
                      sep_rw [ptsTo_join2 (ab 0 + 0x1268#64) (ab 0 + 0x1470#64) (pbBs ++ ucBs) dec2Bs 0x208 0x190
                        (by simp only [BitVec.add_assoc]; rfl) (by simp [hpbLen, hucLen]) hdec2Len
                        (hab_off hab 0x1268 0x398 (by decide))]
                      prog_steps 10
                      apply call_gpr1 (xs := [ab 0 + 0x190#64, ab 0 + 0x1268#64, 920#64])
                        (abi := memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                      · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                        apply frame_pure_pre ⟨by simp [hpbLen, hucLen, hdec2Len],
                          hab_off hab 0x190 920 (by decide), hab_off hab 0x1268 920 (by decide)⟩
                        sep_frame; exact Entails.rfl
                      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                      · rfl
                      · intro _
                        dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                        refine elim_memcpy_post ?_
                        -- B31: load chunk from 0x1600, store to 0x1060, copy es from 0x1628..0x1640, check log level
                        have h1060_len : (enc1Bs ++ authBs).length = 448 := by simp [henc1Len, hauthLen]
                        have hsp1 := ptsTo_split2 (ab 0 + 0x1060#64) (enc1Bs ++ authBs) 16 432 h1060_len
                          (hab_off hab 0x1060 448 (by decide))
                        have hsp2 := ptsTo_split2 (ab 0 + 0x1070#64) ((enc1Bs ++ authBs).drop 16) 16 416
                          (by simp [h1060_len]) (hab_off hab 0x1070 432 (by decide))
                        have hsp3 := ptsTo_split2 (ab 0 + 0x1080#64) ((enc1Bs ++ authBs).drop 32) 2 414
                          (by simp [h1060_len]) (hab_off hab 0x1080 416 (by decide))
                        rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by simp only [BitVec.add_assoc]; rfl] at hsp1
                        rw [show ab 0 + 0x1070#64 + 16#64 = ab 0 + 0x1080#64 by simp only [BitVec.add_assoc]; rfl,
                            List.drop_drop] at hsp2
                        rw [show ab 0 + 0x1080#64 + 2#64 = ab 0 + 0x1082#64 by simp only [BitVec.add_assoc]; rfl,
                            List.drop_drop, show (32 : Nat) + 2 = 34 from rfl] at hsp3
                        sep_rw [hsp1]; sep_rw [hsp2]; sep_rw [hsp3]
                        have hm0 : ((enc1Bs ++ authBs).take 16).length = 16 := by simp [h1060_len]
                        have hm1 : (((enc1Bs ++ authBs).drop 16).take 16).length = 16 := by simp [h1060_len]
                        have hm2 : (((enc1Bs ++ authBs).drop 32).take 2).length = 2 := by simp [h1060_len]
                        sep_rw [chunkOwn_split16_at (ab 0 + 0x1600#64) (ab 0 + 0x1600#64) (ab 0 + 0x1610#64) (ab 0 + 0x1620#64)
                          chunk rfl (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)]
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
                        rw [sepExists_sepConj_left]; refine sepExists_elim fun c1 => ?_
                        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc0, hc1, hcat⟩ => ?_
                        sep_rw [ptsTo16_eq_ptsToU64_pair (ab 0 + 0x1628#64) (ab 0 + 0x1630#64)
                          (BitVec.ofNat 64 secCap) secPtr (by simp only [BitVec.add_assoc]; rfl)
                          (hab_off hab 0x1628 16 (by decide))]
                        have hse_pair := ptsToU64_pair_eq_ptsTo16 (ab 0 + 0x1638#64) (ab 0 + 0x1640#64)
                          (BitVec.ofNat 64 secret.length) epoch (by simp only [BitVec.add_assoc]; rfl)
                          (hab_off hab 0x1638 16 (by decide))
                        sep_rw [hse_pair]
                        have hse16 : (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch).length = 16 := by
                          simp [leBytes64]
                        prog_steps 30
                        rw [v4_w128_rt hc0, v4_w128_rt hc1]
                        have hsym27 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) 27 =
                            pl.symAddr maxLogLevelFilterSym := cliSpqrSendSymAddr_27 pl
                        rw [hsym27]
                        prog_alloca_split (ab 0 + 0x550#64) into [16, 16, 2, 4]
                        simp only [BitVec.add_assoc]
                        rw [show (0x550#64 : BitVec 64) + 16#64 = 0x560#64 from rfl,
                            show (0x550#64 : BitVec 64) + 32#64 = 0x570#64 from rfl,
                            show (0x550#64 : BitVec 64) + 34#64 = 0x572#64 from rfl]
                        prog_steps 10
                        rw [v4_w128_rt hse16]
                        prog_steps 25
                        -- B33: memcpy(0x590, 0x190, 920)
                        apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 0x190#64, 920#64])
                          (abi := memcpyUninitSpec .full ((pbBs ++ ucBs) ++ dec2Bs))
                        · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                          apply frame_pure_pre ⟨by simp [hpbLen, hucLen, hdec2Len],
                            hab_off hab 0x590 920 (by decide), hab_off hab 0x190 920 (by decide)⟩
                          sep_frame; exact Entails.rfl
                        · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, (pbBs ++ ucBs) ++ dec2Bs, rfl⟩
                        · rfl
                        · intro _
                          dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                          refine elim_memcpy_post ?_
                          prog_steps 20
                          rw [v4_w128_rt hse16, v4_w128_rt hc0, v4_w128_rt hc1]
                          sep_rw [show ptsTo (ab 0 + 0x570#64) .full (Val.encodeLE .w16 (.int .w16 chunk.index)) =
                              ptsToU16 (ab 0 + 0x570#64) .full chunk.index from rfl]
                          have hch_pack := chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1
                            (hab_off hab 0x550 0x22 (by decide)) hc0 hc1 hcat
                          rw [show ab 0 + 0x550#64 + 16#64 = ab 0 + 0x560#64 by simp only [BitVec.add_assoc]; rfl,
                              show ab 0 + 0x550#64 + 32#64 = ab 0 + 0x570#64 by simp only [BitVec.add_assoc]; rfl] at hch_pack
                          sep_rw [hch_pack]
                          have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x572#64) 4) ⊢
                              MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } := by
                            dsimp only [MsgSlotAt0c00]
                            exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
                          sep_rw [hmsg]
                          have hes_slot :
                              (ptsTo (ab 0 + 0x580#64) .full (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) ∗
                               (if secCap = 0 then emp else
                                 ptsTo secPtr .full secret ∗
                                 ptsToUninit (secPtr + BitVec.ofNat 64 secret.length) (secCap - secret.length) ∗
                                 m.Block secPtr secCap)) ⊢
                              OptEsSlotAt0c00 m.Block (ab 0) (BitVec.ofNat 64 secCap) secPtr
                                (some { epoch := epoch, secret := secret }) := by
                            rw [ptsTo16_eq_ptsToU64_pair (ab 0 + 0x580#64) (ab 0 + 0x588#64)
                                (BitVec.ofNat 64 secret.length) epoch
                                (by simp only [BitVec.add_assoc]; rfl) (hab_off hab 0x580 16 (by decide))]
                            unfold OptEsSlotAt0c00
                            refine Entails.trans ?_ (sepExists_intro _ secCap)
                            exact pure_sepConj_intro_left
                              ⟨rfl, hsecVec.2.1, hsecVec.2.2.1, hsecVec.2.2.2.1, hsecVec.2.2.2.2⟩ (by sep_perm)
                          sep_rw [hes_slot]
                          sep_rw [ptsTo_split2 (ab 0 + 0x590#64) ((pbBs ++ ucBs) ++ dec2Bs) 0x208 0x190
                            (by simp [hpbLen, hucLen, hdec2Len]) (hab_off hab 0x590 0x398 (by decide))]
                          rw [List.take_left' (by simp [hpbLen, hucLen]), List.drop_left' (by simp [hpbLen, hucLen])]
                          sep_rw [ptsTo_split2 (ab 0 + 0x590#64) (pbBs ++ ucBs) 0x188 0x80
                            (by simp [hpbLen, hucLen]) (hab_off hab 0x590 0x208 (by decide))]
                          rw [List.take_left' hpbLen, List.drop_left' hpbLen]
                          sep_rw [hpbRec (ab 0 + 0x590#64) (hab_off hab 0x590 0x188 (by decide))]
                          sep_rw [hucRec (ab 0 + 0x590#64 + 0x188#64)
                            (by rw [show ab 0 + 0x590#64 + 0x188#64 = ab 0 + 0x718#64 by simp only [BitVec.add_assoc]; rfl]
                                exact hab_off hab 0x718 0x80 (by decide))]
                          sep_rw [hdec2Rec (ab 0 + 0x590#64 + 0x208#64)
                            (by rw [show ab 0 + 0x590#64 + 0x208#64 = ab 0 + 0x798#64 by simp only [BitVec.add_assoc]; rfl]
                                exact hab_off hab 0x798 0x190 (by decide))]
                          have hbody : (PolyEncoderBodyOwn m.Block (ab 0 + 0x590#64) .full enc1 ∗
                              UnchunkedCt1SentOwn m.Block (ab 0 + 0x590#64 + 0x188#64) .full uc' ∗
                              PolyDecoderOwn m.Block (ab 0 + 0x590#64 + 0x208#64) .full receiving_ek) ⊢
                              StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') :=
                            pure_sepConj_intro_left (hab_off hab 0x590 0x398 (by decide)) Entails.rfl
                          sep_rw [hbody]
                          -- Build |==> reclamation of dead stack slots
                          have hr_20 : (ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
                              ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap)) ⊢
                              |==> ptsToUninit (ab 0 + 0x20#64) 16 :=
                            bupd_merge2 (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
                              (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_190 : ptsTo (ab 0 + 0x190#64) .full ((pbBs ++ ucBs) ++ dec2Bs) ⊢
                              |==> ptsToUninit (ab 0 + 0x190#64) 0x398 :=
                            ptsTo_full_to_uninit_len _ _ 0x398 (by simp [hpbLen, hucLen, hdec2Len])
                          have hr_9a8 : ptsTo (ab 0 + 0x9a8#64) .full decBs ⊢
                              |==> ptsToUninit (ab 0 + 0x9a8#64) 0x190 :=
                            ptsTo_full_to_uninit_len _ _ 0x190 hdecLen
                          have hr_fe0 : ptsTo (ab 0 + 0xfe0#64) .full
                              (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) ⊢
                              |==> ptsToUninit (ab 0 + 0xfe0#64) 16 :=
                            ptsTo_full_to_uninit_len _ _ 16 hse16
                          have hr_ff0 : (ptsTo (ab 0 + 0xff0#64) .full (authBs.take 16) ∗
                              ptsTo (ab 0 + 0x1000#64) .full ((authBs.drop 16).take 16) ∗
                              ptsTo (ab 0 + 0x1010#64) .full (authBs.drop 32)) ⊢
                              |==> ptsToUninit (ab 0 + 0xff0#64) 0x30 :=
                            bupd_merge3 (ptsTo_full_to_uninit_len _ _ 16 ha0)
                              (ptsTo_full_to_uninit_len _ _ 16 ha1)
                              (ptsTo_full_to_uninit_len _ _ 16 ha2)
                              (by simp only [BitVec.add_assoc]; rfl)
                              (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_1060 : (ptsTo (ab 0 + 0x1060#64) .full c0 ∗
                              ptsTo (ab 0 + 0x1070#64) .full c1 ∗
                              ptsTo (ab 0 + 0x1080#64) .full (leBytes16 chunk.index) ∗
                              ptsTo (ab 0 + 0x1082#64) .full ((enc1Bs ++ authBs).drop 34) ∗
                              ptsToUninit (ab 0 + 0x1220#64) 0x40) ⊢
                              |==> ptsToUninit (ab 0 + 0x1060#64) 0x200 :=
                            bupd_merge5 (ptsTo_full_to_uninit_len _ _ 16 hc0)
                              (ptsTo_full_to_uninit_len _ _ 16 hc1)
                              (ptsTo_full_to_uninit_len _ _ 2 (by simp [leBytes16]))
                              (ptsTo_full_to_uninit_len _ _ 414 (by simp [h1060_len]))
                              (bupd_intro _)
                              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_1260 : (ptsToU64 (ab 0 + 0x1260#64) .full
                                (match enc1.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
                              ptsTo (ab 0 + 0x1268#64) .full ((pbBs ++ ucBs) ++ dec2Bs)) ⊢
                              |==> ptsToUninit (ab 0 + 0x1260#64) 0x3a0 :=
                            bupd_merge2 (ptsToU64_to_uninit _ _)
                              (ptsTo_full_to_uninit_len _ _ 0x398 (by simp [hpbLen, hucLen, hdec2Len]))
                              (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_1600 : (ptsTo (ab 0 + 0x1600#64) .full c0 ∗
                              ptsTo (ab 0 + 0x1610#64) .full c1 ∗
                              ptsToU16 (ab 0 + 0x1620#64) .full chunk.index ∗
                              ptsToUninit (ab 0 + 0x1622#64) 6 ∗
                              (ptsToU64 (ab 0 + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗
                               ptsToU64 (ab 0 + 0x1630#64) .full secPtr ∗
                               ptsTo (ab 0 + 0x1638#64) .full (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch))) ⊢
                              |==> ptsToUninit (ab 0 + 0x1600#64) 0x48 :=
                            bupd_merge5 (ptsTo_full_to_uninit_len _ _ 16 hc0)
                              (ptsTo_full_to_uninit_len _ _ 16 hc1)
                              (ptsToU16_to_uninit _ _) (bupd_intro _)
                              (bupd_merge3 (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
                                (ptsTo_full_to_uninit_len _ _ 16 hse16)
                                (by simp only [BitVec.add_assoc]; rfl)
                                (by simp only [BitVec.add_assoc]; rfl) rfl)
                              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                              (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_1bc0 : (ptsTo (ab 0 + 0x1bc0#64) .full
                                (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
                              ptsTo (ab 0 + 0x1bd0#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 secret.length))) ∗
                              ptsToUninit (ab 0 + 0x1bd8#64) 8) ⊢
                              |==> ptsToUninit (ab 0 + 0x1bc0#64) 0x20 :=
                            bupd_merge3 (ptsTo_full_to_uninit_len _ _ 16 hsp16)
                              (ptsToU64_to_uninit _ _) (bupd_intro _)
                              (by simp only [BitVec.add_assoc]; rfl)
                              (by simp only [BitVec.add_assoc]; rfl) (by decide)
                          have hr_1be0 : ptsTo (ab 0 + 0x1be0#64) .full enc0Bs ⊢
                              |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190 :=
                            ptsTo_full_to_uninit_len _ _ 0x190 henc0Len
                          have hr_1d70 : ptsTo (ab 0 + 0x1d70#64) .full enc1Bs ⊢
                              |==> ptsToUninit (ab 0 + 0x1d70#64) 0x190 :=
                            ptsTo_full_to_uninit_len _ _ 0x190 henc1Len
                          have hr_all :
                              ((ptsToU64 (ab 0 + 0x20#64) .full (BitVec.ofNat 64 hdr.length) ∗
                                ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 hdrCap)) ∗
                               ptsTo (ab 0 + 0x190#64) .full ((pbBs ++ ucBs) ++ dec2Bs) ∗
                               ptsTo (ab 0 + 0x9a8#64) .full decBs ∗
                               ptsTo (ab 0 + 0xfe0#64) .full (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch) ∗
                               (ptsTo (ab 0 + 0xff0#64) .full (authBs.take 16) ∗
                                ptsTo (ab 0 + 0x1000#64) .full ((authBs.drop 16).take 16) ∗
                                ptsTo (ab 0 + 0x1010#64) .full (authBs.drop 32)) ∗
                               (ptsTo (ab 0 + 0x1060#64) .full c0 ∗
                                ptsTo (ab 0 + 0x1070#64) .full c1 ∗
                                ptsTo (ab 0 + 0x1080#64) .full (leBytes16 chunk.index) ∗
                                ptsTo (ab 0 + 0x1082#64) .full ((enc1Bs ++ authBs).drop 34) ∗
                                ptsToUninit (ab 0 + 0x1220#64) 0x40) ∗
                               (ptsToU64 (ab 0 + 0x1260#64) .full
                                  (match enc1.s with | .points _ => 0#64 | .polys _ => 1#64) ∗
                                ptsTo (ab 0 + 0x1268#64) .full ((pbBs ++ ucBs) ++ dec2Bs)) ∗
                               (ptsTo (ab 0 + 0x1600#64) .full c0 ∗
                                ptsTo (ab 0 + 0x1610#64) .full c1 ∗
                                ptsToU16 (ab 0 + 0x1620#64) .full chunk.index ∗
                                ptsToUninit (ab 0 + 0x1622#64) 6 ∗
                                (ptsToU64 (ab 0 + 0x1628#64) .full (BitVec.ofNat 64 secCap) ∗
                                 ptsToU64 (ab 0 + 0x1630#64) .full secPtr ∗
                                 ptsTo (ab 0 + 0x1638#64) .full (leBytes64 (BitVec.ofNat 64 secret.length) ++ leBytes64 epoch))) ∗
                               (ptsTo (ab 0 + 0x1bc0#64) .full (leBytes64 (BitVec.ofNat 64 secCap) ++ leBytes64 secPtr) ∗
                                ptsTo (ab 0 + 0x1bd0#64) .full (Val.encodeLE .w64 (.int .w64 (BitVec.ofNat 64 secret.length))) ∗
                                ptsToUninit (ab 0 + 0x1bd8#64) 8) ∗
                               ptsTo (ab 0 + 0x1be0#64) .full enc0Bs ∗
                               ptsTo (ab 0 + 0x1d70#64) .full enc1Bs) ⊢
                              |==> (ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
                                ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗ ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
                                ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                ptsToUninit (ab 0 + 0x1d70#64) 0x190) := by
                            refine Entails.trans (sepConj_mono hr_20 (sepConj_mono hr_190 (sepConj_mono hr_9a8
                              (sepConj_mono hr_fe0 (sepConj_mono hr_ff0 (sepConj_mono hr_1060
                                (sepConj_mono hr_1260 (sepConj_mono hr_1600 (sepConj_mono hr_1bc0
                                  (sepConj_mono hr_1be0 hr_1d70)))))))))) ?_
                            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                  (sepConj_mono Entails.rfl (bupd_sepConj _ _)))))))))) ?_
                            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                  (sepConj_mono Entails.rfl (bupd_sepConj _ _))))))))) ?_
                            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _)))))))) ?_
                            refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                              (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
                                (sepConj_mono Entails.rfl (bupd_sepConj _ _))))))) ?_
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
                          have hpa2_le : pa_in - (B.encodeBytesPhys 960 + B.nextChunkPhys) ≤ pa2 := by
                            rw [hct1_len] at hpa1; omega
                          have hsa2_le : sa_in - (B.encodeBytesSlots 960 + B.nextChunkSlots) ≤ sa2 := by
                            rw [hct1_len] at hsa1; omega
                          have hk' := hk pa2 sa2 (BitVec.ofNat 64 secCap) secPtr hpa2_le hsa2_le
                          dsimp only at hk'; rw [ct1Sampled_tagWord_eq s'] at hk'
                          let R_live : SepProp :=
                            MsgSlotAt0c00 (ab 0) epoch 5#64 { epoch := epoch, payload := .ct1 chunk } ∗
                            OptEsSlotAt0c00 m.Block (ab 0) (BitVec.ofNat 64 secCap) secPtr
                              (some { epoch := epoch, secret := secret }) ∗
                            StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
                            ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
                            SpqrOnceStorageInv pl ∗ m.Heap pa2 sa2 ∗ R
                          have hto51 := Entails.trans
                            (Entails.trans (sepConj_mono hr_all (Entails.rfl : R_live ⊢ R_live)) (bupd_frame_r _ _))
                            (Entails.trans (bupd_mono (by dsimp only [R_live]; sep_perm)) hk')
                          rw [ct1Sampled_tag_cmn1_false enc1]; simp only [Bool.false_eq_true, ite_false]
                          prog_steps 3
                          exact Entails.trans (by dsimp only [R_live]; sep_perm) hto51

end ArmHR

/-! ## 2. Complete `States::HeaderReceived` Arm (`B23 -> B29 -> B51`) -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000 in
/-- Complete V5 VDec proof of the `States::HeaderReceived` arm (`B23 -> B34 -> B51`), parametric over `hk`. -/
theorem b23_arm_headerReceived_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)
    (dqTape dqScka dqZ32 dqLog : Dfrac) (nextPtr : BitVec 64) (tape : List (BitVec 8))
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (hhdr_len : s.uc.hdr.length = 64) (hauth_rk : s.uc.auth.rootKey.length = 32)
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
    (sretPtr x23 : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (esCap esPtr' : BitVec 64),
      pa - headerReceivedArmPhys B ≤ pa' → sa - headerReceivedArmSlots B ≤ sa' →
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
      let auth' := s.uc.auth.update F s.uc.epoch secret
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := { epoch := s.uc.epoch, auth := auth', hdr := s.uc.hdr,
                  es := esVec.toList, ct1 := ct1Vec.toList },
          sending_ct1 := enc1, receiving_ek := s.receiving_ek }
      (|==> (MsgSlotAt0c00 (ab 0) s.uc.epoch 5#64 { epoch := s.uc.epoch, payload := .ct1 chunk } ∗
       OptEsSlotAt0c00 m.Block (ab 0) esCap esPtr' (some { epoch := s.uc.epoch, secret := secret }) ∗
       StatesBodyOwn m.Block (ab 0 + 0x590#64) .full (.ct1Sampled s') ∗
       ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
       ptsToUninit (ab 0 + 0x950#64) (0x1f20 - 0x950) ∗
       ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
       CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ∗
       ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
       ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
       ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
       SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)) ⊢
      wpBlockTerm arm64V4Arch .erased
        (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) cfg cliSpqrSendCoins_l2 ab retQ tailQ
        (fun out _ => onExit out) 51
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 (ab 0 + 0x1260#64),
         .int .w64 (statesTagWord (.ct1Sampled s')), .int .w64 5#64,
         .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
         .int .w64 s.uc.epoch, .int .w64 esPtr']) :
    (ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
     ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
     StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerReceived s) ∗
     ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
     CoinsState pl dqTape nextPtr tape ∗
     ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
     ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R) ⊢
    wpBlockTerm arm64V4Arch .erased
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) cfg cliSpqrSendCoins_l2 ab retQ tailQ
      (fun out _ => onExit out) 23
      [.int .w64 sretPtr, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
       .int .w64 (ab 0 + 0x1f20#64), .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64)] := by
  rcases s with ⟨⟨epoch, auth, hdr⟩, receiving_ek⟩
  change CryptoVerification.LibsignalSpqrV1.Authenticator at auth
  dsimp only at hhdr_len hauth_rk hterm henc1
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes epoch
  let secret := spqrHkdfWith F (List.replicate 32 0#8) ssVec.toList info 32
  let auth' := auth.update F epoch secret
  have hinfo_len : info.length = 41 := by
    simp [info, sckaKeyInfoPrefix, CryptoVerification.LibsignalSpqrV1.asciiBytes, u64ToBeBytes]
  have hsec_len : secret.length = 32 :=
    SpqrSendKemHelpers.spqrHkdfWith_length_32 F (List.replicate 32 0#8) ssVec.toList info
  have hab_1260_even : (ab 0 + 0x1260#64).toNat % 2 = 0 := by have := hab.1; have := hab.2; bv_omega
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail440, ⌜(ab 0 + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail440.length = 440⌝ ∗
      ptsToU64 (ab 0 + 0x950#64) .full 8#64 ∗
      (⌜(ab 0 + 0x950#64 + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
       AuthenticatorOwn m.Block (ab 0 + 0x950#64 + 8#64) .full auth ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 8#64 + 0x30#64) .full hdr ∗
       ptsToU64 (ab 0 + 0x950#64 + 8#64 + 0x48#64) .full epoch) ∗
      PolyDecoderOwn m.Block (ab 0 + 0x950#64 + 0x58#64) .full receiving_ek ∗
      ptsTo (ab 0 + 0x950#64 + 0x1e8#64) .full tail440) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail440 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail440⟩ => ?_
  rw [show ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x958#64 + 0x30#64 = ab 0 + 0x988#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x958#64 + 0x48#64 = ab 0 + 0x9a0#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x950#64 + 0x58#64 = ab 0 + 0x9a8#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x950#64 + 0x1e8#64 = ab 0 + 0xb38#64 by simp only [BitVec.add_assoc]; rfl]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0 + 0x958#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
    AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full auth ∗ _) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  refine wp_reloc_open (relocatable_authenticatorOwn m.Block auth) (hab_off hab 0x958 48 (by decide))
    fun auth0Bs auth0H hauth0Len hauth0Rec => ?_
  have ha0_sp := split_48_3x16 (ab 0 + 0x958#64) auth0Bs hauth0Len (hab_off hab 0x958 48 (by decide))
  rw [show ab 0 + 0x958#64 + 16#64 = ab 0 + 0x968#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x958#64 + 32#64 = ab 0 + 0x978#64 by simp only [BitVec.add_assoc]; rfl] at ha0_sp
  sep_rw [ha0_sp]
  have ha0_0 : (auth0Bs.take 16).length = 16 := by simp [hauth0Len]
  have ha0_1 : ((auth0Bs.drop 16).take 16).length = 16 := by simp [hauth0Len]
  have ha0_2 : (auth0Bs.drop 32).length = 16 := by simp [hauth0Len]
  -- Unpack SpqrByteVecOwn for hdr at ab0 + 0x988
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrByteVecOwn m.Block (ab 0 + 0x988#64) .full hdr ∗
    (ptsTo (ab 0 + 0x958#64) .full (auth0Bs.take 16) ∗
     ptsTo (ab 0 + 0x968#64) .full ((auth0Bs.drop 16).take 16) ∗
     ptsTo (ab 0 + 0x978#64) .full (auth0Bs.drop 32) ∗
     auth0H ∗ ptsToU64 (ab 0 + 0x9a0#64) .full epoch ∗
     ptsToU64 (ab 0 + 0x950#64) .full 8#64 ∗
     PolyDecoderOwn m.Block (ab 0 + 0x9a8#64) .full receiving_ek ∗
     ptsTo (ab 0 + 0xb38#64) .full tail440 ∗
     ptsToUninit (ab 0 + 0x20#64) 16 ∗ ptsToUninit (ab 0 + 0x190#64) 0x398 ∗
     ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗
     ptsToUninit (ab 0 + 0xcf0#64) (0x1f20 - 0xcf0) ∗
     CoinsState pl dqTape nextPtr tape ∗
     ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
     ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
     ptsToU64 (pl.symAddr maxLogLevelFilterSym) dqLog 0#64 ∗
     SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ R)) ?_
  dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrCap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun hdrPtr => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hhdrVec => ?_
  have hhdr_nz : hdrCap ≠ 0 := by intro h; have := hhdrVec.2.1; rw [hhdr_len, h] at this; omega
  rw [ite_eq_right (by intro h; exact hhdr_nz h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
      show ab 0 + 0x988#64 + 8#64 = ab 0 + 0x990#64 by simp only [BitVec.add_assoc]; rfl,
      show ab 0 + 0x988#64 + 16#64 = ab 0 + 0x998#64 by simp only [BitVec.add_assoc]; rfl]
  prog_alloca_split (ab 0 + 0x20#64) into [8, 8]
  prog_alloca_split (ab 0 + 0xcf0#64) into
    [0x2e8, 8, 16, 0x30, 0x40, 16, 16, 16, 0x1d0, 961, 0x27, 0x578, 0x20, 16, 16, 0x170, 16, 16, 0x170, 0x20]
  simp only [BitVec.add_assoc]
  rw [show (0x20#64 : BitVec 64) + 8#64 = 0x28#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x2e8#64 = 0xfd8#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x2f0#64 = 0xfe0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x300#64 = 0xff0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x330#64 = 0x1020#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x370#64 = 0x1060#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x380#64 = 0x1070#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x390#64 = 0x1080#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x3a0#64 = 0x1090#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x570#64 = 0x1260#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x931#64 = 0x1621#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x958#64 = 0x1648#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xed0#64 = 0x1bc0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xef0#64 = 0x1be0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf00#64 = 0x1bf0#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0xf10#64 = 0x1c00#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1080#64 = 0x1d70#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1090#64 = 0x1d80#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x10a0#64 = 0x1d90#64 from rfl,
      show (0xcf0#64 : BitVec 64) + 0x1210#64 = 0x1f00#64 from rfl]
  prog_steps 30
  have hz32 := z32_v4_join (ab 0 + 0x1be0#64)
  rw [show ab 0 + 0x1be0#64 + 16#64 = ab 0 + 0x1bf0#64 by simp only [BitVec.add_assoc]; rfl] at hz32
  sep_rw [hz32]
  apply call_gpr1 (xs := [ab 0 + 0x1be0#64, 32#64])
    (abi := coinsFillSpec pl dqTape (ab 0 + 0x1be0#64) nextPtr (List.replicate 32 0#8) tape)
  · dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply frame_pure_pre ⟨rfl, rfl, hab_off hab 0x1be0 32 (by decide)⟩
    sep_frame; exact Entails.rfl
  · dsimp only [cliSpqrSendEnvCtx]
    exact Or.inr ⟨dqTape, ab 0 + 0x1be0#64, nextPtr, List.replicate 32 0#8, tape, rfl⟩
  · rfl
  · intro _
    dsimp only [coinsFillSpec, regsOfGpr, listAt]
    apply call_void (xs := []) (abi := rustNoAllocShimSpec)
    · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; rfl
    · rfl
    · dsimp only [rustNoAllocShimSpec]; refine elim_void_emp ?_
      prog_steps 10
      have hpa1_ok : mallocPhysCost 2080 ≤ pa := by unfold headerReceivedArmPhys at hpa; omega
      have hsa1_ok : mallocSlotsCost 2080 ≤ sa := by unfold headerReceivedArmSlots at hsa; omega
      apply call_gpr1 (xs := [2080#64, 1#64])
        (abi := rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX pa sa (Nat.max 48 callocStack))
      · dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
        apply frame_pure_pre ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa1_ok, hsa1_ok⟩
        sep_frame; exact Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa, sa, rfl⟩
      · rfl
      · intro esPtr
        dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
        refine elim_pure_left_assoc fun ⟨hes_nz, _, _, hes_bd⟩ => ?_
        rw [show (2080#64 : BitVec 64).toNat = 2080 from rfl] at hes_bd ⊢
        prog_steps 10
        rw [ite_eq_right (by intro h; simp [hes_nz] at h)]
        -- B24
        prog_steps 5
        apply call_void (xs := []) (abi := rustNoAllocShimSpec)
        · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
        · dsimp only [cliSpqrSendEnvCtx]; rfl
        · rfl
        · dsimp only [rustNoAllocShimSpec]; refine elim_void_emp ?_
          prog_steps 10
          have hpa2_ok : mallocPhysCost 32 ≤ pa - mallocPhysCost 2080 := by unfold headerReceivedArmPhys at hpa; omega
          have hsa2_ok : mallocSlotsCost 32 ≤ sa - mallocSlotsCost 2080 := by unfold headerReceivedArmSlots at hsa; omega
          apply call_gpr1 (xs := [32#64, 1#64])
            (abi := rdlAllocZeroedSpec m.Heap m.Block CALLOC_ALLZEROP_ZERO_MAX
              (pa - mallocPhysCost 2080) (sa - mallocSlotsCost 2080) (Nat.max 48 callocStack))
          · dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
            apply frame_pure_pre ⟨by decide, by unfold CALLOC_ALLZEROP_ZERO_MAX; decide, by decide, by decide, hpa2_ok, hsa2_ok⟩
            sep_frame; exact Entails.rfl
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨pa - mallocPhysCost 2080, sa - mallocSlotsCost 2080, rfl⟩
          · rfl
          · intro ssPtr
            dsimp only [rdlAllocZeroedSpec, regsOfGpr, listAt]
            refine elim_pure_left_assoc fun ⟨hss_nz, _, _, hss_bd⟩ => ?_
            rw [show (32#64 : BitVec 64).toNat = 32 from rfl] at hss_bd ⊢
            prog_steps 10
            rw [ite_eq_right (by intro h; simp [hss_nz] at h)]
            -- B25: copy 32B rand 0x1be0 -> 0x1d70, call mlkem_encaps1
            have hrand_len : (coinsDraw tape 32).1.length = 32 := coinsDraw_fst_length tape 32
            have hr_sp := split_32_2x16 (ab 0 + 0x1be0#64) (coinsDraw tape 32).1 hrand_len (hab_off hab 0x1be0 32 (by decide))
            rw [show ab 0 + 0x1be0#64 + 16#64 = ab 0 + 0x1bf0#64 by simp only [BitVec.add_assoc]; rfl] at hr_sp
            sep_rw [hr_sp]
            have hr0 : ((coinsDraw tape 32).1.take 16).length = 16 := by simp [hrand_len]
            have hr1 : ((coinsDraw tape 32).1.drop 16).length = 16 := by simp [hrand_len]
            prog_steps 25
            rw [v4_w128_rt hr0, v4_w128_rt hr1]
            have hr_jn := join_32_2x16 (ab 0 + 0x1d70#64) (coinsDraw tape 32).1 hrand_len (hab_off hab 0x1d70 32 (by decide))
            rw [show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by simp only [BitVec.add_assoc]; rfl] at hr_jn
            sep_rw [hr_jn]
            sep_rw [show ptsTo (ab 0 + 0x1d70#64) .full (coinsDraw tape 32).1 =
              ptsTo (ab 0 + 0x1d70#64) .full letRand.toList by rw [hletRand]; rfl]
            apply call_sret_bupd (xs := [hdrPtr, BitVec.ofNat 64 hdr.length, ab 0 + 0x1d70#64, esPtr, 2080#64, ssPtr, 32#64])
              (x8 := ab 0 + 0x1260#64)
              (Pre1 := ptsTo hdrPtr .full hdr ∗ ptsTo (ab 0 + 0x1d70#64) .full letRand.toList ∗
                ptsTo esPtr .full (List.replicate 2080 0#8) ∗ ptsTo ssPtr .full (List.replicate 32 0#8) ∗
                ptsToUninit (ab 0 + 0x1260#64) 961)
              (abi := mlkemEncaps1CallSpec K hdrPtr (ab 0 + 0x1d70#64) esPtr ssPtr
                (ab 0 + 0x1260#64) .full .full hdr letRand B.mlkemEncaps1Stack)
            · sep_frame; exact Entails.rfl
            · dsimp only [mlkemEncaps1CallSpec, regsOfGpr, listAt]
              have hu_es := ptsTo_full_to_uninit_len esPtr (List.replicate 2080 0#8) 2080 (List.length_replicate ..)
              have hu_ss := ptsTo_full_to_uninit_len ssPtr (List.replicate 32 0#8) 32 (List.length_replicate ..)
              have hu2 : (ptsTo esPtr .full (List.replicate 2080 0#8) ∗ ptsTo ssPtr .full (List.replicate 32 0#8)) ⊢
                  |==> (ptsToUninit esPtr 2080 ∗ ptsToUninit ssPtr 32) :=
                Entails.trans (sepConj_mono hu_es hu_ss) (bupd_sepConj _ _)
              refine Entails.trans (by sep_perm)
                (Entails.trans (sepConj_mono hu2 Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
              exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hterm,
                by rw [hhdr_len]; decide,
                by have := hhdrVec.2.2.2.2; have := hhdrVec.2.1; omega,
                hab_off hab 0x1d70 32 (by decide), hes_bd, hss_bd, hab_off hab 0x1260 961 (by decide)⟩
                (by sep_perm)
            · dsimp only [cliSpqrSendEnvCtx]
              exact ⟨rfl, hdrPtr, ab 0 + 0x1d70#64, esPtr, ssPtr, ab 0 + 0x1260#64, .full, .full, hdr, letRand, rfl⟩
            · rfl
            · dsimp only [mlkemEncaps1CallSpec]
              rw [henc1]; dsimp only [MlkemEncaps1OutOwn]
              prog_steps 15
              -- B26: rust_no_alloc_shim + rdlAlloc(960, 1)
              apply call_void (xs := []) (abi := rustNoAllocShimSpec)
              · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
              · dsimp only [cliSpqrSendEnvCtx]; rfl
              · rfl
              · dsimp only [rustNoAllocShimSpec]; refine elim_void_emp ?_
                prog_steps 10
                let pa2 := pa - mallocPhysCost 2080 - mallocPhysCost 32
                let sa2 := sa - mallocSlotsCost 2080 - mallocSlotsCost 32
                have hpa3_ok : mallocPhysCost 960 ≤ pa2 := by unfold headerReceivedArmPhys at hpa; dsimp [pa2]; omega
                have hsa3_ok : mallocSlotsCost 960 ≤ sa2 := by unfold headerReceivedArmSlots at hsa; dsimp [sa2]; omega
                apply call_gpr1 (xs := [960#64, 1#64])
                  (abi := rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
                · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                  apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa3_ok, hsa3_ok⟩
                  sep_frame; exact Entails.rfl
                · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa2, sa2, rfl⟩
                · rfl
                · intro ct1Buf1
                  dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                  refine elim_pure_left_assoc fun ⟨hct1_nz, _, _, hct1_bd⟩ => ?_
                  rw [show (960#64 : BitVec 64).toNat = 960 from rfl] at hct1_bd ⊢
                  prog_steps 10
                  rw [ite_eq_right (by intro h; simp [hct1_nz] at h)]
                  -- B27: memcpy 960B ct1 + rust_no_alloc_shim + rdlAlloc(41, 1)
                  prog_steps 15
                  have hor1 : (ab 0 + 0x1260#64) ||| 1#64 = ab 0 + 0x1260#64 + 1#64 :=
                    even_or_one (ab 0 + 0x1260#64) hab_1260_even
                  rw [hor1]
                  apply call_gpr1 (xs := [ct1Buf1, ab 0 + 0x1260#64 + 1#64, 960#64])
                    (abi := memcpyUninitSpec .full ct1Vec.toList)
                  · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    apply frame_pure_pre ⟨by rw [List.Vector.toList_length]; rfl, hct1_bd,
                      by have := hab.2; bv_omega⟩
                    sep_frame; exact Entails.rfl
                  · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, ct1Vec.toList, rfl⟩
                  · rfl
                  · intro _
                    dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
                    refine elim_memcpy_post ?_
                    apply call_void (xs := []) (abi := rustNoAllocShimSpec)
                    · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
                    · dsimp only [cliSpqrSendEnvCtx]; rfl
                    · rfl
                    · dsimp only [rustNoAllocShimSpec]; refine elim_void_emp ?_
                      prog_steps 10
                      let pa3 := pa2 - mallocPhysCost 960
                      let sa3 := sa2 - mallocSlotsCost 960
                      have hpa4_ok : mallocPhysCost 41 ≤ pa3 := by unfold headerReceivedArmPhys at hpa; dsimp [pa3, pa2]; omega
                      have hsa4_ok : mallocSlotsCost 41 ≤ sa3 := by unfold headerReceivedArmSlots at hsa; dsimp [sa3, sa2]; omega
                      apply call_gpr1 (xs := [41#64, 1#64])
                        (abi := rdlAllocSpec m.Heap m.Block pa3 sa3 m.mallocStackNeed)
                      · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                        apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa4_ok, hsa4_ok⟩
                        sep_frame; exact Entails.rfl
                      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa3, sa3, rfl⟩
                      · rfl
                      · intro infoPtr
                        dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                        refine elim_pure_left_assoc fun ⟨hinfo_nz, _, _, hinfo_bd⟩ => ?_
                        rw [show (41#64 : BitVec 64).toNat = 41 from rfl] at hinfo_bd ⊢
                        prog_steps 10
                        rw [ite_eq_right (by intro h; simp [hinfo_nz] at h)]
                        -- B28: build info (41B), hkdf_to_vec, auth_update, rdlAlloc(960, 1) -> B29
                        sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes 32 1 scka_len_eq hscka_bd]
                        sep_rw [ptsTo_split2_dq (pl.atomAddr sckaKeyInfoAtom.id) dqScka (sckaKeyInfoAtom.bytes.take 32) 16 16
                          (by decide) (by rw [scka_len_eq] at hscka_bd; omega)]
                        have hscka0 : ((sckaKeyInfoAtom.bytes.take 32).take 16).length = 16 := by decide
                        have hscka1 : ((sckaKeyInfoAtom.bytes.take 32).drop 16).length = 16 := by decide
                        prog_alloca_split infoPtr into [16, 16, 1, 8]
                        prog_steps 10
                        have hsym21 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) 21 =
                            pl.atomAddr sckaKeyInfoAtom.id := cliSpqrSendSymAddr_21 pl
                        have hsym22 : arm64V4Arch.symAddr (cliSpqrSendEnvCtx pl m F K B abortPre callocStack true) 22 =
                            pl.atomAddr cst32_off0Atom.id := cliSpqrSendSymAddr_22 pl
                        rw [hsym21]
                        prog_steps 30
                        rw [hsym22]
                        have hscka_re : (ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka ((sckaKeyInfoAtom.bytes.take 32).take 16) ∗
                            ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka ((sckaKeyInfoAtom.bytes.take 32).drop 16) ∗
                            ptsTo (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka (sckaKeyInfoAtom.bytes.drop 32)) =
                            ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes := by
                          have j1 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 16#64) dqScka
                            ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl
                            (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                          rw [List.take_append_drop] at j1
                          have j2 := ptsTo_join2_dq (pl.atomAddr sckaKeyInfoAtom.id) (pl.atomAddr sckaKeyInfoAtom.id + 32#64) dqScka
                            (sckaKeyInfoAtom.bytes.take 32) (sckaKeyInfoAtom.bytes.drop 32) 32 1 rfl
                            (by decide) (by decide) (by rw [scka_len_eq] at hscka_bd; omega)
                          rw [List.take_append_drop] at j2; rw [← sepConj_assoc, j1, j2]
                        sep_rw [hscka_re]
                        rw [v4_w128_rt hscka0, v4_w128_rt hscka1, bvBswap64_eq_rev64]
                        have hinfo_re : (ptsTo infoPtr .full ((sckaKeyInfoAtom.bytes.take 32).take 16) ∗
                            ptsTo (infoPtr + 16#64) .full ((sckaKeyInfoAtom.bytes.take 32).drop 16) ∗
                            ptsTo (infoPtr + 32#64) .full (Val.encodeLE .w8 (.int .w8 0x79#8)) ∗
                            ptsTo (infoPtr + 33#64) .full (Val.encodeLE .w64 (.int .w64 (rev64 epoch)))) =
                            ptsTo infoPtr .full info := by
                          have hb1 : Val.encodeLE .w8 (.int .w8 0x79#8) = [0x79#8] := rfl
                          have hb2 : Val.encodeLE .w64 (.int .w64 (rev64 epoch)) = u64ToBeBytes epoch :=
                            leBytes64_rev64_eq_u64ToBeBytes epoch
                          rw [hb1, hb2]
                          have j1 := ptsTo_join2 infoPtr (infoPtr + 16#64)
                            ((sckaKeyInfoAtom.bytes.take 32).take 16) ((sckaKeyInfoAtom.bytes.take 32).drop 16) 16 16 rfl
                            (by decide) (by decide) (by bv_omega)
                          rw [List.take_append_drop] at j1
                          have j2 := ptsTo_join2 (infoPtr + 32#64) (infoPtr + 33#64) [0x79#8] (u64ToBeBytes epoch) 1 8
                            (by bv_omega) rfl (by simp [u64ToBeBytes]) (by bv_omega)
                          have j3 := ptsTo_join2 infoPtr (infoPtr + 32#64) (sckaKeyInfoAtom.bytes.take 32)
                            ([0x79#8] ++ u64ToBeBytes epoch) 32 9 rfl (by decide) (by simp [u64ToBeBytes]) (by bv_omega)
                          rw [← sepConj_assoc, j1, j2, j3, ← List.append_assoc, scka_prefix_eq]
                        sep_rw [hinfo_re]
                        sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes =
                          ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) by rw [cst32_0_eq]]
                        have hrand_sp := ptsTo_split2 (ab 0 + 0x1d70#64) letRand.toList 24 8 letRand.2 (hab_off hab 0x1d70 32 (by decide))
                        rw [show ab 0 + 0x1d70#64 + 24#64 = ab 0 + 0x1d88#64 by bv_omega] at hrand_sp
                        sep_rw [hrand_sp]
                        let pa4 := pa3 - mallocPhysCost 41
                        let sa4 := sa3 - mallocSlotsCost 41
                        have hpa_hk : B.hkdfToVecPhys ≤ pa4 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2]; omega
                        have hsa_hk : B.hkdfToVecSlots ≤ sa4 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2]; omega
                        apply call_sret_bupd (xs := [pl.atomAddr cst32_off0Atom.id, 32#64, ssPtr, 32#64, infoPtr, 41#64, 32#64])
                          (x8 := ab 0 + 0x1d70#64)
                          (Pre1 := ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) ∗
                            ptsTo ssPtr .full ssVec.toList ∗ ptsTo infoPtr .full info ∗
                            ptsTo (ab 0 + 0x1d70#64) .full (letRand.toList.take 24) ∗ m.Heap pa4 sa4)
                          (abi := hkdfToVecCallSpec F m.Heap m.Block
                            (pl.atomAddr cst32_off0Atom.id) ssPtr infoPtr (ab 0 + 0x1d70#64)
                            dqZ32 .full .full (List.replicate 32 0#8) ssVec.toList info 32
                            pa4 sa4 B.hkdfToVecPhys B.hkdfToVecSlots B.hkdfToVecStack)
                        · sep_frame; exact Entails.rfl
                        · dsimp only [hkdfToVecCallSpec, regsOfGpr, listAt]
                          have hu_r := ptsTo_full_to_uninit_len (ab 0 + 0x1d70#64) (letRand.toList.take 24) 24 (by simp)
                          refine Entails.trans (by sep_perm)
                            (Entails.trans (sepConj_mono hu_r Entails.rfl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
                          exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, by rw [List.Vector.toList_length],
                            rfl, by rw [hinfo_len], rfl, rfl,
                            by simpa using hz32_bd, by simpa using hss_bd,
                            by simpa [hinfo_len] using hinfo_bd,
                            by have := hab.1; bv_omega, hab_off hab 0x1d70 24 (by decide),
                            by decide, by unfold MAX_MALLOC_REQ; decide, hpa_hk, hsa_hk⟩ (by sep_perm)
                        · dsimp only [cliSpqrSendEnvCtx]
                          exact ⟨pl.atomAddr cst32_off0Atom.id, ssPtr, infoPtr, ab 0 + 0x1d70#64,
                            dqZ32, .full, .full, List.replicate 32 0#8, ssVec.toList, info, 32, pa4, sa4,
                            by decide, rfl⟩
                        · rfl
                        · dsimp only [hkdfToVecCallSpec]
                          refine elim_exists_assoc fun pa5 => elim_exists_assoc fun sa5 =>
                            elim_pure_left_assoc fun ⟨hpa5, hsa5⟩ => ?_
                          dsimp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own]
                          rw [sepConj_assoc]
                          refine elim_exists_assoc fun secCap => elim_exists_assoc fun secPtr =>
                            elim_pure_left_assoc fun hsecVec => ?_
                          sep_rw [show ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 (List.replicate 32 0#8) =
                            ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes by rw [cst32_0_eq]]
                          rw [v4_w128_rt ha0_0, v4_w128_rt ha0_1, v4_w128_rt ha0_2]
                          have ha0_jn := join_48_3x16 (ab 0 + 0x1060#64) auth0Bs hauth0Len (hab_off hab 0x1060 48 (by decide))
                          rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by bv_omega,
                              show ab 0 + 0x1060#64 + 32#64 = ab 0 + 0x1080#64 by bv_omega] at ha0_jn
                          sep_rw [ha0_jn]
                          sep_rw [hauth0Rec (ab 0 + 0x1060#64) (hab_off hab 0x1060 48 (by decide))]
                          have hsec_nz : secCap ≠ 0 := by intro h; have := hsecVec.2.1; rw [hsec_len, h] at this; omega
                          rw [ite_eq_right (by intro h; exact hsec_nz h), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                          rw [show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by bv_omega,
                              show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by bv_omega]
                          prog_steps 15
                          have hpa_au : B.authUpdatePhys ≤ pa5 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                          have hsa_au : B.authUpdateSlots ≤ sa5 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                          apply call_void (xs := [ab 0 + 0x1060#64, epoch, secPtr, BitVec.ofNat 64 secret.length])
                            (abi := authUpdateCallSpec F m.Heap m.Block (ab 0 + 0x1060#64) secPtr .full
                              auth epoch secret pa5 sa5 B.authUpdatePhys B.authUpdateSlots B.authUpdateStack)
                          · dsimp only [authUpdateCallSpec, regsOfGpr, listAt]
                            apply frame_pure_pre ⟨rfl, rfl, rfl, rfl,
                              by have := hab.1; bv_omega, hab_off hab 0x1060 48 (by decide),
                              by have h1 := hsecVec.2.2.2.2; have h2 := hsecVec.2.1; dsimp only [secret] at hsec_len ⊢; omega,
                              by rw [hauth_rk, hsec_len]; unfold MAX_MALLOC_REQ; decide, hpa_au, hsa_au⟩
                            sep_frame; exact Entails.rfl
                          · dsimp only [cliSpqrSendEnvCtx]
                            exact ⟨ab 0 + 0x1060#64, secPtr, .full, auth, epoch, secret, pa5, sa5,
                              hauth_rk, hsec_len, rfl⟩
                          · rfl
                          · dsimp only [authUpdateCallSpec]
                            refine elim_exists_assoc fun pa6 => elim_exists_assoc fun sa6 =>
                              elim_pure_left_assoc fun ⟨hpa6, hsa6⟩ => ?_
                            have hsec_re := pack_spqrByteVecOwn m.Block (ab 0 + 0x1d70#64) secPtr secCap secret hsecVec
                            rw [ite_eq_right (by intro h; exact hsec_nz h),
                                show ab 0 + 0x1d70#64 + 8#64 = ab 0 + 0x1d78#64 by bv_omega,
                                show ab 0 + 0x1d70#64 + 16#64 = ab 0 + 0x1d80#64 by bv_omega] at hsec_re
                            sep_rw [hsec_re]
                            sep_rw [relocatable_authenticatorOwn m.Block auth' (ab 0 + 0x1060#64) (hab_off hab 0x1060 48 (by decide))]
                            refine elim_exists_assoc fun auth1Bs => elim_exists_assoc fun auth1H =>
                              elim_pure_left_assoc fun ⟨hauth1Len, hauth1Rec⟩ => ?_
                            have ha1_sp := split_48_3x16 (ab 0 + 0x1060#64) auth1Bs hauth1Len (hab_off hab 0x1060 48 (by decide))
                            rw [show ab 0 + 0x1060#64 + 16#64 = ab 0 + 0x1070#64 by bv_omega,
                                show ab 0 + 0x1060#64 + 32#64 = ab 0 + 0x1080#64 by bv_omega] at ha1_sp
                            sep_rw [ha1_sp]
                            have ha1_0 : (auth1Bs.take 16).length = 16 := by simp [hauth1Len]
                            have ha1_1 : ((auth1Bs.drop 16).take 16).length = 16 := by simp [hauth1Len]
                            have ha1_2 : (auth1Bs.drop 32).length = 16 := by simp [hauth1Len]
                            -- Join 1B tag + 960B ct1Vec at 0x1260 and split into [16, 16, 16, 913] for in-place store of auth1Bs!
                            let ct1Full := [0#8] ++ ct1Vec.toList
                            have hct1f_len : ct1Full.length = 961 := by simp [ct1Full]
                            have hct1f_jn : (ptsToU8 (ab 0 + 0x1260#64) .full 0#8 ∗ ptsTo (ab 0 + 0x1260#64 + 1#64) .full ct1Vec.toList) =
                                ptsTo (ab 0 + 0x1260#64) .full ct1Full := by
                              exact ptsTo_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 1#64) [0#8] ct1Vec.toList 1 960
                                rfl rfl ct1Vec.2 (hab_off hab 0x1260 961 (by decide))
                            sep_rw [hct1f_jn]
                            have hct1f_sp0 := ptsTo_split2 (ab 0 + 0x1260#64) ct1Full 16 945 hct1f_len (hab_off hab 0x1260 961 (by decide))
                            have hct1f_sp1 := ptsTo_split2 (ab 0 + 0x1270#64) (ct1Full.drop 16) 16 929
                              (by simp [hct1f_len]) (hab_off hab 0x1270 945 (by decide))
                            have hct1f_sp2 := ptsTo_split2 (ab 0 + 0x1280#64) ((ct1Full.drop 16).drop 16) 16 913
                              (by simp [hct1f_len]) (hab_off hab 0x1280 929 (by decide))
                            rw [show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by bv_omega] at hct1f_sp0
                            rw [show ab 0 + 0x1270#64 + 16#64 = ab 0 + 0x1280#64 by bv_omega] at hct1f_sp1
                            rw [show ab 0 + 0x1280#64 + 16#64 = ab 0 + 0x1290#64 by bv_omega] at hct1f_sp2
                            sep_rw [hct1f_sp0]; sep_rw [hct1f_sp1]; sep_rw [hct1f_sp2]
                            have hcf0 : (ct1Full.take 16).length = 16 := by simp [hct1f_len]
                            have hcf1 : ((ct1Full.drop 16).take 16).length = 16 := by simp [hct1f_len]
                            have hcf2 : (((ct1Full.drop 16).drop 16).take 16).length = 16 := by simp [hct1f_len]
                            prog_steps 15
                            apply call_void (xs := []) (abi := rustNoAllocShimSpec)
                            · dsimp only [rustNoAllocShimSpec, regsOfGpr, listAt]; exact Entails.trans (by sep_perm) Entails.rfl
                            · dsimp only [cliSpqrSendEnvCtx]; rfl
                            · rfl
                            · dsimp only [rustNoAllocShimSpec]; refine elim_void_emp ?_
                              prog_steps 10
                              have hpa7_ok : mallocPhysCost 960 ≤ pa6 := by unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                              have hsa7_ok : mallocSlotsCost 960 ≤ sa6 := by unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                              apply call_gpr1 (xs := [960#64, 1#64])
                                (abi := rdlAllocSpec m.Heap m.Block pa6 sa6 m.mallocStackNeed)
                              · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                                apply frame_pure_pre ⟨by decide, by unfold MAX_MALLOC_REQ; decide, by decide, by decide, hpa7_ok, hsa7_ok⟩
                                sep_frame; exact Entails.rfl
                              · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa6, sa6, rfl⟩
                              · rfl
                              · intro ct1Buf2
                                dsimp only [rdlAllocSpec, regsOfGpr, listAt]
                                refine elim_pure_left_assoc fun ⟨hct12_nz, _, _, hct12_bd⟩ => ?_
                                rw [show (960#64 : BitVec 64).toNat = 960 from rfl] at hct12_bd ⊢
                                prog_steps 10
                                rw [ite_eq_right (by intro h; simp [hct12_nz] at h)]
                                -- Repack auth' at 0x1260 and split 0x1290 (913B) + 0x1621 (39B) + 0x1090 (0x1d0)
                                rw [v4_w128_rt ha1_0, v4_w128_rt ha1_1, v4_w128_rt ha1_2]
                                have ha1_jn := join_48_3x16 (ab 0 + 0x1260#64) auth1Bs hauth1Len (hab_off hab 0x1260 48 (by decide))
                                rw [show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by simp only [BitVec.add_assoc]; rfl,
                                    show ab 0 + 0x1260#64 + 32#64 = ab 0 + 0x1280#64 by simp only [BitVec.add_assoc]; rfl] at ha1_jn
                                sep_rw [ha1_jn]
                                sep_rw [hauth1Rec (ab 0 + 0x1260#64) (hab_off hab 0x1260 48 (by decide))]
                                -- Split ct1Full.drop 48 (913B at 0x1290) into [400, 80, 400, 33]
                                let rem := (((ct1Full.drop 16).drop 16).drop 16)
                                have hrem_len : rem.length = 913 := by simp [rem, hct1f_len]
                                have hsp_r0 := ptsTo_split2 (ab 0 + 0x1290#64) rem 400 513
                                  hrem_len (hab_off hab 0x1290 913 (by decide))
                                have hsp_r1 := ptsTo_split2 (ab 0 + 0x1420#64) (rem.drop 400) 80 433
                                  (by simp [hrem_len]) (hab_off hab 0x1420 513 (by decide))
                                have hsp_r2 := ptsTo_split2 (ab 0 + 0x1470#64) ((rem.drop 400).drop 80) 400 33
                                  (by simp [hrem_len]) (hab_off hab 0x1470 433 (by decide))
                                rw [show ab 0 + 0x1290#64 + 400#64 = ab 0 + 0x1420#64 by simp only [BitVec.add_assoc]; rfl] at hsp_r0
                                rw [show ab 0 + 0x1420#64 + 80#64 = ab 0 + 0x1470#64 by simp only [BitVec.add_assoc]; rfl] at hsp_r1
                                rw [show ab 0 + 0x1470#64 + 400#64 = ab 0 + 0x1600#64 by simp only [BitVec.add_assoc]; rfl] at hsp_r2
                                sep_rw [hsp_r0]; sep_rw [hsp_r1]; sep_rw [hsp_r2]
                                prog_alloca_split (ab 0 + 0x1090#64) into [0x160, 0x70]
                                prog_alloca_split (ab 0 + 0x1621#64) into [1, 0x26]
                                simp only [BitVec.add_assoc]
                                rw [show (0x1090#64 : BitVec 64) + 0x160#64 = 0x11f0#64 from rfl,
                                    show (0x1621#64 : BitVec 64) + 1#64 = 0x1622#64 from rfl]
                                -- Build P_* reclamation proofs for b29_to_b51
                                have hP_info : ptsTo infoPtr .full info ⊢ |==> ptsToUninit infoPtr 41 :=
                                  ptsTo_full_to_uninit_len infoPtr info 41 hinfo_len
                                have hP_ss : ptsTo ssPtr .full ssVec.toList ⊢ |==> ptsToUninit ssPtr 32 :=
                                  ptsTo_full_to_uninit_len ssPtr ssVec.toList 32 ssVec.2
                                have hP_1060 : (ptsTo (ab 0 + 0x1060#64) .full (auth1Bs.take 16) ∗
                                    ptsTo (ab 0 + 0x1070#64) .full ((auth1Bs.drop 16).take 16) ∗
                                    ptsTo (ab 0 + 0x1080#64) .full (auth1Bs.drop 32) ∗
                                    ptsToUninit (ab 0 + 0x1090#64) 0x160) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1060#64) 0x190 :=
                                  bupd_merge4 (ptsTo_full_to_uninit_len _ _ 16 ha1_0)
                                    (ptsTo_full_to_uninit_len _ _ 16 ha1_1)
                                    (ptsTo_full_to_uninit_len _ _ 16 ha1_2) (bupd_intro _)
                                    (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have hP_1290 : ptsTo (ab 0 + 0x1290#64) .full (rem.take 400) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1290#64) 0x190 :=
                                  ptsTo_full_to_uninit_len _ _ 400 (by simp [hrem_len])
                                have hP_1470 : ptsTo (ab 0 + 0x1470#64) .full (((rem.drop 400).drop 80).take 400) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1470#64) 0x190 :=
                                  ptsTo_full_to_uninit_len _ _ 400 (by simp [hrem_len])
                                have hP_1600 : (ptsTo (ab 0 + 0x1600#64) .full (((rem.drop 400).drop 80).drop 400) ∗
                                    ptsToUninit (ab 0 + 0x1621#64) 1) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1600#64) 0x22 :=
                                  bupd_merge2 (ptsTo_full_to_uninit_len _ _ 33 (by simp [hrem_len])) (bupd_intro _)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have hP_1be0 : (ptsTo (ab 0 + 0x1be0#64) .full ((coinsDraw tape 32).1.take 16) ∗
                                    ptsTo (ab 0 + 0x1bf0#64) .full ((coinsDraw tape 32).1.drop 16) ∗
                                    ptsToUninit (ab 0 + 0x1c00#64) 0x170) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1be0#64) 0x190 :=
                                  bupd_merge3 (ptsTo_full_to_uninit_len _ _ 16 hr0)
                                    (ptsTo_full_to_uninit_len _ _ 16 hr1) (bupd_intro _)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have hP_1d88 : (ptsTo (ab 0 + 0x1d88#64) .full (letRand.toList.drop 24) ∗
                                    ptsToUninit (ab 0 + 0x1d90#64) 0x170) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1d88#64) 0x178 :=
                                  bupd_merge2 (ptsTo_full_to_uninit_len _ _ 8 (by simp)) (bupd_intro _)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have hpa_in : B.encodeBytesPhys 960 + B.nextChunkPhys ≤ pa6 - mallocPhysCost 960 := by
                                  unfold headerReceivedArmPhys at hpa; dsimp [pa4, pa3, pa2] at hpa5; omega
                                have hsa_in : B.encodeBytesSlots 960 + B.nextChunkSlots ≤ sa6 - mallocSlotsCost 960 := by
                                  unfold headerReceivedArmSlots at hsa; dsimp [sa4, sa3, sa2] at hsa5; omega
                                let R_outer : SepProp :=
                                  ptsToU64 (ab 0 + 0x950#64) .full 8#64 ∗
                                  ptsTo (ab 0 + 0x958#64) .full (auth0Bs.take 16) ∗
                                  ptsTo (ab 0 + 0x968#64) .full ((auth0Bs.drop 16).take 16) ∗
                                  ptsTo (ab 0 + 0x978#64) .full (auth0Bs.drop 32) ∗
                                  ptsToU64 (ab 0 + 0x988#64) .full (BitVec.ofNat 64 hdrCap) ∗
                                  ptsToU64 (ab 0 + 0x990#64) .full hdrPtr ∗
                                  ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 hdr.length) ∗
                                  ptsToU64 (ab 0 + 0x9a0#64) .full epoch ∗
                                  ptsTo (ab 0 + 0xb38#64) .full tail440 ∗
                                  ptsToUninit (ab 0 + 0xcf0#64) 0x2e8 ∗
                                  ptsTo (ab 0 + 0xfd8#64) .full (Val.encodeLE .w64 (.int .w64 epoch)) ∗
                                  ptsToUninit (ab 0 + 0x1020#64) 0x40 ∗
                                  ptsToUninit (ab 0 + 0x1648#64) 0x578 ∗
                                  ptsToUninit (ab 0 + 0x1f00#64) 0x20 ∗
                                  ptsTo nextPtr dqTape (tape.take (min tape.length 32)) ∗
                                  CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32)) (tape.drop (min tape.length 32)) ∗
                                  ptsTo (pl.atomAddr sckaKeyInfoAtom.id) dqScka sckaKeyInfoAtom.bytes ∗
                                  ptsTo (pl.atomAddr cst32_off0Atom.id) dqZ32 cst32_off0Atom.bytes ∗
                                  R
                                refine Entails.trans (by
                                  dsimp only [R_outer]
                                  rw [ite_eq_right (by intro h; exact hhdr_nz h)]
                                  simp only [List.length_replicate]
                                  sep_perm)
                                  (b29_to_b51 pl m F K B abortPre callocStack cfg ab retQ tailQ dqLog
                                    auth' receiving_ek hdr esVec.toList ct1Vec.toList secret epoch
                                    hhdr_len esVec.2 ct1Vec.2 hsec_len enc0 enc1 chunk henc hnc
                                    ct1Buf1 ct1Buf2 infoPtr ssPtr hdrPtr esPtr sretPtr x23 hdrCap
                                    hct1_nz hct1_bd hct12_nz hct12_bd hinfo_nz hss_nz hhdrVec.2
                                    hes_nz hes_bd (pa6 - mallocPhysCost 960) (sa6 - mallocSlotsCost 960)
                                    hpa_in hsa_in hab
                                    _ _ _ _ _ _ _ _ R_outer
                                    ((rem.drop 400).take 80) (by simp [hrem_len])
                                    hP_info hP_ss hP_1060 hP_1290 hP_1470 hP_1600 hP_1be0 hP_1d88 ?_)
                                intro pa' sa' esCap esPtr' hpa' hsa'
                                dsimp only
                                have hpa_tot : pa - headerReceivedArmPhys B ≤ pa' := by
                                  unfold headerReceivedArmPhys at hpa ⊢; dsimp [pa4, pa3, pa2] at hpa5; omega
                                have hsa_tot : sa - headerReceivedArmSlots B ≤ sa' := by
                                  unfold headerReceivedArmSlots at hsa ⊢; dsimp [sa4, sa3, sa2] at hsa5; omega
                                have h950_9a8 :
                                    (ptsToU64 (ab 0 + 0x950#64) .full 8#64 ∗
                                     (ptsTo (ab 0 + 0x958#64) .full (auth0Bs.take 16) ∗
                                      ptsTo (ab 0 + 0x968#64) .full ((auth0Bs.drop 16).take 16) ∗
                                      ptsTo (ab 0 + 0x978#64) .full (auth0Bs.drop 32)) ∗
                                     (ptsToU64 (ab 0 + 0x988#64) .full (BitVec.ofNat 64 hdrCap) ∗
                                      ptsToU64 (ab 0 + 0x990#64) .full hdrPtr ∗
                                      ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 hdr.length)) ∗
                                     ptsToU64 (ab 0 + 0x9a0#64) .full epoch) ⊢
                                    |==> ptsToUninit (ab 0 + 0x950#64) 0x58 :=
                                  bupd_merge4 (ptsToU64_to_uninit _ _)
                                    (bupd_merge3 (ptsTo_full_to_uninit_len _ _ 16 ha0_0)
                                      (ptsTo_full_to_uninit_len _ _ 16 ha0_1)
                                      (ptsTo_full_to_uninit_len _ _ 16 ha0_2)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl) rfl)
                                    (bupd_merge3 (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)
                                      (ptsToU64_to_uninit _ _)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl) rfl)
                                    (ptsToU64_to_uninit _ _)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have h950_1060 :
                                    ((ptsToU64 (ab 0 + 0x950#64) .full 8#64 ∗
                                      (ptsTo (ab 0 + 0x958#64) .full (auth0Bs.take 16) ∗
                                       ptsTo (ab 0 + 0x968#64) .full ((auth0Bs.drop 16).take 16) ∗
                                       ptsTo (ab 0 + 0x978#64) .full (auth0Bs.drop 32)) ∗
                                      (ptsToU64 (ab 0 + 0x988#64) .full (BitVec.ofNat 64 hdrCap) ∗
                                       ptsToU64 (ab 0 + 0x990#64) .full hdrPtr ∗
                                       ptsToU64 (ab 0 + 0x998#64) .full (BitVec.ofNat 64 hdr.length)) ∗
                                      ptsToU64 (ab 0 + 0x9a0#64) .full epoch) ∗
                                     ptsToUninit (ab 0 + 0x9a8#64) 0x190 ∗
                                     ptsTo (ab 0 + 0xb38#64) .full tail440 ∗
                                     ptsToUninit (ab 0 + 0xcf0#64) 0x2e8 ∗
                                     (ptsTo (ab 0 + 0xfd8#64) .full (Val.encodeLE .w64 (.int .w64 epoch)) ∗
                                      ptsToUninit (ab 0 + 0xfe0#64) 16 ∗
                                      ptsToUninit (ab 0 + 0xff0#64) 0x30 ∗
                                      ptsToUninit (ab 0 + 0x1020#64) 0x40)) ⊢
                                    |==> ptsToUninit (ab 0 + 0x950#64) 0x710 :=
                                  bupd_merge5 h950_9a8 (bupd_intro _)
                                    (ptsTo_full_to_uninit_len _ _ 440 htail440) (bupd_intro _)
                                    (bupd_merge4 (ptsToU64_to_uninit _ _) (bupd_intro _)
                                      (bupd_intro _) (bupd_intro _)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl) rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have h1060_1f20 :
                                    (ptsToUninit (ab 0 + 0x1060#64) 0x200 ∗
                                     ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗
                                     ptsToUninit (ab 0 + 0x1600#64) 0x48 ∗
                                     ptsToUninit (ab 0 + 0x1648#64) 0x578 ∗
                                     (ptsToUninit (ab 0 + 0x1bc0#64) 0x20 ∗
                                      ptsToUninit (ab 0 + 0x1be0#64) 0x190 ∗
                                      ptsToUninit (ab 0 + 0x1d70#64) 0x190 ∗
                                      ptsToUninit (ab 0 + 0x1f00#64) 0x20)) ⊢
                                    |==> ptsToUninit (ab 0 + 0x1060#64) 0xec0 :=
                                  bupd_merge5 (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _)
                                    (bupd_merge4 (bupd_intro _) (bupd_intro _) (bupd_intro _) (bupd_intro _)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl)
                                      (by simp only [BitVec.add_assoc]; rfl) rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl)
                                    (by simp only [BitVec.add_assoc]; rfl) (by decide)
                                have h950_1f20 := bupd_merge2 h950_1060 h1060_1f20
                                  (by simp only [BitVec.add_assoc]; rfl) (by decide : 0x710 + 0xec0 = 0x1f20 - 0x950)
                                refine Entails.trans (bupd_mono ?_)
                                  (Entails.trans (Entails.of_eq (bupd_trans _))
                                    (hk pa' sa' esCap esPtr' hpa_tot hsa_tot))
                                exact Entails.trans (by dsimp only [R_outer]; sep_perm)
                                  (Entails.trans (sepConj_mono h950_1f20 Entails.rfl)
                                    (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmHR
