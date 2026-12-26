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
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc

/-!
# VDec Non-KEM `States::send` Arms (`B15..B22`, `B34..B37`, `B49..B50`) (`Cli.SpqrSendVDecArmsSimple`)

Proves all 9 non-KEM `States::send` arms in `GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp.cliSpqrSendCoins_l2`
parametrically over any CPS continuation at `B51` and any `useMlKem : Bool`, so each arm proof serves
both the normal (`spqr_send_coins_ok`) and panic (`spqr_send_coins_panic`) paths without duplication.
Also exports the shared join blocks `b34_ct1_sampled_join_ok` and `b49_keys_sampled_join_ok`
for `SpqrSendVDecArmKU` and `SpqrSendVDecArmHR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU16 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro bupd_mono bupd_trans bupd_sepConj bupd_frame_r bupd_frame_l
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Chunk PolyEncoder PolyDecoder Message States spqrPolyApi spqrAuthApi
)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (ChunkOwn PolyEncoderOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  PolyEncoderTag64Own UnchunkedHeaderSentOwn UnchunkedEkSentOwn
  UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedCt1SentOwn UnchunkedCt1SentEkReceivedOwn UnchunkedCt2SentOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn
  ChunkedEkSentCt1ReceivedOwn StatesOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (sendChunkSingleSpec sendChunkBraidSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (
  CliSpqrSendBudgets NextChunkExtraPre NextChunkExtraPost
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  MsgSlotAt0c00 OptEsSlotAt0c00 sendChunkBraidTag64Spec
)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (
  bokTight_encWF_keysSampled bokTight_encWF_headerSent bokTight_encWF_ct1Received
  bokTight_encWF_ct1Sampled bokTight_encWF_ekReceivedCt1Sampled bokTight_encWF_ct2Sampled
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (Relocatable relocatable_polyEncoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord StatesBodyOwn relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_unchunkedHeaderSentOwn relocatable_unchunkedEkSentOwn
  relocatable_unchunkedEkSentCt1ReceivedOwn relocatable_unchunkedCt1SentOwn
  relocatable_unchunkedCt1SentEkReceivedOwn relocatable_unchunkedCt2SentOwn
  relocatable_chunkedHeaderSentOwn relocatable_chunkedCt1ReceivedOwn
  relocatable_chunkedEkReceivedCt1SampledOwn relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  SpqrSendAbOk hab_off cliSpqrSendEnvCtx
  listAt regsOfGpr frame_pure_pre wp_reloc_open
  call_sret call_gpr1 v4_w128_rt
  ptsTo_split2 ptsTo_join2 ptsToUninit_split2
  ncExtraPre_intro optEs_none_intro ptsTo_full_to_uninit_len ptsToU64_to_uninit
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Shared Chunk, MsgSlot, Reclamation, & Join Helpers (`B34..B35`, `B49..B50`) -/

theorem chunkOwn_split16 (ptr : BitVec 64) (c : Chunk) :
    ChunkOwn ptr .full c ⊢ ∃ₛ (c0 c1 : List (BitVec 8)),
      ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
      ptsTo ptr .full c0 ∗ ptsTo (ptr + 16#64) .full c1 ∗ ptsToU16 (ptr + 32#64) .full c.index := by
  unfold ChunkOwn; apply pure_sepConj_elim_left; intro hbnd
  have h32 : c.data.toList.length = 32 := c.data.toList_length
  have hsp := ptsTo_split2 ptr c.data.toList 16 16 h32 (by omega)
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.take 16))
  refine Entails.trans ?_ (sepExists_intro _ (c.data.toList.drop 16))
  rw [hsp]; sep_cancel
  exact ⟨by simp [h32], by simp [h32], (List.take_append_drop 16 c.data.toList).symm⟩

theorem chunkOwn_split16_at (ptr a0 a1 a2 : BitVec 64) (c : Chunk)
    (h0 : ptr = a0) (h1 : ptr + 16#64 = a1) (h2 : ptr + 32#64 = a2) :
    ChunkOwn ptr .full c ⊢ ∃ₛ (c0 c1 : List (BitVec 8)),
      ⌜c0.length = 16 ∧ c1.length = 16 ∧ c.data.toList = c0 ++ c1⌝ ∗
      ptsTo a0 .full c0 ∗ ptsTo a1 .full c1 ∗ ptsToU16 a2 .full c.index := by
  subst h0; subst h1; subst h2; exact chunkOwn_split16 ptr c

theorem chunkOwn_pack16 (dst : BitVec 64) (c : Chunk) (c0 c1 : List (BitVec 8))
    (hdst : dst.toNat + 0x22 ≤ 2 ^ 64) (hc0 : c0.length = 16) (hc1 : c1.length = 16)
    (hcat : c.data.toList = c0 ++ c1) :
    (ptsTo dst .full c0 ∗ ptsTo (dst + 16#64) .full c1 ∗ ptsToU16 (dst + 32#64) .full c.index) ⊢
      ChunkOwn dst .full c := by
  unfold ChunkOwn
  have hj := ptsTo_join2 dst (dst + 16#64) c0 c1 16 16 rfl hc0 hc1 (by omega)
  rw [← hcat] at hj; sep_rw [hj]; exact pure_sepConj_intro_left hdst Entails.rfl

theorem v4_w16_rt (w : BitVec 16) :
    Val.encodeLE .w16 (Val.decodeLE .w16 (List.take 2 (List.drop 0 (leBytes16 w)))) = leBytes16 w := by
  have hlen : (leBytes16 w).length = 2 := by simp [leBytes16]
  simp only [List.drop_zero, List.take_of_length_le (by omega : (leBytes16 w).length ≤ 2)]
  exact ProofLib.V4.Val.encodeLE_decodeLE .w16 hlen

theorem ptsToU16_to_uninit (addr : BitVec 64) (w : BitVec 16) :
    ptsToU16 addr .full w ⊢ |==> ptsToUninit addr 2 := by
  unfold ptsToU16; exact ptsTo_full_to_uninit_len addr (leBytes16 w) 2 (by simp [leBytes16])

theorem bupd_merge2 {A B : SepProp} {a1 a2 : BitVec 64} {n1 n2 tot : Nat}
    (h1 : A ⊢ |==> ptsToUninit a1 n1) (h2 : B ⊢ |==> ptsToUninit a2 n2)
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = tot) :
    (A ∗ B) ⊢ |==> ptsToUninit a1 tot := by
  subst haddr; subst hsum
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  exact AtomSep.ptsToUninit_coalesce_entails rfl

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

private theorem ct1Sampled_cmn1_false {F : ShaCompress}
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)) :
    ((statesTagWord (.ct1Sampled s) + 1#64) == 0#64) = false := by
  rcases s with ⟨_, ⟨_, _ | _⟩, _⟩ <;> simp only [statesTagWord] <;> decide

private theorem ptsToUninit_550_split (p : BitVec 64) :
    ptsToUninit p 38 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 2 ∗ ptsToUninit (p + 34#64) 4) := by
  have h1 := ptsToUninit_split2 p 16 22 (by decide)
  have h2 := ptsToUninit_split2 (p + 16#64) 16 6 (by decide)
  have h3 := ptsToUninit_split2 (p + 32#64) 2 4 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3
  rw [h1, h2, h3]

private theorem pull_4th {A B C D E Q : SepProp} (h : (D ∗ A ∗ B ∗ C ∗ E) ⊢ Q) :
    (A ∗ B ∗ C ∗ D ∗ E) ⊢ Q := Entails.trans (by sep_perm) h

private theorem elim_memcpy_post {dst src r0 : BitVec 64} {bs : List (BitVec 8)} {Rest Q : SepProp}
    (h : (ptsTo dst .full bs ∗ ptsTo src .full bs ∗ Rest) ⊢ Q) :
    ((ptsTo dst .full bs ∗ ptsTo src .full bs ∗ ⌜r0 = dst⌝) ∗ Rest) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜r0 = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src .full bs ∗ Rest)
    (pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap1 {φ : Prop} {T A B C Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C) ⊢ Q) : ((T ∗ (⌜φ⌝ ∗ A) ∗ B) ∗ C) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ⌝ ∗ T ∗ A ∗ B ∗ C) (pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap1_mid {φ : Prop} {T A B C D Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C ∗ D) ⊢ Q) : ((T ∗ A ∗ (⌜φ⌝ ∗ B) ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ⌝ ∗ T ∗ A ∗ B ∗ C ∗ D) (pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap1_right {φ : Prop} {T A B C D Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C ∗ D) ⊢ Q) : ((T ∗ (⌜φ⌝ ∗ A) ∗ B ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ⌝ ∗ T ∗ A ∗ B ∗ C ∗ D) (pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap2_left {φ1 φ2 : Prop} {T A B C D Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C ∗ D) ⊢ Q) : ((T ∗ (⌜φ1⌝ ∗ (⌜φ2⌝ ∗ A) ∗ B) ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ T ∗ A ∗ B ∗ C ∗ D)
    (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap2_mid {φ1 φ2 : Prop} {T A B C D Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C ∗ D) ⊢ Q) : ((T ∗ (⌜φ1⌝ ∗ A ∗ ⌜φ2⌝ ∗ B) ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ T ∗ A ∗ B ∗ C ∗ D)
    (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap2_right {φ1 φ2 : Prop} {T A B C D E Q : SepProp}
    (h : (T ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ Q) : ((T ∗ (⌜φ1⌝ ∗ A ∗ (⌜φ2⌝ ∗ B) ∗ C) ∗ D) ∗ E) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ T ∗ A ∗ B ∗ C ∗ D ∗ E)
    (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => h)

private theorem elim_wrap_b19 {φ1 φ2 : Prop} {A B C D Q : SepProp}
    (h : (A ∗ B ∗ C ∗ D) ⊢ Q) : ((⌜φ1⌝ ∗ A ∗ (⌜φ2⌝ ∗ B) ∗ C) ∗ D) ⊢ Q :=
  Entails.trans (by sep_perm : _ ⊢ ⌜φ1⌝ ∗ ⌜φ2⌝ ∗ A ∗ B ∗ C ∗ D)
    (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => h)

private theorem elim_nextChunk_post4 {A B C D : SepProp} {P : Nat → SepProp} {F Q : SepProp}
    (h : ∀ x, (P x ∗ A ∗ B ∗ C ∗ D ∗ F) ⊢ Q) :
    ((A ∗ B ∗ C ∗ D ∗ ∃ₛ x, P x) ∗ F) ⊢ Q := by
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ x, P x) ∗ A ∗ B ∗ C ∗ D ∗ F) ?_
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem elim_nextChunk_post5 {A B C D E : SepProp} {P : Nat → SepProp} {F Q : SepProp}
    (h : ∀ x, (P x ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F) ⊢ Q) :
    ((A ∗ B ∗ C ∗ D ∗ E ∗ ∃ₛ x, P x) ∗ F) ⊢ Q := by
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ x, P x) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F) ?_
  rw [sepExists_sepConj_left]; exact sepExists_elim h

private theorem elim_uninit_pull {a : BitVec 64} {n : Nat} {P Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (h : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo a .full bs ∗ P) ⊢ Q) :
    (ptsToUninit a n ∗ P) ⊢ Q :=
  AtomSep.IPM.ElimUninit.elim_uninit a n P h

section ArmsSimple

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) (cfg : Arm64CallCfg)
  (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)

local macro "spqrWP" bid:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
      (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
      cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) $bid $args)

local macro "ArmSlotPre" r:term : term =>
  `(ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗
    ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ $r)

set_option hygiene false in
local macro "ArmB51Post" ep:term "," mTag:term "," payload:term "," st':term "," rest:term : term =>
  `(MsgSlotAt0c00 (ab 0) $ep $mTag { epoch := $ep, payload := $payload } ∗
    OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord x27 none ∗
    StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $st' ∗
    ptsToUninit (ab 0 + 0x950#64) 0x3a0 ∗ $rest)

/-- Shared `B50 -> B51` trampoline (`esCap = -1#64`). -/
theorem b50_to_b51_ok (sretPtr a4704 stTag msgTag a4192 a4096 epoch x27 : BitVec 64) (P : SepProp)
    (hk : P ⊢ spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 a4704,
      .int .w64 stTag, .int .w64 msgTag, .int .w64 a4192, .int .w64 a4096,
      .int .w64 epoch, .int .w64 x27]) :
    P ⊢ spqrWP 50, [.int .w64 sretPtr, .int .w64 a4704, .int .w64 stTag, .int .w64 msgTag,
      .int .w64 a4192, .int .w64 a4096, .int .w64 epoch, .int .w64 x27] := by
  prog_steps 3
  exact hk

/-- Shared `B49 -> B50 -> B51` join for `KeysSampled` (`msgTag = 1`, `stTag = 3`), used by both
`B20` (`KeysSampled`) and `B48` (`KeysUnsampled`). -/
theorem b49_keys_sampled_join_ok (sretPtr a4704 a4192 a4096 epoch x27 : BitVec 64) (P : SepProp)
    (hk : P ⊢ spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 a4704,
      .int .w64 3#64, .int .w64 1#64, .int .w64 a4192, .int .w64 a4096,
      .int .w64 epoch, .int .w64 x27]) :
    P ⊢ spqrWP 49, [.int .w64 sretPtr, .int .w64 a4704, .int .w64 a4192, .int .w64 a4096,
      .int .w64 epoch, .int .w64 x27] := by
  prog_steps 3
  exact b50_to_b51_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
    sretPtr a4704 3#64 1#64 a4192 a4096 epoch x27 P hk

/-- Shared `B34 -> B35 -> B51` join for `Ct1Sampled` (`msgTag = 5`, `stTag ≠ -1`), used by both
`B19` (`Ct1Sampled`) and `B33` (`HeaderReceived`). -/
theorem b34_ct1_sampled_join_ok
    (sretPtr esCap dropCap a4704 stTag a4192 a4096 epoch esPtr : BitVec 64)
    (htag : (stTag + 1#64 == 0#64) = false) (P : SepProp)
    (hk : P ⊢ spqrWP 51, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 a4704,
      .int .w64 stTag, .int .w64 5#64, .int .w64 a4192, .int .w64 a4096,
      .int .w64 epoch, .int .w64 esPtr]) :
    P ⊢ spqrWP 34, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 dropCap, .int .w64 a4704,
      .int .w64 stTag, .int .w64 a4192, .int .w64 a4096, .int .w64 epoch, .int .w64 esPtr] := by
  prog_steps 5
  split
  · rename_i hbr; exfalso; rw [htag] at hbr; cases hbr
  · prog_steps 3; exact hk

/-! ## 2. Pure-Copy Arms (`B15` `ekSentCt1Received`, `B16` `ct1Acknowledged`, `B21` `noHeaderReceived`) -/

/-- Shared `B22 -> B50 -> B51` copy for `ct1Acknowledged` and `noHeaderReceived` (`msgTag = 0`). -/
private theorem b22_copy_to_b50 (st : States spqrPolyApi (spqrAuthApi F))
    (sretPtr epoch : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      (|==> (StatesBodyOwn m.Block (ab 0 + 0x590#64) .full st ∗
             ptsToUninit (ab 0 + 0x958#64) 0x398 ∗ R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord st), .int .w64 0#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 epoch, .int .w64 x27]) :
    (StatesBodyOwn m.Block (ab 0 + 0x958#64) .full st ∗
     ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ R) ⊢
    spqrWP 22, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64), .int .w64 (statesTagWord st),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
      .int .w64 epoch] := by
  refine wp_reloc_open (relocatable_statesBodyOwn m.Block st) (hab_off hab 0x958 0x398 (by decide))
    fun bs H hbs_len hrec => ?_
  prog_steps 8
  rename_i x27v hx27v
  cases x27v with
  | int w x27 =>
    cases hx27v
    apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 0x958#64, 920#64])
      (abi := memcpyUninitSpec .full bs)
    · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨by rw [hbs_len]; rfl,
        hab_off hab 0x590 920 (by decide), hab_off hab 0x958 920 (by decide)⟩
      change _ ⊢ (ptsToUninit _ 920 ∗ ptsTo _ .full _) ∗ _
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, bs, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
    · intro r0
      dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      refine elim_memcpy_post ?_
      prog_steps 2
      refine b50_to_b51_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        sretPtr (ab 0 + 0x1260#64) (statesTagWord st) 0#64 (ab 0 + 0x1060#64)
        (ab 0 + 0x550#64) epoch x27 _ ?_
      refine Entails.trans ?_ (hk x27)
      have hrecl : ptsTo (ab 0 + 0x958#64) .full bs ⊢ |==> ptsToUninit (ab 0 + 0x958#64) 0x398 :=
        ptsTo_full_to_uninit_len _ _ 0x398 (by omega)
      have hclose := hrec (ab 0 + 0x590#64) (hab_off hab 0x590 0x398 (by decide))
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (ab 0 + 0x590#64) .full bs ∗ H) ∗
        ptsTo (ab 0 + 0x958#64) .full bs ∗ R) ?_
      refine Entails.trans (sepConj_mono hclose (sepConj_mono hrecl Entails.rfl)) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
      exact Entails.trans (bupd_frame_l _ _) (bupd_mono Entails.rfl)
  | _ => cases hx27v

/-- Arm 1 (`B15`): `States::EkSentCt1Received` (`msg = { epoch, payload := .ct1Ack ... }`, `msgTag = 4`). -/
theorem b15_arm_ekSentCt1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      (|==> (ArmB51Post s.uc.epoch, 4#64, .ct1Ack true, (.ekSentCt1Received s), R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord (.ekSentCt1Received s)), .int .w64 4#64,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ekSentCt1Received s) ∗ R)) ⊢
    spqrWP 15, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (statesTagWord (.ekSentCt1Received s)), .int .w64 (ab 0 + 0x950#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  have h590 := hab_off hab 0x590 0x398 (by decide)
  have h958 := hab_off hab 0x958 0x398 (by decide)
  have hbd_ch := hab_off hab 0x958 0x1f8 (by decide)
  have hbd_uc := hab_off hab 0x958 0x68 (by decide)
  refine pull_4th ?_
  dsimp only [StatesOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
  refine elim_wrap2_left ?_
  have ha0 : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
  have ha1 : ab 0 + 0x958#64 + 0x60#64 = ab 0 + 0x9b8#64 := by simp only [BitVec.add_assoc]; rfl
  have ha2 : ab 0 + 0x950#64 + 0x200#64 = ab 0 + 0x958#64 + 0x1f8#64 := by simp only [BitVec.add_assoc]; rfl
  rw [ha0]; rw [ha1, ha2]
  prog_steps 11
  rename_i x27v hx27v
  cases x27v with
  | int w x27 =>
    cases hx27v
    have hpackBody : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x30#64) .full s.uc.dk ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x48#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 0x9b8#64) .full s.uc.epoch ∗
        PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x68#64) .full s.receiving_ct2 ∗
        ptsTo (ab 0 + 0x958#64 + 0x1f8#64) .full tail) ⊢
        StatesBodyOwn m.Block (ab 0 + 0x958#64) .full (.ekSentCt1Received s) := by
      dsimp only [StatesBodyOwn, ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]; rw [ha1]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨h958, htail⟩ ?_
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hbd_ch
        (sepConj_mono_left _ (pure_sepConj_intro_left hbd_uc Entails.rfl))))
    sep_rw [hpackBody]
    refine Entails.trans (by sep_perm : _ ⊢ StatesBodyOwn m.Block (ab 0 + 0x958#64) .full (.ekSentCt1Received s) ∗
      ptsToU64 (ab 0 + 0x950#64) .full 6#64 ∗ ptsToUninit (ab 0 + 0x550#64) 38 ∗
      ptsToUninit (ab 0 + 0x580#64) 16 ∗ ptsToUninit (ab 0 + 0x590#64) 0x398 ∗ R) ?_
    refine wp_reloc_open (relocatable_statesBodyOwn m.Block (.ekSentCt1Received s)) h958
      fun bs H hbs_len hrec => ?_
    apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 0x958#64, 920#64])
      (abi := memcpyUninitSpec .full bs)
    · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨by rw [hbs_len]; rfl, h590, h958⟩
      change _ ⊢ (ptsToUninit _ 920 ∗ ptsTo _ .full _) ∗ _
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, bs, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
    · intro r0
      dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      refine elim_memcpy_post ?_
      prog_steps 2
      refine b50_to_b51_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        sretPtr (ab 0 + 0x1260#64) (statesTagWord (.ekSentCt1Received s)) 4#64
        (ab 0 + 0x1060#64) (ab 0 + 0x550#64) s.uc.epoch x27 _ ?_
      refine Entails.trans ?_ (hk x27)
      have hrecl : (ptsToU64 (ab 0 + 0x950#64) .full 6#64 ∗ ptsTo (ab 0 + 0x958#64) .full bs) ⊢
          |==> ptsToUninit (ab 0 + 0x950#64) 0x3a0 :=
        bupd_merge2 (ptsToU64_to_uninit _ _) (ptsTo_full_to_uninit_len _ _ 0x398 (by omega))
          (by simp only [BitVec.add_assoc]; rfl) (by decide)
      have hmsg : ptsToUninit (ab 0 + 0x550#64) 38 ⊢
          MsgSlotAt0c00 (ab 0) s.uc.epoch 4#64 { epoch := s.uc.epoch, payload := .ct1Ack true } := by
        dsimp only [MsgSlotAt0c00]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
      have hclose := hrec (ab 0 + 0x590#64) h590
      have hopt := optEs_none_intro m.Block (ab 0) x27
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 0x550#64) 38 ∗
        ptsToUninit (ab 0 + 0x580#64) 16 ∗ (ptsTo (ab 0 + 0x590#64) .full bs ∗ H) ∗
        (ptsToU64 (ab 0 + 0x950#64) .full 6#64 ∗ ptsTo (ab 0 + 0x958#64) .full bs) ∗ R) ?_
      refine Entails.trans (sepConj_mono hmsg (sepConj_mono hopt (sepConj_mono hclose (sepConj_mono hrecl Entails.rfl)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
      exact Entails.trans (bupd_frame_l _ _) (bupd_mono Entails.rfl)
  | _ => cases hx27v

-- Finish `B16`/`B21` after `StatesOwn` is unpacked at `ab 0 + 0x950#64`.
set_option hygiene false in
local macro "prove_b22_arm" ucOwn:ident "," epOff:term "," epAbs:term "," dOff0:term "," dOff1:term ","
    tOff0:term "," tOff1:term "," bodyPre:term "," stExpr:term "," epExpr:term : tactic =>
  `(tactic| (
    have h958 := hab_off hab 0x958 0x398 (by decide)
    refine pull_4th ?_
    dsimp only [StatesOwn, $ucOwn:ident]
    rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
    refine elim_wrap1_right ?_
    have ha0 : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
    have ha1 : ab 0 + 0x958#64 + $epOff = ab 0 + $epAbs := by simp only [BitVec.add_assoc]; rfl
    have ha2 : ab 0 + 0x950#64 + $dOff0 = ab 0 + 0x958#64 + $dOff1 := by simp only [BitVec.add_assoc]; rfl
    have ha3 : ab 0 + 0x950#64 + $tOff0 = ab 0 + 0x958#64 + $tOff1 := by simp only [BitVec.add_assoc]; rfl
    rw [ha0]; rw [ha1, ha2, ha3]
    prog_steps 5
    have hpackBody : ($bodyPre) ⊢ StatesBodyOwn m.Block (ab 0 + 0x958#64) .full $stExpr := by
      dsimp only [StatesBodyOwn, $ucOwn:ident]; rw [ha1]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨h958, htail⟩ ?_
      exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left (hab_off hab 0x958 _ (by decide)) Entails.rfl))
    sep_rw [hpackBody]
    refine Entails.trans (by sep_perm)
      (b22_copy_to_b50 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ $stExpr sretPtr $epExpr hab
        (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord $stExpr) ∗ ptsToUninit (ab 0 + 0x550#64) 38 ∗ ptsToUninit (ab 0 + 0x580#64) 16 ∗ R) ?_)
    intro x27
    refine Entails.trans (bupd_mono ?_) (Entails.trans (Entails.of_eq (bupd_trans _)) (hk x27))
    have hrecl : (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord $stExpr) ∗ ptsToUninit (ab 0 + 0x958#64) 0x398) ⊢
        |==> ptsToUninit (ab 0 + 0x950#64) 0x3a0 :=
      bupd_merge2 (ptsToU64_to_uninit _ _) (bupd_intro _) (by simp only [BitVec.add_assoc]; rfl) (by decide)
    have hmsg : ptsToUninit (ab 0 + 0x550#64) 38 ⊢
        MsgSlotAt0c00 (ab 0) $epExpr 0#64 { epoch := $epExpr, payload := .none } := by
      dsimp only [MsgSlotAt0c00]; exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
    have hopt := optEs_none_intro m.Block (ab 0) x27
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 0x550#64) 38 ∗
      ptsToUninit (ab 0 + 0x580#64) 16 ∗ StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $stExpr ∗
      (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord $stExpr) ∗ ptsToUninit (ab 0 + 0x958#64) 0x398) ∗ R) ?_
    refine Entails.trans (sepConj_mono hmsg (sepConj_mono hopt (sepConj_mono Entails.rfl (sepConj_mono hrecl Entails.rfl)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
    exact Entails.trans (bupd_frame_l _ _) (bupd_mono Entails.rfl)
  ))

/-- Arm 2 (`B16`): `States::Ct1Acknowledged` (`msg = { epoch, payload := .none }`, `msgTag = 0`). -/
theorem b16_arm_ct1Acknowledged_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      (|==> (ArmB51Post s.uc.epoch, 0#64, .none, (.ct1Acknowledged s), R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord (.ct1Acknowledged s)), .int .w64 0#64,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Acknowledged s) ∗ R)) ⊢
    spqrWP 16, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (statesTagWord (.ct1Acknowledged s)), .int .w64 (ab 0 + 0x950#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_b22_arm UnchunkedCt1SentOwn, 0x78#64, 0x9d0#64, 0x88#64, 0x80#64, 0x218#64, 0x210#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x30#64) .full s.uc.hdr ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x48#64) .full s.uc.es ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x60#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0x9d0#64) .full s.uc.epoch ∗
     PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x80#64) .full s.receiving_ek ∗
     ptsTo (ab 0 + 0x958#64 + 0x210#64) .full tail), (.ct1Acknowledged s), s.uc.epoch

/-- Arm 3 (`B21`): `States::NoHeaderReceived` (`msg = { epoch, payload := .none }`, `msgTag = 0`). -/
theorem b21_arm_noHeaderReceived_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F))
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ x27 : BitVec 64,
      (|==> (ArmB51Post s.uc.epoch, 0#64, .none, (.noHeaderReceived s), R)) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord (.noHeaderReceived s)), .int .w64 0#64,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.noHeaderReceived s) ∗ R)) ⊢
    spqrWP 21, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (statesTagWord (.noHeaderReceived s)), .int .w64 (ab 0 + 0x950#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_b22_arm UnchunkedNoHeaderReceivedOwn, 0x30#64, 0x988#64, 0x40#64, 0x38#64, 0x1d0#64, 0x1c8#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64) .full s.uc.auth ∗
     ptsToU64 (ab 0 + 0x988#64) .full s.uc.epoch ∗
     PolyDecoderOwn m.Block (ab 0 + 0x958#64 + 0x38#64) .full s.receiving_hdr ∗
     ptsTo (ab 0 + 0x958#64 + 0x1c8#64) .full tail), (.noHeaderReceived s), s.uc.epoch

/-! ## 3. Encoder-Chunk Arms (`B20`, `B17`, `B18`, `B19`, `B37`, `B36`) -/

set_option hygiene false in
local macro "ArmEncTail" sz:term "," paV:ident "," saV:ident "," r:term : term =>
  `(ptsToUninit (ab 0 + 0x1260#64) ($sz + 0x22) ∗ SpqrOnceStorageInv pl ∗ m.Heap $paV $saV ∗ $r)

-- Shared post-`sendChunk*` memcpy, chunk transfer, padding materialization, and alloca reclamation
-- for non-tag64 encoder arms (`B20`, `B17`, `B18`, `B37`, `B36`).
set_option hygiene false in
local macro "step_enc_arm_tail" chunk:ident x27:ident ","
    sz:term "," pad:term "," cOff:term "," cIdx:term "," nTail:num ","
    ep:term "," msgTag:term "," payload:term ","
    bodyOwn:term "," stExpr:term "," useB49:ident : tactic => do
  let finishTerm ← if useB49.getId == `true then
      `(term|
        b49_keys_sampled_join_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          sretPtr (ab 0 + 0x1260#64) (ab 0 + 0x1060#64) (ab 0 + 0x550#64) $ep $x27 _ hfin)
    else
      `(term| hfin)
  `(tactic| (
    have h590 := hab_off hab 0x590 0x398 (by decide)
    have h550 := hab_off hab 0x550 38 (by decide)
    have hsp590 : ptsToUninit (ab 0 + 0x590#64) 0x398 =
        (ptsToUninit (ab 0 + 0x590#64) $sz ∗ ptsToUninit (ab 0 + 0x590#64 + BitVec.ofNat 64 $sz) $pad) :=
      ptsToUninit_split2 (ab 0 + 0x590#64) $sz $pad (by decide)
    sep_rw [hsp590]
    prog_steps 15
    apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 0x1260#64, BitVec.ofNat 64 $sz])
      (abi := memcpyUninitSpec .full bs)
    · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨by rw [hbs_len]; rfl,
        hab_off hab 0x590 $sz (by decide), hab_off hab 0x1260 $sz (by decide)⟩
      change _ ⊢ (ptsToUninit _ $sz ∗ ptsTo _ .full _) ∗ _
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, bs, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
    · intro r0
      dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
      refine elim_memcpy_post ?_
      prog_steps 10
      sep_rw [Entails.rfl (P := ptsToUninit (ab 0 + 0x590#64 + BitVec.ofNat 64 $sz) $pad)]
      refine elim_uninit_pull fun padB hpadB => ?_
      sep_rw [chunkOwn_split16_at (ab 0 + 0x1260#64 + BitVec.ofNat 64 $sz)
        (ab 0 + $cOff) (ab 0 + $cOff + 16#64) (ab 0 + $cIdx) $chunk
        (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
        (by simp only [BitVec.add_assoc]; rfl)]
      rw [sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun c1 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc0, hc1, hcat⟩ => ?_
      sep_rw [ptsToUninit_550_split (ab 0 + 0x550#64)]
      prog_steps $nTail
      try rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 hc0]
      try rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 hc1]
      try rw [ProofLib.V4.Val.encodeLE_decodeLE .w16 (by simp [leBytes16])]
      try rw [v4_w128_rt hc0]
      try rw [v4_w128_rt hc1]
      try rw [v4_w16_rt ($chunk).index]
      sep_rw [show ptsTo (ab 0 + 0x550#64 + 32#64) .full (leBytes16 ($chunk).index) =
          ptsToU16 (ab 0 + 0x550#64 + 32#64) .full ($chunk).index from rfl]
      sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) $chunk c0 c1 (by omega) hc0 hc1 hcat]
      have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full $chunk ∗ ptsToUninit (ab 0 + 0x550#64 + 34#64) 4) ⊢
          MsgSlotAt0c00 (ab 0) $ep $msgTag { epoch := $ep, payload := $payload } := by
        rw [show ab 0 + 0x550#64 + 34#64 = ab 0 + 0x572#64 by simp only [BitVec.add_assoc]; rfl]
        dsimp only [MsgSlotAt0c00]
        exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
      sep_rw [hmsg]
      sep_rw [hrec (ab 0 + 0x590#64) (hab_off hab 0x590 $sz (by decide))]
      have hbody : ($bodyOwn ∗ ptsTo (ab 0 + 0x590#64 + BitVec.ofNat 64 $sz) .full padB) ⊢
          StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $stExpr := by
        dsimp only [StatesBodyOwn]
        refine Entails.trans ?_ (sepExists_intro _ padB)
        exact pure_sepConj_intro_left ⟨h590, hpadB⟩ (by sep_perm)
      sep_rw [hbody]
      sep_rw [optEs_none_intro m.Block (ab 0) $x27]
      have hrecl950 : (ptsToU64 (ab 0 + 0x950#64) .full (statesTagWord $stExpr) ∗
          ptsToUninit (ab 0 + 0x958#64) $sz ∗
          ptsTo (ab 0 + 0x950#64 + BitVec.ofNat 64 (8 + $sz)) .full tail) ⊢
          |==> ptsToUninit (ab 0 + 0x950#64) 0x3a0 :=
        bupd_merge3 (ptsToU64_to_uninit _ _) (bupd_intro _) (ptsTo_full_to_uninit_len _ _ $pad htail)
          (by simp only [BitVec.add_assoc]; try rfl) (by simp only [BitVec.add_assoc]; try rfl) (by decide)
      have hrecl1260 : (ptsTo (ab 0 + 0x1260#64) .full bs ∗
          ptsTo (ab 0 + $cOff) .full c0 ∗
          ptsTo (ab 0 + $cOff + 16#64) .full c1 ∗
          ptsToU16 (ab 0 + $cIdx) .full ($chunk).index) ⊢
          |==> ptsToUninit (ab 0 + 0x1260#64) ($sz + 0x22) :=
        bupd_merge4 (ptsTo_full_to_uninit_len _ _ $sz hbs_len)
          (ptsTo_full_to_uninit_len _ _ 16 hc0) (ptsTo_full_to_uninit_len _ _ 16 hc1)
          (ptsToU16_to_uninit _ _)
          (by simp only [BitVec.add_assoc]; try rfl) (by simp only [BitVec.add_assoc]; try rfl)
          (by simp only [BitVec.add_assoc]; try rfl) (by decide)
      have hfin := finish_enc_bupd
        (A := MsgSlotAt0c00 (ab 0) $ep $msgTag { epoch := $ep, payload := $payload } ∗
          OptEsSlotAt0c00 m.Block (ab 0) vecNoneNicheWord $x27 none ∗
          StatesBodyOwn m.Block (ab 0 + 0x590#64) .full $stExpr)
        (B := SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ R)
        hrecl950 hrecl1260
        (Entails.trans (bupd_mono (by sep_perm)) (hk pa' sa' $x27 hpa' hsa'))
      exact Entails.trans (by sep_perm) $finishTerm
  ))

set_option hygiene false in
local macro "prove_enc_single_arm" hasWrap:ident "," chOwn:ident "," ucOwn:ident ","
    epOff:term "," epAbs:term "," ucPre:term "," ucSz:term "," encFld:term ","
    s'Expr:term "," relCh:ident "," relUc:ident "," wfLem:ident ","
    sz:term "," pad:term "," cOff:term "," cIdx:term "," nTail:num ","
    mTag:term "," payload:term "," stExpr:term "," useB49:ident : tactic => do
  let unpackT ← if hasWrap.getId == `true then
      `(tactic| (
        refine pull_4th ?_
        dsimp only [StatesOwn, $chOwn:ident, $ucOwn:ident]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
        refine elim_wrap2_mid ?_
        have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
        have ha_ep : ab 0 + 0x958#64 + 0x190#64 + $epOff = ab 0 + $epAbs := by simp only [BitVec.add_assoc]; rfl
        rw [hpe_addr, ha_ep]))
    else
      `(tactic| (
        refine pull_4th ?_
        dsimp only [StatesOwn, $ucOwn:ident]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
        refine elim_wrap1_mid ?_
        have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
        have huc_addr : ab 0 + 0x950#64 + 0x198#64 = ab 0 + 0x958#64 + 0x190#64 := by simp only [BitVec.add_assoc]; rfl
        have ha_ep : ab 0 + 0x958#64 + 0x190#64 + $epOff = ab 0 + $epAbs := by simp only [BitVec.add_assoc]; rfl
        rw [huc_addr, hpe_addr, ha_ep]))
  let relocT ← if hasWrap.getId == `true then
      `(tactic| (
        have hch_pack : (PolyEncoderOwn m.Block (ab 0 + 0x1260#64) .full enc' ∗
            $ucOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc) ⊢
            $chOwn m.Block (ab 0 + 0x1260#64) .full s' :=
          pure_sepConj_intro_left (hab_off hab 0x1260 $sz (by decide)) Entails.rfl
        sep_rw [hch_pack]
        refine wp_reloc_open ($relCh m.Block s') (hab_off hab 0x1260 $sz (by decide))
          fun bs H hbs_len hrec => ?_))
    else
      `(tactic| (
        have hrel := Relocatable.seq (relocatable_polyEncoderOwn m.Block enc') ($relUc m.Block s.uc)
        sep_rw [Entails.rfl (P := PolyEncoderOwn m.Block (ab 0 + 0x1260#64) .full enc' ∗
          $ucOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc)]
        rw [← sepConj_assoc]
        refine wp_reloc_open hrel (hab_off hab 0x1260 $sz (by decide))
          fun bs H hbs_len hrec => ?_))
  let bodyT ← if hasWrap.getId == `true then
      `(term| $chOwn m.Block (ab 0 + 0x590#64) .full s')
    else
      `(term| PolyEncoderOwn m.Block (ab 0 + 0x590#64) .full enc' ∗
        $ucOwn m.Block (ab 0 + 0x590#64 + 0x190#64) .full s.uc)
  `(tactic| (
    $unpackT
    prog_steps 15
    rename_i x27v hx27v
    cases x27v with
    | int w x27 =>
      cases hx27v
      have huc : ($ucPre) ⊢ $ucOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc := by
        unfold $ucOwn; rw [ha_ep]
        have hbd : (ab 0 + 0x958#64 + 0x190#64).toNat + $ucSz ≤ 2 ^ 64 := by
          rw [show ab 0 + 0x958#64 + 0x190#64 = ab 0 + BitVec.ofNat 64 (0x958 + 0x190) by
            simp only [BitVec.add_assoc]; rfl]
          exact hab_off hab (0x958 + 0x190) $ucSz (by decide)
        exact pure_sepConj_intro_left hbd Entails.rfl
      sep_rw [huc]; sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
      apply call_sret (xs := [ab 0 + 0x958#64]) (x8 := ab 0 + 0x1260#64)
        (abi := sendChunkSingleSpec m.Block $ucSz 64
          (fun p => $ucOwn m.Block p .full s.uc)
          (ab 0 + 0x958#64) (ab 0 + 0x1260#64) $encFld enc' chunk
          (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
      · dsimp only [sendChunkSingleSpec, regsOfGpr, listAt]
        apply frame_pure_pre ⟨rfl, rfl,
          by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
          by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
          by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega⟩
        sep_frame; exact Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨fun p => $ucOwn m.Block p .full s.uc, ab 0 + 0x958#64, ab 0 + 0x1260#64,
          $encFld, enc', chunk, pa, sa, $relUc m.Block s.uc, $wfLem hbok, hnc, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.cons_append,
          List.nil_append]; rfl
      · dsimp only [sendChunkSingleSpec, NextChunkExtraPost, regsOfGpr, listAt]
        refine elim_nextChunk_post4 fun pa' => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
        let s' := $s'Expr
        $relocT
        step_enc_arm_tail chunk x27, $sz, $pad, $cOff, $cIdx, $nTail,
          s.uc.epoch, $mTag, $payload, ($bodyT), $stExpr, $useB49
    | _ => cases hx27v
  ))

/-- Finish a non-B49/B34 encoder arm directly at `B51` after reclaiming `0x950` and `0x1260`. -/
private theorem finish_enc_bupd {A B C D E F : SepProp} {Q : SepProp}
    (h1 : C ⊢ |==> D) (h2 : E ⊢ |==> F)
    (hk : (|==> (A ∗ D ∗ F ∗ B)) ⊢ Q) :
    (A ∗ C ∗ E ∗ B) ⊢ Q := by
  refine Entails.trans ?_ hk
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 Entails.rfl))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact Entails.trans (bupd_frame_l _ _) (bupd_mono Entails.rfl)

/-- Arm 4 (`B20`): `States::KeysSampled` (`sym 18` `send_hdr_chunk`, `msgTag = 1`, `stTag = 3`). -/
theorem b20_arm_keysSampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.keysSampled s))
    (hnc : PolyEncoder.nextChunk s.sending_hdr = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_hdr := enc' }
      (|==> (ArmB51Post s.uc.epoch, 1#64, .hdr chunk, (.keysSampled s'), (ArmEncTail 0x1f8, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 3#64, .int .w64 1#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.keysSampled s) ∗ ArmEncTail 0x1f8, pa, sa, R)) ⊢
    spqrWP 20, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_enc_single_arm false, UnchunkedHeaderSentOwn, UnchunkedHeaderSentOwn, 0x60#64, 0xb48#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.ek ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.dk ∗
     ptsToU64 (ab 0 + 0xb48#64) .full s.uc.epoch), 0x68, s.sending_hdr,
    ({ uc := s.uc, sending_hdr := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)),
    relocatable_unchunkedHeaderSentOwn, relocatable_unchunkedHeaderSentOwn,
    bokTight_encWF_keysSampled, 0x1f8, 0x1a0, 5208#64, 0x1478#64, 13, 1#64, .hdr chunk, (.keysSampled s'), true

/-- Arm 5 (`B17`): `States::HeaderSent` (`sym 15` `send_ek_chunk`, `msgTag = 2`, `stTag = 4`). -/
theorem b17_arm_headerSent_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.headerSent s))
    (hnc : PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
      (|==> (ArmB51Post s.uc.epoch, 2#64, .ek chunk, (.headerSent s'), (ArmEncTail 0x370, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 4#64, .int .w64 2#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.headerSent s) ∗ ArmEncTail 0x370, pa, sa, R)) ⊢
    spqrWP 17, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  refine pull_4th ?_
  dsimp only [StatesOwn, ChunkedHeaderSentOwn, UnchunkedEkSentOwn]
  rw [sepExists_sepConj_left]; refine sepExists_elim fun tail => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail⟩ => ?_
  refine elim_wrap2_right ?_
  have hpe_addr : ab 0 + 0x950#64 + 8#64 = ab 0 + 0x958#64 := by simp only [BitVec.add_assoc]; rfl
  have ha_ep : ab 0 + 0x958#64 + 0x190#64 + 0x48#64 = ab 0 + 0xb30#64 := by simp only [BitVec.add_assoc]; rfl
  have hdec_addr : ab 0 + 0x958#64 + 0x1e0#64 = ab 0 + 0x958#64 + BitVec.ofNat 64 (0x190 + 0x50) := rfl
  rw [hpe_addr, ha_ep, hdec_addr]
  prog_steps 15
  rename_i x27v hx27v
  cases x27v with
  | int w x27 =>
    cases hx27v
    have huc : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.dk ∗
        ptsToU64 (ab 0 + 0xb30#64) .full s.uc.epoch) ⊢
        UnchunkedEkSentOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc := by
      unfold UnchunkedEkSentOwn; rw [ha_ep]
      have hbd : (ab 0 + 0x958#64 + 0x190#64).toNat + 0x50 ≤ 2 ^ 64 := by
        rw [show ab 0 + 0x958#64 + 0x190#64 = ab 0 + BitVec.ofNat 64 (0x958 + 0x190) by
          simp only [BitVec.add_assoc]; rfl]
        exact hab_off hab (0x958 + 0x190) 0x50 (by decide)
      exact pure_sepConj_intro_left hbd Entails.rfl
    sep_rw [huc]; sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
    apply call_sret (xs := [ab 0 + 0x958#64]) (x8 := ab 0 + 0x1260#64)
      (abi := sendChunkBraidSpec m.Block 0x50 64
        (fun p => UnchunkedEkSentOwn m.Block p .full s.uc)
        (ab 0 + 0x958#64) (ab 0 + 0x1260#64) s.sending_ek enc' s.receiving_ct1 chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
    · dsimp only [sendChunkBraidSpec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨rfl, rfl,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega⟩
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]
      exact ⟨fun p => UnchunkedEkSentOwn m.Block p .full s.uc, ab 0 + 0x958#64, ab 0 + 0x1260#64,
        s.sending_ek, enc', s.receiving_ct1, chunk, pa, sa, relocatable_unchunkedEkSentOwn m.Block s.uc,
        bokTight_encWF_headerSent hbok, hnc, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.cons_append,
        List.nil_append]; rfl
    · dsimp only [sendChunkBraidSpec, NextChunkExtraPost, regsOfGpr, listAt]
      refine elim_nextChunk_post5 fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ek := enc', receiving_ct1 := s.receiving_ct1 }
      have hch_pack : (PolyEncoderOwn m.Block (ab 0 + 0x1260#64) .full enc' ∗
          UnchunkedEkSentOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc ∗
          PolyDecoderOwn m.Block (ab 0 + 0x1260#64 + 0x1e0#64) .full s.receiving_ct1) ⊢
          ChunkedHeaderSentOwn m.Block (ab 0 + 0x1260#64) .full s' :=
        pure_sepConj_intro_left (hab_off hab 0x1260 0x370 (by decide)) Entails.rfl
      sep_rw [hch_pack]
      refine wp_reloc_open (relocatable_chunkedHeaderSentOwn m.Block s') (hab_off hab 0x1260 0x370 (by decide))
        fun bs H hbs_len hrec => ?_
      step_enc_arm_tail chunk x27, 0x370, 0x28, 0x15d0#64, 0x15f0#64, 13,
        s.uc.epoch, 2#64, .ek chunk, (ChunkedHeaderSentOwn m.Block (ab 0 + 0x590#64) .full s'),
        (.headerSent s'), false
  | _ => cases hx27v

/-- Arm 6 (`B18`): `States::Ct1Received` (`sym 16` `send_ek_chunk`, `msgTag = 3`, `stTag = 5`). -/
theorem b18_arm_ct1Received_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct1Received s))
    (hnc : PolyEncoder.nextChunk s.sending_ek = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ek := enc' }
      (|==> (ArmB51Post s.uc.epoch, 3#64, .ekCt1Ack chunk, (.ct1Received s'), (ArmEncTail 0x1f8, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 5#64, .int .w64 3#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Received s) ∗ ArmEncTail 0x1f8, pa, sa, R)) ⊢
    spqrWP 18, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_enc_single_arm true, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, 0x60#64, 0xb48#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.dk ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0xb48#64) .full s.uc.epoch), 0x68, s.sending_ek,
    ({ uc := s.uc, sending_ek := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedCt1ReceivedOwn, relocatable_unchunkedEkSentCt1ReceivedOwn,
    bokTight_encWF_ct1Received, 0x1f8, 0x1a0, 5208#64, 0x1478#64, 13, 3#64, .ekCt1Ack chunk, (.ct1Received s'), false

/-- Arm 7 (`B19`): `States::Ct1Sampled` (`sym 17` `send_ct1_chunk`, `msgTag = 5`, `stTag = 0/1`). -/
theorem b19_arm_ct1Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct1Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr dropCap : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
      (|==> (ArmB51Post s.uc.epoch, 5#64, .ct1 chunk, (.ct1Sampled s'), (ArmEncTail 0x3a0, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 (statesTagWord (.ct1Sampled s')), .int .w64 5#64,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64),
        .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct1Sampled s) ∗ ArmEncTail 0x3a0, pa, sa, R)) ⊢
    spqrWP 19, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  have h590 := hab_off hab 0x590 0x398 (by decide)
  have h550 := hab_off hab 0x550 38 (by decide)
  refine pull_4th ?_
  dsimp only [StatesOwn, UnchunkedCt1SentOwn]
  refine elim_wrap_b19 ?_
  have ha_ep : ab 0 + 0x950#64 + 0x190#64 + 0x78#64 = ab 0 + 0xb58#64 := by simp only [BitVec.add_assoc]; rfl
  have hdec_addr : ab 0 + 0x950#64 + 0x210#64 = ab 0 + 0x950#64 + BitVec.ofNat 64 (0x190 + 0x80) := rfl
  rw [ha_ep, hdec_addr]
  prog_steps 15
  rename_i x27v hx27v
  cases x27v with
  | int w x27 =>
    cases hx27v
    have huc : (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x950#64 + 0x190#64) .full s.uc.auth ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x30#64) .full s.uc.hdr ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x48#64) .full s.uc.es ∗
        SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x950#64 + 0x190#64 + 0x60#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 0xb58#64) .full s.uc.epoch) ⊢
        UnchunkedCt1SentOwn m.Block (ab 0 + 0x950#64 + 0x190#64) .full s.uc := by
      unfold UnchunkedCt1SentOwn; rw [ha_ep]
      have hbd : (ab 0 + 0x950#64 + 0x190#64).toNat + 0x80 ≤ 2 ^ 64 := by
        rw [show ab 0 + 0x950#64 + 0x190#64 = ab 0 + BitVec.ofNat 64 (0x950 + 0x190) by
          simp only [BitVec.add_assoc]; rfl]
        exact hab_off hab (0x950 + 0x190) 0x80 (by decide)
      exact pure_sepConj_intro_left hbd Entails.rfl
    sep_rw [huc]; sep_rw [ncExtraPre_intro pl m.Heap B hpa hsa]
    apply call_sret (xs := [ab 0 + 0x950#64]) (x8 := ab 0 + 0x1260#64)
      (abi := sendChunkBraidTag64Spec m.Block 0x80 64
        (fun p => UnchunkedCt1SentOwn m.Block p .full s.uc)
        (ab 0 + 0x950#64) (ab 0 + 0x1260#64) s.sending_ct1 enc' s.receiving_ek chunk
        (NextChunkExtraPre pl m.Heap B pa sa) (NextChunkExtraPost pl m.Heap B pa sa) B.nextChunkStack)
    · dsimp only [sendChunkBraidTag64Spec, regsOfGpr, listAt]
      apply frame_pure_pre ⟨rfl, rfl,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega,
        by have := hab.1; have := hab.2; bv_omega, by have := hab.1; have := hab.2; bv_omega⟩
      sep_frame; exact Entails.rfl
    · dsimp only [cliSpqrSendEnvCtx]
      exact ⟨fun p => UnchunkedCt1SentOwn m.Block p .full s.uc, ab 0 + 0x950#64, ab 0 + 0x1260#64,
        s.sending_ct1, enc', s.receiving_ek, chunk, pa, sa, relocatable_unchunkedCt1SentOwn m.Block s.uc,
        bokTight_encWF_ct1Sampled hbok, hnc, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.cons_append,
        List.nil_append]; rfl
    · dsimp only [sendChunkBraidTag64Spec, NextChunkExtraPost, regsOfGpr, listAt]
      refine elim_nextChunk_post5 fun pa' => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun sa' => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa', hsa'⟩ => ?_
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct1 := enc', receiving_ek := s.receiving_ek }
      have hst_pack : (PolyEncoderTag64Own m.Block (ab 0 + 0x1260#64) .full enc' ∗
          UnchunkedCt1SentOwn m.Block (ab 0 + 0x1260#64 + 0x190#64) .full s.uc ∗
          PolyDecoderOwn m.Block (ab 0 + 0x1260#64 + 0x210#64) .full s.receiving_ek) ⊢
          StatesOwn m.Block (ab 0 + 0x1260#64) .full (.ct1Sampled s') := by
        dsimp only [StatesOwn]; exact pure_sepConj_intro_left (hab_off hab 0x1260 0x3a0 (by decide)) Entails.rfl
      sep_rw [hst_pack, (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full (.ct1Sampled s')
        (hab_off hab 0x1260 0x3a0 (by decide))).1,
        show StatesBodyOwn m.Block (ab 0 + 0x1260#64 + 8#64) .full (.ct1Sampled s') ⊢
          StatesBodyOwn m.Block (ab 0 + 4712#64) .full (.ct1Sampled s') from by
          rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 4712#64 by simp only [BitVec.add_assoc]; rfl]
          exact Entails.rfl]
      prog_steps 15
      sep_rw [Entails.rfl (P := StatesBodyOwn m.Block (ab 0 + 4712#64) .full (.ct1Sampled s'))]
      refine wp_reloc_open (relocatable_statesBodyOwn m.Block (.ct1Sampled s')) (hab_off hab 4712 920 (by decide))
        fun bs H hbs_len hrec => ?_
      apply call_gpr1 (xs := [ab 0 + 0x590#64, ab 0 + 4712#64, 920#64])
        (abi := memcpyUninitSpec .full bs)
      · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        apply frame_pure_pre ⟨by rw [hbs_len]; rfl, h590, hab_off hab 4712 920 (by decide)⟩
        change _ ⊢ (ptsToUninit _ 920 ∗ ptsTo _ .full _) ∗ _
        sep_frame; exact Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, bs, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
      · intro r0
        dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
        refine elim_memcpy_post ?_
        sep_rw [chunkOwn_split16_at (ab 0 + 0x1260#64 + BitVec.ofNat 64 0x3a0)
          (ab 0 + 0x1600#64) (ab 0 + 0x1600#64 + 16#64) (ab 0 + 0x1620#64) chunk
          (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
          (by simp only [BitVec.add_assoc]; rfl)]
        rw [sepExists_sepConj_left]; refine sepExists_elim fun c0 => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun c1 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc0, hc1, hcat⟩ => ?_
        sep_rw [ptsToUninit_550_split (ab 0 + 0x550#64)]
        prog_steps 14
        rw [v4_w128_rt hc0, ProofLib.V4.Val.encodeLE_decodeLE .w128 hc1]
        sep_rw [show ptsTo (ab 0 + 0x550#64 + 32#64) .full (leBytes16 chunk.index) =
            ptsToU16 (ab 0 + 0x550#64 + 32#64) .full chunk.index from rfl]
        sep_rw [chunkOwn_pack16 (ab 0 + 0x550#64) chunk c0 c1 (by omega) hc0 hc1 hcat]
        have hmsg : (ChunkOwn (ab 0 + 0x550#64) .full chunk ∗ ptsToUninit (ab 0 + 0x550#64 + 34#64) 4) ⊢
            MsgSlotAt0c00 (ab 0) s.uc.epoch 5#64 { epoch := s.uc.epoch, payload := .ct1 chunk } := by
          rw [show ab 0 + 0x550#64 + 34#64 = ab 0 + 0x572#64 by simp only [BitVec.add_assoc]; rfl]
          dsimp only [MsgSlotAt0c00]
          exact pure_sepConj_intro_left rfl (pure_sepConj_intro_left rfl Entails.rfl)
        sep_rw [hmsg]
        sep_rw [hrec (ab 0 + 0x590#64) h590]
        sep_rw [optEs_none_intro m.Block (ab 0) x27]
        have hrecl1260 : (ptsToU64 (ab 0 + 0x1260#64) .full (statesTagWord (.ct1Sampled s')) ∗
            ptsTo (ab 0 + 4712#64) .full bs ∗
            ptsTo (ab 0 + 0x1600#64) .full c0 ∗
            ptsTo (ab 0 + 0x1600#64 + 16#64) .full c1 ∗
            ptsToU16 (ab 0 + 0x1620#64) .full chunk.index) ⊢
            |==> ptsToUninit (ab 0 + 0x1260#64) (0x3a0 + 0x22) :=
          bupd_merge5 (ptsToU64_to_uninit _ _) (ptsTo_full_to_uninit_len _ _ 0x398 hbs_len)
            (ptsTo_full_to_uninit_len _ _ 16 hc0) (ptsTo_full_to_uninit_len _ _ 16 hc1)
            (ptsToU16_to_uninit _ _)
            (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl)
            (by simp only [BitVec.add_assoc]; rfl) (by simp only [BitVec.add_assoc]; rfl) (by decide)
        refine b34_ct1_sampled_join_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          sretPtr vecNoneNicheWord dropCap (ab 0 + 0x1260#64) (statesTagWord (.ct1Sampled s'))
          (ab 0 + 0x1060#64) (ab 0 + 0x550#64) s.uc.epoch x27 (ct1Sampled_cmn1_false s') _ ?_
        refine Entails.trans (by sep_perm)
          (Entails.trans (sepConj_mono hrecl1260 Entails.rfl)
            (Entails.trans (bupd_frame_r _ _)
              (Entails.trans (bupd_mono (by sep_perm)) (hk pa' sa' x27 hpa' hsa'))))
  | _ => cases hx27v

/-- Arm 8 (`B37`): `States::EkReceivedCt1Sampled` (`sym 37` `send_ct1_chunk`, `msgTag = 5`, `stTag = 0xa`). -/
theorem b37_arm_ekReceivedCt1Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ekReceivedCt1Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct1 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct1 := enc' }
      (|==> (ArmB51Post s.uc.epoch, 5#64, .ct1 chunk, (.ekReceivedCt1Sampled s'), (ArmEncTail 0x210, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 0xa#64, .int .w64 5#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ekReceivedCt1Sampled s) ∗ ArmEncTail 0x210, pa, sa, R)) ⊢
    spqrWP 37, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_enc_single_arm true, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn, 0x78#64, 0xb60#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x30#64) .full s.uc.es ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x48#64) .full s.uc.ek ∗
     SpqrSendDefs.SpqrByteVecOwn m.Block (ab 0 + 0x958#64 + 0x190#64 + 0x60#64) .full s.uc.ct1 ∗
     ptsToU64 (ab 0 + 0xb60#64) .full s.uc.epoch), 0x80, s.sending_ct1,
    ({ uc := s.uc, sending_ct1 := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedEkReceivedCt1SampledOwn, relocatable_unchunkedCt1SentEkReceivedOwn,
    bokTight_encWF_ekReceivedCt1Sampled, 0x210, 0x188, 0x1470#64, 0x1490#64, 13, 5#64, .ct1 chunk, (.ekReceivedCt1Sampled s'), false

/-- Arm 9 (`B36`): `States::Ct2Sampled` (`sym 36` `send_ct2_chunk`, `msgTag = 6`, `stTag = 0xc`). -/
theorem b36_arm_ct2Sampled_ok
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (enc' : PolyEncoder) (chunk : Chunk)
    (hbok : BOkTight (.ct2Sampled s))
    (hnc : PolyEncoder.nextChunk s.sending_ct2 = .ok (enc', chunk))
    (pa sa : Nat) (hpa : B.nextChunkPhys ≤ pa) (hsa : B.nextChunkSlots ≤ sa)
    (sretPtr : BitVec 64) (hab : SpqrSendAbOk ab) (R : SepProp)
    (hk : ∀ (pa' sa' : Nat) (x27 : BitVec 64),
      pa - B.nextChunkPhys ≤ pa' → sa - B.nextChunkSlots ≤ sa' →
      let s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F) :=
        { uc := s.uc, sending_ct2 := enc' }
      (|==> (ArmB51Post s.uc.epoch, 6#64, .ct2 chunk, (.ct2Sampled s'), (ArmEncTail 0x1c8, pa', sa', R))) ⊢
      spqrWP 51, [.int .w64 sretPtr, .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 0xc#64, .int .w64 6#64, .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (ab 0 + 0x550#64), .int .w64 s.uc.epoch, .int .w64 x27]) :
    (ArmSlotPre (StatesOwn m.Block (ab 0 + 0x950#64) .full (.ct2Sampled s) ∗ ArmEncTail 0x1c8, pa, sa, R)) ⊢
    spqrWP 36, [.int .w64 sretPtr, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x950#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 (ab 0 + 0x550#64)] := by
  prove_enc_single_arm true, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn, 0x30#64, 0xb18#64,
    (SpqrSendDefs.AuthenticatorOwn m.Block (ab 0 + 0x958#64 + 0x190#64) .full s.uc.auth ∗
     ptsToU64 (ab 0 + 0xb18#64) .full s.uc.epoch), 0x38, s.sending_ct2,
    ({ uc := s.uc, sending_ct2 := enc' } : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)),
    relocatable_chunkedCt2SampledOwn, relocatable_unchunkedCt2SentOwn,
    bokTight_encWF_ct2Sampled, 0x1c8, 0x1d0, 5160#64, 0x1448#64, 13, 6#64, .ct2 chunk, (.ct2Sampled s'), false

end ArmsSimple

end LibsignalBinary.Proofs.Cli.SpqrSendVDecArmsSimple
