/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresGetKpkPollDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` Poll Proof (`Cli.StoresKyber2`)

Proves the `0-sorry` `AbiCallOk` contract for `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}`
(`171i`) under `SpkFileBounded` using ProofLib V5 in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber2
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails
  fsTreeOwn ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro
)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn
  ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirOwn CliStoresDropPlacement freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS
  DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded PollReadySignedPreKeyResultOwn
  BoxedFuture16IdOwn decimalSpec dirGetSpec decodeKyberPreKeySpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  dirGetOpt_length_le_file_cap leBytes128_word128_exact split_ptsTo_word64 split_ptsTo_word128
  headRelocatable_speAnyOwn headRelocatable_signedPreKeyRecordStructureOwn
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (
  ptsTo_split40 ptsTo_split80 speOwn_to_any spe_copy_tag_own cmn_neg2_ne cmn_neg1_ne
)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (getKyberPreKeyPollAtom)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open AtomSep.ABI.V2 (FnSpecAt)
open GeneratedLean.VDec.CliV5StoresGetKpkPollDecomp (
  cliStoresGetKpkPoll_cc cliStoresGetKpkPoll_ccTable cliStoresGetKpkPoll_hints
  cliStoresGetKpkPoll_l2 cliStoresGetKpkPoll_lowerSoundWith
)

/-! ## 1. Word Splitting, Fusion, & Packing Helpers -/

theorem ptsTo_split40_at (p0 p8 p16 p24 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40)
    (h8 : p0 + 8#64 = p8 := by bv_omega) (h16 : p0 + 16#64 = p16 := by bv_omega) (h24 : p0 + 24#64 = p24 := by bv_omega) :
    ptsTo p0 .full bs = (ptsToU64 p0 .full (word64OfBytesLE bs 0) ∗ ptsToU64 p8 .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 p16 .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU128 p24 .full (word128OfBytesLE (bs.drop 24) 0)) := by
  subst h8 h16 h24
  rw [split_ptsTo_word64 p0 (n := 32) h, split_ptsTo_word64 (p0 + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p0 + 8#64) + 8#64) (n := 16) (by simp [h])]; simp only [List.drop_drop, Nat.reduceAdd]
  have hw : ptsTo (((p0 + 8#64) + 8#64) + 8#64) .full (bs.drop 24) = ptsToU128 (p0 + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) := by
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 24) (by simp [h]), show ((p0 + 8#64) + 8#64) + 8#64 = p0 + 24#64 by bv_omega]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by bv_omega]

theorem ptsTo_split80_at (p0 p8 p16 p24 p32 p48 p64 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80)
    (h8 : p0 + 8#64 = p8 := by bv_omega) (h16 : p0 + 16#64 = p16 := by bv_omega) (h24 : p0 + 24#64 = p24 := by bv_omega)
    (h32 : p0 + 32#64 = p32 := by bv_omega) (h48 : p0 + 48#64 = p48 := by bv_omega) (h64 : p0 + 64#64 = p64 := by bv_omega) :
    ptsTo p0 .full bs = (ptsToU64 p0 .full (word64OfBytesLE bs 0) ∗ ptsToU64 p8 .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 p16 .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU64 p24 .full (word64OfBytesLE (bs.drop 24) 0) ∗
      ptsToU128 p32 .full (word128OfBytesLE (bs.drop 32) 0) ∗ ptsToU128 p48 .full (word128OfBytesLE (bs.drop 48) 0) ∗
      ptsToU128 p64 .full (word128OfBytesLE (bs.drop 64) 0)) := by
  subst h8 h16 h24 h32 h48 h64
  rw [split_ptsTo_word64 p0 (n := 72) h, split_ptsTo_word64 (p0 + 8#64) (n := 64) (by simp [h]),
    split_ptsTo_word64 ((p0 + 8#64) + 8#64) (n := 56) (by simp [h]), split_ptsTo_word64 (((p0 + 8#64) + 8#64) + 8#64) (n := 48) (by simp [h]),
    split_ptsTo_word128 ((((p0 + 8#64) + 8#64) + 8#64) + 8#64) (n := 32) (by simp [h]),
    split_ptsTo_word128 (((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) (n := 16) (by simp [h])]; simp only [List.drop_drop, Nat.reduceAdd]
  have hw : ptsTo ((((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 16#64) .full (bs.drop 64) =
      ptsToU128 (p0 + 64#64) .full (word128OfBytesLE (bs.drop 64) 0) := by
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 64) (by simp [h]), show (((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 16#64 = p0 + 64#64 by bv_omega]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by bv_omega, show (p0 + 16#64) + 8#64 = p0 + 24#64 by bv_omega,
    show (p0 + 24#64) + 8#64 = p0 + 32#64 by bv_omega, show (p0 + 32#64) + 16#64 = p0 + 48#64 by bv_omega]

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd

private theorem sepConj_pure_l {φ : Prop} {A B : SepProp} :
    ((⌜φ⌝ ∗ A) ∗ B) = (⌜φ⌝ ∗ (A ∗ B)) := AtomSep.sepConj_assoc _ _ _

private theorem sepConj_pure_r {φ : Prop} {A B : SepProp} :
    (A ∗ (⌜φ⌝ ∗ B)) = (⌜φ⌝ ∗ (A ∗ B)) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm A ⌜φ⌝, AtomSep.sepConj_assoc]

private theorem sepConj_pure_end {φ : Prop} {A : SepProp} :
    (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) := AtomSep.sepConj_comm _ _

local macro "open_pure " p:rcasesPat : tactic => `(tactic| (
  simp only [sepConj_pure_l, sepConj_pure_r, sepConj_pure_end]
  refine pure_sepConj_elim_left fun h_open_pure => ?_
  rcases h_open_pure with $p))

local macro "open_ex1 " x1:ident "," p:rcasesPat : tactic => `(tactic| (
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun $x1 => ?_
  open_pure $p))

local macro "open_ex2 " x1:ident x2:ident "," p:rcasesPat : tactic => `(tactic| (
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun $x1 => AtomSep.sepExists_elim fun $x2 => ?_
  open_pure $p))

local macro "open_ex3 " x1:ident x2:ident x3:ident "," p:rcasesPat : tactic => `(tactic| (
  simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine AtomSep.sepExists_elim fun $x1 => AtomSep.sepExists_elim fun $x2 => AtomSep.sepExists_elim fun $x3 => ?_
  open_pure $p))

private theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]

private theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bupd_forget_vec_data (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit buf cap := by
  refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full buf bs) Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine AtomSep.bupd_mono ?_
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega), Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem bupd_forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem bupd_forget_vecHdr24 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢ |==> ptsToUninit p 24 := by
  have h1 := AtomSep.ptsToU64_to_uninit p a
  have h2 := AtomSep.ptsToU64_to_uninit (p + 8#64) b
  have h3 := AtomSep.ptsToU64_to_uninit (p + 16#64) c
  refine Entails.trans (AtomSep.bupd_pair h1 (AtomSep.bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 8) (n := 8) (by decide),
    show p + BitVec.ofNat 64 8 = p + 8#64 from rfl,
    show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  exact Entails.rfl

private theorem bupd_reset_dir_get_slot (p w0 w1 w2 w3 : BitVec 64) (pad16 : List (BitVec 8)) (nRest : Nat)
    (hpad : pad16.length = 16) (hsz : 48 + nRest ≤ 2 ^ 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16 ∗ ptsToUninit (p + 48#64) nRest) ⊢
      |==> ptsToUninit p (48 + nRest) := by
  have h0 := AtomSep.ptsToU64_to_uninit p w0
  have h1 := AtomSep.ptsToU64_to_uninit (p + 8#64) w1
  have h2 := AtomSep.ptsToU64_to_uninit (p + 16#64) w2
  have h3 := AtomSep.ptsToU64_to_uninit (p + 24#64) w3
  have h4 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := bupd_forget_ptsTo _ pad16 16 hpad
  have h5 : ptsToUninit (p + 48#64) nRest ⊢ |==> ptsToUninit (p + 48#64) nRest := bupd_intro _
  refine Entails.trans (AtomSep.bupd_pair h0 (AtomSep.bupd_pair h1 (AtomSep.bupd_pair h2 (AtomSep.bupd_pair h3 (AtomSep.bupd_pair h4 h5))))) (AtomSep.bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 48) (n := nRest) hsz,
    ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide),
    ptsToUninit_add (addr := p) (m := 24) (n := 8) (by decide),
    ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
    ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide),
    show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
    show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl,
    show BitVec.ofNat 64 48 = 48#64 from rfl]
  sep_perm

private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 24) 0)))) ⊢
      ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 24) 0))) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 32) 0))) ∗
      ptsTo (p + 56#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 48) 0))) ∗
      ptsTo (p + 72#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 64) 0)))) ⊢
      ptsTo (p + 8#64) .full bs := by
  have h80 := (ptsTo_split80 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h80
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h80; exact Entails.of_eq h80

private theorem fuse_40_sret8 (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 16#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 16#64) _ (leBytes128 q4) (hb (by simp)), show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 16#64) _ (leBytes64 w3) (hb (by simp)), show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 16#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem fuse_32_sret56 (p : BitVec 64) {q0 q1 : BitVec 128} :
    (ptsTo (p + 56#64) .full (leBytes128 q0) ∗ ptsTo (p + 72#64) .full (leBytes128 q1)) ⊢ ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1) := by
  have hlen : (leBytes128 q0).length + (leBytes128 q1).length ≤ 2 ^ 64 := by
    rw [show (leBytes128 q0).length = 16 from rfl, show (leBytes128 q1).length = 16 from rfl]; decide
  rw [ptsTo_append_full (p + 56#64) (leBytes128 q0) (leBytes128 q1) hlen,
    show (leBytes128 q0).length = 16 from rfl]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem spe_copy_tag_15_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) :
    (ptsTo (p + 8#64) .full (leBytes64 0x800000000000000f#64) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢ SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  sep_rw [fuse_40_sret8 p]
  have h := spe_copy_tag_own block (p + 8#64) 15 (bs := ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) hp (by decide) rfl
  unfold ptsToU64 at h
  rw [show speTagBaseWord + BitVec.ofNat 64 15 = 0x800000000000000f#64 by decide, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
  sep_rw [h]; exact Entails.rfl

private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {q0 q1 : BitVec 128} (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1)) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (leBytes128 q0 ++ leBytes128 q1))
  exact pure_sepConj_intro_left ⟨hp, by simp⟩ (by sep_perm)

/-! ## 2. `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` Specification (`171i`) -/

@[expose] def getKyberPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option SignedPreKeyRecordStructure :=
  let nm := decimalBytes id.toNat
  match dirGetOpt entries dirBytes0 ch0 nm with
  | none => none
  | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
  | some [] =>
    match dirGetOpt entries dirBytes1 ch1 nm with
    | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
    | _ => none

@[expose] def getKyberPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (tree : FsTree)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 nm ∧
      SpkFileBounded tree.entries dirBytes0 ch0 nm ∧ SpkFileBounded tree.entries dirBytes1 ch1 nm ∧
      2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getKyberPreKeyPollSpec

/-! ## 3. V5 `MidProg` Environment & Linking -/

private abbrev getKpkPollSym : SymId := 6

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement) (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  if s = getKpkPollSym then entry
  else match hints.callees.find? (fun d => d.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none => match hints.syms.find? (fun d => d.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none => 0#64

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) (regsOfGprList rs))

private def getKpkPollProg : MidProg :=
  MidProg.empty.add getKpkPollSym
    { fn := cliStoresGetKpkPoll_l2, cc := 0,
      abPred := FrameChunksAbLayout cliStoresGetKpkPoll_hints.frameSize cliStoresGetKpkPoll_hints.chunks }

private def getKpkPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def getKpkPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => getKpkPollMaxCalleeStack m
  | 1 => getKpkPollMaxCalleeStack m
  | 2 => getKpkPollMaxCalleeStack m
  | 3 => m.freeStackNeed
  | 6 => 432 + getKpkPollMaxCalleeStack m
  | _ => 0

private def getKpkPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := symAddrOfHints cliStoresGetKpkPoll_hints pl (pl.atomAddr getKyberPreKeyPollAtom.id)
  callConvs := cliStoresGetKpkPoll_ccTable
  calls := fun sym ccId sp =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ sretPtr id pa sa, sp = abiToV4Gpr 1 2 0 (decimalSpec m sretPtr id pa sa)) ∨
    (sym = 1 ∧ ccId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (sym = 2 ∧ ccId = 3 ∧ ∃ sretPtr slicePtr dq bs pa sa, bs ≠ [] ∧
      sp = abiToV4Gpr 3 3 0 (decodeKyberPreKeySpec m sretPtr slicePtr dq bs pa sa)) ∨
    (sym = 3 ∧ ccId = 3 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))
  callsInd := fun _ _ _ => False

private theorem getKpkPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) :
    Arm64ProgLinked onExit ctx getKpkPollProg (getKpkPollExt m) (getKpkPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getKyberPreKeyPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getKyberPreKeyPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExtSound : Arm64ExtSound onExit ctx (getKpkPollExt m) (getKpkPollStackOf m) .sysv := by
    intro sym ccId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, sretPtr, id, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sretPtr, dirPtr, pathPtr, namePtr, dqD, dqP, dqN, dqF, tree, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sretPtr, slicePtr, dq, bs, pa, sa, hbs, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hcc : cc = aapcs64CallConv 2 0 0 0 false := by
        have : cliStoresGetKpkPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
        rw [getKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 2 0 (getKpkPollStackOf m 0) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 2) (nRets := 0) (getKpkPollStackOf m 0) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (getKpkPollExt m).symAddr 0 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
        simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 2) (nRets := 0)
        (by change (decimalSpec m sretPtr id pa sa).stackNeed ≤ getKpkPollMaxCalleeStack m
            simp only [decimalSpec, getKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
        (fun _ => by dsimp only [decimalSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [decimalSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.decimal_ok sretPtr id pa sa)
    · have hcc : cc = aapcs64CallConv 4 0 0 0 false := by
        have : cliStoresGetKpkPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
        rw [getKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 4 0 (getKpkPollStackOf m 1) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 4) (nRets := 0) (getKpkPollStackOf m 1) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (getKpkPollExt m).symAddr 1 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 4) (nRets := 0)
        (by change (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa).stackNeed ≤ getKpkPollMaxCalleeStack m
            dsimp only [dirGetSpec, getKpkPollMaxCalleeStack]; omega)
        (fun _ => by dsimp only [dirGetSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [dirGetSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.dir_get_ok sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := by
        have : cliStoresGetKpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
        rw [getKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (getKpkPollStackOf m 2) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 3) (nRets := 0) (getKpkPollStackOf m 2) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (getKpkPollExt m).symAddr 2 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id := by
        simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0)
        (by dsimp [getKpkPollStackOf, getKpkPollMaxCalleeStack, decodeKyberPreKeySpec]; exact Nat.le_refl _)
        (fun _ => by dsimp only [decodeKyberPreKeySpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [decodeKyberPreKeySpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.decode_kyber_pre_key_ok sretPtr slicePtr dq bs pa sa hbs)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := by
        have : cliStoresGetKpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
        rw [getKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (getKpkPollStackOf m 3) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 3) (nRets := 0) (getKpkPollStackOf m 3) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (getKpkPollExt m).symAddr 3 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
        simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints]
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0)
        (by dsimp [getKpkPollStackOf, freeBlockNoRefundSpec]; exact Nat.le_refl _)
        (fun _ => by dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  refine (arm64ProgLinked_empty hExtSound).add (sym := getKpkPollSym)
    (mf := ({ fn := cliStoresGetKpkPoll_l2, cc := 0,
              abPred := FrameChunksAbLayout cliStoresGetKpkPoll_hints.frameSize cliStoresGetKpkPoll_hints.chunks } : MidFn))
    (cc := cliStoresGetKpkPoll_cc) (by dsimp only [getKpkPollExt]; decide) ?_
  intro envCtx hSym hInd hConv hEnv
  have hLow := cliStoresGetKpkPoll_lowerSoundWith onExit pl ctx envCtx (getKpkPollMaxCalleeStack m)
    (fun d => getKpkPollStackOf m d.sym) hcode hven
    (by intro d hd; simp [cliStoresGetKpkPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · exact Nat.le_refl _
        · change m.freeStackNeed ≤ getKpkPollMaxCalleeStack m
          simp only [getKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega
        · exact Nat.zero_le _)
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hT : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = (getKpkPollExt m).symAddr desc.sym := by
        simp [cliStoresGetKpkPoll_hints] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints]⟩
      refine ⟨hT.2.1, ?_⟩
      rw [hT.2.2]
      exact hEnv desc.sym desc.ccId calleeCc sig spec hLk (by rw [← hT.1]; exact hSig) hCall)
    (by intro d hd; simp [cliStoresGetKpkPoll_hints] at hd; rcases hd with rfl;
        rw [hSym]; simp [getKpkPollExt, symAddrOfHints, cliStoresGetKpkPoll_hints])
  simpa [getKpkPollExt, symAddrOfHints, getKpkPollStackOf, cliStoresGetKpkPoll_hints] using hLow

private theorem ptsToUninit_336_split (p : BitVec 64) :
    ptsToUninit p 336 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗
       ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗
       ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16 ∗ ptsToUninit (p + 160#64) 8 ∗
       ptsToUninit (p + 168#64) 24 ∗ ptsToUninit (p + 192#64) 16 ∗ ptsToUninit (p + 208#64) 16 ∗
       ptsToUninit (p + 224#64) 16 ∗ ptsToUninit (p + 240#64) 48 ∗ ptsToUninit (p + 288#64) 40 ∗
       ptsToUninit (p + 328#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 328) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 8) (n := 320) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 16) (n := 304) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) (m := 16) (n := 288) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 272) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 256) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 240) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 224) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 208) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 192) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 176) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 8) (n := 168) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) (m := 24) (n := 144) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24) (m := 16) (n := 128) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16) (m := 16) (n := 112) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 16) (n := 96) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (m := 48) (n := 48) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) (m := 40) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_88_sret_split (p : BitVec 64) :
    ptsToUninit p 88 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗
       ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 80) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 8) (n := 72) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 8) (n := 64) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 8) (n := 56) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 8) (n := 48) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem elim_bupd_wp_call {P Q Q' R : SepProp}
    {Pprog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    (hb : Q ⊢ |==> Q') (hperm : P ⊢ Q ∗ R)
    (hk : Q' ∗ R ⊢ wpOps (progArch arm64V4Arch .erased Pprog ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased Pprog ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k := by
  refine Entails.trans hperm ?_
  refine Entails.trans (AtomSep.sepConj_mono hb Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  exact Entails.trans (AtomSep.bupd_mono hk)
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp _ _
      (instElimBupdArm64WpOpsProgCall Pprog ext cfg ab onExit sym cc argVars rest env k))

private abbrev getKpkPollBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased getKpkPollProg (getKpkPollExt m) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (getKpkPollExt m) { tlsBase := 0#64 }
    cliStoresGetKpkPoll_l2 ab post tailPost (fun o _ => onExit o) blkId args

private theorem encode_w8 (v : BitVec 8) : Val.encodeLE .w8 (.int .w8 v) = [v] := rfl
private theorem encode_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
private theorem encode_w128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem wp_blk23_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr w1 w0 w2 w3 w4 : BitVec 64} {q16 q32 q48 : BitVec 128} {R : SepProp}
    (hFinish : (ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q48) ∗
      ptsTo (sretPtr + 56#64) .full (leBytes128 q16) ∗ ptsTo (sretPtr + 72#64) .full (leBytes128 q32) ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ R) ⊢ post []) :
    (ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R) ⊢
      getKpkPollBlk m ab post tailPost 23
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 w1, Val.int .w64 w0,
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  rw [ptsToUninit_88_sret_split sretPtr]
  unfold getKpkPollBlk
  prog_steps_block
  refine Entails.trans ?_ hFinish
  unfold AtomSep.ptsToU8
  simp only [encode_w8, encode_w64, encode_w128]
  sep_perm

private theorem wp_blk21_free_d {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufD w1 w0 w2 w3 w4 : BitVec 64} {capD pa sa : Nat} {nm : List (BitVec 8)}
    {q16 q32 q48 : BitVec 128} {P R : SepProp}
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q48) ∗
      ptsTo (sretPtr + 56#64) .full (leBytes128 q16) ∗ ptsTo (sretPtr + 72#64) .full (leBytes128 q32) ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 21
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 bufD, Val.int .w64 w1,
         Val.int .w64 w0, Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hne64 : BitVec.ofNat 64 capD ≠ 0#64 := fun h => hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch
  prog_steps_block
  have hFreeCall : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD capD pa sa m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufD, capD, pa, sa, rfl⟩))
  refine elim_bupd_wp_call (bupd_forget_vec_data bufD capD nm hleD (by omega)) (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call! hFreeCall => _
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  change m.Heap pa sa ∗ _ ⊢ _
  refine Entails.trans (by sep_perm) (wp_blk23_ret (q16 := q16) (q32 := q32) (q48 := q48)
    (R := ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗ m.Heap pa sa ∗ R) ?_)
  exact Entails.trans (by sep_perm) hFinish

private theorem val_encode_decode_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  change leBytes128 (word128OfBytesLE bs 0) = bs
  exact leBytes128_word128_exact h

private theorem wp_blk23_ret_uninit16_32 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr w1 w0 w2 w3 w4 : BitVec 64} {bs48 : List (BitVec 8)} {R : SepProp}
    (h48 : bs48.length = 16)
    (hFinish : ∀ (bs16 bs32 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 →
      (ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ R) ⊢ post []) :
    (ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R) ⊢
      getKpkPollBlk m ab post tailPost 23
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 w1, Val.int .w64 w0,
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  rw [ptsToUninit_88_sret_split sretPtr]
  unfold getKpkPollBlk
  prog_steps_block
  rename_i bs32 h32 bs16 h16
  refine Entails.trans ?_ (hFinish bs16 bs32 h16 h32)
  unfold AtomSep.ptsToU8
  have htake48 : List.take MemW.w128.bytes (List.drop 0 bs48) = bs48 := by
    simp [MemW.bytes, List.take_of_length_le (Nat.le_of_eq h48)]
  rw [htake48, val_encode_decode_w128 h32, val_encode_decode_w128 h16, val_encode_decode_w128 h48]
  simp only [encode_w8, encode_w64]
  sep_perm

private theorem wp_blk21_free_d_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufD w1 w0 w2 w3 w4 : BitVec 64} {capD pa sa : Nat} {nm : List (BitVec 8)}
    {bs48 : List (BitVec 8)} {P R : SepProp}
    (h48 : bs48.length = 16)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : ∀ (bs16 bs32 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 →
      (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 21
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 bufD, Val.int .w64 w1,
         Val.int .w64 w0, Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hne64 : BitVec.ofNat 64 capD ≠ 0#64 := fun h => hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch
  prog_steps_block
  have hFreeCall : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD capD pa sa m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufD, capD, pa, sa, rfl⟩))
  refine elim_bupd_wp_call (bupd_forget_vec_data bufD capD nm hleD (by omega)) (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call! hFreeCall => _
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  change m.Heap pa sa ∗ _ ⊢ _
  refine Entails.trans (by sep_perm) (wp_blk23_ret_uninit16_32 (bs48 := bs48) h48
    (R := ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗ m.Heap pa sa ∗ R)
    fun bs16 bs32 h16 h32 => Entails.trans (by sep_perm) (hFinish bs16 bs32 h16 h32))

private theorem pack_spk_err_bs (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {bs16 bs32 : List (BitVec 8)}
    (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) (h16 : bs16.length = 16) (h32 : bs32.length = 16) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full bs16 ∗ ptsTo (p + 72#64) .full bs32) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  have hlen : bs16.length + bs32.length ≤ 2 ^ 64 := by omega
  have happ := (ptsTo_append_full (p + 56#64) bs16 bs32 hlen).symm
  rw [h16, show (p + 56#64) + BitVec.ofNat 64 16 = p + 72#64 by bv_omega] at happ
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (bs16 ++ bs32))
  refine pure_sepConj_intro_left ⟨hp, by simp [h16, h32]⟩ ?_
  rw [happ]; sep_perm

private theorem wp_blk20_free_b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufB bufD w1 w0 w2 w3 w4 : BitVec 64} {capB capD pa sa : Nat}
    {bsB nm : List (BitVec 8)} {q16 q32 q48 : BitVec 128} {P R : SepProp}
    (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗
      m.Block bufB capB ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 q16) ∗ ptsTo (ab 0 + 32#64) .full (leBytes128 q32) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 q48) ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q48) ∗
      ptsTo (sretPtr + 56#64) .full (leBytes128 q16) ∗ ptsTo (sretPtr + 72#64) .full (leBytes128 q32) ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 20
        [Val.int .w64 bufB, Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 bufD,
         Val.int .w64 w1, Val.int .w64 w0, Val.int .w64 w2, Val.int .w64 w3,
         Val.int .w64 w4, Val.int .w64 (BitVec.ofNat 64 capB)] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hFreeB : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB capB pa sa m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufB, capB, pa, sa, rfl⟩))
  refine elim_bupd_wp_call (bupd_forget_vec_data bufB capB bsB hleB (by omega)) (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call! hFreeB => _
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  change m.Heap pa sa ∗ _ ⊢ _
  apply wp_blk21_free_d (q16 := q16) (q32 := q32) (q48 := q48) (pa := pa) (sa := sa) hcapD_ne hleD h63D hneD
  · sep_frame; exact Entails.rfl
  · exact Entails.trans (by sep_perm) hFinish

private theorem wp_blk20_free_b_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufB bufD w1 w0 w2 w3 w4 : BitVec 64} {capB capD pa sa : Nat}
    {bsB nm bs48 : List (BitVec 8)} {P R : SepProp}
    (h48 : bs48.length = 16)
    (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗
      m.Block bufB capB ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : ∀ (bs16 bs32 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 →
      (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 20
        [Val.int .w64 bufB, Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 bufD,
         Val.int .w64 w1, Val.int .w64 w0, Val.int .w64 w2, Val.int .w64 w3,
         Val.int .w64 w4, Val.int .w64 (BitVec.ofNat 64 capB)] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hFreeB : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB capB pa sa m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufB, capB, pa, sa, rfl⟩))
  refine elim_bupd_wp_call (bupd_forget_vec_data bufB capB bsB hleB (by omega)) (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call! hFreeB => _
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  change m.Heap pa sa ∗ _ ⊢ _
  apply wp_blk21_free_d_uninit (bs48 := bs48) (pa := pa) (sa := sa) h48 hcapD_ne hleD h63D hneD
  · sep_frame; exact Entails.rfl
  · intro bs16 bs32 h16 h32; exact Entails.trans (by sep_perm) (hFinish bs16 bs32 h16 h32)

private theorem wp_blk17_dir_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufD w0 : BitVec 64} {bsTail : List (BitVec 8)} {capD pa sa : Nat}
    {nm : List (BitVec 8)} {P R : SepProp}
    (htail : bsTail.length = 40)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsTo (ab 0 + 248#64) .full bsTail ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : ∀ (bs16 bs32 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 →
      (ptsTo (ab 0 + 248#64) .full bsTail ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗
      ptsTo (sretPtr + 16#64) .full bsTail ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 17
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD, Val.int .w64 w0] := by
  refine Entails.trans hPre ?_
  rw [ptsTo_split40_at (ab 0 + 248#64) (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64) htail]
  unfold getKpkPollBlk
  prog_steps_block
  simp only [encode_w128]
  apply wp_blk21_free_d_uninit (bs48 := leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) (pa := pa) (sa := sa) rfl
    hcapD_ne hleD h63D hneD
  · sep_frame; exact Entails.rfl
  · intro bs16 bs32 h16 h32
    refine Entails.trans ?_ (hFinish bs16 bs32 h16 h32)
    have h40 := Entails.of_eq (ptsTo_split40_at (ab 0 + 248#64) (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64) htail).symm
    sep_rw [h40, fuse_split40_sret16 sretPtr htail]
    unfold vecNoneNicheWord; sep_perm

private theorem wp_blk19_deser_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufB bufD wE : BitVec 64} {bsTailE : List (BitVec 8)} {capB capD pa sa : Nat}
    {bsB nm : List (BitVec 8)} {P R : SepProp}
    (htailE : bsTailE.length = 40)
    (hcapB_ne : capB ≠ 0) (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 248#64) .full wE ∗ ptsTo (ab 0 + 256#64) .full bsTailE ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capB) ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗
      m.Block bufB capB ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : ∀ (bs16 bs32 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 →
      (ptsToU64 (ab 0 + 248#64) .full wE ∗ ptsTo (ab 0 + 256#64) .full bsTailE ∗
      ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 capB) ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (bsTailE.drop 24) 0)) ∗
      ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE (bsTailE.drop 24) 0)) ∗
      ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 wE) ∗
      ptsTo (sretPtr + 16#64) .full bsTailE ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 19
        [Val.int .w64 bufB, Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr,
         Val.int .w64 sretPtr, Val.int .w64 bufD, Val.int .w64 (ab 0 + 240#64)] := by
  refine Entails.trans hPre ?_
  rw [ptsTo_split40_at (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64) (ab 0 + 280#64) htailE]
  unfold getKpkPollBlk
  prog_steps_block
  have hcapB64 : BitVec.ofNat 64 capB ≠ 0#64 := fun h => hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch
  simp only [encode_w128]
  apply wp_blk20_free_b_uninit (bs48 := leBytes128 (word128OfBytesLE (bsTailE.drop 24) 0)) (pa := pa) (sa := sa) rfl
    hleB h63B hneB hcapD_ne hleD h63D hneD
  · sep_frame; exact Entails.rfl
  · intro bs16 bs32 h16 h32
    refine Entails.trans ?_ (hFinish bs16 bs32 h16 h32)
    have h40 := Entails.of_eq (ptsTo_split40_at (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64) (ab 0 + 280#64) htailE).symm
    sep_rw [h40, fuse_split40_sret16 sretPtr htailE]
    unfold vecNoneNicheWord; sep_perm

private theorem wp_blk7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr bufB bufD w0 : BitVec 64} {bsTail : List (BitVec 8)} {capB capD pa sa : Nat}
    {bsB nm : List (BitVec 8)} {P R : SepProp}
    (htail : bsTail.length = 80)
    (hcapB_ne : capB ≠ 0) (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcapD_ne : capD ≠ 0) (hleD : nm.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hPre : P ⊢
      ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 48) 0)) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 64) 0)) ∗
      ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 32) 0)) ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗
      m.Block bufB capB ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
      m.Block bufD capD ∗ m.Heap pa sa ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : (ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 48) 0)) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 64) 0)) ∗
      ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 32) 0)) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 48) 0)) ∗
      ptsTo (ab 0 + 32#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 64) 0)) ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 32) 0)) ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full bsTail ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 7
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD, Val.int .w64 bufB, Val.int .w64 w0,
         Val.int .w64 (word64OfBytesLE (bsTail.drop 8) 0),
         Val.int .w64 (word64OfBytesLE (bsTail.drop 16) 0),
         Val.int .w64 (word64OfBytesLE (bsTail.drop 24) 0),
         Val.int .w64 (BitVec.ofNat 64 capB),
         Val.int .w64 (word64OfBytesLE bsTail 0)] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hcapB64 : BitVec.ofNat 64 capB ≠ 0#64 := fun h => hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch
  simp only [encode_w128]
  apply wp_blk20_free_b
    (q16 := word128OfBytesLE (bsTail.drop 48) 0)
    (q32 := word128OfBytesLE (bsTail.drop 64) 0)
    (q48 := word128OfBytesLE (bsTail.drop 32) 0)
    (pa := pa) (sa := sa)
    hleB h63B hneB hcapD_ne hleD h63D hneD
  · sep_frame; exact Entails.rfl
  · refine Entails.trans ?_ hFinish
    sep_rw [fuse_split80_sret8 sretPtr htail]
    sep_perm

private theorem wp_blk23_ret_all_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr w1 w0 w2 w3 w4 : BitVec 64} {P R : SepProp}
    (hPre : P ⊢
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
      ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ R)
    (hFinish : ∀ (bs16 bs32 bs48 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 → bs48.length = 16 →
      (ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗
      ptsTo (ab 0 + 48#64) .full bs48 ∗
      ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 23
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 w1, Val.int .w64 w0,
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  rw [ptsToUninit_88_sret_split sretPtr]
  unfold getKpkPollBlk
  prog_steps_block
  rename_i bs32 h32 bs48 h48 bs16 h16
  refine Entails.trans ?_ (hFinish bs16 bs32 bs48 h16 h32 h48)
  unfold AtomSep.ptsToU8
  rw [val_encode_decode_w128 h32, val_encode_decode_w128 h16, val_encode_decode_w128 h48]
  simp only [encode_w8, encode_w64]
  sep_perm

private theorem spe_copy_tag_15_sret8_bs (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {bs4 : List (BitVec 8)} (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) (h4 : bs4.length = 16) :
    (ptsTo (p + 8#64) .full (leBytes64 0x800000000000000f#64) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full bs4) ⊢ SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  have h4' : bs4 = leBytes128 (word128OfBytesLE bs4 0) := (leBytes128_word128_exact h4).symm
  rw [h4']
  exact spe_copy_tag_15_sret8 block p hp

private theorem entails_sep_pure_l {P A R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ A ∗ R) :
    P ⊢ (⌜φ⌝ ∗ A) ∗ R :=
  Entails.trans h (AtomSep.sepConj_mono (pure_sepConj_intro_left hφ Entails.rfl) Entails.rfl)

private abbrev kpkPollPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (tree : FsTree)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetKpkPoll_l2.allocas ab ∗
      Bridges.matchGprList 0 rets fun _ =>
        PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) ∗
        BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
        ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        m.Heap (physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
          (slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)))

private theorem kpk_reclaim_336 {ab : AllocaId → BitVec 64} {P Q : SepProp}
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (h : P ⊢ |==> (ptsToUninit (ab 0) 336 ∗ Q)) :
    P ⊢ |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresGetKpkPoll_l2.allocas ab ∗ Q) := by
  refine Entails.trans h (AtomSep.bupd_mono ?_)
  change ptsToUninit (ab 0) 336 ∗ Q ⊢ (⌜(ab 0).toNat + 336 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 336 ∗ AtomSep.emp) ∗ Q
  exact AtomSep.sepConj_mono (pure_sepConj_intro_left hab (by sep_perm)) Entails.rfl

private theorem val_encode_decode_take_w128 {bs : List (BitVec 8)} (h : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 bs))) = bs := by
  rw [show List.take MemW.w128.bytes (List.drop 0 bs) = bs by
    simp [MemW.bytes, List.take_of_length_le (Nat.le_of_eq h)], val_encode_decode_w128 h]

private theorem wp_blk28_lr_empty_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {sretPtr pinBoxPtr bufD1 w2 w3 w4 : BitVec 64} {capD1 p4 s4 : Nat} {nm : List (BitVec 8)} {P R : SepProp}
    (hcapD1_ne : capD1 ≠ 0) (hleD1 : nm.length ≤ capD1) (h63D1 : capD1 < 2 ^ 63) (hneD1 : bufD1 ≠ 0#64)
    (hPre : P ⊢
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD1) ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsTo bufD1 .full nm ∗ ptsToUninit (bufD1 + BitVec.ofNat 64 nm.length) (capD1 - nm.length) ∗
      m.Block bufD1 capD1 ∗ ptsToUninit sretPtr 88 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ m.Heap p4 s4 ∗ R)
    (hFinish : ∀ (bs16 bs32 bs48 : List (BitVec 8)), bs16.length = 16 → bs32.length = 16 → bs48.length = 16 →
      (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD1) ∗
      ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗ ptsTo (ab 0 + 48#64) .full bs48 ∗
      ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (sretPtr + 8#64) .full (leBytes64 0x800000000000000f#64) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
      ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap p4 s4 ∗ R) ⊢ post []) :
    P ⊢
      getKpkPollBlk m ab post tailPost 28
        [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 bufD1,
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hcapD1_64 : BitVec.ofNat 64 capD1 ≠ 0#64 := fun h => hcapD1_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch
  prog_steps_block
  have hFreeD1 : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD1 capD1 p4 s4 m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufD1, capD1, p4, s4, rfl⟩))
  refine elim_bupd_wp_call (bupd_forget_vec_data bufD1 capD1 nm hleD1 (by omega)) (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call! hFreeD1 => _
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  change m.Heap p4 s4 ∗ _ ⊢ _
  prog_steps_block
  apply wp_blk23_ret_all_uninit
  · sep_frame; exact Entails.rfl
  · intro bs16 bs32 bs48 h16 h32 h48
    refine Entails.trans ?_ (hFinish bs16 bs32 bs48 h16 h32 h48)
    unfold vecNoneNicheWord; sep_perm

private theorem wp_blk24_lr_empty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 bufD1 bufB1 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail capD1 capB1 p4 s4 : Nat}
    {w8 w2 w3 w4 : BitVec 64} {q64 q80 q96 q112 q128 q144 q192 q208 q224 pad16 : List (BitVec 8)}
    {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hopt : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none)
    (hcapD1_ne : capD1 ≠ 0) (hleD1 : (decimalBytes id.toNat).length ≤ capD1) (h63D1 : capD1 < 2 ^ 63) (hneD1 : bufD1 ≠ 0#64)
    (h63B1 : capB1 < 2 ^ 63) (hneB1 : bufB1 ≠ 0#64)
    (hp4 : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p4)
    (hs4 : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s4)
    (hq64 : q64.length = 16) (hq80 : q80.length = 16) (hq96 : q96.length = 16)
    (hq112 : q112.length = 16) (hq128 : q128.length = 16) (hq144 : q144.length = 16)
    (hq192 : q192.length = 16) (hq208 : q208.length = 16) (hq224 : q224.length = 16) (hpad : pad16.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsTo (ab 0 + 64#64) .full q64 ∗ ptsTo (ab 0 + 80#64) .full q80 ∗ ptsTo (ab 0 + 96#64) .full q96 ∗
      ptsTo (ab 0 + 112#64) .full q112 ∗ ptsTo (ab 0 + 128#64) .full q128 ∗ ptsTo (ab 0 + 144#64) .full q144 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD1) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD1 ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsTo (ab 0 + 192#64) .full q192 ∗ ptsTo (ab 0 + 208#64) .full q208 ∗ ptsTo (ab 0 + 224#64) .full q224 ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB1) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB1 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
      ptsTo (ab 0 + 272#64) .full pad16 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      (if capB1 = 0 then AtomSep.emp else ptsTo bufB1 .full [] ∗ ptsToUninit (bufB1 + 0#64) capB1 ∗ m.Block bufB1 capB1) ∗
      ptsTo bufD1 .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD1 + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD1 - (decimalBytes id.toNat).length) ∗
      m.Block bufD1 capD1 ∗ ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p4 s4) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        24
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD1, Val.int .w64 bufB1, Val.int .w64 w2, Val.int .w64 w3,
         Val.int .w64 w4, Val.int .w64 (BitVec.ofNat 64 capB1)] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  prog_steps_block
  prog_branch
  prog_steps_block
  rw [val_encode_decode_take_w128 hq112, val_encode_decode_take_w128 hq128, val_encode_decode_take_w128 hq144]
  have finish : ∀ {bs16 bs32 bs48 : List (BitVec 8)}, bs16.length = 16 → bs32.length = 16 → bs48.length = 16 →
      (ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD1) ∗
       ptsTo (ab 0 + 16#64) .full bs16 ∗ ptsTo (ab 0 + 32#64) .full bs32 ∗ ptsTo (ab 0 + 48#64) .full bs48 ∗
       ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗
       ptsTo (sretPtr + 8#64) .full (leBytes64 0x800000000000000f#64) ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
       ptsTo (sretPtr + 32#64) .full (leBytes64 w4) ∗ ptsTo (sretPtr + 40#64) .full bs48 ∗
       ptsTo (sretPtr + 56#64) .full bs16 ∗ ptsTo (sretPtr + 72#64) .full bs32 ∗
       AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ m.Heap p4 s4 ∗
       ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
       ptsTo (ab 0 + 64#64) .full q112 ∗ ptsTo (ab 0 + 80#64) .full q128 ∗ ptsTo (ab 0 + 96#64) .full q144 ∗
       ptsTo (ab 0 + 112#64) .full q112 ∗ ptsTo (ab 0 + 128#64) .full q128 ∗ ptsTo (ab 0 + 144#64) .full q144 ∗
       ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToU64 (ab 0 + 176#64) .full bufD1 ∗
       ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
       ptsTo (ab 0 + 192#64) .full q112 ∗ ptsTo (ab 0 + 208#64) .full q128 ∗ ptsTo (ab 0 + 224#64) .full q144 ∗
       ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
       ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB1) ∗
       ptsToU64 (ab 0 + 256#64) .full bufB1 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
       ptsTo (ab 0 + 272#64) .full pad16 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
       ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
       ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
       DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
       DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
       ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
       openatCap ∗ fsTreeOwn dqFs tree) ⊢
      kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab [] := by
    intro bs16 bs32 bs48 h16 h32 h48
    refine Entails.trans (by
      have hmem := m.Heap_mono (phys := p4) (slots := s4)
        (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
        (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)) hp4 hs4
      have hspe := spe_copy_tag_15_sret8_bs m.Block sretPtr (w1 := w2) (w2 := w3) (w3 := w4) (bs4 := bs48) (by bv_omega) h48
      have hres := pack_spk_err_bs m.Block sretPtr _ hopt hsret88 h16 h32
      have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
          AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
          BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
        unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
      sep_rw [hmem, hspe, hres, hbox]; exact Entails.rfl) ?_
    dsimp only [kpkPollPost, Bridges.matchGprList]
    refine kpk_reclaim_336 hab ?_
    prog_reclaim
    sep_cancel
  by_cases hcapB1 : capB1 = 0
  · subst hcapB1
    simp only [↓reduceIte]
    prog_branch
    apply wp_blk28_lr_empty_tail (p4 := p4) (s4 := s4) hcapD1_ne hleD1 h63D1 hneD1
    · sep_frame; exact Entails.rfl
    · intro bs16 bs32 bs48 h16 h32 h48; exact Entails.trans (by sep_perm) (finish h16 h32 h48)
  · simp only [hcapB1, ↓reduceIte]
    have hcapB1_64 : BitVec.ofNat 64 capB1 ≠ 0#64 := fun h => hcapB1 ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
    prog_branch
    prog_steps_block
    have hFreeB1 : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB1 capB1 p4 s4 m.freeStackNeed)) :=
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufB1, capB1, p4, s4, rfl⟩))
    refine elim_bupd_wp_call (bupd_forget_vec_data bufB1 capB1 [] (Nat.zero_le _) (by omega))
      (by simp only [List.length_nil, Nat.sub_zero]; sep_frame; exact Entails.rfl) ?_
    prog_ext_call! hFreeB1 => _
    simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
    change m.Heap p4 s4 ∗ _ ⊢ _
    apply wp_blk28_lr_empty_tail (p4 := p4) (s4 := s4) hcapD1_ne hleD1 h63D1 hneD1
    · sep_frame; exact Entails.rfl
    · intro bs16 bs32 bs48 h16 h32 h48; exact Entails.trans (by sep_perm) (finish h16 h32 h48)

private theorem wp_blk15_lr_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 bufD1 bufB1 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail capD1 capB1 p4 s4 : Nat}
    {w8 : BitVec 64} {b1 : BitVec 8} {bs1 : List (BitVec 8)}
    {q64 q80 q96 q112 q128 q144 q192 q208 q224 pad16 : List (BitVec 8)}
    {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hLr : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat))
    (hsb1 : SpkFileBounded tree.entries dirBytes1 ch1 (decimalBytes id.toNat))
    (hcapD1_ne : capD1 ≠ 0) (hleD1 : (decimalBytes id.toNat).length ≤ capD1) (h63D1 : capD1 < 2 ^ 63) (hneD1 : bufD1 ≠ 0#64)
    (hleB1 : (b1 :: bs1).length ≤ capB1) (h63B1 : capB1 < 2 ^ 63) (hneB1 : bufB1 ≠ 0#64) (hbufB1 : bufB1.toNat + capB1 ≤ 2 ^ 64)
    (hp4_dec : DECODE_SPK_PHYS ≤ p4) (hs4_dec : DECODE_SPK_SLOTS ≤ s4)
    (hp4_end : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p4 - DECODE_SPK_PHYS)
    (hs4_end : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s4 - DECODE_SPK_SLOTS)
    (hq64 : q64.length = 16) (hq80 : q80.length = 16) (hq96 : q96.length = 16)
    (hq112 : q112.length = 16) (hq128 : q128.length = 16) (hq144 : q144.length = 16)
    (hq192 : q192.length = 16) (hq208 : q208.length = 16) (hq224 : q224.length = 16) (hpad : pad16.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsTo (ab 0 + 64#64) .full q64 ∗ ptsTo (ab 0 + 80#64) .full q80 ∗ ptsTo (ab 0 + 96#64) .full q96 ∗
      ptsTo (ab 0 + 112#64) .full q112 ∗ ptsTo (ab 0 + 128#64) .full q128 ∗ ptsTo (ab 0 + 144#64) .full q144 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD1) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD1 ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsTo (ab 0 + 192#64) .full q192 ∗ ptsTo (ab 0 + 208#64) .full q208 ∗ ptsTo (ab 0 + 224#64) .full q224 ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB1) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB1 ∗ ptsToU64 (ab 0 + 264#64) .full (BitVec.ofNat 64 (b1 :: bs1).length) ∗
      ptsTo (ab 0 + 272#64) .full pad16 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsTo bufB1 .full (b1 :: bs1) ∗
      ptsToUninit (bufB1 + BitVec.ofNat 64 (b1 :: bs1).length) (capB1 - (b1 :: bs1).length) ∗
      m.Block bufB1 capB1 ∗
      ptsTo bufD1 .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD1 + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD1 - (decimalBytes id.toNat).length) ∗
      m.Block bufD1 capD1 ∗ ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p4 s4) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        15
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD1, Val.int .w64 bufB1, Val.int .w64 (BitVec.ofNat 64 capB1),
         Val.int .w64 (BitVec.ofNat 64 (b1 :: bs1).length)] := by
  refine Entails.trans hPre ?_
  have hcapB1_ne : capB1 ≠ 0 := by simp at hleB1; omega
  have h240_88 : (ab 0 + 240#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  unfold getKpkPollBlk
  prog_steps_block
  refine elim_bupd_wp_call
    (AtomSep.bupd_pair
      (bupd_reset_dir_get_slot (ab 0 + 240#64) resultOkNeg2Word (BitVec.ofNat 64 capB1) bufB1
        (BitVec.ofNat 64 (b1 :: bs1).length) pad16 40 hpad (by decide))
      (bupd_forget_ptsTo (ab 0 + 96#64) q96 16 hq96))
    (by sep_frame; exact Entails.rfl) ?_
  have hDecK1 : (getKpkPollExt m).calls 2 3 (abiToV4Gpr 3 3 0
      (decodeKyberPreKeySpec m (ab 0 + 240#64) bufB1 .full (b1 :: bs1) p4 s4)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 240#64, bufB1, .full, b1 :: bs1, p4, s4, nofun, rfl⟩))
  prog_ext_call hDecK1
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decodeKyberPreKeySpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    have hlen_cap1 := StoresSessionPreKey1.dirGetOpt_length_le_file_cap hvr1 hLr
    have hspk1 := hsb1 (b1 :: bs1) hLr
    apply entails_sep_pure_l ⟨rfl, rfl, rfl, h240_88, by omega, hlen_cap1, hspk1, hp4_dec, hs4_dec⟩
    sep_frame; exact Entails.rfl
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decodeKyberPreKeySpec, regsOfGprList,
        Bridges.matchGprList, List.reverse_nil, List.nil_append]
      cases hDec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) with
      | error err1 =>
        dsimp only [KyberPreKeyResultOwn]
        open_ex1 pad32_1, ⟨_, hpad32_1⟩
        refine Entails.trans (by
          sep_rw [StoresSessionPreKey2.speOwn_to_any (ptr := ab 0 + 240#64 + 8#64)]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 240#64 + 8#64) (by bv_omega)]
          exact Entails.rfl) ?_
        open_ex3 wE1 bsTailE1 HerrE1, ⟨hwE1_ne, htailE1_len, hrelocE1⟩
        rw [show ab 0 + 240#64 + 8#64 = ab 0 + 248#64 by bv_omega,
          show (ab 0 + 248#64) + 8#64 = ab 0 + 256#64 by bv_omega]
        prog_steps_block
        prog_branch_true by unfold vecNoneNicheWord; decide
        prog_steps_block
        simp only [encode_w64]
        apply wp_blk19_deser_err (bsTailE := bsTailE1) (pa := p4 - DECODE_SPK_PHYS) (sa := s4 - DECODE_SPK_SLOTS)
          htailE1_len hcapB1_ne hleB1 h63B1 hneB1 hcapD1_ne hleD1 h63D1 hneD1
        · unfold ptsToU64; sep_frame; exact Entails.rfl
        · intro bs16 bs32 h16 h32
          refine Entails.trans (by
            have hmem := m.Heap_mono (phys := p4 - DECODE_SPK_PHYS) (slots := s4 - DECODE_SPK_SLOTS)
              (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
              (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)) hp4_end hs4_end
            have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 wE1) ∗ ptsTo (sretPtr + 16#64) .full bsTailE1 ∗ HerrE1) ⊢
                SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
              have hrel := hrelocE1 (sretPtr + 8#64) (by bv_omega)
              unfold ptsToU64 at hrel
              rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at hrel
              exact hrel
            have hopt_none : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none := by
              unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hLr]; dsimp only; rw [hDec1]
            have hres := pack_spk_err_bs m.Block sretPtr _ hopt_none hsret88 h16 h32
            have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
                AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
                BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
              unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
            sep_rw [hmem, hspe, hres, hbox]; exact Entails.rfl) ?_
          dsimp only [kpkPollPost, Bridges.matchGprList]
          refine kpk_reclaim_336 hab ?_
          prog_reclaim
          sep_cancel
      | ok rec1 =>
        dsimp only [KyberPreKeyResultOwn]
        refine Entails.trans (by
          sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec1.signedPreKey (ab 0 + 240#64) h240_88]
          exact Entails.rfl) ?_
        open_ex3 wK1 bsTailK1 Hspk1, ⟨hwK1_ne, htailK1_len, hrelocK1⟩
        rw [show ab 0 + 240#64 + 8#64 = ab 0 + 248#64 by bv_omega,
          ptsTo_split80_at (ab 0 + 248#64) (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64)
            (ab 0 + 280#64) (ab 0 + 296#64) (ab 0 + 312#64) htailK1_len]
        prog_steps_block
        have hcmnK1 : wK1 + 1#64 ≠ 0#64 := fun h => hwK1_ne (by unfold vecNoneNicheWord; bv_omega)
        prog_branch_false by simp [hcmnK1]
        prog_steps_block
        simp only [encode_w128]
        prog_steps_block
        prog_branch_true by simp [hcmnK1]
        simp only [encode_w128]
        apply wp_blk7_ok (bsTail := bsTailK1) (pa := p4 - DECODE_SPK_PHYS) (sa := s4 - DECODE_SPK_SLOTS)
          htailK1_len hcapB1_ne hleB1 h63B1 hneB1 hcapD1_ne hleD1 h63D1 hneD1
        · sep_frame; exact Entails.rfl
        · refine Entails.trans (by
            have hmem := m.Heap_mono (phys := p4 - DECODE_SPK_PHYS) (slots := s4 - DECODE_SPK_SLOTS)
              (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
              (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)) hp4_end hs4_end
            have hres : (ptsTo sretPtr .full (leBytes64 wK1) ∗ ptsTo (sretPtr + 8#64) .full bsTailK1 ∗ Hspk1) ⊢
                PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) := by
              unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hLr]; dsimp only; rw [hDec1]
              dsimp only [PollReadySignedPreKeyResultOwn]
              exact hrelocK1 sretPtr hsret88
            have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
                AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
                BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
              unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
            sep_rw [hmem, hres, hbox]; exact Entails.rfl) ?_
          dsimp only [kpkPollPost, Bridges.matchGprList]
          refine kpk_reclaim_336 hab ?_
          prog_reclaim
          sep_cancel
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem wp_blk13_lr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail p2 s2 : Nat}
    {w8 w2 w3 w4 : BitVec 64} {q64 q80 q96 q112 q128 q144 q192 q208 q224 : List (BitVec 8)}
    {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64) (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat))
    (hsb1 : SpkFileBounded tree.entries dirBytes1 ch1 (decimalBytes id.toNat))
    (hp2_dec : DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ p2)
    (hs2_dec : DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ s2)
    (hp2_end : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p2 - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS)
    (hs2_end : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s2 - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS)
    (hq64 : q64.length = 16) (hq80 : q80.length = 16) (hq96 : q96.length = 16)
    (hq112 : q112.length = 16) (hq128 : q128.length = 16) (hq144 : q144.length = 16)
    (hq192 : q192.length = 16) (hq208 : q208.length = 16) (hq224 : q224.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsTo (ab 0 + 64#64) .full q64 ∗ ptsTo (ab 0 + 80#64) .full q80 ∗ ptsTo (ab 0 + 96#64) .full q96 ∗
      ptsTo (ab 0 + 112#64) .full q112 ∗ ptsTo (ab 0 + 128#64) .full q128 ∗ ptsTo (ab 0 + 144#64) .full q144 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗ ptsToUninit (ab 0 + 168#64) 24 ∗
      ptsTo (ab 0 + 192#64) .full q192 ∗ ptsTo (ab 0 + 208#64) .full q208 ∗ ptsTo (ab 0 + 224#64) .full q224 ∗
      ptsToUninit (ab 0 + 240#64) 48 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p2 s2) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        13
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 selfPtr, Val.int .w64 (BitVec.zeroExtend 64 id),
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  have h168_24 : (ab 0 + 168#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  unfold getKpkPollBlk
  prog_steps_block
  have hDec2 : (getKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 168#64) id p2 s2)) :=
    Or.inl ⟨rfl, rfl, ab 0 + 168#64, id, p2, s2, rfl⟩
  prog_ext_call hDec2
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, by bv_omega, h168_24, by omega, by omega⟩
    sep_frame; exact Entails.rfl
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
        List.reverse_nil, List.nil_append]
      unfold RustVecU8Own
      open_ex2 capD1 bufD1, ⟨_, hleD1, h63D1, hneD1, hbufD1⟩
      have hcapD1_ne : capD1 ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
      simp only [hcapD1_ne, ↓reduceIte]
      rw [show ab 0 + 168#64 + 8#64 = ab 0 + 176#64 by bv_omega,
        show ab 0 + 168#64 + 16#64 = ab 0 + 184#64 by bv_omega]
      prog_steps_block
      have hGet1 : (getKpkPollExt m).calls 1 2 (abiToV4Gpr 2 4 0
          (dirGetSpec m (ab 0 + 240#64) (selfPtr + 40#64) pathPtr1 bufD1 dqLr dqPath1 .full dqFs tree dirBytes1 ch1
            (decimalBytes id.toNat) (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS))) :=
        Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 240#64, selfPtr + 40#64, pathPtr1, bufD1, dqLr, dqPath1, .full, dqFs,
          tree, dirBytes1, ch1, decimalBytes id.toNat, p2 - DECIMAL_PHYS, s2 - DECIMAL_SLOTS, rfl⟩)
      prog_ext_call hGet1
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
        apply entails_sep_pure_l ⟨rfl, rfl, rfl, rfl, by bv_omega, hp1, by omega, hvr1, by omega, by omega⟩
        sep_frame; exact Entails.rfl
      · intro rets1
        rcases rets1 with _ | ⟨_, _⟩
        · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
            List.reverse_nil, List.nil_append]
          cases hLr : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat) with
          | none =>
            dsimp only [ResultNeg2AnyErrOwn]
            refine Entails.trans (by sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 240#64) (by bv_omega)]; exact Entails.rfl) ?_
            open_ex3 w1 bsTail1 Herr1, ⟨hw1_ne, htail1_len, hreloc1⟩
            rw [show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega]
            prog_steps_block
            have hcmn1 : w1 + 2#64 ≠ 0#64 := fun h => hw1_ne (by unfold resultOkNeg2Word; bv_omega)
            prog_branch_true by simp [hcmn1]
            apply wp_blk17_dir_err (bsTail := bsTail1) (pa := p2 - DECIMAL_PHYS - DIR_GET_PHYS)
              (sa := s2 - DECIMAL_SLOTS - DIR_GET_SLOTS) htail1_len hcapD1_ne hleD1 h63D1 hneD1
            · sep_frame; exact Entails.rfl
            · intro bs16 bs32 h16 h32
              refine Entails.trans (by
                have hmem := m.Heap_mono (phys := p2 - DECIMAL_PHYS - DIR_GET_PHYS) (slots := s2 - DECIMAL_SLOTS - DIR_GET_SLOTS)
                  (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
                  (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))
                  (by omega) (by omega)
                have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗ ptsTo (sretPtr + 16#64) .full bsTail1 ∗ Herr1) ⊢
                    SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
                  have hrel := hreloc1 (sretPtr + 8#64) (by bv_omega)
                  unfold ptsToU64 at hrel
                  rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at hrel
                  exact hrel
                have hopt_none : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none := by
                  unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hLr]
                have hres := pack_spk_err_bs m.Block sretPtr _ hopt_none hsret88 h16 h32
                have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
                    AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
                    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
                  unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
                sep_rw [hmem, hspe, hres, hbox]; exact Entails.rfl) ?_
              dsimp only [kpkPollPost, Bridges.matchGprList]
              refine kpk_reclaim_336 hab ?_
              prog_reclaim
              sep_cancel
          | some bs1 =>
            dsimp only [ResultNeg2AnyErrOwn]
            open_ex1 pad16_1, ⟨_, _, hpad1⟩
            rw [show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
              show (ab 0 + 240#64) + 32#64 = ab 0 + 272#64 by bv_omega]
            unfold RustVecU8Own
            open_ex2 capB1 bufB1, ⟨_, hleB1, h63B1, hneB1, hbufB1⟩
            rw [show ab 0 + 248#64 + 8#64 = ab 0 + 256#64 by bv_omega,
              show ab 0 + 248#64 + 16#64 = ab 0 + 264#64 by bv_omega]
            prog_steps_block
            prog_branch_false by unfold resultOkNeg2Word; decide
            prog_steps_block
            cases bs1 with
            | nil =>
              prog_branch_true by decide
              have hopt_none : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none := by
                unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hLr]
              apply wp_blk24_lr_empty (p4 := p2 - DECIMAL_PHYS - DIR_GET_PHYS) (s4 := s2 - DECIMAL_SLOTS - DIR_GET_SLOTS)
                hsret88 hpin hab hopt_none hcapD1_ne hleD1 h63D1 hneD1 h63B1 hneB1
                (by omega) (by omega) hq64 hq80 hq96 hq112 hq128 hq144 hq192 hq208 hq224 hpad1
              simp only [List.length_nil, Nat.sub_zero, ↓reduceIte]
              sep_frame
            | cons b1 bs1 =>
              have hcapB1_ne : capB1 ≠ 0 := by simp at hleB1; omega
              simp only [hcapB1_ne, ↓reduceIte]
              have hlenB1_ne : BitVec.ofNat 64 (b1 :: bs1).length ≠ 0#64 := fun h => by
                have h0 := (ofNat64_eq_zero_iff (n := (b1 :: bs1).length) (by simp at hleB1 ⊢; omega)).mp (by simpa using h)
                simp at h0
              prog_branch_false by simpa using hlenB1_ne
              apply wp_blk15_lr_deser (p4 := p2 - DECIMAL_PHYS - DIR_GET_PHYS) (s4 := s2 - DECIMAL_SLOTS - DIR_GET_SLOTS)
                hsret88 hpin hab hOt hLr hvr1 hsb1 hcapD1_ne hleD1 h63D1 hneD1
                hleB1 h63B1 hneB1 hbufB1 (by omega) (by omega) hp2_end hs2_end
                hq64 hq80 hq96 hq112 hq128 hq144 hq192 hq208 hq224 hpad1
              sep_frame
        · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
          exact pure_sepConj_elim_left False.elim
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem wp_blk3_ot_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 bufD bufB0 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail capD capB0 p2 s2 : Nat}
    {b0 : BitVec 8} {bs0 pad16_0 : List (BitVec 8)} {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0))
    (hvr0 : DirValidRead tree dirBytes0 ch0 (decimalBytes id.toNat))
    (hsb0 : SpkFileBounded tree.entries dirBytes0 ch0 (decimalBytes id.toNat))
    (hcapD_ne : capD ≠ 0) (hleD : (decimalBytes id.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hleB0 : (b0 :: bs0).length ≤ capB0) (h63B0 : capB0 < 2 ^ 63) (hneB0 : bufB0 ≠ 0#64) (hbufB0 : bufB0.toNat + capB0 ≤ 2 ^ 64)
    (hp2_dec : DECODE_SPK_PHYS ≤ p2) (hs2_dec : DECODE_SPK_SLOTS ≤ s2)
    (hp2_end : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p2 - DECODE_SPK_PHYS)
    (hs2_end : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s2 - DECODE_SPK_SLOTS)
    (hpad0 : pad16_0.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 16 ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB0) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB0 ∗ ptsToU64 (ab 0 + 264#64) .full (BitVec.ofNat 64 (b0 :: bs0).length) ∗
      ptsTo (ab 0 + 272#64) .full pad16_0 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsTo bufB0 .full (b0 :: bs0) ∗
      ptsToUninit (bufB0 + BitVec.ofNat 64 (b0 :: bs0).length) (capB0 - (b0 :: bs0).length) ∗
      m.Block bufB0 capB0 ∗
      ptsTo bufD .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD - (decimalBytes id.toNat).length) ∗
      m.Block bufD capD ∗ ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p2 s2) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        3
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD, Val.int .w64 bufB0, Val.int .w64 selfPtr,
         Val.int .w64 (BitVec.zeroExtend 64 id), Val.int .w64 (ab 0 + 240#64),
         Val.int .w64 (BitVec.ofNat 64 capB0), Val.int .w64 (BitVec.ofNat 64 (b0 :: bs0).length)] := by
  refine Entails.trans hPre ?_
  have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
  have h240_88 : (ab 0 + 240#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
  unfold getKpkPollBlk
  prog_steps_block
  refine elim_bupd_wp_call
    (bupd_reset_dir_get_slot (ab 0 + 240#64) resultOkNeg2Word (BitVec.ofNat 64 capB0) bufB0
      (BitVec.ofNat 64 (b0 :: bs0).length) pad16_0 40 hpad0 (by decide))
    (by sep_frame; exact Entails.rfl) ?_
  have hDecK0 : (getKpkPollExt m).calls 2 3 (abiToV4Gpr 3 3 0
      (decodeKyberPreKeySpec m (ab 0 + 240#64) bufB0 .full (b0 :: bs0) p2 s2)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 240#64, bufB0, .full, b0 :: bs0, p2, s2, nofun, rfl⟩))
  prog_ext_call hDecK0
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decodeKyberPreKeySpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    have hlen_cap0 := StoresSessionPreKey1.dirGetOpt_length_le_file_cap hvr0 hOt
    have hspk0 := hsb0 (b0 :: bs0) hOt
    apply entails_sep_pure_l ⟨rfl, rfl, rfl, h240_88, by omega, hlen_cap0, hspk0, hp2_dec, hs2_dec⟩
    sep_frame; exact Entails.rfl
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decodeKyberPreKeySpec, regsOfGprList,
        Bridges.matchGprList, List.reverse_nil, List.nil_append]
      cases hDec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) with
      | error err0 =>
        dsimp only [KyberPreKeyResultOwn]
        open_ex1 pad32_0, ⟨_, hpad32_0⟩
        refine Entails.trans (by
          sep_rw [StoresSessionPreKey2.speOwn_to_any (ptr := ab 0 + 240#64 + 8#64)]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 240#64 + 8#64) (by bv_omega)]
          exact Entails.rfl) ?_
        open_ex3 wE0 bsTailE0 HerrE0, ⟨hwE0_ne, htailE0_len, hrelocE0⟩
        rw [show ab 0 + 240#64 + 8#64 = ab 0 + 248#64 by bv_omega,
          show (ab 0 + 248#64) + 8#64 = ab 0 + 256#64 by bv_omega]
        prog_steps_block
        prog_branch_true by unfold vecNoneNicheWord; decide
        prog_steps_block
        apply wp_blk19_deser_err (bsTailE := bsTailE0) (pa := p2 - DECODE_SPK_PHYS) (sa := s2 - DECODE_SPK_SLOTS)
          htailE0_len hcapB0_ne hleB0 h63B0 hneB0 hcapD_ne hleD h63D hneD
        · unfold ptsToU64; sep_frame; exact Entails.rfl
        · intro bs16 bs32 h16 h32
          refine Entails.trans (by
            have hmem := m.Heap_mono (phys := p2 - DECODE_SPK_PHYS) (slots := s2 - DECODE_SPK_SLOTS)
              (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
              (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)) hp2_end hs2_end
            have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 wE0) ∗ ptsTo (sretPtr + 16#64) .full bsTailE0 ∗ HerrE0) ⊢
                SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
              have hrel := hrelocE0 (sretPtr + 8#64) (by bv_omega)
              unfold ptsToU64 at hrel
              rw [show (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 by bv_omega] at hrel
              exact hrel
            have hopt_none : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none := by
              unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hDec0]
            have hres := pack_spk_err_bs m.Block sretPtr _ hopt_none hsret88 h16 h32
            have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
                AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
                BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
              unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
            sep_rw [hmem, hspe, hres, hbox]; exact Entails.rfl) ?_
          dsimp only [kpkPollPost, Bridges.matchGprList]
          refine kpk_reclaim_336 hab ?_
          prog_reclaim
          sep_cancel
      | ok rec0 =>
        dsimp only [KyberPreKeyResultOwn]
        refine Entails.trans (by
          sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec0.signedPreKey (ab 0 + 240#64) h240_88]
          exact Entails.rfl) ?_
        open_ex3 wK0 bsTailK0 Hspk0, ⟨hwK0_ne, htailK0_len, hrelocK0⟩
        rw [show ab 0 + 240#64 + 8#64 = ab 0 + 248#64 by bv_omega,
          ptsTo_split80_at (ab 0 + 248#64) (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64)
            (ab 0 + 280#64) (ab 0 + 296#64) (ab 0 + 312#64) htailK0_len]
        prog_steps_block
        have hcmnK0 : wK0 + 1#64 ≠ 0#64 := fun h => hwK0_ne (by unfold vecNoneNicheWord; bv_omega)
        prog_branch_false by simp [hcmnK0]
        prog_steps_block
        prog_steps_block
        prog_branch_false by simp [hcmnK0]
        simp only [encode_w128]
        apply wp_blk7_ok (bsTail := bsTailK0) (pa := p2 - DECODE_SPK_PHYS) (sa := s2 - DECODE_SPK_SLOTS)
          htailK0_len hcapB0_ne hleB0 h63B0 hneB0 hcapD_ne hleD h63D hneD
        · sep_frame; exact Entails.rfl
        · refine Entails.trans (by
            have hmem := m.Heap_mono (phys := p2 - DECODE_SPK_PHYS) (slots := s2 - DECODE_SPK_SLOTS)
              (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
              (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)) hp2_end hs2_end
            have hres : (ptsTo sretPtr .full (leBytes64 wK0) ∗ ptsTo (sretPtr + 8#64) .full bsTailK0 ∗ Hspk0) ⊢
                PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) := by
              unfold getKyberPreKeyOpt; dsimp only; rw [hOt]; dsimp only; rw [hDec0]
              dsimp only [PollReadySignedPreKeyResultOwn]
              exact hrelocK0 sretPtr hsret88
            have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
                AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16) ⊢
                BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 := by
              unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left hpin Entails.rfl
            sep_rw [hmem, hres, hbox]; exact Entails.rfl) ?_
          dsimp only [kpkPollPost, Bridges.matchGprList]
          refine kpk_reclaim_336 hab ?_
          prog_reclaim
          sep_cancel
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem val_int_w64_eq {v : Val} (h : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> simp [Val.ty] at h; exact ⟨x, rfl⟩
  | _ => simp [Val.ty] at h

private theorem wp_blk11_free_d_to_lr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 bufD bufB0 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail capD capB0 p2 s2 : Nat}
    {w8 w2 w3 w4 : BitVec 64} {q112 q128 q144 pad16_0 : List (BitVec 8)} {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64) (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat))
    (hsb1 : SpkFileBounded tree.entries dirBytes1 ch1 (decimalBytes id.toNat))
    (hcapD_ne : capD ≠ 0) (hleD : (decimalBytes id.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hp2_dec : DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ p2)
    (hs2_dec : DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ s2)
    (hp2_end : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p2 - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS)
    (hs2_end : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s2 - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS)
    (hq112 : q112.length = 16) (hq128 : q128.length = 16) (hq144 : q144.length = 16) (hpad0 : pad16_0.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (ab 0 + 8#64) .full w8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsTo (ab 0 + 64#64) .full q112 ∗ ptsTo (ab 0 + 80#64) .full q128 ∗ ptsTo (ab 0 + 96#64) .full q144 ∗
      ptsTo (ab 0 + 112#64) .full q112 ∗ ptsTo (ab 0 + 128#64) .full q128 ∗ ptsTo (ab 0 + 144#64) .full q144 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsTo (ab 0 + 192#64) .full q112 ∗ ptsTo (ab 0 + 208#64) .full q128 ∗ ptsTo (ab 0 + 224#64) .full q144 ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB0) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB0 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
      ptsTo (ab 0 + 272#64) .full pad16_0 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      ptsTo bufD .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD - (decimalBytes id.toNat).length) ∗
      m.Block bufD capD ∗ ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p2 s2) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        11
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD, Val.int .w64 selfPtr, Val.int .w64 (BitVec.zeroExtend 64 id),
         Val.int .w64 w2, Val.int .w64 w3, Val.int .w64 w4] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  have hcapD_64 : BitVec.ofNat 64 capD ≠ 0#64 := fun h => hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
  prog_branch_false by simp [hcapD_64]
  prog_steps_block
  have hFreeD : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩))
  have hResetBoth : (ptsTo bufD .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD - (decimalBytes id.toNat).length) ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB0) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB0 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
      ptsTo (ab 0 + 272#64) .full pad16_0) ⊢
      |==> (ptsToUninit bufD capD ∗ ptsToUninit (ab 0 + 168#64) 24 ∗ ptsToUninit (ab 0 + 240#64) 48) := by
    have h1 := bupd_forget_vec_data bufD capD (decimalBytes id.toNat) hleD (by omega)
    have h2 := bupd_forget_vecHdr24 (ab 0 + 168#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 (decimalBytes id.toNat).length)
    rw [show (ab 0 + 168#64) + 8#64 = ab 0 + 176#64 by bv_omega,
      show (ab 0 + 168#64) + 16#64 = ab 0 + 184#64 by bv_omega] at h2
    have h3 := bupd_reset_dir_get_slot (ab 0 + 240#64) resultOkNeg2Word (BitVec.ofNat 64 capB0) bufB0 0#64 pad16_0 0 hpad0 (by decide)
    rw [show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
      show (ab 0 + 240#64) + 16#64 = ab 0 + 256#64 by bv_omega,
      show (ab 0 + 240#64) + 24#64 = ab 0 + 264#64 by bv_omega,
      show (ab 0 + 240#64) + 32#64 = ab 0 + 272#64 by bv_omega,
      AtomSep.ptsToUninit_zero] at h3
    have h3' : (ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB0) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB0 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
      ptsTo (ab 0 + 272#64) .full pad16_0) ⊢ |==> ptsToUninit (ab 0 + 240#64) 48 :=
      Entails.trans (by sep_perm) h3
    refine Entails.trans (by sep_perm) (AtomSep.bupd_pair h1 (AtomSep.bupd_pair h2 h3'))
  refine elim_bupd_wp_call hResetBoth (by sep_frame; exact Entails.rfl) ?_
  prog_ext_call hFreeD
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, hneD⟩
    sep_frame; exact Entails.rfl
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
        Bridges.matchGprList, List.reverse_nil, List.nil_append]
      simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
      apply wp_blk13_lr (p2 := p2) (s2 := s2) hsret88 hp1 hpin hab hOt hvr1 hsb1
        hp2_dec hs2_dec hp2_end hs2_end hq112 hq128 hq144 hq112 hq128 hq144 hq112 hq128 hq144
      sep_frame
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem wp_blk5_ot_empty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64}
    {sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 bufD bufB0 : BitVec 64}
    {dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac} {tree : FsTree}
    {dirBytes0 dirBytes1 : List (BitVec 8)} {ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))}
    {id : BitVec 32} {physAvail slotsAvail capD capB0 p2 s2 : Nat}
    {pad16_0 : List (BitVec 8)} {P : SepProp}
    (hsret88 : sretPtr.toNat + 88 ≤ 2 ^ 64) (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hpin : pinBoxPtr ≠ 0#64 ∧ pinBoxPtr.toNat % 8 = 0 ∧ pinBoxPtr.toNat + 16 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 336 ≤ 2 ^ 64)
    (hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat))
    (hsb1 : SpkFileBounded tree.entries dirBytes1 ch1 (decimalBytes id.toNat))
    (hcapD_ne : capD ≠ 0) (hleD : (decimalBytes id.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (h63B0 : capB0 < 2 ^ 63) (hneB0 : bufB0 ≠ 0#64)
    (hp2_dec : DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ p2)
    (hs2_dec : DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ s2)
    (hp2_end : physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS) ≤ p2 - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS)
    (hs2_end : slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS) ≤ s2 - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS)
    (hpad0 : pad16_0.length = 16)
    (hPre : P ⊢
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
      ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
      ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
      ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 16 ∗ ptsToUninit (ab 0 + 144#64) 16 ∗
      ptsToUninit (ab 0 + 160#64) 8 ∗
      ptsToU64 (ab 0 + 168#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 176#64) .full bufD ∗
      ptsToU64 (ab 0 + 184#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToUninit (ab 0 + 192#64) 16 ∗ ptsToUninit (ab 0 + 208#64) 16 ∗ ptsToUninit (ab 0 + 224#64) 16 ∗
      ptsToU64 (ab 0 + 240#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 248#64) .full (BitVec.ofNat 64 capB0) ∗
      ptsToU64 (ab 0 + 256#64) .full bufB0 ∗ ptsToU64 (ab 0 + 264#64) .full 0#64 ∗
      ptsTo (ab 0 + 272#64) .full pad16_0 ∗ ptsToUninit (ab 0 + 288#64) 40 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗
      (if capB0 = 0 then AtomSep.emp else ptsTo bufB0 .full [] ∗ ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0) ∗
      ptsTo bufD .full (decimalBytes id.toNat) ∗
      ptsToUninit (bufD + BitVec.ofNat 64 (decimalBytes id.toNat).length) (capD - (decimalBytes id.toNat).length) ∗
      m.Block bufD capD ∗ ptsToUninit sretPtr 88 ∗
      ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
      AtomSep.ptsToU8 (pinBoxPtr + 12#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 13#64) 3 ∗ m.Block pinBoxPtr 16 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p2 s2) :
    P ⊢
      getKpkPollBlk m ab
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        (kpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail ab)
        5
        [Val.int .w64 (ab 0 + 336#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 bufD, Val.int .w64 bufB0, Val.int .w64 selfPtr,
         Val.int .w64 (BitVec.zeroExtend 64 id), Val.int .w64 (ab 0 + 240#64),
         Val.int .w64 (BitVec.ofNat 64 capB0)] := by
  refine Entails.trans hPre ?_
  unfold getKpkPollBlk
  prog_steps_block
  prog_steps_block
  rename_i w1 w2 w3 w4 w5 w6 q128 hq128 q144 hq144 q112 hq112
  rcases val_int_w64_eq w2 with ⟨v1, rfl⟩
  rcases val_int_w64_eq w4 with ⟨v3, rfl⟩
  rcases val_int_w64_eq w6 with ⟨v5, rfl⟩
  prog_branch_true by decide
  prog_steps_block
  rw [val_encode_decode_w128 hq112, val_encode_decode_w128 hq128, val_encode_decode_w128 hq144]
  simp only [encode_w64]
  by_cases hcapB0 : capB0 = 0
  · subst hcapB0
    simp only [↓reduceIte]
    prog_branch_true by decide
    apply wp_blk11_free_d_to_lr (bufB0 := bufB0) (w8 := v5) (p2 := p2) (s2 := s2) hsret88 hp1 hpin hab hOt hvr1 hsb1
      hcapD_ne hleD h63D hneD hp2_dec hs2_dec hp2_end hs2_end hq112 hq128 hq144 hpad0
    unfold ptsToU64; sep_cancel
  · simp only [hcapB0, ↓reduceIte]
    have hcapB0_64 : BitVec.ofNat 64 capB0 ≠ 0#64 := fun h => hcapB0 ((ofNat64_eq_zero_iff (by omega)).mp (by simp [h]))
    prog_branch_false by simp [hcapB0_64]
    prog_steps_block
    have hFreeB0 : (getKpkPollExt m).calls 3 3 (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB0 capB0 p2 s2 m.freeStackNeed)) :=
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, bufB0, capB0, p2, s2, rfl⟩))
    refine elim_bupd_wp_call (bupd_forget_vec_data bufB0 capB0 [] (Nat.zero_le _) (by omega))
      (by simp only [List.length_nil, Nat.sub_zero]; sep_frame; exact Entails.rfl) ?_
    prog_ext_call hFreeB0
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l ⟨rfl, hneB0⟩
      sep_frame; exact Entails.rfl
    · intro rets
      rcases rets with _ | ⟨_, _⟩
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
          Bridges.matchGprList, List.reverse_nil, List.nil_append]
        simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
        apply wp_blk11_free_d_to_lr (bufB0 := bufB0) (w8 := v5) (p2 := p2) (s2 := s2) hsret88 hp1 hpin hab hOt hvr1 hsb1
          hcapD_ne hleD h63D hneD hp2_dec hs2_dec hp2_end hs2_end hq112 hq128 hq144 hpad0
        unfold ptsToU64; sep_cancel
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
        exact pure_sepConj_elim_left False.elim

theorem kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
        tree dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hLinked := getKpkPoll_hLinked hpl hctx hext hintra
  let nm := decimalBytes id.toNat
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [pin] =>
      ⌜sret = sretPtr ∧ pin = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
        pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
        DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 nm ∧
        SpkFileBounded tree.entries dirBytes0 ch0 nm ∧ SpkFileBounded tree.entries dirBytes1 ch1 nm ∧
        2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
        2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))
  have hAddrEntry : pl.atomAddr getKyberPreKeyPollAtom.id = (getKpkPollExt m).symAddr getKpkPollSym := rfl
  rw [hAddrEntry]
  refine abiCallOk_of_wpProgCall_sret_first (sym := getKpkPollSym) (ccId := 0) (cc := cliStoresGetKpkPoll_cc)
    (nArgs := 1) (tp := 0#64) hLinked (by dsimp only [getKpkPollExt]; decide)
    (by change 432 + getKpkPollMaxCalleeStack m ≤ _
        dsimp only [getKpkPollMaxCalleeStack, getKyberPreKeyPollSpec]
        simp only [show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
    preFn postFn
    (fun rb => by dsimp only [getKyberPreKeyPollSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [getKyberPreKeyPollSpec, postFn]; exact Entails.rfl)
    ?_
  intro sret xs hxs
  match xs, hxs with
  | [pin], _ =>
    dsimp only [preFn]
    rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hPre => ?_
    rcases hPre with ⟨hsretEq, hpinEq, hsret88, hself80, hp0, hp1,
      hvr0, hvr1, hsb0, hsb1, hphys, hslots⟩
    subst hsretEq hpinEq
    unfold BoxedFuture16IdOwn
    open_pure ⟨hpin_ne, hpin_al, hpin_bnd⟩
    prog_inline; intro ab _; dsimp only
    prog_alloca_split (ab 0) into [8, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 24, 16, 16, 16, 48, 40, 8]
    simp only [sepConj_pure_r]
    refine pure_sepConj_elim_left fun habBnd => ?_
    have habBnd' : (ab 0).toNat + 336 ≤ 2 ^ 64 := habBnd
    have h168_24 : (ab 0 + 168#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
    have h240_88 : (ab 0 + 240#64).toNat + 88 ≤ 2 ^ 64 := by bv_omega
    prog_steps_block
    prog_steps_block
    have hDec1 : (getKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 168#64) id physAvail slotsAvail)) :=
      Or.inl ⟨rfl, rfl, ab 0 + 168#64, id, physAvail, slotsAvail, rfl⟩
    prog_ext_call! hDec1 => _
    · exact ⟨rfl, by bv_omega, h168_24, by omega, by omega⟩
    unfold RustVecU8Own
    open_ex2 capD bufD, ⟨h168_bnd, hleD, h63D, hneD, hbufD_bnd⟩
    have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
    simp only [hcapD_ne, ↓reduceIte]
    rw [show ab 0 + 168#64 + 8#64 = ab 0 + 176#64 by bv_omega,
        show ab 0 + 168#64 + 16#64 = ab 0 + 184#64 by bv_omega]
    prog_steps_block
    have hGet0 : (getKpkPollExt m).calls 1 2 (abiToV4Gpr 2 4 0
        (dirGetSpec m (ab 0 + 240#64) selfPtr pathPtr0 bufD dqOt dqPath0 .full dqFs tree dirBytes0 ch0
          (decimalBytes id.toNat) (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS))) :=
      Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 240#64, selfPtr, pathPtr0, bufD, dqOt, dqPath0, .full, dqFs,
        tree, dirBytes0, ch0, decimalBytes id.toNat, physAvail - DECIMAL_PHYS, slotsAvail - DECIMAL_SLOTS, rfl⟩)
    prog_ext_call hGet0
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l ⟨rfl, rfl, rfl, rfl, by bv_omega, hp0, by omega, hvr0, by omega, by omega⟩
      sep_frame; exact Entails.rfl
    · intro rets
      rcases rets with _ | ⟨_, _⟩
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
          List.reverse_nil, List.nil_append]
        cases hOt : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) with
        | none =>
          dsimp only [ResultNeg2AnyErrOwn]
          refine Entails.trans (by sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 240#64) (by bv_omega)]; exact Entails.rfl) ?_
          open_ex3 w0 bsTail0 Herr0, ⟨hw0_ne, htail0_len, hreloc0⟩
          rw [show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
            ptsTo_split40_at (ab 0 + 248#64) (ab 0 + 256#64) (ab 0 + 264#64) (ab 0 + 272#64) htail0_len]
          prog_steps_block
          have hcmn0 : w0 + 2#64 ≠ 0#64 := fun h => hw0_ne (by unfold resultOkNeg2Word; bv_omega)
          prog_branch
          prog_steps_block
          simp only [encode_w128]
          apply wp_blk21_free_d_uninit (pa := physAvail - DECIMAL_PHYS - DIR_GET_PHYS)
            (sa := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS)
            (bs48 := leBytes128 (word128OfBytesLE (bsTail0.drop 24) 0)) rfl
            hcapD_ne hleD h63D hneD
          · sep_frame; exact Entails.rfl
          · intro bs16 bs32 h16 h32
            refine Entails.trans (by
              have hmem := m.Heap_mono (phys := physAvail - DECIMAL_PHYS - DIR_GET_PHYS)
                (slots := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS)
                (phys' := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
                (slots' := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))
                (by omega) (by omega)
              have hspe : (ptsTo (sret + 8#64) .full (leBytes64 w0) ∗
                  ptsTo (sret + 16#64) .full (leBytes64 (word64OfBytesLE bsTail0 0)) ∗
                  ptsTo (sret + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail0.drop 8) 0)) ∗
                  ptsTo (sret + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail0.drop 16) 0)) ∗
                  ptsTo (sret + 40#64) .full (leBytes128 (word128OfBytesLE (bsTail0.drop 24) 0)) ∗ Herr0) ⊢
                  SignalProtocolErrorAnyOwn m.Block (sret + 8#64) .full := by
                sep_rw [fuse_split40_sret16 sret htail0_len]
                have hrel := hreloc0 (sret + 8#64) (by bv_omega)
                unfold ptsToU64 at hrel
                rw [show (sret + 8#64) + 8#64 = sret + 16#64 by bv_omega] at hrel
                sep_rw [hrel]; exact Entails.rfl
              have hopt_none : getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id = none := by
                unfold getKyberPreKeyOpt; dsimp only; rw [hOt]
              have hres : (ptsTo sret .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn m.Block (sret + 8#64) .full ∗
                  ptsTo (sret + 56#64) .full bs16 ∗ ptsTo (sret + 72#64) .full bs32) ⊢
                  PollReadySignedPreKeyResultOwn m.Block sret (getKyberPreKeyOpt tree.entries dirBytes0 dirBytes1 ch0 ch1 id) :=
                pack_spk_err_bs m.Block sret _ hopt_none hsret88 h16 h32
              have hbox : (ptsToU64 pin .full selfPtr ∗ ptsToU32 (pin + 8#64) .full id ∗
                  AtomSep.ptsToU8 (pin + 12#64) .full 1#8 ∗ ptsToUninit (pin + 13#64) 3 ∗ m.Block pin 16) ⊢
                  BoxedFuture16IdOwn m.Block pin selfPtr id 1#8 := by
                unfold BoxedFuture16IdOwn; exact pure_sepConj_intro_left ⟨hpin_ne, hpin_al, hpin_bnd⟩ Entails.rfl
              sep_rw [hmem, hspe, hres, hbox]; exact Entails.rfl) ?_
            dsimp only [Bridges.matchGprList, postFn]
            prog_reclaim
            sep_cancel
        | some bs0 =>
          dsimp only [ResultNeg2AnyErrOwn]
          open_ex1 pad16_0, ⟨_, _, hpad0⟩
          rw [show (ab 0 + 240#64) + 8#64 = ab 0 + 248#64 by bv_omega,
            show (ab 0 + 240#64) + 32#64 = ab 0 + 272#64 by bv_omega]
          unfold RustVecU8Own
          open_ex2 capB0 bufB0, ⟨_, hleB0, h63B0, hneB0, hbufB0⟩
          rw [show ab 0 + 248#64 + 8#64 = ab 0 + 256#64 by bv_omega,
            show ab 0 + 248#64 + 16#64 = ab 0 + 264#64 by bv_omega]
          prog_steps_block
          prog_branch_false by unfold resultOkNeg2Word; decide
          prog_steps_block
          cases bs0 with
          | nil =>
            prog_branch_true by decide
            apply wp_blk5_ot_empty (physAvail := physAvail) (slotsAvail := slotsAvail)
              (p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS) (s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS)
              hsret88 hp1 ⟨hpin_ne, hpin_al, hpin_bnd⟩ habBnd' hOt hvr1 hsb1
              hcapD_ne hleD h63D hneD h63B0 hneB0
              (by omega) (by omega) (by omega) (by omega) hpad0
            simp only [List.length_nil, Nat.sub_zero, ↓reduceIte]
            sep_cancel
          | cons b0 bs0 =>
            have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
            simp only [hcapB0_ne, ↓reduceIte]
            have hlenB0_ne : BitVec.ofNat 64 (b0 :: bs0).length ≠ 0#64 := fun h => by
              have h0 := (ofNat64_eq_zero_iff (n := (b0 :: bs0).length) (by simp at hleB0 ⊢; omega)).mp (by simpa using h)
              simp at h0
            prog_branch_false by simpa using hlenB0_ne
            apply wp_blk3_ot_deser (physAvail := physAvail) (slotsAvail := slotsAvail)
              (p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS) (s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS)
              hsret88 ⟨hpin_ne, hpin_al, hpin_bnd⟩ habBnd' hOt hvr0 hsb0
              hcapD_ne hleD h63D hneD hleB0 h63B0 hneB0 hbufB0
              (by omega) (by omega) (by omega) (by omega) hpad0
            sep_cancel
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, Bridges.matchGprList]
        exact pure_sepConj_elim_left False.elim

end LibsignalBinary.Proofs.Cli.StoresKyber2
