/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `OneTimePreKeyFiles::get_pre_key` & `SignedPreKeyFiles::get_signed_pre_key` Poll Proofs (`Cli.StoresSessionPreKey4`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::get_pre_key::{closure#0}` and
`SignedPreKeyFiles::get_signed_pre_key::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_left bupd_intro bupd_mono bupd_trans bupd_frame_r sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.RecordCodecs (PreKeyRecord SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  DECODE_SPK_PHYS DECODE_SPK_SLOTS DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded
  PreKeyRecordResultOwn PollReadyPreKeyResultOwn PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn
  decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16
  decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (preKeyRecordDeserializeSpec_frameX16
  preKeyRecordDeserializeSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (getPreKeyPollAtom getSignedPreKeyPollAtom
  mov_w_id dirGetOpt_length_le_file_cap headRelocatable_speAnyOwn headRelocatable_preKeyRecordOwn
  headRelocatable_signedPreKeyRecordStructureOwn dropGlueSpeCopyWordSpec_frameX16
  dropGlueSpeCopyWordSpec_frameX30 cli_drop_glue_spe_copy_word_ok)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40 ptsTo_split48 ptsTo_split80
  speOwn_to_any spe_copy_tag_own reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot
  cmn_neg2_ne cmn_neg1_ne)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  decimalSpec_frameX16 decimalSpec_frameX30
  decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30
  preKeyRecordDeserializeSpec_frameX16 preKeyRecordDeserializeSpec_frameX30
  dropGlueSpeCopyWordSpec_frameX16 dropGlueSpeCopyWordSpec_frameX30

private #derive_code_word_tree
  LibsignalBinary.Generated.Cli.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore11get_pre_key0B9Atom
  LibsignalBinary.Generated.Cli.rNCNvXs6_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_17SignedPreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits17SignedPreKeyStore18get_signed_pre_key0B9Atom

/-! ## 0. Opaque Budget, `bupd`, SIMD, & Word Splitting Helpers -/

private theorem bud_d {a d g k : Nat} (h : d + g + k ≤ a) : d ≤ a := by omega
private theorem bud_g {a d g k : Nat} (h : d + g + k ≤ a) : g ≤ a - d := by omega
private theorem bud_k {a d g k : Nat} (h : d + g + k ≤ a) : k ≤ a - d - g := by omega
private theorem bud_p2_end {a d g k : Nat} : a - (d + g + k) ≤ a - d - g := by omega
private theorem bud_p2k_eq {a d g k : Nat} : a - d - g - k = a - (d + g + k) := by omega

private theorem bupd_sep {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) : A ∗ B ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2)
    (Entails.trans (bupd_frame_r C (|==> D))
      (Entails.trans (bupd_mono (Entails.trans ((by sep_perm) : C ∗ (|==> D) ⊢ (|==> D) ∗ C)
        (Entails.trans (bupd_frame_r D C) (bupd_mono (by sep_perm)))))
        (Entails.of_eq (bupd_trans (C ∗ D)))))

private theorem u64_to_uninit (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 :=
  ptsTo_uninit_of_full a (leBytes64 v)

private theorem u128_to_uninit (a : BitVec 64) (v : BitVec 128) : ptsToU128 a .full v ⊢ |==> ptsToUninit a 16 :=
  ptsTo_uninit_of_full a (leBytes128 v)

private theorem pts_to_uninit_len {a : BitVec 64} {bs : List (BitVec 8)} {n : Nat} (h : bs.length = n) :
    ptsTo a .full bs ⊢ |==> ptsToUninit a n :=
  h ▸ ptsTo_uninit_of_full a bs

private def SimdCsEq (a b : MachineRegs) : Prop := CalleeSavedPreserved { b with simd := a.simd } b

private theorem simdCsEq_of_csp {a b c d e : MachineRegs} (h1 : SimdCsEq a b) (h2 : CalleeSavedPreserved c d)
    (hb8 : c.simd.v8.truncate 64 = b.simd.v8.truncate 64 := by rfl)
    (hb9 : c.simd.v9.truncate 64 = b.simd.v9.truncate 64 := by rfl)
    (hb10 : c.simd.v10.truncate 64 = b.simd.v10.truncate 64 := by rfl)
    (hb11 : c.simd.v11.truncate 64 = b.simd.v11.truncate 64 := by rfl)
    (hb12 : c.simd.v12.truncate 64 = b.simd.v12.truncate 64 := by rfl)
    (hb13 : c.simd.v13.truncate 64 = b.simd.v13.truncate 64 := by rfl)
    (hb14 : c.simd.v14.truncate 64 = b.simd.v14.truncate 64 := by rfl)
    (hb15 : c.simd.v15.truncate 64 = b.simd.v15.truncate 64 := by rfl)
    (he8 : e.simd.v8.truncate 64 = d.simd.v8.truncate 64 := by rfl)
    (he9 : e.simd.v9.truncate 64 = d.simd.v9.truncate 64 := by rfl)
    (he10 : e.simd.v10.truncate 64 = d.simd.v10.truncate 64 := by rfl)
    (he11 : e.simd.v11.truncate 64 = d.simd.v11.truncate 64 := by rfl)
    (he12 : e.simd.v12.truncate 64 = d.simd.v12.truncate 64 := by rfl)
    (he13 : e.simd.v13.truncate 64 = d.simd.v13.truncate 64 := by rfl)
    (he14 : e.simd.v14.truncate 64 = d.simd.v14.truncate 64 := by rfl)
    (he15 : e.simd.v15.truncate 64 = d.simd.v15.truncate 64 := by rfl) : SimdCsEq a e :=
  { d8_eq := he8.trans (h2.d8_eq.trans (hb8.trans h1.d8_eq)), d9_eq := he9.trans (h2.d9_eq.trans (hb9.trans h1.d9_eq)),
    d10_eq := he10.trans (h2.d10_eq.trans (hb10.trans h1.d10_eq)), d11_eq := he11.trans (h2.d11_eq.trans (hb11.trans h1.d11_eq)),
    d12_eq := he12.trans (h2.d12_eq.trans (hb12.trans h1.d12_eq)), d13_eq := he13.trans (h2.d13_eq.trans (hb13.trans h1.d13_eq)),
    d14_eq := he14.trans (h2.d14_eq.trans (hb14.trans h1.d14_eq)), d15_eq := he15.trans (h2.d15_eq.trans (hb15.trans h1.d15_eq)) }

private theorem simdCsEq_mk {a b : MachineRegs}
    (h8 : b.simd.v8.truncate 64 = a.simd.v8.truncate 64) (h9 : b.simd.v9.truncate 64 = a.simd.v9.truncate 64)
    (h10 : b.simd.v10.truncate 64 = a.simd.v10.truncate 64) (h11 : b.simd.v11.truncate 64 = a.simd.v11.truncate 64)
    (h12 : b.simd.v12.truncate 64 = a.simd.v12.truncate 64) (h13 : b.simd.v13.truncate 64 = a.simd.v13.truncate 64)
    (h14 : b.simd.v14.truncate 64 = a.simd.v14.truncate 64) (h15 : b.simd.v15.truncate 64 = a.simd.v15.truncate 64) :
    SimdCsEq a b :=
  { d8_eq := h8, d9_eq := h9, d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13, d14_eq := h14, d15_eq := h15 }

local macro "close_simd_cs" : tactic => `(tactic| (
  repeat (any_goals cases ‹CalleeSavedPreserved _ _›)
  repeat (any_goals refine And.intro ?_ ?_)
  any_goals apply simdCsEq_mk
  all_goals (try dsimp +zetaDelta only at *; first | rfl | assumption | simp only [*])))

private theorem eq_regs_5 {r : MachineRegs} {x19v x20v x22v x27v x29v spv : BitVec 64}
    (h1 : r.x19 = x19v) (h2 : r.x20 = x20v) (h3 : r.x22 = x22v)
    (h4 : r.x27 = x27v) (h5 : r.x29 = x29v) (h6 : r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x22 := x22v, x27 := x27v, x29 := x29v, sp := spv } := by
  cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6]

private theorem eq_regs_deser {r : MachineRegs} {x19v x20v x22v x23v x24v x27v x29v spv : BitVec 64}
    (h1 : r.x19 = x19v) (h2 : r.x20 = x20v) (h3 : r.x22 = x22v) (h4 : r.x23 = x23v)
    (h5 : r.x24 = x24v) (h6 : r.x27 = x27v) (h7 : r.x29 = x29v) (h8 : r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x22 := x22v, x23 := x23v, x24 := x24v, x27 := x27v, x29 := x29v, sp := spv } := by
  cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem leBytes128_len (q : BitVec 128) : (leBytes128 q).length = 16 := rfl
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp
private theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes128; rfl
private theorem ldp128_pair_fst (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0 = a := by
  rw [readSlice_leBytes128_pair]; simp
private theorem ldp128_pair_snd (a b : BitVec 128) :
    word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16 = b := by
  rw [readSlice_leBytes128_pair]; simp

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
private theorem ptsTo_leBytes64_pair (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)
private theorem ptsTo_leBytes128_pair (p : BitVec 64) (a b : BitVec 128) :
    ptsTo p .full (leBytes128 a ++ leBytes128 b) = (ptsToU128 p .full a ∗ ptsToU128 (p + 16#64) .full b) := by
  unfold ptsToU128
  simpa using ptsTo_append_full p (leBytes128 a) (leBytes128 b) (by simp only [leBytes128_len]; decide)
private theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]
set_option hygiene false in
local macro "norm_epilogue" : tactic => `(tactic| (
  try simp only [ldp_pair_fst, ldp_pair_snd, ptsTo_leBytes64_pair, ptsTo_add_assoc, BitVec.reduceAdd]
  repeat rw [ldp128_pair_fst]; repeat rw [ldp128_pair_snd]))
private theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢ ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40
private theorem fuse_split48_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h48 := (ptsTo_split48 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h48
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h48; exact Entails.of_eq h48
private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗
      ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h80 := (ptsTo_split80 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h80
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h80; exact Entails.of_eq h80
private theorem fuse_40_sret8 (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 16#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 16#64) _ (leBytes128 q4) (hb (by simp)),
    show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 16#64) _ (leBytes64 w3) (hb (by simp)),
    show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 16#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm
private theorem fuse_32_sret56 (p : BitVec 64) {q0 q1 : BitVec 128} :
    (ptsTo (p + 56#64) .full (leBytes128 q0) ∗ ptsTo (p + 72#64) .full (leBytes128 q1)) ⊢
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1) := by
  rw [ptsTo_append_full (p + 56#64) (leBytes128 q0) (leBytes128 q1) (by simp only [leBytes128_len]; decide), leBytes128_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢

private theorem spe_copy_tag_40_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tag : Nat) (tagWord : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128}
    (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) (htag : tag = 13 ∨ tag = 14)
    (htw : speTagBaseWord + BitVec.ofNat 64 tag = tagWord) :
    (ptsTo (p + 8#64) .full (leBytes64 tagWord) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  subst htw; sep_rw [fuse_40_sret8 p]
  have hbs : (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4).length = 40 := by simp
  rcases htag with rfl | rfl
  · have h := spe_copy_tag_own block (p + 8#64) 13 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; sep_rw [h]; exact Entails.rfl
  · have h := spe_copy_tag_own block (p + 8#64) 14 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h; sep_rw [h]; exact Entails.rfl

private theorem pack_pk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option PreKeyRecord) (hopt : opt = none) (hp : p.toNat + 56 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full) ⊢
      PollReadyPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadyPreKeyResultOwn ptsToU64; exact pure_sepConj_intro_left hp (by sep_perm)
private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {q0 q1 : BitVec 128}
    (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1)) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (leBytes128 q0 ++ leBytes128 q1))
  exact pure_sepConj_intro_left ⟨hp, by simp⟩ (by sep_perm)

/-! ## 1. `OneTimePreKeyFiles::get_pre_key::{closure#0}` -/

@[expose] def getPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option PreKeyRecord :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => (PreKeyRecord.deserialize (b :: bs)).toOption
  | _ => none

@[expose] def getPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + codecPhys ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyPreKeyResultOwn m.Block sretPtr (getPreKeyOpt entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗
    ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + codecPhys))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots))

#derive_abi_frames getPreKeyPollSpec

private theorem uninit_32_of_2x16 (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16) ⊢ ptsToUninit a 32 := by
  have h : ptsToUninit a 32 = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16) :=
    ptsToUninit_add (addr := a) (m := 16) (n := 16) (by decide)
  exact Entails.of_eq h.symm

private theorem uninit_24_of_3x8 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) ⊢ ptsToUninit a 24 := by
  have h : ptsToUninit a 24 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) := by
    rw [ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 8) (by decide),
      show (a + 8#64) + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_u128_2 (a : BitVec 64) (q0 q1 : BitVec 128) :
    (ptsToU128 a .full q0 ∗ ptsToU128 (a + 16#64) .full q1) ⊢ |==> ptsToUninit a 32 :=
  Entails.trans (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _)) (bupd_mono (uninit_32_of_2x16 a))

private theorem bupd_u64_3 (a w0 w1 w2 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) ⊢
      |==> ptsToUninit a 24 :=
  Entails.trans (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (u64_to_uninit _ _)))
    (bupd_mono (uninit_24_of_3x8 a))

private theorem stack160_merge (spF : BitVec 64) :
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗ ptsToUninit (spF + 48#64) 8 ∗
      ptsToUninit (spF + 56#64) 24 ∗ ptsToUninit (spF + 80#64) 16 ∗ ptsToUninit (spF + 96#64) 8 ∗
      ptsToUninit (spF + 104#64) 56) ⊢ ptsToUninit spF 160 := by
  have h : ptsToUninit spF 160 =
      (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 32 ∗ ptsToUninit (spF + 48#64) 8 ∗
        ptsToUninit (spF + 56#64) 24 ∗ ptsToUninit (spF + 80#64) 16 ∗ ptsToUninit (spF + 96#64) 8 ∗
        ptsToUninit (spF + 104#64) 56) := by
    rw [ptsToUninit_add (addr := spF) (m := 16) (n := 144) (by decide),
      ptsToUninit_add (addr := spF + 16#64) (m := 32) (n := 112) (by decide),
      show (spF + 16#64) + 32#64 = spF + 48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 48#64) (m := 8) (n := 104) (by decide),
      show (spF + 48#64) + 8#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 56#64) (m := 24) (n := 80) (by decide),
      show (spF + 56#64) + 24#64 = spF + 80#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 80#64) (m := 16) (n := 64) (by decide),
      show (spF + 80#64) + 16#64 = spF + 96#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 96#64) (m := 8) (n := 56) (by decide),
      show (spF + 96#64) + 8#64 = spF + 104#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_pk_104_split40 (spF w0 w1 w2 w3 : BitVec 64) (q4 : BitVec 128) :
    (ptsToU64 (spF + 104#64) .full w0 ∗ ptsToU64 (spF + 112#64) .full w1 ∗
      ptsToU64 (spF + 120#64) .full w2 ∗ ptsToU64 (spF + 128#64) .full w3 ∗
      ptsToU128 (spF + 136#64) .full q4 ∗ ptsToUninit (spF + 152#64) 8) ⊢ |==> ptsToUninit (spF + 104#64) 56 := by
  have hm : ptsToUninit (spF + 104#64) 56 =
      (ptsToUninit (spF + 104#64) 8 ∗ ptsToUninit (spF + 112#64) 8 ∗ ptsToUninit (spF + 120#64) 8 ∗
        ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 136#64) 16 ∗ ptsToUninit (spF + 152#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 104#64) (m := 8) (n := 48) (by decide),
      show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 112#64) (m := 8) (n := 40) (by decide),
      show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 120#64) (m := 8) (n := 32) (by decide),
      show (spF + 120#64) + 8#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 24) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 136#64) (m := 16) (n := 8) (by decide),
      show (spF + 136#64) + 16#64 = spF + 152#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_pk_104_empty (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16) :
    (ptsToU64 (spF + 104#64) .full w0 ∗ ptsToU64 (spF + 112#64) .full w1 ∗
      ptsToU64 (spF + 120#64) .full w2 ∗ ptsToU64 (spF + 128#64) .full w3 ∗
      ptsTo ((spF + 104#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 152#64) 8) ⊢ |==> ptsToUninit (spF + 104#64) 56 := by
  rw [show (spF + 104#64) + 32#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl]
  have hm : ptsToUninit (spF + 104#64) 56 =
      (ptsToUninit (spF + 104#64) 8 ∗ ptsToUninit (spF + 112#64) 8 ∗ ptsToUninit (spF + 120#64) 8 ∗
        ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 136#64) 16 ∗ ptsToUninit (spF + 152#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 104#64) (m := 8) (n := 48) (by decide),
      show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 112#64) (m := 8) (n := 40) (by decide),
      show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 120#64) (m := 8) (n := 32) (by decide),
      show (spF + 120#64) + 8#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 24) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 136#64) (m := 16) (n := 8) (by decide),
      show (spF + 136#64) + 16#64 = spF + 152#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (pts_to_uninit_len hpad) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_pk_104_split48 (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 : BitVec 128) :
    (ptsToU64 (spF + 104#64) .full w0 ∗ ptsToU64 (spF + 112#64) .full w1 ∗
      ptsToU64 (spF + 120#64) .full w2 ∗ ptsToU64 (spF + 128#64) .full w3 ∗
      ptsToU64 (spF + 136#64) .full w4 ∗ ptsToU128 (spF + 144#64) .full q5) ⊢ |==> ptsToUninit (spF + 104#64) 56 := by
  have hm : ptsToUninit (spF + 104#64) 56 =
      (ptsToUninit (spF + 104#64) 8 ∗ ptsToUninit (spF + 112#64) 8 ∗ ptsToUninit (spF + 120#64) 8 ∗
        ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 136#64) 8 ∗ ptsToUninit (spF + 144#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 104#64) (m := 8) (n := 48) (by decide),
      show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 112#64) (m := 8) (n := 40) (by decide),
      show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 120#64) (m := 8) (n := 32) (by decide),
      show (spF + 120#64) + 8#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 24) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 136#64) (m := 8) (n := 16) (by decide),
      show (spF + 136#64) + 8#64 = spF + 144#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (u128_to_uninit _ _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_pk_rest (spF : BitVec 64) (q1 q2 q3 : BitVec 128)
    {S104 : SepProp} (h104 : S104 ⊢ |==> ptsToUninit (spF + 104#64) 56) :
    ((ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2) ∗
      ptsToU128 (spF + 80#64) .full q3 ∗ S104) ⊢
      |==> (ptsToUninit (spF + 16#64) 32 ∗ ptsToUninit (spF + 80#64) 16 ∗ ptsToUninit (spF + 104#64) 56) := by
  have h16 := bupd_u128_2 (spF + 16#64) q1 q2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16
  exact bupd_sep h16 (bupd_sep (u128_to_uninit _ _) h104)

private abbrev GetPreKeyEpilogueKont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail codecPhys codecSlots capD : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let stackCap := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 256
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + codecPhys)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots)
  ∀ (rb15c : MachineRegs) (q0 : BitVec 128) (SretExtra LocalRest : SepProp),
    rb15c.x19 = pinBoxPtr → rb15c.x20 = sretPtr → rb15c.sp = spF → SimdCsEq rb0 rb15c →
    (LocalRest ⊢ |==> (ptsToUninit (spF + 16#64) 32 ∗ ptsToUninit (spF + 80#64) 16 ∗ ptsToUninit (spF + 104#64) 56)) →
    ((ptsTo sretPtr .full (leBytes64 rb15c.x26) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb15c.x25) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 rb15c.x23) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb15c.x24) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 rb15c.x21) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q0) ∗
      SretExtra) ⊢ PollReadyPreKeyResultOwn m.Block sretPtr (getPreKeyOpt entries dirBytes changed id)) →
    Reaches onExit (pl.atomAddr getPreKeyPollAtom.id + 0x15c#64)
      (ctx ∗ regsOwn rb15c ∗ StackBelow spF stackCap ∗ SavedFrame ∗
        ptsToU128 spF .full q0 ∗ ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 capD) ∗
        LocalRest ∗ SretExtra ∗ ptsToUninit sretPtr 56 ∗
        DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post

set_option maxHeartbeats 400000 in
private theorem get_pre_key_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hk : ∀ (rb0 r058 : MachineRegs) (spF bufD : BitVec 64) (q0 q1 q2 q3 : BitVec 128) (capD : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 256
      let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 56 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      DirValidRead entries dirBytes changed nm →
      DECIMAL_PHYS + DIR_GET_PHYS + codecPhys ≤ physAvail →
      DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots ≤ slotsAvail →
      spF.toNat % 16 = 0 → (spF + 104#64).toNat + 56 ≤ 2 ^ 64 → (spF + 112#64).toNat + 48 ≤ 2 ^ 64 →
      r058.x19 = pinBoxPtr → r058.x20 = sretPtr → r058.x22 = bufD →
      r058.x27 = spF + 104#64 → r058.x29 = spF + 160#64 → r058.sp = spF →
      SimdCsEq rb0 r058 → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 → bufD.toNat + capD ≤ 2 ^ 64 →
      GetPreKeyEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
        entries dirBytes changed id physAvail slotsAvail codecPhys codecSlots capD SavedFrame post →
      Reaches onExit (pl.atomAddr getPreKeyPollAtom.id + 0x058#64)
        (ctx ∗ regsOwn r058 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU128 spF .full q0 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 80#64) .full q3 ∗ ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 capD) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 104#64) .full (dirGetOpt entries dirBytes changed nm) ∗
          ptsToUninit (spF + 152#64) 8 ∗ ptsToUninit sretPtr 56 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2) post) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail codecPhys codecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getPreKeyPollAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 256; sym_steps
  let spF := rb.sp - 256#64
  have hspF : spF.toNat + 256 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 256 + 256 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_init_u128 spF (by sep_frame; exact Entails.rfl) fun q0 =>
    reaches_init_u128 (spF + 16#64) (by sep_frame; exact Entails.rfl) fun q1 =>
    reaches_init_u128 (spF + 32#64) (by sep_frame; exact Entails.rfl) fun q2 =>
    reaches_init_u128 (spF + 80#64) (by sep_frame; exact Entails.rfl) fun q3 => ?_
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec_pre : (spF + 56#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail := by
    refine ⟨?_, bud_d hphys, bud_d hslots⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 56 < _; omega)]; change spF.toNat + 56 + 24 ≤ _; omega
  sym_call (hintra.decimal_ok (spF + 56#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h104_bnd : (spF + 104#64).toNat + 56 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 104 < _; omega)]; change spF.toNat + 104 + 56 ≤ _; omega
  have h112_bnd : (spF + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 112 < _; omega)]; change spF.toNat + 112 + 48 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  rw [show spF + 160#64 - 56#64 = spF + 104#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  have hget_pre : (spF + 104#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DIR_GET_PHYS ≤ physAvail - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ slotsAvail - DECIMAL_SLOTS :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread, bud_g hphys, bud_g hslots⟩
  sym_call (hintra.dir_get_ok (spF + 104#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs entries dirBytes changed nm
    (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS))
  rw [show (spF + 56#64) + 8#64 = spF + 64#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 56#64) + 16#64 = spF + 72#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs r058
  have hsimd058 : SimdCsEq rb r058 := by close_simd_cs
  refine Reaches.mono_pre (by sep_perm) (hk rb r058 spF bufD q0 q1 q2 q3 capD
    (ptsToUninit (spF + 48#64) 8 ∗ ptsToU64 (spF + 64#64) .full bufD ∗ ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
      ptsToUninit (spF + 96#64) 8 ∗
      ptsTo (spF + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (spF + 176#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (spF + 192#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (spF + 208#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spF + 224#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spF + 240#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU64 rb.x0 .full selfPtr ∗ ptsToU32 (rb.x0 + 8#64) .full id ∗
      ptsToU8 (rb.x0 + 12#64) .full 0#8 ∗ ptsToUninit (rb.x0 + 13#64) 3 ∗ m.Block rb.x0 16) _
    hsret hsret8_bnd hvread hphys hslots hspF_al h104_bnd h112_bnd
    rfl rfl rfl rfl rfl rfl hsimd058 hcapD_ne hleD h63D hneD hbufD ?_)
  intro rb15c q0' SretExtra LocalRest h19 h20 hsp1 hsimd1 hloc hsret_pack
  have hrb15c : rb15c = { rb15c with x19 := rb.x0, x20 := rb.x8, sp := spF } := by
    cases rb15c; dsimp only at *; rw [h19, h20, hsp1]
  rw [hrb15c]; dsimp only [SimdCsEq] at hsimd1
  sym_steps to 0x178
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ LocalRest ∗ _)
    (Entails.trans (sepConj_mono_left _ hloc) (bupd_frame_r _ _))) ?_
  have h56 := bupd_u64_3 (spF + 56#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 nm.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h56
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    (ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 64#64) .full bufD ∗
      ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 nm.length)) ∗ _)
    (Entails.trans (sepConj_mono_left _ h56) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU128 spF .full q0' ∗ _)
    (Entails.trans (sepConj_mono_left _ (u128_to_uninit spF q0')) (bupd_frame_r _ _))) ?_
  refine Reaches.mono_pre (by
    norm_epilogue
    sep_rw [stack160_merge spF]
    sep_rw [hsret_pack]; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  dsimp only [spF]; rw [BitVec.sub_add_cancel]
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

set_option maxHeartbeats 400000 in
private theorem get_pre_key_deser_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hk : ∀ (rb0 r07c : MachineRegs) (spF bufD bufB : BitVec 64) (q0 q1 q2 q3 : BitVec 128) (capD capB : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 256
      let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
      let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
      sretPtr.toNat + 56 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 → (spF + 104#64).toNat + 56 ≤ 2 ^ 64 → (spF + 112#64).toNat + 48 ≤ 2 ^ 64 →
      r07c.x19 = pinBoxPtr → r07c.x20 = sretPtr → r07c.x22 = bufD →
      r07c.x23 = BitVec.ofNat 64 capB → r07c.x24 = bufB →
      r07c.x27 = spF + 104#64 → r07c.x29 = spF + 160#64 → r07c.sp = spF →
      SimdCsEq rb0 r07c → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 →
      capB ≠ 0 → (b0 :: bsRest).length ≤ capB → capB < 2 ^ 63 → bufB ≠ 0#64 →
      GetPreKeyEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
        entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots capD SavedFrame post →
      Reaches onExit (pl.atomAddr getPreKeyPollAtom.id + 0x07c#64)
        (ctx ∗ regsOwn r07c ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU128 spF .full q0 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 80#64) .full q3 ∗ ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 capD) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
          PreKeyRecordResultOwn m.Block (spF + 104#64) (PreKeyRecord.deserialize (b0 :: bsRest)) ∗
          ptsToUninit sretPtr 56 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  refine get_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots ?_
  intro rb0 r058 spF bufD q0 q1 q2 q3 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd hvread hphys hslots hspF_al h104_bnd h112_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv78 := hpl.no_veneers getPreKeyPollAtom.id 0x78
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot (spF + 104#64) _ _ _ _ 8 hpad16 (by decide) (by
      rw [show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 104#64) + 16#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 104#64) + 24#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 104#64) + 32#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 104#64) + 48#64 = spF + 152#64 by rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show spF + 160#64 - 56#64 = spF + 104#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    dsimp only [stackCap]
    have hbufB_len : bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 := by simp at hleB; omega
    have hpk_pre : keyCodecPhys ≤ p2 ∧ keyCodecSlots ≤ s2 := ⟨bud_k hphys, bud_k hslots⟩
    sym_call (hext.pre_key_record_deserialize_ok (spF + 104#64) bufB .full (b0 :: bsRest) p2 s2)
    sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
    let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
    let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
    refine Reaches.mono_pre (by
      sep_rw [m.Heap_mono (phys := paP) (slots := saP) (phys' := pEnd) (slots' := sEnd)
        (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)]; exact Entails.rfl) ?_
    sym_bind_regs r07c
    have hsimd07c : SimdCsEq rb0 r07c := simdCsEq_of_csp hsimd058 (by assumption)
    exact Reaches.mono_pre (by sep_perm) (hk rb0 r07c spF bufD bufB q0 q1 q2 q3 capD capB SavedFrame post
      hsret hsret8_bnd hspF_al h104_bnd h112_bnd rfl rfl rfl rfl rfl rfl rfl rfl hsimd07c
      hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont)

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  refine get_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots ?_
  intro rb0 r058 spF bufD q0 q1 q2 q3 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd _hvread _hphys _hslots hspF_al h104_bnd _h112_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hve0 := hpl.no_veneers getPreKeyPollAtom.id 0xe0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed nm = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 104#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 104#64) + 8#64) htail_len,
    show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 16#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 24#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps to 0x15c; sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd058 (by assumption)
      refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd _ Hspe _ rfl rfl rfl hsimdEnd
          (bupd_pk_rest spF q1 q2 q3 (bupd_pk_104_split40 spF _ _ _ _ _)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_pk_err m.Block sretPtr (getPreKeyOpt entries dirBytes changed id)
        (by unfold getPreKeyOpt; rw [hget]) hsret]; exact Entails.rfl
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  refine get_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots ?_
  intro rb0 r058 spF bufD q0 q1 q2 q3 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd _hvread _hphys _hslots hspF_al _h104_bnd _h112_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv10c := hpl.no_veneers getPreKeyPollAtom.id 0x10c; have hv120 := hpl.no_veneers getPreKeyPollAtom.id 0x120
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed nm = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
  sym_bind_regs r0fc
  refine reaches_bind_framed (nextPc := pl.atomAddr getPreKeyPollAtom.id + 0x110#64)
    (A := ctx ∗ regsOwn r0fc ∗ StackBelow spF stackCap ∗
      (if capB = 0 then emp else ptsTo bufB .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB + 0#64) capB ∗ m.Block bufB capB)) ∗
      m.Heap p2 s2)
    (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved r0fc r1⌝ ∗ regsOwn r1 ∗ StackBelow spF stackCap ∗ m.Heap p2 s2)
    (by simp only [List.length_nil]; sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : capB = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        rw [ite_eq_left_iff.mpr (fun h => (h hc0).elim)]; sym_pack_post []
      · have hc_ne : capB ≠ 0 := fun h0 => by subst h0; simp at hcbz
        rw [ite_eq_right_iff.mpr (fun h => (hc_ne h).elim)]
        refine reaches_forget_vec_data bufB capB [] (Nat.zero_le capB) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post [])
    ?_
  sym_open_inv as ⟨r1, hcs1⟩
  have hr1 : r1 = { r1 with
      x19 := pinBoxPtr, x20 := sretPtr, x21 := 0#64, x22 := bufD,
      x26 := 0xffffffffffffffff#64, x27 := spF + 104#64, x28 := r058.x28, x29 := spF + 160#64, sp := spF } := by
    have h19' := hcs1.x19_eq; have h20' := hcs1.x20_eq; have h21' := hcs1.x21_eq; have h22' := hcs1.x22_eq
    have h26' := hcs1.x26_eq; have h27' := hcs1.x27_eq; have h28' := hcs1.x28_eq; have h29' := hcs1.x29_eq; have hsp' := hcs1.sp_eq
    cases r1; dsimp only [r0fc] at *; rw [h19', h20', h21', h22', h26', h27', h28', h29', hsp']
  rw [hr1]; sym_steps; sym_branch hbr_capD
  · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
  · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps to 0x15c; sym_bind_regs rEnd
    have hsimd1 : SimdCsEq rb0 r1 := simdCsEq_of_csp hsimd058 hcs1
    have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd1 hcs
    refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; simp only [Nat.reduceAdd]; sep_cancel)
      (hkont rEnd q0 emp _ rfl rfl rfl hsimdEnd
        (bupd_pk_rest spF _ _ _ (bupd_pk_104_empty spF _ _ _ _ hpad16)) ?_)
    dsimp only [rEnd]
    sep_rw [spe_copy_tag_40_sret8 m.Block sretPtr 13 0x800000000000000d#64 hsret8_bnd (Or.inl rfl) (by decide)]
    sep_rw [pack_pk_err m.Block sretPtr (getPreKeyOpt entries dirBytes changed id)
      (by unfold getPreKeyOpt; rw [hget]) hsret]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hpk : PreKeyRecord.deserialize (b0 :: bsRest) = .error err) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  refine get_pre_key_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r07c spF bufD bufB q0 q1 q2 q3 capD capB SavedFrame post nm stackCap pEnd sEnd
    hsret hsret8_bnd hspF_al _h104_bnd h112_bnd
    h19 h20 h22 h23 h24 h27 h29 hsp hsimd07c hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hvb0 := hpl.no_veneers getPreKeyPollAtom.id 0xb0; have hve0 := hpl.no_veneers getPreKeyPollAtom.id 0xe0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_deser h19 h20 h22 h23 h24 h27 h29 hsp]
  rw [hpk]; dsimp only [PreKeyRecordResultOwn, Except.toOption]; sym_open_inv as ⟨_⟩
  rw [show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block (spF + 112#64) h112_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 112#64) + 8#64) htail_len,
    show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 120#64) + 8#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 120#64) + 16#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 120#64) + 24#64 = spF + 144#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_capB
  · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
  · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps; sym_branch hbr_cbnzD
    · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps to 0x15c; sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
      refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd _ Hspe _ rfl rfl rfl hsimdEnd
          (bupd_pk_rest spF _ _ q3 (bupd_pk_104_split48 spF _ _ _ _ _ _)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_pk_err m.Block sretPtr (getPreKeyOpt entries dirBytes changed id)
        (by unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; rfl) hsret]; exact Entails.rfl
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzD))

set_option maxHeartbeats 400000 in
private theorem get_pre_key_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (rec : PreKeyRecord) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hpk : PreKeyRecord.deserialize (b0 :: bsRest) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  refine get_pre_key_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r07c spF bufD bufB q0 q1 q2 q3 capD capB SavedFrame post nm stackCap pEnd sEnd
    hsret _hsret8_bnd hspF_al h104_bnd _h112_bnd
    h19 h20 h22 h23 h24 h27 h29 hsp hsimd07c hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv10c := hpl.no_veneers getPreKeyPollAtom.id 0x10c; have hv120 := hpl.no_veneers getPreKeyPollAtom.id 0x120
  have hv144 := hpl.no_veneers getPreKeyPollAtom.id 0x144
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_deser h19 h20 h22 h23 h24 h27 h29 hsp]
  rw [hpk]; dsimp only [PreKeyRecordResultOwn]
  refine Reaches.mono_pre (by
    sep_rw [headRelocatable_preKeyRecordOwn m.Block rec.preKey.publicKey rec.preKey.privateKey
      rec.preKey.id (spF + 104#64) h104_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hpk, hw0_ne, htail_len, hrec_pk⟩
  rw [ptsTo_split48 ((spF + 104#64) + 8#64) htail_len,
    show (spF + 104#64) + 8#64 = spF + 112#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 8#64 = spF + 120#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 16#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 24#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 112#64) + 32#64 = spF + 144#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn1
  · sym_steps; sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; sym_branch hbr_cmn2
        · exfalso; simp at hbr_cmn2; exact cmn_neg1_ne hw0_ne hbr_cmn2
        · sym_steps; rw [show spF + 160#64 - 56#64 = spF + 104#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
          sym_call (cli_drop_glue_spe_copy_word_ok hctx (spF + 104#64) 0x800000000000000d#64)
          sym_steps to 0x15c; sym_bind_regs rEnd
          have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
          refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
            (hkont rEnd _ Hpk _ rfl rfl rfl hsimdEnd
              (bupd_pk_rest spF _ _ _ (bupd_pk_104_split48 spF _ _ _ _ _ _)) ?_)
          dsimp only [rEnd]; sep_rw [fuse_split48_sret8 sretPtr htail_len]
          have hres : (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full bsTail ∗ Hpk) ⊢
              PollReadyPreKeyResultOwn m.Block sretPtr (getPreKeyOpt entries dirBytes changed id) := by
            unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; dsimp only [Except.toOption, PollReadyPreKeyResultOwn]
            exact hrec_pk sretPtr hsret
          sep_rw [hres]; exact Entails.rfl
  · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1

theorem one_time_pre_key_files_get_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_pre_key_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact get_pre_key_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hpk : PreKeyRecord.deserialize (b0 :: bsRest) with
      | error err => exact get_pre_key_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest err physAvail slotsAvail hget hpk
      | ok rec => exact get_pre_key_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest rec physAvail slotsAvail hget hpk

/-! ## 2. `SignedPreKeyFiles::get_signed_pre_key::{closure#0}` -/

@[expose] def getSignedPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option SignedPreKeyRecordStructure :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
  | _ => none

@[expose] def getSignedPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes changed nm ∧ SpkFileBounded entries dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getSignedPreKeyPollSpec

private theorem uninit_48_of_3x16 (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16) ⊢ ptsToUninit a 48 := by
  have h : ptsToUninit a 48 = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16) := by
    rw [ptsToUninit_add (addr := a) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 16) (by decide),
      show (a + 16#64) + 16#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem uninit_64_of_4x16 (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16) ⊢ ptsToUninit a 64 := by
  have h1 := uninit_32_of_2x16 a
  have h2 := uninit_32_of_2x16 (a + 32#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
  have h3 : ptsToUninit a 64 = (ptsToUninit a 32 ∗ ptsToUninit (a + 32#64) 32) :=
    ptsToUninit_add (addr := a) (m := 32) (n := 32) (by decide)
  exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16) ∗ (ptsToUninit (a + 32#64) 16 ∗ ptsToUninit (a + 48#64) 16))
    (Entails.trans (sepConj_mono h1 h2) (Entails.of_eq h3.symm))

private theorem bupd_u128_3 (a : BitVec 64) (q0 q1 q2 : BitVec 128) :
    (ptsToU128 a .full q0 ∗ ptsToU128 (a + 16#64) .full q1 ∗ ptsToU128 (a + 32#64) .full q2) ⊢
      |==> ptsToUninit a 48 :=
  Entails.trans (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _)))
    (bupd_mono (uninit_48_of_3x16 a))

private theorem bupd_u128_4 (a : BitVec 64) (q0 q1 q2 q3 : BitVec 128) :
    (ptsToU128 a .full q0 ∗ ptsToU128 (a + 16#64) .full q1 ∗ ptsToU128 (a + 32#64) .full q2 ∗
      ptsToU128 (a + 48#64) .full q3) ⊢ |==> ptsToUninit a 64 :=
  Entails.trans (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _))))
    (bupd_mono (uninit_64_of_4x16 a))

private theorem stack288_merge (spF : BitVec 64) :
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 48 ∗
      ptsToUninit (spF + 64#64) 64 ∗ ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 136#64) 24 ∗
      ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 176#64) 8 ∗ ptsToUninit (spF + 184#64) 88 ∗
      ptsToUninit (spF + 272#64) 16) ⊢ ptsToUninit spF 288 := by
  have h : ptsToUninit spF 288 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 48 ∗
        ptsToUninit (spF + 64#64) 64 ∗ ptsToUninit (spF + 128#64) 8 ∗ ptsToUninit (spF + 136#64) 24 ∗
        ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 176#64) 8 ∗ ptsToUninit (spF + 184#64) 88 ∗
        ptsToUninit (spF + 272#64) 16) := by
    rw [ptsToUninit_add (addr := spF) (m := 8) (n := 280) (by decide),
      ptsToUninit_add (addr := spF + 8#64) (m := 8) (n := 272) (by decide),
      show (spF + 8#64) + 8#64 = spF + 16#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 16#64) (m := 48) (n := 224) (by decide),
      show (spF + 16#64) + 48#64 = spF + 64#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 64#64) (m := 64) (n := 160) (by decide),
      show (spF + 64#64) + 64#64 = spF + 128#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 128#64) (m := 8) (n := 152) (by decide),
      show (spF + 128#64) + 8#64 = spF + 136#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 136#64) (m := 24) (n := 128) (by decide),
      show (spF + 136#64) + 24#64 = spF + 160#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 160#64) (m := 16) (n := 112) (by decide),
      show (spF + 160#64) + 16#64 = spF + 176#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 176#64) (m := 8) (n := 104) (by decide),
      show (spF + 176#64) + 8#64 = spF + 184#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 184#64) (m := 88) (n := 16) (by decide),
      show (spF + 184#64) + 88#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_spk_184_split40 (spF w0 w1 w2 w3 : BitVec 64) (q4 : BitVec 128) :
    (ptsToU64 (spF + 184#64) .full w0 ∗ ptsToU64 (spF + 192#64) .full w1 ∗
      ptsToU64 (spF + 200#64) .full w2 ∗ ptsToU64 (spF + 208#64) .full w3 ∗
      ptsToU128 (spF + 216#64) .full q4 ∗ ptsToUninit (spF + 232#64) 40) ⊢ |==> ptsToUninit (spF + 184#64) 88 := by
  have hm : ptsToUninit (spF + 184#64) 88 =
      (ptsToUninit (spF + 184#64) 8 ∗ ptsToUninit (spF + 192#64) 8 ∗ ptsToUninit (spF + 200#64) 8 ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 16 ∗ ptsToUninit (spF + 232#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 184#64) (m := 8) (n := 80) (by decide),
      show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 192#64) (m := 8) (n := 72) (by decide),
      show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 200#64) (m := 8) (n := 64) (by decide),
      show (spF + 200#64) + 8#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 208#64) (m := 8) (n := 56) (by decide),
      show (spF + 208#64) + 8#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 216#64) (m := 16) (n := 40) (by decide),
      show (spF + 216#64) + 16#64 = spF + 232#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_spk_184_empty (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16) :
    (ptsToU64 (spF + 184#64) .full w0 ∗ ptsToU64 (spF + 192#64) .full w1 ∗
      ptsToU64 (spF + 200#64) .full w2 ∗ ptsToU64 (spF + 208#64) .full w3 ∗
      ptsTo ((spF + 184#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 232#64) 40) ⊢ |==> ptsToUninit (spF + 184#64) 88 := by
  rw [show (spF + 184#64) + 32#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl]
  have hm : ptsToUninit (spF + 184#64) 88 =
      (ptsToUninit (spF + 184#64) 8 ∗ ptsToUninit (spF + 192#64) 8 ∗ ptsToUninit (spF + 200#64) 8 ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 16 ∗ ptsToUninit (spF + 232#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 184#64) (m := 8) (n := 80) (by decide),
      show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 192#64) (m := 8) (n := 72) (by decide),
      show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 200#64) (m := 8) (n := 64) (by decide),
      show (spF + 200#64) + 8#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 208#64) (m := 8) (n := 56) (by decide),
      show (spF + 208#64) + 8#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 216#64) (m := 16) (n := 40) (by decide),
      show (spF + 216#64) + 16#64 = spF + 232#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (pts_to_uninit_len hpad) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_spk_184_err_deser (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 : BitVec 128)
    {t32 : List (BitVec 8)} (ht : t32.length = 32) :
    (ptsToU64 (spF + 184#64) .full w0 ∗ ptsToU64 (spF + 192#64) .full w1 ∗
      ptsToU64 (spF + 200#64) .full w2 ∗ ptsToU64 (spF + 208#64) .full w3 ∗
      ptsToU64 (spF + 216#64) .full w4 ∗ ptsToU128 (spF + 224#64) .full q5 ∗
      ptsTo ((spF + 184#64) + 56#64) .full t32) ⊢ |==> ptsToUninit (spF + 184#64) 88 := by
  rw [show (spF + 184#64) + 56#64 = spF + 240#64 by rw [BitVec.add_assoc]; rfl]
  have hm : ptsToUninit (spF + 184#64) 88 =
      (ptsToUninit (spF + 184#64) 8 ∗ ptsToUninit (spF + 192#64) 8 ∗ ptsToUninit (spF + 200#64) 8 ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 8 ∗ ptsToUninit (spF + 224#64) 16 ∗
        ptsToUninit (spF + 240#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 184#64) (m := 8) (n := 80) (by decide),
      show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 192#64) (m := 8) (n := 72) (by decide),
      show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 200#64) (m := 8) (n := 64) (by decide),
      show (spF + 200#64) + 8#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 208#64) (m := 8) (n := 56) (by decide),
      show (spF + 208#64) + 8#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 216#64) (m := 8) (n := 48) (by decide),
      show (spF + 216#64) + 8#64 = spF + 224#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 224#64) (m := 16) (n := 32) (by decide),
      show (spF + 224#64) + 16#64 = spF + 240#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (pts_to_uninit_len ht)))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_spk_184_ok_deser (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 q6 q7 : BitVec 128) :
    (ptsToU64 (spF + 184#64) .full w0 ∗ ptsToU64 (spF + 192#64) .full w1 ∗
      ptsToU64 (spF + 200#64) .full w2 ∗ ptsToU64 (spF + 208#64) .full w3 ∗
      ptsToU64 (spF + 216#64) .full w4 ∗ ptsToU128 (spF + 224#64) .full q5 ∗
      ptsToU128 (spF + 240#64) .full q6 ∗ ptsToU128 (spF + 256#64) .full q7) ⊢ |==> ptsToUninit (spF + 184#64) 88 := by
  have hm : ptsToUninit (spF + 184#64) 88 =
      (ptsToUninit (spF + 184#64) 8 ∗ ptsToUninit (spF + 192#64) 8 ∗ ptsToUninit (spF + 200#64) 8 ∗
        ptsToUninit (spF + 208#64) 8 ∗ ptsToUninit (spF + 216#64) 8 ∗ ptsToUninit (spF + 224#64) 16 ∗
        ptsToUninit (spF + 240#64) 16 ∗ ptsToUninit (spF + 256#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 184#64) (m := 8) (n := 80) (by decide),
      show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 192#64) (m := 8) (n := 72) (by decide),
      show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 200#64) (m := 8) (n := 64) (by decide),
      show (spF + 200#64) + 8#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 208#64) (m := 8) (n := 56) (by decide),
      show (spF + 208#64) + 8#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 216#64) (m := 8) (n := 48) (by decide),
      show (spF + 216#64) + 8#64 = spF + 224#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 224#64) (m := 16) (n := 32) (by decide),
      show (spF + 224#64) + 16#64 = spF + 240#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 240#64) (m := 16) (n := 16) (by decide),
      show (spF + 240#64) + 16#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _)
        (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _))))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_spk_rest (spF v8 : BitVec 64) (q4 q5 q6 q7 q8 : BitVec 128)
    {S184 : SepProp} (h184 : S184 ⊢ |==> ptsToUninit (spF + 184#64) 88) :
    (ptsToU64 (spF + 8#64) .full v8 ∗
      (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗
        ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7) ∗
      ptsToU128 (spF + 160#64) .full q8 ∗ S184) ⊢
      |==> (ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 64#64) 64 ∗
        ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 184#64) 88) := by
  have h64 := bupd_u128_4 (spF + 64#64) q4 q5 q6 q7; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h64
  exact bupd_sep (u64_to_uninit _ _) (bupd_sep h64 (bupd_sep (u128_to_uninit _ _) h184))

private abbrev GetSignedPreKeyEpilogueKont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail capD : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let stackCap := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 384
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  ∀ (rb158 : MachineRegs) (q16 q32 q48 : BitVec 128) (SretExtra LocalRest : SepProp),
    rb158.x19 = pinBoxPtr → rb158.x20 = sretPtr → rb158.sp = spF → SimdCsEq rb0 rb158 →
    (LocalRest ⊢ |==> (ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 64#64) 64 ∗
      ptsToUninit (spF + 160#64) 16 ∗ ptsToUninit (spF + 184#64) 88)) →
    ((ptsTo sretPtr .full (leBytes64 rb158.x26) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb158.x25) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 rb158.x23) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb158.x24) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 rb158.x21) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q48) ∗
      ptsTo (sretPtr + 56#64) .full (leBytes128 q16) ∗ ptsTo (sretPtr + 72#64) .full (leBytes128 q32) ∗
      SretExtra) ⊢ PollReadySignedPreKeyResultOwn m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id)) →
    Reaches onExit (pl.atomAddr getSignedPreKeyPollAtom.id + 0x158#64)
      (ctx ∗ regsOwn rb158 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
        ptsToU128 (spF + 16#64) .full q16 ∗ ptsToU128 (spF + 32#64) .full q32 ∗ ptsToU128 (spF + 48#64) .full q48 ∗
        ptsToU64 (spF + 136#64) .full (BitVec.ofNat 64 capD) ∗
        LocalRest ∗ SretExtra ∗ ptsToUninit sretPtr 88 ∗
        DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail : Nat)
    (hk : ∀ (rb0 r058 : MachineRegs) (spF bufD v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 : BitVec 128) (capD : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 384
      let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      DirValidRead entries dirBytes changed nm → SpkFileBounded entries dirBytes changed nm →
      DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail →
      DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail →
      spF.toNat % 16 = 0 → (spF + 184#64).toNat + 88 ≤ 2 ^ 64 → (spF + 192#64).toNat + 48 ≤ 2 ^ 64 →
      r058.x19 = pinBoxPtr → r058.x20 = sretPtr → r058.x22 = bufD →
      r058.x27 = spF + 184#64 → r058.x29 = spF + 288#64 → r058.sp = spF →
      SimdCsEq rb0 r058 → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 → bufD.toNat + capD ≤ 2 ^ 64 →
      GetSignedPreKeyEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
        entries dirBytes changed id physAvail slotsAvail capD SavedFrame post →
      Reaches onExit (pl.atomAddr getSignedPreKeyPollAtom.id + 0x058#64)
        (ctx ∗ regsOwn r058 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗
          ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 160#64) .full q8 ∗
          ptsToU64 (spF + 136#64) .full (BitVec.ofNat 64 capD) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 184#64) .full (dirGetOpt entries dirBytes changed nm) ∗
          ptsToUninit (spF + 232#64) 40 ∗ ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2) post) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getSignedPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hspk_bnd, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 384; sym_steps
  let spF := rb.sp - 384#64
  have hspF : spF.toNat + 384 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 384 + 384 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_init_u64 (spF + 8#64) (by sep_frame; exact Entails.rfl) fun v8 =>
    reaches_init_u128 (spF + 16#64) (by sep_frame; exact Entails.rfl) fun q1 =>
    reaches_init_u128 (spF + 32#64) (by sep_frame; exact Entails.rfl) fun q2 =>
    reaches_init_u128 (spF + 48#64) (by sep_frame; exact Entails.rfl) fun q3 =>
    reaches_init_u128 (spF + 64#64) (by sep_frame; exact Entails.rfl) fun q4 =>
    reaches_init_u128 (spF + 80#64) (by sep_frame; exact Entails.rfl) fun q5 =>
    reaches_init_u128 (spF + 96#64) (by sep_frame; exact Entails.rfl) fun q6 =>
    reaches_init_u128 (spF + 112#64) (by sep_frame; exact Entails.rfl) fun q7 =>
    reaches_init_u128 (spF + 160#64) (by sep_frame; exact Entails.rfl) fun q8 => ?_
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec_pre : (spF + 136#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail := by
    refine ⟨?_, bud_d hphys, bud_d hslots⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 136 < _; omega)]; change spF.toNat + 136 + 24 ≤ _; omega
  sym_call (hintra.decimal_ok (spF + 136#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h184_bnd : (spF + 184#64).toNat + 88 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 184 < _; omega)]; change spF.toNat + 184 + 88 ≤ _; omega
  have h192_bnd : (spF + 192#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 192 < _; omega)]; change spF.toNat + 192 + 48 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  rw [show spF + 288#64 - 104#64 = spF + 184#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  have hget_pre : (spF + 184#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DIR_GET_PHYS ≤ physAvail - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ slotsAvail - DECIMAL_SLOTS :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread, bud_g hphys, bud_g hslots⟩
  sym_call (hintra.dir_get_ok (spF + 184#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs entries dirBytes changed nm
    (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS))
  rw [show (spF + 136#64) + 8#64 = spF + 144#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 136#64) + 16#64 = spF + 152#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs r058
  have hsimd058 : SimdCsEq rb r058 := by close_simd_cs
  refine Reaches.mono_pre (by
    rw [ptsToUninit_add (addr := spF + 232#64) (m := 40) (n := 16) (by decide),
      show (spF + 232#64) + 40#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl]; sep_perm)
    (hk rb r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 capD
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 128#64) 8 ∗
      ptsToU64 (spF + 144#64) .full bufD ∗ ptsToU64 (spF + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
      ptsToUninit (spF + 176#64) 8 ∗ ptsToUninit (spF + 272#64) 16 ∗
      ptsTo (spF + 288#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (spF + 304#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (spF + 320#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (spF + 336#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spF + 352#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spF + 368#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU64 rb.x0 .full selfPtr ∗ ptsToU32 (rb.x0 + 8#64) .full id ∗
      ptsToU8 (rb.x0 + 12#64) .full 0#8 ∗ ptsToUninit (rb.x0 + 13#64) 3 ∗ m.Block rb.x0 16) _
    hsret hsret8_bnd hvread hspk_bnd hphys hslots hspF_al h184_bnd h192_bnd
    rfl rfl rfl rfl rfl rfl hsimd058 hcapD_ne hleD h63D hneD hbufD ?_)
  intro rb158 q16 q32 q48 SretExtra LocalRest h19 h20 hsp1 hsimd1 hloc hsret_pack
  have hrb158 : rb158 = { rb158 with x19 := rb.x0, x20 := rb.x8, sp := spF } := by
    cases rb158; dsimp only at *; rw [h19, h20, hsp1]
  rw [hrb158]; dsimp only [SimdCsEq] at hsimd1
  sym_steps to 0x180
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ LocalRest ∗ _)
    (Entails.trans (sepConj_mono_left _ hloc) (bupd_frame_r _ _))) ?_
  have h136 := bupd_u64_3 (spF + 136#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 nm.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h136
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    (ptsToU64 (spF + 136#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 144#64) .full bufD ∗
      ptsToU64 (spF + 152#64) .full (BitVec.ofNat 64 nm.length)) ∗ _)
    (Entails.trans (sepConj_mono_left _ h136) (bupd_frame_r _ _))) ?_
  have h16 := bupd_u128_3 (spF + 16#64) q16 q32 q48; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    (ptsToU128 (spF + 16#64) .full q16 ∗ ptsToU128 (spF + 32#64) .full q32 ∗ ptsToU128 (spF + 48#64) .full q48) ∗ _)
    (Entails.trans (sepConj_mono_left _ h16) (bupd_frame_r _ _))) ?_
  refine Reaches.mono_pre (by
    norm_epilogue
    sep_rw [stack288_merge spF]
    sep_rw [hsret_pack]; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  dsimp only [spF]; rw [BitVec.sub_add_cancel]
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_deser_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hk : ∀ (rb0 r07c : MachineRegs) (spF bufD bufB v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 : BitVec 128) (capD capB : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 384
      let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
      let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 → (spF + 184#64).toNat + 88 ≤ 2 ^ 64 → (spF + 192#64).toNat + 48 ≤ 2 ^ 64 →
      r07c.x19 = pinBoxPtr → r07c.x20 = sretPtr → r07c.x22 = bufD →
      r07c.x23 = BitVec.ofNat 64 capB → r07c.x24 = bufB →
      r07c.x27 = spF + 184#64 → r07c.x29 = spF + 288#64 → r07c.sp = spF →
      SimdCsEq rb0 r07c → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 →
      capB ≠ 0 → (b0 :: bsRest).length ≤ capB → capB < 2 ^ 63 → bufB ≠ 0#64 →
      GetSignedPreKeyEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
        entries dirBytes changed id physAvail slotsAvail capD SavedFrame post →
      Reaches onExit (pl.atomAddr getSignedPreKeyPollAtom.id + 0x07c#64)
        (ctx ∗ regsOwn r07c ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗
          ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 160#64) .full q8 ∗
          ptsToU64 (spF + 136#64) .full (BitVec.ofNat 64 capD) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
          KyberPreKeyResultOwn m.Block (spF + 184#64) .full (KyberPreKeyRecord.deserialize (b0 :: bsRest)) ∗
          ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine get_signed_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail ?_
  intro rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd hvread hspk_bnd hphys hslots hspF_al h184_bnd h192_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv78 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x78
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot (spF + 184#64) _ _ _ _ 40 hpad16 (by decide) (by
      rw [show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 184#64) + 16#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 184#64) + 24#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 184#64) + 32#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 184#64) + 48#64 = spF + 232#64 by rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show spF + 288#64 - 104#64 = spF + 184#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    dsimp only [stackCap]
    have hbufB_len : bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 := by simp at hleB; omega
    have hspk_steps : spkDecodeSteps (bsRest.length + 1) .empty (b0 :: bsRest) ≤ 5 := hspk_bnd (b0 :: bsRest) hget
    have hspk_pre : DECODE_SPK_PHYS ≤ p2 ∧ DECODE_SPK_SLOTS ≤ s2 := ⟨bud_k hphys, bud_k hslots⟩
    sym_call (hintra.decode_kyber_pre_key_ok (spF + 184#64) bufB .full (b0 :: bsRest) p2 s2 nofun)
    rw [show p2 - DECODE_SPK_PHYS = physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS) from bud_p2k_eq,
      show s2 - DECODE_SPK_SLOTS = slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS) from bud_p2k_eq]
    sym_bind_regs r07c
    have hsimd07c : SimdCsEq rb0 r07c := simdCsEq_of_csp hsimd058 (by assumption)
    exact Reaches.mono_pre (by sep_perm) (hk rb0 r07c spF bufD bufB v8 q1 q2 q3 q4 q5 q6 q7 q8 capD capB SavedFrame post
      hsret hsret8_bnd hspF_al h184_bnd h192_bnd rfl rfl rfl rfl rfl rfl rfl rfl hsimd07c
      hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont)

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine get_signed_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail ?_
  intro rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd _hvread _hspk_bnd _hphys _hslots hspF_al h184_bnd _h192_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv128 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x128
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed nm = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 184#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 184#64) + 8#64) htail_len,
    show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 16#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 24#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps to 0x158; sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd058 (by assumption)
      refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd q1 q2 _ Hspe _ rfl rfl rfl hsimdEnd
          (bupd_spk_rest spF v8 q4 q5 q6 q7 q8 (bupd_spk_184_split40 spF _ _ _ _ _)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id)
        (by unfold getSignedPreKeyOpt; rw [hget]) hsret]; exact Entails.rfl
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine get_signed_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail ?_
  intro rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 capD SavedFrame post nm stackCap p2 s2
    hsret hsret8_bnd _hvread _hspk_bnd _hphys _hslots hspF_al _h184_bnd _h192_bnd
    h19 h20 h22 h27 h29 hsp hsimd058 hcapD_ne hleD h63D hneD _hbufD hkont
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hvc4 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xc4; have hvd8 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xd8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_5 h19 h20 h22 h27 h29 hsp]
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed nm = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
  sym_bind_regs r144
  refine reaches_bind_framed (nextPc := pl.atomAddr getSignedPreKeyPollAtom.id + 0x0c8#64)
    (A := ctx ∗ regsOwn r144 ∗ StackBelow spF stackCap ∗
      (if capB = 0 then emp else ptsTo bufB .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB + 0#64) capB ∗ m.Block bufB capB)) ∗
      m.Heap p2 s2)
    (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved r144 r1⌝ ∗ regsOwn r1 ∗ StackBelow spF stackCap ∗ m.Heap p2 s2)
    (by simp only [List.length_nil]; sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbnz
      · have hc_ne : capB ≠ 0 := fun h0 => by subst h0; simp at hcbnz
        rw [ite_eq_right_iff.mpr (fun h => (hc_ne h).elim)]
        refine reaches_forget_vec_data bufB capB [] (Nat.zero_le capB) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post []
      · have hc0 : capB = 0 := (ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hcbnz)
        rw [ite_eq_left_iff.mpr (fun h => (h hc0).elim)]; sym_steps; sym_pack_post [])
    ?_
  sym_open_inv as ⟨r1, hcs1⟩
  have hr1 : r1 = { r1 with
      x19 := pinBoxPtr, x20 := sretPtr, x21 := 0#64, x22 := bufD, x24 := bufB,
      x26 := 0xffffffffffffffff#64, x28 := r058.x28, x29 := spF + 288#64, sp := spF } := by
    have h19' := hcs1.x19_eq; have h20' := hcs1.x20_eq; have h21' := hcs1.x21_eq; have h22' := hcs1.x22_eq
    have h24' := hcs1.x24_eq; have h26' := hcs1.x26_eq; have h28' := hcs1.x28_eq; have h29' := hcs1.x29_eq; have hsp' := hcs1.sp_eq
    cases r1; dsimp only [r144] at *; rw [h19', h20', h21', h22', h24', h26', h28', h29', hsp']
  rw [hr1]; sym_steps; sym_branch hbr_capD
  · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
  · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps to 0x158; sym_bind_regs rEnd
    have hsimd1 : SimdCsEq rb0 r1 := simdCsEq_of_csp hsimd058 hcs1
    have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd1 hcs
    refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; simp only [Nat.reduceAdd]; sep_cancel)
      (hkont rEnd q1 q2 q3 emp _ rfl rfl rfl hsimdEnd
        (bupd_spk_rest spF v8 _ q5 q6 q7 _ (bupd_spk_184_empty spF _ _ _ _ hpad16)) ?_)
    dsimp only [rEnd]
    sep_rw [spe_copy_tag_40_sret8 m.Block sretPtr 14 0x800000000000000e#64 hsret8_bnd (Or.inr rfl) (by decide)]
    sep_rw [fuse_32_sret56 sretPtr]
    sep_rw [pack_spk_err m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id)
      (by unfold getSignedPreKeyOpt; rw [hget]) hsret]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) = .error err) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine get_signed_pre_key_deser_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r07c spF bufD bufB v8 q1 q2 q3 q4 q5 q6 q7 q8 capD capB SavedFrame post nm stackCap pEnd sEnd
    hsret hsret8_bnd hspF_al _h184_bnd h192_bnd
    h19 h20 h22 h23 h24 h27 h29 hsp hsimd07c hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv128 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x128; have hv1bc := hpl.no_veneers getSignedPreKeyPollAtom.id 0x1bc
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_deser h19 h20 h22 h23 h24 h27 h29 hsp]
  rw [hspk]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
  rw [show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block (spF + 192#64) h192_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 192#64) + 8#64) htail_len,
    show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 200#64) + 8#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 200#64) + 16#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 200#64) + 24#64 = spF + 224#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_capB
  · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
  · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps; sym_branch hbr_capD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps to 0x158; sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
      refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd q1 q2 _ Hspe _ rfl rfl rfl hsimdEnd
          (bupd_spk_rest spF v8 _ q5 q6 _ q8 (bupd_spk_184_err_deser spF _ _ _ _ _ _ ht32)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id)
        (by unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]) hsret]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem get_signed_pre_key_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (entries : _) (dirBytes : _) (changed : _) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest))
    (hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine get_signed_pre_key_deser_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs
    entries dirBytes changed id b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r07c spF bufD bufB v8 q1 q2 q3 q4 q5 q6 q7 q8 capD capB SavedFrame post nm stackCap pEnd sEnd
    hsret _hsret8_bnd hspF_al h184_bnd _h192_bnd
    h19 h20 h22 h23 h24 h27 h29 hsp hsimd07c hcapD_ne hleD h63D hneD hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hvc4 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xc4; have hvd8 := hpl.no_veneers getSignedPreKeyPollAtom.id 0xd8
  have hv104 := hpl.no_veneers getSignedPreKeyPollAtom.id 0x104
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_deser h19 h20 h22 h23 h24 h27 h29 hsp]
  rw [hspk]; dsimp only [KyberPreKeyResultOwn]
  refine Reaches.mono_pre (by
    sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey
      (spF + 184#64) h184_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
  rw [ptsTo_split80 ((spF + 184#64) + 8#64) htail_len,
    show (spF + 184#64) + 8#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 8#64 = spF + 200#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 16#64 = spF + 208#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 24#64 = spF + 216#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 32#64 = spF + 224#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 48#64 = spF + 240#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 192#64) + 64#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn1
  · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
  · sym_steps; sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps; rw [show spF + 288#64 - 104#64 = spF + 184#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        sym_call (cli_drop_glue_spe_copy_word_ok hctx (spF + 184#64) 0x800000000000000e#64)
        sym_steps to 0x158; sym_bind_regs rEnd
        have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
        refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
          (hkont rEnd _ _ _ Hspk _ rfl rfl rfl hsimdEnd
            (bupd_spk_rest spF _ _ _ _ _ _ (bupd_spk_184_ok_deser spF _ _ _ _ _ _ _ _)) ?_)
        dsimp only [rEnd]; sep_rw [fuse_split80_sret8 sretPtr htail_len]
        have hres : (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full bsTail ∗ Hspk) ⊢
            PollReadySignedPreKeyResultOwn m.Block sretPtr (getSignedPreKeyOpt entries dirBytes changed id) := by
          unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn]
          exact hrec_spk sretPtr hsret
        sep_rw [hres]; exact Entails.rfl

theorem signed_pre_key_files_get_signed_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_signed_pre_key_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact get_signed_pre_key_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) with
      | error err => exact get_signed_pre_key_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest err physAvail slotsAvail hget hspk
      | ok rec => exact get_signed_pre_key_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs entries dirBytes changed id b0 bsRest rec physAvail slotsAvail hget hspk

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
