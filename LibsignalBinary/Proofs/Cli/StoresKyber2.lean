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
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` Poll Proof (`Cli.StoresKyber2`)

Proves the `0-sorry` `AbiCallOk` contract for `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}`
(`171i`) under `SpkFileBounded` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add sepConj_mono sepConj_mono_left bupd_intro bupd_mono bupd_trans bupd_frame_r sepExists_intro pure_sepConj_intro_left)
open CryptoVerification.RecordCodecs (SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS DECODE_SPK_PHYS DECODE_SPK_SLOTS DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (mov_w_id dirGetOpt_length_le_file_cap leBytes128_word128_exact split_ptsTo_word64 split_ptsTo_word128 headRelocatable_speAnyOwn headRelocatable_signedPreKeyRecordStructureOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40 ptsTo_split80 speOwn_to_any spe_copy_tag_own reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot cmn_neg2_ne cmn_neg1_ne)
open scoped LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
open LibsignalBinary.Proofs.Cli.StoresKyber1 (getKyberPreKeyPollAtom)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 decimalSpec_frameX16 decimalSpec_frameX30 decodeKyberPreKeySpec_frameX16 decodeKyberPreKeySpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30

/-! ## 1. Opaque Budget, `bupd`, & Word Splitting Helpers -/

private theorem bud2_init {a d g k : Nat} (h : 2 * d + 2 * g + k ≤ a) : d + g ≤ a := by omega
private theorem bud2_p2_end {a d g k : Nat} : a - (2 * d + 2 * g + k) ≤ a - d - g := by omega
private theorem bud2_p2_k {a d g k : Nat} (h : 2 * d + 2 * g + k ≤ a) : k ≤ a - d - g := by omega
private theorem bud2_p2k_end {a d g k : Nat} : a - (2 * d + 2 * g + k) ≤ a - d - g - k := by omega
private theorem bud2_p2_lr {a d g k : Nat} (h : 2 * d + 2 * g + k ≤ a) : d + g ≤ a - d - g := by omega
private theorem bud2_p4_end {a d g k : Nat} : a - (2 * d + 2 * g + k) ≤ a - d - g - d - g := by omega
private theorem bud2_p4_k {a d g k : Nat} (h : 2 * d + 2 * g + k ≤ a) : k ≤ a - d - g - d - g := by omega
private theorem bud2_p4k_eq {a d g k : Nat} : a - d - g - d - g - k = a - (2 * d + 2 * g + k) := by omega
private theorem bud2_fst {a d g : Nat} (h : d + g ≤ a) : d ≤ a := by omega
private theorem bud2_snd {a d g : Nat} (h : d + g ≤ a) : g ≤ a - d := by omega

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

theorem ptsTo_split40_at (p0 p8 p16 p24 : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40)
    (h8 : p0 + 8#64 = p8 := by bv_omega) (h16 : p0 + 16#64 = p16 := by bv_omega) (h24 : p0 + 24#64 = p24 := by bv_omega) :
    ptsTo p0 .full bs = (ptsToU64 p0 .full (word64OfBytesLE bs 0) ∗ ptsToU64 p8 .full (word64OfBytesLE (bs.drop 8) 0) ∗
      ptsToU64 p16 .full (word64OfBytesLE (bs.drop 16) 0) ∗ ptsToU128 p24 .full (word128OfBytesLE (bs.drop 24) 0)) := by
  subst h8 h16 h24
  rw [split_ptsTo_word64 p0 (n := 32) h, split_ptsTo_word64 (p0 + 8#64) (n := 24) (by simp [h]),
    split_ptsTo_word64 ((p0 + 8#64) + 8#64) (n := 16) (by simp [h])]; simp only [List.drop_drop, Nat.reduceAdd]
  have hw : ptsTo (((p0 + 8#64) + 8#64) + 8#64) .full (bs.drop 24) = ptsToU128 (p0 + 24#64) .full (word128OfBytesLE (bs.drop 24) 0) := by
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 24) (by simp [h]), show ((p0 + 8#64) + 8#64) + 8#64 = p0 + 24#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by rw [BitVec.add_assoc]; rfl]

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
    unfold ptsToU128; rw [leBytes128_word128_exact (xs := bs.drop 64) (by simp [h]), show (((((p0 + 8#64) + 8#64) + 8#64) + 8#64) + 16#64) + 16#64 = p0 + 64#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  rw [hw, show (p0 + 8#64) + 8#64 = p0 + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (p0 + 16#64) + 8#64 = p0 + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (p0 + 24#64) + 8#64 = p0 + 32#64 by rw [BitVec.add_assoc]; rfl,
    show (p0 + 32#64) + 16#64 = p0 + 48#64 by rw [BitVec.add_assoc]; rfl]

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem leBytes128_len (q : BitVec 128) : (leBytes128 q).length = 16 := rfl
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) : word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by rw [readSlice_leBytes64_pair]; simp
private theorem readSlice_leBytes128_pair (a b : BitVec 128) :
    AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32 = leBytes128 a ++ leBytes128 b := by unfold AtomSep.Pure.readSlice Arm64.leBytes128; rfl
private theorem ldp128_pair_fst (a b : BitVec 128) : word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 0 = a := by rw [readSlice_leBytes128_pair]; simp
private theorem ldp128_pair_snd (a b : BitVec 128) : word128OfBytesLE (AtomSep.Pure.readSlice (leBytes128 a ++ leBytes128 b) 0 32) 16 = b := by rw [readSlice_leBytes128_pair]; simp

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
private theorem ptsTo_leBytes64_pair (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) = (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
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
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗ ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢
      ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗ ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗ ptsTo (p + 32#64) .full (leBytes64 (word64OfBytesLE (bs.drop 24) 0)) ∗
      ptsTo (p + 40#64) .full (leBytes128 (word128OfBytesLE (bs.drop 32) 0)) ∗ ptsTo (p + 56#64) .full (leBytes128 (word128OfBytesLE (bs.drop 48) 0)) ∗
      ptsTo (p + 72#64) .full (leBytes128 (word128OfBytesLE (bs.drop 64) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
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
  rw [ptsTo_append_full (p + 56#64) (leBytes128 q0) (leBytes128 q1) (by simp only [leBytes128_len]; decide), leBytes128_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm
set_option hygiene false in
local macro "free_ne_vec_cbz" "(" bufV:ident "," capV:ident "," bsV:term "," hneV:ident "," hleV:ident "," paV:term "," saV:term ")" : tactic => `(tactic| (
  sym_branch hbr_c
  · exfalso; exact $hneV ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_c))
  refine reaches_forget_vec_data $bufV $capV $bsV $hleV (by (try dsimp +zetaDelta only at *); omega) (by sep_frame; exact Entails.rfl) ?_
  sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m $bufV $capV $paV $saV hdropPl hext.runtimeCtx hext.mallocCtx)))
private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢
private theorem spe_copy_tag_15_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) :
    (ptsTo (p + 8#64) .full (leBytes64 0x800000000000000f#64) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢ SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  sep_rw [fuse_40_sret8 p]
  have h := spe_copy_tag_own block (p + 8#64) 15 (bs := ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) hp (by decide) rfl
  unfold ptsToU64 at h
  rw [show speTagBaseWord + BitVec.ofNat 64 15 = 0x800000000000000f#64 by decide, show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h
  sep_rw [h]; exact Entails.rfl
private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {q0 q1 : BitVec 128} (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (leBytes128 q0 ++ leBytes128 q1)) ⊢ PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (leBytes128 q0 ++ leBytes128 q1))
  exact pure_sepConj_intro_left ⟨hp, by simp⟩ (by sep_perm)

/-! ## 2. Stack-Uninit Merging Helpers for Shared `+0x1f4 .. ret` Epilogue -/

private theorem uninit_48_of_3x16 (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16) ⊢ ptsToUninit a 48 := by
  have h : ptsToUninit a 48 = (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16) := by
    rw [ptsToUninit_add (addr := a) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 16) (by decide),
      show (a + 16#64) + 16#64 = a + 32#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem uninit_96_of_6x16 (a : BitVec 64) :
    (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16 ∗
      ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16) ⊢ ptsToUninit a 96 := by
  have h1 := uninit_48_of_3x16 a
  have h2 := uninit_48_of_3x16 (a + 48#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
  have h3 : ptsToUninit a 96 = (ptsToUninit a 48 ∗ ptsToUninit (a + 48#64) 48) :=
    ptsToUninit_add (addr := a) (m := 48) (n := 48) (by decide)
  exact Entails.trans (by sep_perm : _ ⊢ (ptsToUninit a 16 ∗ ptsToUninit (a + 16#64) 16 ∗ ptsToUninit (a + 32#64) 16) ∗
    (ptsToUninit (a + 48#64) 16 ∗ ptsToUninit (a + 64#64) 16 ∗ ptsToUninit (a + 80#64) 16))
    (Entails.trans (sepConj_mono h1 h2) (Entails.of_eq h3.symm))

private theorem uninit_24_of_3x8 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) ⊢ ptsToUninit a 24 := by
  have h : ptsToUninit a 24 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) := by
    rw [ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 8) (by decide),
      show (a + 8#64) + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem stack336_merge (spF : BitVec 64) :
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 48 ∗
      ptsToUninit (spF + 64#64) 96 ∗ ptsToUninit (spF + 160#64) 8 ∗ ptsToUninit (spF + 168#64) 24 ∗
      ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88 ∗ ptsToUninit (spF + 328#64) 8) ⊢
      ptsToUninit spF 336 := by
  have h : ptsToUninit spF 336 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 16#64) 48 ∗
        ptsToUninit (spF + 64#64) 96 ∗ ptsToUninit (spF + 160#64) 8 ∗ ptsToUninit (spF + 168#64) 24 ∗
        ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88 ∗ ptsToUninit (spF + 328#64) 8) := by
    rw [ptsToUninit_add (addr := spF) (m := 8) (n := 328) (by decide),
      ptsToUninit_add (addr := spF + 8#64) (m := 8) (n := 320) (by decide),
      show (spF + 8#64) + 8#64 = spF + 16#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 16#64) (m := 48) (n := 272) (by decide),
      show (spF + 16#64) + 48#64 = spF + 64#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 64#64) (m := 96) (n := 176) (by decide),
      show (spF + 64#64) + 96#64 = spF + 160#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 160#64) (m := 8) (n := 168) (by decide),
      show (spF + 160#64) + 8#64 = spF + 168#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 168#64) (m := 24) (n := 144) (by decide),
      show (spF + 168#64) + 24#64 = spF + 192#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 192#64) (m := 48) (n := 96) (by decide),
      show (spF + 192#64) + 48#64 = spF + 240#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 240#64) (m := 88) (n := 8) (by decide),
      show (spF + 240#64) + 88#64 = spF + 328#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_u128_3 (a : BitVec 64) (q0 q1 q2 : BitVec 128) :
    (ptsToU128 a .full q0 ∗ ptsToU128 (a + 16#64) .full q1 ∗ ptsToU128 (a + 32#64) .full q2) ⊢
      |==> ptsToUninit a 48 :=
  Entails.trans (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _)))
    (bupd_mono (uninit_48_of_3x16 a))

private theorem bupd_u128_6 (a : BitVec 64) (q0 q1 q2 q3 q4 q5 : BitVec 128) :
    (ptsToU128 a .full q0 ∗ ptsToU128 (a + 16#64) .full q1 ∗ ptsToU128 (a + 32#64) .full q2 ∗
      ptsToU128 (a + 48#64) .full q3 ∗ ptsToU128 (a + 64#64) .full q4 ∗ ptsToU128 (a + 80#64) .full q5) ⊢
      |==> ptsToUninit a 96 :=
  Entails.trans
    (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _)
      (bupd_sep (u128_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _))))))
    (bupd_mono (uninit_96_of_6x16 a))

private theorem bupd_u64_3 (a w0 w1 w2 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) ⊢
      |==> ptsToUninit a 24 :=
  Entails.trans (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (u64_to_uninit _ _)))
    (bupd_mono (uninit_24_of_3x8 a))

private theorem bupd_s240_split40_40 (spF w0 w1 w2 w3 : BitVec 64) (q4 : BitVec 128) :
    (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗
      ptsToU64 (spF + 256#64) .full w2 ∗ ptsToU64 (spF + 264#64) .full w3 ∗
      ptsToU128 (spF + 272#64) .full q4 ∗ ptsToUninit (spF + 288#64) 40) ⊢ |==> ptsToUninit (spF + 240#64) 88 := by
  have hm : ptsToUninit (spF + 240#64) 88 =
      (ptsToUninit (spF + 240#64) 8 ∗ ptsToUninit (spF + 248#64) 8 ∗ ptsToUninit (spF + 256#64) 8 ∗
        ptsToUninit (spF + 264#64) 8 ∗ ptsToUninit (spF + 272#64) 16 ∗ ptsToUninit (spF + 288#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 240#64) (m := 8) (n := 80) (by decide),
      show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 248#64) (m := 8) (n := 72) (by decide),
      show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 256#64) (m := 8) (n := 64) (by decide),
      show (spF + 256#64) + 8#64 = spF + 264#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 264#64) (m := 8) (n := 56) (by decide),
      show (spF + 264#64) + 8#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 272#64) (m := 16) (n := 40) (by decide),
      show (spF + 272#64) + 16#64 = spF + 288#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_s240_err_deser (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 : BitVec 128) {t32 : List (BitVec 8)} (ht : t32.length = 32) :
    (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗
      ptsToU64 (spF + 256#64) .full w2 ∗ ptsToU64 (spF + 264#64) .full w3 ∗
      ptsToU64 (spF + 272#64) .full w4 ∗ ptsToU128 (spF + 280#64) .full q5 ∗
      ptsTo (spF + 296#64) .full t32) ⊢ |==> ptsToUninit (spF + 240#64) 88 := by
  have hm : ptsToUninit (spF + 240#64) 88 =
      (ptsToUninit (spF + 240#64) 8 ∗ ptsToUninit (spF + 248#64) 8 ∗ ptsToUninit (spF + 256#64) 8 ∗
        ptsToUninit (spF + 264#64) 8 ∗ ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 16 ∗
        ptsToUninit (spF + 296#64) 32) := by
    rw [ptsToUninit_add (addr := spF + 240#64) (m := 8) (n := 80) (by decide),
      show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 248#64) (m := 8) (n := 72) (by decide),
      show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 256#64) (m := 8) (n := 64) (by decide),
      show (spF + 256#64) + 8#64 = spF + 264#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 264#64) (m := 8) (n := 56) (by decide),
      show (spF + 264#64) + 8#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 272#64) (m := 8) (n := 48) (by decide),
      show (spF + 272#64) + 8#64 = spF + 280#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 280#64) (m := 16) (n := 32) (by decide),
      show (spF + 280#64) + 16#64 = spF + 296#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (pts_to_uninit_len ht)))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_s240_ok_deser (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 q6 q7 : BitVec 128) :
    (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗
      ptsToU64 (spF + 256#64) .full w2 ∗ ptsToU64 (spF + 264#64) .full w3 ∗
      ptsToU64 (spF + 272#64) .full w4 ∗ ptsToU128 (spF + 280#64) .full q5 ∗
      ptsToU128 (spF + 296#64) .full q6 ∗ ptsToU128 (spF + 312#64) .full q7) ⊢ |==> ptsToUninit (spF + 240#64) 88 := by
  have hm : ptsToUninit (spF + 240#64) 88 =
      (ptsToUninit (spF + 240#64) 8 ∗ ptsToUninit (spF + 248#64) 8 ∗ ptsToUninit (spF + 256#64) 8 ∗
        ptsToUninit (spF + 264#64) 8 ∗ ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 16 ∗
        ptsToUninit (spF + 296#64) 16 ∗ ptsToUninit (spF + 312#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 240#64) (m := 8) (n := 80) (by decide),
      show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 248#64) (m := 8) (n := 72) (by decide),
      show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 256#64) (m := 8) (n := 64) (by decide),
      show (spF + 256#64) + 8#64 = spF + 264#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 264#64) (m := 8) (n := 56) (by decide),
      show (spF + 264#64) + 8#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 272#64) (m := 8) (n := 48) (by decide),
      show (spF + 272#64) + 8#64 = spF + 280#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 280#64) (m := 16) (n := 32) (by decide),
      show (spF + 280#64) + 16#64 = spF + 296#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 296#64) (m := 16) (n := 16) (by decide),
      show (spF + 296#64) + 16#64 = spF + 312#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _)
        (bupd_sep (u128_to_uninit _ _) (u128_to_uninit _ _))))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_s240_empty_vec (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16) :
    (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗
      ptsToU64 (spF + 256#64) .full w2 ∗ ptsToU64 (spF + 264#64) .full w3 ∗
      ptsTo ((spF + 240#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 288#64) 40) ⊢ |==> ptsToUninit (spF + 240#64) 88 := by
  rw [show (spF + 240#64) + 32#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl]
  have hm : ptsToUninit (spF + 240#64) 88 =
      (ptsToUninit (spF + 240#64) 8 ∗ ptsToUninit (spF + 248#64) 8 ∗ ptsToUninit (spF + 256#64) 8 ∗
        ptsToUninit (spF + 264#64) 8 ∗ ptsToUninit (spF + 272#64) 16 ∗ ptsToUninit (spF + 288#64) 40) := by
    rw [ptsToUninit_add (addr := spF + 240#64) (m := 8) (n := 80) (by decide),
      show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 248#64) (m := 8) (n := 72) (by decide),
      show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 256#64) (m := 8) (n := 64) (by decide),
      show (spF + 256#64) + 8#64 = spF + 264#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 264#64) (m := 8) (n := 56) (by decide),
      show (spF + 264#64) + 8#64 = spF + 272#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 272#64) (m := 16) (n := 40) (by decide),
      show (spF + 272#64) + 16#64 = spF + 288#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (pts_to_uninit_len hpad) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_local_336_rest (spF v8 c0 c1 c2 : BitVec 64) (q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128)
    {S240 : SepProp} (h240 : S240 ⊢ |==> ptsToUninit (spF + 240#64) 88) :
    (ptsToU64 (spF + 8#64) .full v8 ∗
      (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗
        ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
      (ptsToU64 (spF + 168#64) .full c0 ∗ ptsToU64 (spF + 176#64) .full c1 ∗ ptsToU64 (spF + 184#64) .full c2) ∗
      (ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗
      S240) ⊢
      |==> (ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 64#64) 96 ∗
        ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88) := by
  have h64 := bupd_u128_6 (spF + 64#64) q4 q5 q6 q7 q8 q9; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h64
  have h168 := bupd_u64_3 (spF + 168#64) c0 c1 c2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h168
  have h192 := bupd_u128_3 (spF + 192#64) q10 q11 q12; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h192
  exact bupd_sep (u64_to_uninit _ _) (bupd_sep h64 (bupd_sep h168 (bupd_sep h192 h240)))

/-! ## 3. `KyberPreKeyFiles::get_kyber_pre_key::{closure#0}` (`171i`) -/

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
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes0 ch0 nm ∧ DirValidRead entries dirBytes1 ch1 nm ∧
      SpkFileBounded entries dirBytes0 ch0 nm ∧ SpkFileBounded entries dirBytes1 ch1 nm ∧
      2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getKyberPreKeyPollSpec

private theorem reaches_init_slots_432 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (_hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToUninit (spF + 8#64) 152 ∗ ptsToUninit (spF + 192#64) 48) ∗ R)
    (hk : ∀ (v0 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128),
      Reaches onExit pc ((ptsToU64 (spF + 8#64) .full v0 ∗ ptsToU128 (spF + 16#64) .full q1 ∗
        ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗
        ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗
        ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗
        ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_init_u64 (spF + 8#64) (by sep_frame; exact Entails.rfl) fun v0 =>
    reaches_init_u128 (spF + 16#64) (by sep_frame; exact Entails.rfl) fun q1 => reaches_init_u128 (spF + 32#64) (by sep_frame; exact Entails.rfl) fun q2 =>
    reaches_init_u128 (spF + 48#64) (by sep_frame; exact Entails.rfl) fun q3 => reaches_init_u128 (spF + 64#64) (by sep_frame; exact Entails.rfl) fun q4 =>
    reaches_init_u128 (spF + 80#64) (by sep_frame; exact Entails.rfl) fun q5 => reaches_init_u128 (spF + 96#64) (by sep_frame; exact Entails.rfl) fun q6 =>
    reaches_init_u128 (spF + 112#64) (by sep_frame; exact Entails.rfl) fun q7 => reaches_init_u128 (spF + 128#64) (by sep_frame; exact Entails.rfl) fun q8 =>
    reaches_init_u128 (spF + 144#64) (by sep_frame; exact Entails.rfl) fun q9 => reaches_init_u128 (spF + 192#64) (by sep_frame; exact Entails.rfl) fun q10 =>
    reaches_init_u128 (spF + 208#64) (by sep_frame; exact Entails.rfl) fun q11 => reaches_init_u128 (spF + 224#64) (by sep_frame; exact Entails.rfl) fun q12 =>
    Reaches.mono_pre (by sep_perm) (hk v0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12))

private def SimdCsEq (a b : MachineRegs) : Prop := CalleeSavedPreserved { b with simd := a.simd } b

private theorem simdCsEq_trans {a b c d : MachineRegs} (h1 : SimdCsEq a b) (h2 : SimdCsEq c d)
    (h8 : c.simd.v8.truncate 64 = b.simd.v8.truncate 64 := by rfl)
    (h9 : c.simd.v9.truncate 64 = b.simd.v9.truncate 64 := by rfl)
    (h10 : c.simd.v10.truncate 64 = b.simd.v10.truncate 64 := by rfl)
    (h11 : c.simd.v11.truncate 64 = b.simd.v11.truncate 64 := by rfl)
    (h12 : c.simd.v12.truncate 64 = b.simd.v12.truncate 64 := by rfl)
    (h13 : c.simd.v13.truncate 64 = b.simd.v13.truncate 64 := by rfl)
    (h14 : c.simd.v14.truncate 64 = b.simd.v14.truncate 64 := by rfl)
    (h15 : c.simd.v15.truncate 64 = b.simd.v15.truncate 64 := by rfl) : SimdCsEq a d :=
  { d8_eq := h2.d8_eq.trans (h8.trans h1.d8_eq), d9_eq := h2.d9_eq.trans (h9.trans h1.d9_eq),
    d10_eq := h2.d10_eq.trans (h10.trans h1.d10_eq), d11_eq := h2.d11_eq.trans (h11.trans h1.d11_eq),
    d12_eq := h2.d12_eq.trans (h12.trans h1.d12_eq), d13_eq := h2.d13_eq.trans (h13.trans h1.d13_eq),
    d14_eq := h2.d14_eq.trans (h14.trans h1.d14_eq), d15_eq := h2.d15_eq.trans (h15.trans h1.d15_eq) }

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

private theorem eq_regs_058 {r : MachineRegs} {x19v x20v x21v x24v x25v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x24 = x24v ∧ r.x25 = x25v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x24 := x24v, x25 := x25v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7]

private theorem eq_regs_140 {r : MachineRegs} {x19v x20v x21v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩; cases r; dsimp only at h1 h2 h3 h4 h5 ⊢; rw [h1, h2, h3, h4, h5]

private theorem eq_regs_168 {r : MachineRegs} {x19v x20v x21v x22v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = x22v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x22 := x22v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6]

private theorem eq_regs_084 {r : MachineRegs} {x19v x20v x21v x22v x27v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = x22v ∧ r.x27 = x27v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x22 := x22v, x27 := x27v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7]

private theorem eq_restore_gpr_cs {rb0 r : MachineRegs} (h : CalleeSavedPreserved rb0 r) :
    r = { r with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23,
      x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } := by
  have h19 := h.x19_eq; have h20 := h.x20_eq; have h21 := h.x21_eq; have h22 := h.x22_eq
  have h23 := h.x23_eq; have h24 := h.x24_eq; have h25 := h.x25_eq; have h26 := h.x26_eq
  have h27 := h.x27_eq; have h28 := h.x28_eq; have h29 := h.x29_eq; have hsp := h.sp_eq
  cases r; dsimp only at *; rw [h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp]

private theorem reset_slot240 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16)
    (hperm : P ⊢ (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full w1 ∗ ptsToU64 (spF + 256#64) .full w2 ∗
      ptsToU64 (spF + 264#64) .full w3 ∗ ptsTo ((spF + 240#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 288#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 240#64) 88 ∗ R) post) : Reaches onExit pc P post := by
  refine reaches_reset_dir_get_slot (spF + 240#64) w0 w1 w2 w3 40 hpad (by decide) ?_ hk
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 240#64) + 16#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 240#64) + 24#64 = spF + 264#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 240#64) + 48#64 = spF + 288#64 by rw [BitVec.add_assoc]; rfl]; exact hperm

set_option maxHeartbeats 400000 in
private theorem reaches_get_028_to_058 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr0 : BitVec 64) (dqOt dqPath0 dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 : List (BitVec 8)) (ch0 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (pa0 sa0 : Nat)
    (hrb : rb0.x0 = pinBoxPtr ∧ rb0.x8 = sretPtr ∧ rb0.x29 = spF + 336#64 ∧ rb0.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (h168_bnd : (spF + 168#64).toNat + 24 ≤ 2 ^ 64) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hp0 : pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64) (hvr0 : DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat))
    (hpa : DECIMAL_PHYS + DIR_GET_PHYS ≤ pa0) (hsa : DECIMAL_SLOTS + DIR_GET_SLOTS ≤ sa0) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    let nm := decimalBytes id.toNat
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x028#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x058#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
        ptsToUninit (spF + 8#64) 152 ∗ ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa0 sa0)
      (∃ₛ (r : MachineRegs) (capD : Nat) (bufD v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128),
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x21 = bufD ∧ r.x24 = selfPtr ∧ r.x25 = BitVec.zeroExtend 64 id ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ capD ≠ 0 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU32 (pinBoxPtr + 8#64) .full id ∗
        ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗
        ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗
        ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗
        ptsToU128 (spF + 224#64) .full q12 ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗
        m.Block bufD capD ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes0 ch0 nm) ∗
        ptsToUninit (spF + 288#64) 40 ∗ DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗ ptsTo pathPtr0 dqPath0 dirBytes0 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (pa0 - DECIMAL_PHYS - DIR_GET_PHYS) (sa0 - DECIMAL_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x54
  have hr0 : rb0 = { rb0 with x0 := pinBoxPtr, x8 := sretPtr, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  refine reaches_init_slots_432 spF hspF (by sep_frame; exact Entails.rfl) fun v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 => ?_
  sym_steps
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  have hdec1_pre : (spF + 168#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ pa0 ∧ DECIMAL_SLOTS ≤ sa0 :=
    ⟨h168_bnd, bud2_fst hpa, bud2_fst hsa⟩
  sym_call (hintra.decimal_ok (spF + 168#64) id pa0 sa0)
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  rw [show spF + 336#64 - 96#64 = spF + 240#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl,
    ptsToUninit_add (addr := spF + 240#64) (m := 48) (n := 40) (by decide),
    show (spF + 240#64) + BitVec.ofNat 64 48 = spF + 288#64 by rw [BitVec.add_assoc]; rfl]
  have hget0_pre : (spF + 240#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ bufD.toNat + (decimalBytes id.toNat).length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes0 ch0 (decimalBytes id.toNat) ∧ DIR_GET_PHYS ≤ pa0 - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ sa0 - DECIMAL_SLOTS :=
    ⟨by omega, hp0, by omega, hvr0, bud2_snd hpa, bud2_snd hsa⟩
  sym_call (hintra.dir_get_ok (spF + 240#64) selfPtr pathPtr0 bufD dqOt dqPath0 .full dqFs entries dirBytes0 ch0 (decimalBytes id.toNat) (pa0 - DECIMAL_PHYS) (sa0 - DECIMAL_SLOTS))
  rw [show (spF + 168#64) + 8#64 = spF + 176#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 168#64) + 16#64 = spF + 184#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, capD, bufD, v8, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
  close_simd_cs

set_option maxHeartbeats 400000 in
private theorem reaches_ok_0f0_to_1f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 : MachineRegs) (spF bufB bufD : BitVec 64) (capB capD pa sa : Nat) (bsB bsD : List (BitVec 8))
    (hrb : rb0.x0 = bufB ∧ rb0.x1 = BitVec.ofNat 64 capB ∧ rb0.x21 = bufD ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hcB_ne : capB ≠ 0) (hleB : bsB.length ≤ capB) (h63B : capB < 2 ^ 63) (hneB : bufB ≠ 0#64)
    (hcD_ne : capD ≠ 0) (hleD : bsD.length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x0f0#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsTo bufB .full bsB ∗ ptsToUninit (bufB + BitVec.ofNat 64 bsB.length) (capB - bsB.length) ∗ m.Block bufB capB ∗
        ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗
        ptsTo bufD .full bsD ∗ ptsToUninit (bufD + BitVec.ofNat 64 bsD.length) (capD - bsD.length) ∗ m.Block bufD capD ∗ m.Heap pa sa)
      (∃ₛ r : MachineRegs, ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ m.Heap pa sa) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1dc := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1dc; have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with x0 := bufB, x1 := BitVec.ofNat 64 capB, x21 := bufD, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4⟩; cases rb0; dsimp only at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4]
  dsimp only; unfold ReachesAt; rw [hr0]; sym_branch hbr_cbnzB
  · refine reaches_forget_vec_data bufB capB bsB hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps; free_ne_vec_cbz (bufD, capD, bsD, hcD_ne, hleD, pa, sa); sym_pack_post []
  · exfalso; exact hcB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB))

set_option maxHeartbeats 400000 in
private theorem reaches_lr_0fc_to_140 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (rbPre : MachineRegs) (spF selfPtr pathPtr1 bufD bufB0 : BitVec 64)
    (capD capB0 p2 s2 : Nat) (dqLr dqPath1 dqFs : Dfrac) (entries : _) (dirBytes1 : _) (ch1 : _) (keyId : BitVec 32) (pad16_0 : List (BitVec 8))
    (hrb : rbPre.x1 = BitVec.ofNat 64 capB0 ∧ rbPre.x21 = bufD ∧ rbPre.x22 = bufB0 ∧ rbPre.x24 = selfPtr ∧ rbPre.x25 = BitVec.zeroExtend 64 keyId ∧ rbPre.x29 = spF + 336#64 ∧ rbPre.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (h168_bnd : (spF + 168#64).toNat + 24 ≤ 2 ^ 64) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64) (hvr1 : DirValidRead entries dirBytes1 ch1 (decimalBytes keyId.toNat))
    (hpad0 : pad16_0.length = 16) (hcapB0 : capB0 < 2 ^ 63) (hneB0 : bufB0 ≠ 0#64) (hcapD_ne : capD ≠ 0)
    (hleD : (decimalBytes keyId.toNat).length ≤ capD) (h63D : capD < 2 ^ 63) (hneD : bufD ≠ 0#64)
    (hp2 : DECIMAL_PHYS + DIR_GET_PHYS ≤ p2) (hs2 : DECIMAL_SLOTS + DIR_GET_SLOTS ≤ s2) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    let nm := decimalBytes keyId.toNat
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x0fc#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x140#64)
      (ctx ∗ regsOwn rbPre ∗ StackBelow spF stackCap ∗
        (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗
        ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗ ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
        ptsToU64 (spF + 240#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 248#64) .full (BitVec.ofNat 64 capB0) ∗
        ptsToU64 (spF + 256#64) .full bufB0 ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗ ptsTo ((spF + 240#64) + 32#64) .full pad16_0 ∗ ptsToUninit (spF + 288#64) 40 ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2)
      (∃ₛ (r : MachineRegs) (capD1 : Nat) (bufD1 : BitVec 64),
        ⌜(r.x19 = rbPre.x19 ∧ r.x20 = rbPre.x20 ∧ r.x21 = bufD1 ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧ SimdCsEq rbPre r ∧
          capD1 ≠ 0 ∧ nm.length ≤ capD1 ∧ capD1 < 2 ^ 63 ∧ bufD1 ≠ 0#64 ∧ bufD1.toNat + capD1 ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsTo bufD1 .full nm ∗ ptsToUninit (bufD1 + BitVec.ofNat 64 nm.length) (capD1 - nm.length) ∗
        m.Block bufD1 capD1 ∗ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes1 ch1 nm) ∗
        ptsToUninit (spF + 288#64) 40 ∗ DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap (p2 - DECIMAL_PHYS - DIR_GET_PHYS) (s2 - DECIMAL_SLOTS - DIR_GET_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv108 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x108; have hv11c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x11c
  have hv128 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x128; have hv13c := hpl.no_veneers getKyberPreKeyPollAtom.id 0x13c
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hrPre : rbPre = { rbPre with
      x1 := BitVec.ofNat 64 capB0, x21 := bufD, x22 := bufB0,
      x24 := selfPtr, x25 := BitVec.zeroExtend 64 keyId, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases rbPre; dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢; rw [h1, h2, h3, h4, h5, h6, h7]
  dsimp only; unfold ReachesAt; rw [hrPre]; clear hrPre
  refine reaches_bind_framed (nextPc := pl.atomAddr getKyberPreKeyPollAtom.id + 0x10c#64)
    (A := ctx ∗ regsOwn _ ∗ StackBelow spF _ ∗
      (if capB0 = 0 then emp else ptsTo bufB0 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB0 + 0#64) capB0 ∗ m.Block bufB0 capB0)) ∗
      m.Heap p2 s2)
    (Q := ∃ₛ r0 : MachineRegs, ⌜CalleeSavedPreserved { rbPre with
        x1 := BitVec.ofNat 64 capB0, x21 := bufD, x22 := bufB0,
        x24 := selfPtr, x25 := BitVec.zeroExtend 64 keyId, x29 := spF + 336#64, sp := spF } r0⌝ ∗
      regsOwn r0 ∗ StackBelow spF _ ∗ m.Heap p2 s2)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : capB0 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        simp only [hc0, ↓reduceIte]; sym_pack_post []
      · have hc_ne : capB0 ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufB0 capB0 [] (Nat.zero_le capB0) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB0 capB0 p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post [])
    ?_
  sym_open_inv as ⟨r0, hcs0⟩; rw [eq_restore_gpr_cs hcs0]
  sym_steps; free_ne_vec_cbz (bufD, capD, (decimalBytes keyId.toNat), hcapD_ne, hleD, p2, s2)
  refine reaches_forget_vecHdr24 (spF + 168#64) _ _ _ (by
    rw [show (spF + 168#64) + 8#64 = spF + 176#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 168#64) + 16#64 = spF + 184#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
  refine reset_slot240 spF _ _ _ _ hpad0 (by sep_frame; exact Entails.rfl) ?_
  sym_steps
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 keyId))).truncate 32 = keyId := by rw [mov_w_id]; simp
  have hdec2_pre : (spF + 168#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ p2 ∧ DECIMAL_SLOTS ≤ s2 :=
    ⟨h168_bnd, bud2_fst hp2, bud2_fst hs2⟩
  sym_call (hintra.decimal_ok (spF + 168#64) keyId p2 s2)
  unfold RustVecU8Own; sym_open_inv as ⟨capD1, bufD1, _, hleD1, h63D1, hneD1, hbufD1⟩
  have hcapD1_ne : capD1 ≠ 0 := by have := decimalBytes_length_pos keyId.toNat; omega
  simp only [hcapD1_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  rw [show spF + 336#64 - 96#64 = spF + 240#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  have hget1_pre : (spF + 240#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
      bufD1.toNat + (decimalBytes keyId.toNat).length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes1 ch1 (decimalBytes keyId.toNat) ∧
      DIR_GET_PHYS ≤ p2 - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ s2 - DECIMAL_SLOTS :=
    ⟨by omega, hp1, by omega, hvr1, bud2_snd hp2, bud2_snd hs2⟩
  sym_call (hintra.dir_get_ok (spF + 240#64) (selfPtr + 40#64) pathPtr1 bufD1
    dqLr dqPath1 .full dqFs entries dirBytes1 ch1 (decimalBytes keyId.toNat) (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS))
  rw [show (spF + 168#64) + 8#64 = spF + 176#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 168#64) + 16#64 = spF + 184#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs rbEnd; sym_pack_post [rbEnd, capD1, bufD1]; close_simd_cs

set_option maxHeartbeats 400000 in
private theorem reaches_lr_140_to_168 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr bufD1 v8 : BitVec 64) (p4 s4 : Nat) (b1 : BitVec 8) (bs1 : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x21 = bufD1 ∧ rb0.x29 = spF + 336#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64)
    (hlen_fc1 : (b1 :: bs1).length ≤ FILE_CAP) (hspk1_steps : spkDecodeSteps (bs1.length + 1) .empty (b1 :: bs1) ≤ 5)
    (hp4 : DECODE_SPK_PHYS ≤ p4) (hs4 : DECODE_SPK_SLOTS ≤ s4) :
    let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
    ReachesAt onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x140#64) (pl.atomAddr getKyberPreKeyPollAtom.id + 0x168#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 8#64) .full v8 ∗
        ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (some (b1 :: bs1)) ∗
        ptsToUninit (spF + 288#64) 40 ∗ m.Heap p4 s4)
      (∃ₛ (r : MachineRegs) (capB1 : Nat) (bufB1 : BitVec 64),
        ⌜(r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x21 = bufD1 ∧ r.x22 = bufB1 ∧ r.x29 = spF + 336#64 ∧ r.sp = spF) ∧
          SimdCsEq rb0 r ∧ capB1 ≠ 0 ∧ (b1 :: bs1).length ≤ capB1 ∧ capB1 < 2 ^ 63 ∧ bufB1 ≠ 0#64 ∧ bufB1.toNat + capB1 ≤ 2 ^ 64⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB1) ∗
        KyberPreKeyResultOwn m.Block (spF + 240#64) .full (KyberPreKeyRecord.deserialize (b1 :: bs1)) ∗
        ptsTo bufB1 .full (b1 :: bs1) ∗ ptsToUninit (bufB1 + BitVec.ofNat 64 (b1 :: bs1).length) (capB1 - (b1 :: bs1).length) ∗
        m.Block bufB1 capB1 ∗ m.Heap (p4 - DECODE_SPK_PHYS) (s4 - DECODE_SPK_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv164 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x164
  have hr0 : rb0 = { rb0 with x19 := pinBoxPtr, x20 := sretPtr, x21 := bufD1, x29 := spF + 336#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_1, _, _, hpad1⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]; unfold RustVecU8Own; sym_open_inv as ⟨capB1, bufB1, _, hleB1, h63B1, hneB1, hbufB1⟩
  have hcapB1_ne : capB1 ≠ 0 := by simp at hleB1; omega
  simp only [hcapB1_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len1
  · exfalso; have : (b1 :: bs1).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB1 ⊢; omega)).mp (by simpa using hbr_len1); simp at this
  · refine reset_slot240 spF _ _ _ _ hpad1 (by sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show spF + 336#64 - 96#64 = spF + 240#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    have hbufB1_len : bufB1.toNat + (bs1.length + 1) ≤ 2 ^ 64 := by simp at hleB1; omega
    have hdec_k1_pre : DECODE_SPK_PHYS ≤ p4 ∧ DECODE_SPK_SLOTS ≤ s4 := ⟨hp4, hs4⟩
    sym_call (hintra.decode_kyber_pre_key_ok (spF + 240#64) bufB1 .full (b1 :: bs1) p4 s4 nofun)
    sym_bind_regs rbEnd; sym_pack_post [rbEnd, capB1, bufB1]; close_simd_cs

/-! ## 4. Shared CPS Entry Prologue (`0x000..0x058`) & Exit Epilogue (`0x1f4..ret`) -/

/-- Continuation type for returning via `getKyberPreKeyPollAtom + 0x1f4 .. ret`. -/
private abbrev GetKyberEpilogueKont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : FsPath → Option FsEntry)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  ∀ (rb1f4 : MachineRegs) (q16 q32 q48 : BitVec 128) (SretExtra LocalRest : SepProp),
    rb1f4.x19 = pinBoxPtr → rb1f4.x20 = sretPtr → rb1f4.sp = spF → SimdCsEq rb0 rb1f4 →
    (LocalRest ⊢ |==> (ptsToUninit (spF + 8#64) 8 ∗ ptsToUninit (spF + 64#64) 96 ∗
      ptsToUninit (spF + 168#64) 24 ∗ ptsToUninit (spF + 192#64) 48 ∗ ptsToUninit (spF + 240#64) 88)) →
    ((ptsTo sretPtr .full (leBytes64 rb1f4.x23) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb1f4.x22) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 rb1f4.x26) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb1f4.x27) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 rb1f4.x28) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q48) ∗
      ptsTo (sretPtr + 56#64) .full (leBytes128 q16) ∗ ptsTo (sretPtr + 72#64) .full (leBytes128 q32) ∗
      SretExtra) ⊢
      PollReadySignedPreKeyResultOwn m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id)) →
    Reaches onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x1f4#64)
      (ctx ∗ regsOwn rb1f4 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
        ptsToU128 (spF + 16#64) .full q16 ∗ ptsToU128 (spF + 32#64) .full q32 ∗ ptsToU128 (spF + 48#64) .full q48 ∗
        LocalRest ∗ SretExtra ∗ ptsToUninit sretPtr 88 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
        ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post

set_option maxHeartbeats 400000 in
/-- Shared entry prologue (`0x000..0x058`) and exit epilogue (`0x1f4..ret`) for all 7 branches. -/
private theorem get_kyber_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hk : ∀ (rb0 r058 : MachineRegs) (spF bufD v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128)
      (capD : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
      let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 → selfPtr.toNat + 80 ≤ 2 ^ 64 →
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 → pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 →
      DirValidRead entries dirBytes0 ch0 nm → DirValidRead entries dirBytes1 ch1 nm →
      SpkFileBounded entries dirBytes0 ch0 nm → SpkFileBounded entries dirBytes1 ch1 nm →
      2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail →
      2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail →
      spF.toNat + 432 ≤ 2 ^ 64 → spF.toNat % 16 = 0 →
      (spF + 168#64).toNat + 24 ≤ 2 ^ 64 → (spF + 240#64).toNat + 88 ≤ 2 ^ 64 → (spF + 248#64).toNat + 48 ≤ 2 ^ 64 →
      r058.x19 = pinBoxPtr → r058.x20 = sretPtr → r058.x21 = bufD → r058.x24 = selfPtr →
      r058.x25 = BitVec.zeroExtend 64 id → r058.x29 = spF + 336#64 → r058.sp = spF →
      SimdCsEq rb0 r058 → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 → bufD.toNat + capD ≤ 2 ^ 64 →
      GetKyberEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
        entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail SavedFrame post →
      Reaches onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x058#64)
        (ctx ∗ regsOwn r058 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗
          ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗
          ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗
          ptsToU128 (spF + 224#64) .full q12 ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗
          ptsToU64 (spF + 176#64) .full bufD ∗ ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes0 ch0 nm) ∗
          ptsToUninit (spF + 288#64) 40 ∗ ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
          DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
          ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2) post) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [getKyberPreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself80, hp0, hp1, hvr0, hvr1, hspk0, hspk1, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 432; sym_steps to 0x028
  let spF := rb.sp - 432#64
  have hspF : spF.toNat + 432 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 432 + 432 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h168_bnd : (spF + 168#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 168 < _; omega)]; change spF.toNat + 168 + 24 ≤ _; omega
  have h240_bnd : (spF + 240#64).toNat + 88 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 240 < _; omega)]; change spF.toNat + 240 + 88 ≤ _; omega
  have h248_bnd : (spF + 248#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 248 < _; omega)]; change spF.toNat + 248 + 48 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  sym_bind_regs rb028
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_get_028_to_058 hpl hctx hintra rb028 spF rb.x8 rb.x0 selfPtr pathPtr0 dqOt dqPath0 dqFs entries dirBytes0 ch0 id physAvail slotsAvail
      ⟨rfl, rfl, rfl, rfl⟩ hspF_al hspF h168_bnd h240_bnd hp0 hvr0 (bud2_init hphys) (bud2_init hslots)) ?_
  sym_open_inv as ⟨r058, capD, bufD, v8, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12,
    h19_058, h20_058, h21_058, h24_058, h25_058, h29_058, hsp_058, hsimd058, hcapD_ne, hleD, h63D, hneD, hbufD⟩
  dsimp +zetaDelta only [rb028] at hsimd058; clear rb028
  refine Reaches.mono_pre (by sep_perm) (hk rb r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 160#64) 8 ∗ ptsToUninit (spF + 328#64) 8 ∗
      ptsTo (spF + 336#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo (spF + 352#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
      ptsTo (spF + 368#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (spF + 384#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spF + 400#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spF + 416#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU64 rb.x0 .full selfPtr ∗ ptsToU32 (rb.x0 + 8#64) .full id ∗
      ptsToU8 (rb.x0 + 12#64) .full 0#8 ∗ ptsToUninit (rb.x0 + 13#64) 3 ∗ m.Block rb.x0 16) _
    hsret hsret8_bnd hself80 hp0 hp1 hvr0 hvr1 hspk0 hspk1 hphys hslots hspF hspF_al h168_bnd h240_bnd h248_bnd
    h19_058 h20_058 h21_058 h24_058 h25_058 h29_058 hsp_058 hsimd058 hcapD_ne hleD h63D hneD hbufD ?_)
  intro rb1f4 q16 q32 q48 SretExtra LocalRest h19 h20 hsp1 hsimd1 hloc hsret_pack
  have hrb1f4 : rb1f4 = { rb1f4 with x19 := rb.x0, x20 := rb.x8, sp := spF } := by
    cases rb1f4; dsimp only at *; rw [h19, h20, hsp1]
  rw [hrb1f4]; dsimp only [SimdCsEq] at hsimd1
  sym_steps to 0x234
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ LocalRest ∗ _)
    (Entails.trans (sepConj_mono_left _ hloc) (bupd_frame_r _ _))) ?_
  have h48 := bupd_u128_3 (spF + 16#64) q16 q32 q48; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    (ptsToU128 (spF + 16#64) .full q16 ∗ ptsToU128 (spF + 32#64) .full q32 ∗ ptsToU128 (spF + 48#64) .full q48) ∗ _)
    (Entails.trans (sepConj_mono_left _ h48) (bupd_frame_r _ _))) ?_
  refine Reaches.mono_pre (by
    norm_epilogue
    sep_rw [stack336_merge spF]
    sep_rw [hsret_pack]; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  dsimp only [spF]; rw [BitVec.sub_add_cancel]
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

set_option maxHeartbeats 400000 in
/-- Shared one-time deserialize prologue (`0x058..0x084`) for `ot_err` & `ot_ok`. -/
private theorem get_kyber_ot_deser_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0))
    (hk : ∀ (rb0 r084 : MachineRegs) (spF bufD bufB0 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128)
      (capD capB0 : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
      let p2d := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS
      let s2d := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 → (spF + 240#64).toNat + 88 ≤ 2 ^ 64 → (spF + 248#64).toNat + 48 ≤ 2 ^ 64 →
      r084.x19 = pinBoxPtr → r084.x20 = sretPtr → r084.x21 = bufD → r084.x22 = bufB0 →
      r084.x27 = spF + 240#64 → r084.x29 = spF + 336#64 → r084.sp = spF →
      SimdCsEq rb0 r084 → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 →
      capB0 ≠ 0 → (b0 :: bs0).length ≤ capB0 → capB0 < 2 ^ 63 → bufB0 ≠ 0#64 →
      GetKyberEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
        entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail SavedFrame post →
      Reaches onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x084#64)
        (ctx ∗ regsOwn r084 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB0) ∗
          ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗
          ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗
          ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗
          ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12 ∗
          ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
          ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsTo bufB0 .full (b0 :: bs0) ∗ ptsToUninit (bufB0 + BitVec.ofNat 64 (b0 :: bs0).length) (capB0 - (b0 :: bs0).length) ∗ m.Block bufB0 capB0 ∗
          KyberPreKeyResultOwn m.Block (spF + 240#64) .full (KyberPreKeyRecord.deserialize (b0 :: bs0)) ∗
          ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
          DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
          ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2d s2d) post) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv80 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x80
  refine get_kyber_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail
    fun rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD SavedFrame post
      hsret hsret8 _ _ _ hvr0 _ hspk0 _ hphys hslots _ hspF_al _ h240_bnd h248_bnd
      h19 h20 h21 h24 h25 h29 hsp_058 hsimd058 hcapD_ne hleD h63D hneD _ hfinish => ?_
  rw [eq_regs_058 ⟨h19, h20, h21, h24, h25, h29, hsp_058⟩]
  let nm := decimalBytes id.toNat
  let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some (b0 :: bs0) from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, hleB0, h63B0, hneB0, hbufB0⟩
  have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
  simp only [hcapB0_ne, ↓reduceIte]; have hlen_fc0 : (b0 :: bs0).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvr0 hget0
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len0
  · exfalso; have : (b0 :: bs0).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB0 ⊢; omega)).mp (by simpa using hbr_len0); simp at this
  · refine reset_slot240 spF _ _ _ _ hpad0 (by sep_frame; exact Entails.rfl) ?_
    sym_steps; rw [show spF + 336#64 - 96#64 = spF + 240#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    have hbufB0_len : bufB0.toNat + (bs0.length + 1) ≤ 2 ^ 64 := by simp at hleB0; omega
    have hspk0_steps : spkDecodeSteps (bs0.length + 1) .empty (b0 :: bs0) ≤ 5 := hspk0 (b0 :: bs0) hget0
    have hdec_k0_pre : DECODE_SPK_PHYS ≤ p2 ∧ DECODE_SPK_SLOTS ≤ s2 := ⟨bud2_p2_k hphys, bud2_p2_k hslots⟩
    sym_call (hintra.decode_kyber_pre_key_ok (spF + 240#64) bufB0 .full (b0 :: bs0) p2 s2 nofun)
    sym_bind_regs r084
    have hsimd_tr : SimdCsEq rb0 r084 := by dsimp +zetaDelta only [r084]; exact simdCsEq_of_csp hsimd058 ‹CalleeSavedPreserved _ _›
    exact Reaches.mono_pre (by sep_perm) (hk rb0 r084 spF bufD bufB0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD capB0 SavedFrame post
      hsret hsret8 hspF_al h240_bnd h248_bnd rfl rfl rfl rfl rfl rfl rfl hsimd_tr
      hcapD_ne hleD h63D hneD hcapB0_ne hleB0 h63B0 hneB0 hfinish)

set_option maxHeartbeats 400000 in
/-- Shared last-resort prologue (`0x058..0x140`) for all 4 `lr_*` branches. -/
private theorem get_kyber_lr_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hk : ∀ (rb0 r140 : MachineRegs) (spF bufD1 v8 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128)
      (capD1 : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
      let p4 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - DIR_GET_PHYS
      let s4 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      DirValidRead entries dirBytes1 ch1 nm → SpkFileBounded entries dirBytes1 ch1 nm →
      2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail →
      2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail →
      spF.toNat % 16 = 0 → (spF + 240#64).toNat + 88 ≤ 2 ^ 64 → (spF + 248#64).toNat + 48 ≤ 2 ^ 64 →
      r140.x19 = pinBoxPtr → r140.x20 = sretPtr → r140.x21 = bufD1 → r140.x29 = spF + 336#64 → r140.sp = spF →
      SimdCsEq rb0 r140 → capD1 ≠ 0 → nm.length ≤ capD1 → capD1 < 2 ^ 63 → bufD1 ≠ 0#64 →
      GetKyberEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
        entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail SavedFrame post →
      Reaches onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x140#64)
        (ctx ∗ regsOwn r140 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗
          ptsToU128 (spF + 48#64) .full q3 ∗ ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗
          ptsToU128 (spF + 96#64) .full q6 ∗ ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗
          ptsToU128 (spF + 144#64) .full q9 ∗ ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗
          ptsToU128 (spF + 224#64) .full q12 ∗ ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗
          ptsToU64 (spF + 176#64) .full bufD1 ∗ ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD1 .full nm ∗ ptsToUninit (bufD1 + BitVec.ofNat 64 nm.length) (capD1 - nm.length) ∗ m.Block bufD1 capD1 ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 240#64) .full (dirGetOpt entries dirBytes1 ch1 nm) ∗
          ptsToUninit (spF + 288#64) 40 ∗ ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
          DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
          ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap p4 s4) post) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  refine get_kyber_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail
    fun rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD SavedFrame post
      hsret hsret8 _ _ hp1 _ hvr1 _ hspk1 hphys hslots _ hspF_al h168_bnd h240_bnd h248_bnd
      h19 h20 h21 h24 h25 h29 hsp_058 hsimd058 hcapD_ne hleD h63D hneD _ hfinish => ?_
  rw [eq_regs_058 ⟨h19, h20, h21, h24, h25, h29, hsp_058⟩]
  let nm := decimalBytes id.toNat
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some [] from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, _, h63B0, hneB0, _⟩
  simp only [List.length_nil, ↓reduceIte]
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; sym_bind_regs rbPre
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_lr_0fc_to_140 hpl hctx hext hintra rbPre spF selfPtr pathPtr1 bufD bufB0
      capD capB0 _ _ dqLr dqPath1 dqFs entries dirBytes1 ch1 id pad16_0
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al h168_bnd h240_bnd hp1 hvr1 hpad0 h63B0 hneB0
      hcapD_ne hleD h63D hneD (bud2_p2_lr hphys) (bud2_p2_lr hslots)) ?_
  sym_open_inv as ⟨r140, capD1, bufD1, h19_140, h20_140, h21_140, h29_140, hsp_140, hsimd140, hcapD1_ne, hleD1, h63D1, hneD1, _⟩
  dsimp +zetaDelta only [rbPre] at h19_140 h20_140 hsimd140
  have hsimd_tr : SimdCsEq rb0 r140 := simdCsEq_trans hsimd058 hsimd140
  exact Reaches.mono_pre (by sep_perm) (hk rb0 r140 spF bufD1 r058.x9 q1 q2 q3 q7 q8 q9 q7 q8 q9 q7 q8 q9 capD1 SavedFrame post
    hsret hsret8 hvr1 hspk1 hphys hslots hspF_al h240_bnd h248_bnd
    h19_140 h20_140 h21_140 h29_140 hsp_140 hsimd_tr hcapD1_ne hleD1 h63D1 hneD1 hfinish)

set_option maxHeartbeats 400000 in
/-- Shared last-resort deserialize prologue (`0x140..0x168`) for `lr_err` & `lr_ok`. -/
private theorem get_kyber_lr_deser_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8))
    (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (b1 : BitVec 8) (bs1 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hk : ∀ (rb0 r168 : MachineRegs) (spF bufD1 bufB1 : BitVec 64) (q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : BitVec 128)
      (capD1 capB1 : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let nm := decimalBytes id.toNat
      let stackCap := 12720 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 432
      let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
      let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
      sretPtr.toNat + 88 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 → (spF + 240#64).toNat + 88 ≤ 2 ^ 64 → (spF + 248#64).toNat + 48 ≤ 2 ^ 64 →
      r168.x19 = pinBoxPtr → r168.x20 = sretPtr → r168.x21 = bufD1 → r168.x22 = bufB1 →
      r168.x29 = spF + 336#64 → r168.sp = spF →
      SimdCsEq rb0 r168 → capD1 ≠ 0 → nm.length ≤ capD1 → capD1 < 2 ^ 63 → bufD1 ≠ 0#64 →
      capB1 ≠ 0 → (b1 :: bs1).length ≤ capB1 → capB1 < 2 ^ 63 → bufB1 ≠ 0#64 →
      GetKyberEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
        entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail SavedFrame post →
      Reaches onExit (pl.atomAddr getKyberPreKeyPollAtom.id + 0x168#64)
        (ctx ∗ regsOwn r168 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB1) ∗
          ptsToU128 (spF + 16#64) .full q1 ∗ ptsToU128 (spF + 32#64) .full q2 ∗ ptsToU128 (spF + 48#64) .full q3 ∗
          ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗
          ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9 ∗
          ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12 ∗
          ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
          ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD1 .full nm ∗ ptsToUninit (bufD1 + BitVec.ofNat 64 nm.length) (capD1 - nm.length) ∗ m.Block bufD1 capD1 ∗
          ptsTo bufB1 .full (b1 :: bs1) ∗ ptsToUninit (bufB1 + BitVec.ofNat 64 (b1 :: bs1).length) (capB1 - (b1 :: bs1).length) ∗ m.Block bufB1 capB1 ∗
          KyberPreKeyResultOwn m.Block (spF + 240#64) .full (KyberPreKeyRecord.deserialize (b1 :: bs1)) ∗
          ptsToUninit sretPtr 88 ∗
          DirOwn m.Block selfPtr pathPtr0 dirBytes0.length dqOt ch0 ∗
          DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length dqLr ch1 ∗
          ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  refine get_kyber_lr_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0
    fun rb0 r140 spF bufD1 v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 SavedFrame post
      hsret hsret8 hvr1 hspk1 hphys hslots hspF_al h240_bnd h248_bnd
      h19 h20 h21 h29 hsp_140 hsimd140 hcapD1_ne hleD1 h63D1 hneD1 hfinish => ?_
  rw [eq_regs_140 ⟨h19, h20, h21, h29, hsp_140⟩]
  rw [show dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1) from hget1]
  sym_bind_regs rb140
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_lr_140_to_168 hpl hctx hintra rb140 spF pinBoxPtr sretPtr bufD1 v8 _ _ b1 bs1
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hspF_al h240_bnd (dirGetOpt_length_le_file_cap hvr1 hget1) (hspk1 (b1 :: bs1) hget1)
      (bud2_p4_k hphys) (bud2_p4_k hslots)) ?_
  sym_open_inv as ⟨r168, capB1, bufB1, h19_168, h20_168, h21_168, h22_168, h29_168, hsp_168, hsimd168, hcapB1_ne, hleB1, h63B1, hneB1, _⟩
  dsimp +zetaDelta only [rb140] at hsimd168
  have hsimd_tr : SimdCsEq rb0 r168 := simdCsEq_trans hsimd140 hsimd168
  rw [bud2_p4k_eq (a := physAvail) (d := DECIMAL_PHYS) (g := DIR_GET_PHYS) (k := DECODE_SPK_PHYS),
      bud2_p4k_eq (a := slotsAvail) (d := DECIMAL_SLOTS) (g := DIR_GET_SLOTS) (k := DECODE_SPK_SLOTS)]
  exact Reaches.mono_pre (by sep_perm) (hk rb0 r168 spF bufD1 bufB1 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 capB1 SavedFrame post
    hsret hsret8 hspF_al h240_bnd h248_bnd h19_168 h20_168 h21_168 h22_168 h29_168 hsp_168 hsimd_tr
    hcapD1_ne hleD1 h63D1 hneD1 hcapB1_ne hleB1 h63B1 hneB1 hfinish)

/-! ## 5. Per-Branch Poll Lemmas -/

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  refine get_kyber_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail
    fun rb0 r058 spF bufD v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD SavedFrame post
      hsret hsret8 _ _ _ _ _ _ _ _ _ _ hspF_al _ h240_bnd _
      h19 h20 h21 h24 h25 h29 hsp_058 hsimd058 hcapD_ne hleD h63D hneD _ hfinish => ?_
  rw [eq_regs_058 ⟨h19, h20, h21, h24, h25, h29, hsp_058⟩]
  let nm := decimalBytes id.toNat
  let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
  rw [show dirGetOpt entries dirBytes0 ch0 nm = none from hget0]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 240#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40_at _ (spF + 256#64) (spF + 264#64) (spF + 272#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; free_ne_vec_cbz (bufD, capD, nm, hcapD_ne, hleD, p2, s2)
    sym_bind_regs rb1f4
    have hsimd_tr : SimdCsEq rb0 rb1f4 := by dsimp +zetaDelta only [rb1f4]; exact simdCsEq_of_csp hsimd058 ‹CalleeSavedPreserved _ _›
    let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
    let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
    let LocalRest :=
      ptsToU64 (spF + 8#64) .full v8 ∗
      (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗
        ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
      (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
      (ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗
      (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (spF + 256#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (spF + 272#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗ ptsToUninit (spF + 288#64) 40)
    refine Reaches.mono_pre (by
      have hm := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud2_p2_end bud2_p2_end
      sep_rw [hm]
      dsimp only [LocalRest, pEnd, sEnd]; sep_perm)
      (hfinish rb1f4 q1 q2 (word128OfBytesLE (bsTail.drop 24) 0) Hspe LocalRest rfl rfl rfl hsimd_tr
        (bupd_local_336_rest spF v8 _ _ _ q4 q5 q6 q7 q8 q9 q10 q11 q12 (bupd_s240_split40_40 spF _ _ _ _ _))
        (by
          dsimp +zetaDelta only [rb1f4]
          sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
          have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
            rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8
          sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]) hsret]
          exact Entails.rfl))
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) (hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) = .error err) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1dc := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1dc; have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  refine get_kyber_ot_deser_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 physAvail slotsAvail hget0
    fun rb0 r084 spF bufD bufB0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD capB0 SavedFrame post
      hsret hsret8 hspF_al _ h248_bnd h19 h20 h21 h22 h27 h29 hsp_084 hsimd084
      hcapD_ne hleD h63D hneD hcapB0_ne hleB0 h63B0 hneB0 hfinish => ?_
  rw [eq_regs_084 ⟨h19, h20, h21, h22, h27, h29, hsp_084⟩]
  let nm := decimalBytes id.toNat
  let p2d := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS
  let s2d := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS
  rw [hdec0]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 240#64) + 56#64 = spF + 296#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block (spF + 248#64) h248_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
  rw [ptsTo_split40_at _ (spF + 264#64) (spF + 272#64) (spF + 280#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; free_ne_vec_cbz (bufB0, capB0, (b0 :: bs0), hcapB0_ne, hleB0, p2d, s2d)
  sym_steps; free_ne_vec_cbz (bufD, capD, nm, hcapD_ne, hleD, p2d, s2d)
  sym_bind_regs rb1f4
  have hsimd_tr : SimdCsEq rb0 rb1f4 := by
    unfold SimdCsEq at hsimd084 ⊢; repeat cases ‹CalleeSavedPreserved _ _›
    dsimp +zetaDelta only [rb1f4]
    exact { d8_eq := by simp only [*], d9_eq := by simp only [*], d10_eq := by simp only [*], d11_eq := by simp only [*],
            d12_eq := by simp only [*], d13_eq := by simp only [*], d14_eq := by simp only [*], d15_eq := by simp only [*] }
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  let LocalRest :=
    ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB0) ∗
    (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
    (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
      ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
    (ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗
    (ptsToU64 (spF + 240#64) .full vecNoneNicheWord ∗ ptsToU64 (spF + 248#64) .full w0 ∗
      ptsToU64 (spF + 256#64) .full (word64OfBytesLE bsTail 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (spF + 272#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗ ptsToU128 (spF + 280#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsTo (spF + 296#64) .full tail32)
  refine Reaches.mono_pre (by
    have hm := m.Heap_mono (phys := p2d) (slots := s2d) (phys' := pEnd) (slots' := sEnd) bud2_p2k_end bud2_p2k_end
    sep_rw [hm]
    dsimp only [LocalRest, pEnd, sEnd]; sep_perm)
    (hfinish rb1f4 q1 q2 (word128OfBytesLE (bsTail.drop 24) 0) Hspe LocalRest rfl rfl rfl hsimd_tr
      (bupd_local_336_rest spF _ _ _ _ q4 q5 (word128OfBytesLE (bsTail.drop 24) 0) q7 q8 q9 q10 q11 q12 (bupd_s240_err_deser spF _ _ _ _ _ _ ht32))
      (by
        dsimp +zetaDelta only [rb1f4]
        sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
        have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
          rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8
        sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hdec0]) hsret]
        exact Entails.rfl))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_ot_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) (hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  refine get_kyber_ot_deser_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 physAvail slotsAvail hget0
    fun rb0 r084 spF bufD bufB0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD capB0 SavedFrame post
      hsret _ hspF_al h240_bnd _ h19 h20 h21 h22 h27 h29 hsp_084 hsimd084
      hcapD_ne hleD h63D hneD hcapB0_ne hleB0 h63B0 hneB0 hfinish => ?_
  rw [eq_regs_084 ⟨h19, h20, h21, h22, h27, h29, hsp_084⟩]
  let nm := decimalBytes id.toNat
  let p2d := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECODE_SPK_PHYS
  let s2d := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECODE_SPK_SLOTS
  rw [hdec0]; dsimp only [KyberPreKeyResultOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey (spF + 240#64) h240_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
  rw [ptsTo_split80_at _ (spF + 256#64) (spF + 264#64) (spF + 272#64) (spF + 280#64) (spF + 296#64) (spF + 312#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn1
  · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
  · sym_steps; sym_bind_regs rbF0
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (reaches_ok_0f0_to_1f4 hpl hctx hext rbF0 spF bufB0 bufD capB0 capD p2d s2d (b0 :: bs0) nm ⟨rfl, rfl, rfl, rfl⟩ hspF_al hcapB0_ne hleB0 h63B0 hneB0 hcapD_ne hleD h63D hneD) ?_
    sym_open_inv as ⟨r1f4, hcs1f4⟩
    have hsimd_tr : SimdCsEq rb0 r1f4 := simdCsEq_of_csp hsimd084 hcs1f4
    rw [eq_restore_gpr_cs hcs1f4]
    let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
    let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
    let LocalRest :=
      ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB0) ∗
      (ptsToU128 (spF + 64#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
        ptsToU128 (spF + 80#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
        ptsToU128 (spF + 96#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
        ptsToU128 (spF + 112#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
        ptsToU128 (spF + 128#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
        ptsToU128 (spF + 144#64) .full (word128OfBytesLE (bsTail.drop 32) 0)) ∗
      (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 176#64) .full bufD ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
      (ptsToU128 (spF + 192#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
        ptsToU128 (spF + 208#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
        ptsToU128 (spF + 224#64) .full (word128OfBytesLE (bsTail.drop 32) 0)) ∗
      (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (spF + 256#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU64 (spF + 272#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗ ptsToU128 (spF + 280#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
        ptsToU128 (spF + 296#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗ ptsToU128 (spF + 312#64) .full (word128OfBytesLE (bsTail.drop 64) 0))
    let r1f4' : MachineRegs := { r1f4 with x19 := rbF0.x19, x20 := rbF0.x20, x21 := rbF0.x21, x22 := rbF0.x22, x23 := rbF0.x23, x24 := rbF0.x24, x25 := rbF0.x25, x26 := rbF0.x26, x27 := rbF0.x27, x28 := rbF0.x28, x29 := rbF0.x29, sp := rbF0.sp }
    refine Reaches.mono_pre (by
      have hm := m.Heap_mono (phys := p2d) (slots := s2d) (phys' := pEnd) (slots' := sEnd) bud2_p2k_end bud2_p2k_end
      sep_rw [hm]
      dsimp only [LocalRest, pEnd, sEnd, r1f4']; sep_perm)
      (hfinish r1f4'
        (word128OfBytesLE (bsTail.drop 48) 0) (word128OfBytesLE (bsTail.drop 64) 0) (word128OfBytesLE (bsTail.drop 32) 0)
        Hspk LocalRest rfl rfl rfl (by dsimp only [r1f4']; rw [← eq_restore_gpr_cs hcs1f4]; exact hsimd_tr)
        (bupd_local_336_rest spF _ _ _ _ _ _ _ _ _ _ _ _ _ (bupd_s240_ok_deser spF _ _ _ _ _ _ _ _))
        (by
          dsimp +zetaDelta only [rbF0]
          sep_rw [fuse_split80_sret8 sretPtr htail_len]
          unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hdec0]
          exact (by sep_perm : _ ⊢ _).trans (hrec_spk sretPtr hsret)))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  refine get_kyber_lr_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0
    fun rb0 r140 spF bufD1 v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 SavedFrame post
      hsret hsret8 _ _ _ _ hspF_al h240_bnd _
      h19 h20 h21 h29 hsp_140 hsimd140 hcapD1_ne hleD1 h63D1 hneD1 hfinish => ?_
  rw [eq_regs_140 ⟨h19, h20, h21, h29, hsp_140⟩]
  let nm := decimalBytes id.toNat
  let p4 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - DIR_GET_PHYS
  let s4 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - DIR_GET_SLOTS
  rw [show dirGetOpt entries dirBytes1 ch1 nm = none from hget1]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 240#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40_at _ (spF + 256#64) (spF + 264#64) (spF + 272#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn1
  · sym_steps; free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, p4, s4)
    sym_bind_regs rb1f4
    have hsimd_tr : SimdCsEq rb0 rb1f4 := by dsimp +zetaDelta only [rb1f4]; exact simdCsEq_of_csp hsimd140 ‹CalleeSavedPreserved _ _›
    let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
    let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
    let LocalRest :=
      ptsToU64 (spF + 8#64) .full v8 ∗
      (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full q6 ∗
        ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
      (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
        ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
      (ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗
      (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (spF + 256#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (spF + 272#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗ ptsToUninit (spF + 288#64) 40)
    refine Reaches.mono_pre (by
      have hm := m.Heap_mono (phys := p4) (slots := s4) (phys' := pEnd) (slots' := sEnd) bud2_p4_end bud2_p4_end
      sep_rw [hm]
      dsimp only [LocalRest, pEnd, sEnd]; sep_perm)
      (hfinish rb1f4 q1 q2 (word128OfBytesLE (bsTail.drop 24) 0) Hspe LocalRest rfl rfl rfl hsimd_tr
        (bupd_local_336_rest spF v8 _ _ _ q4 q5 q6 q7 q8 q9 q10 q11 q12 (bupd_s240_split40_40 spF _ _ _ _ _))
        (by
          dsimp +zetaDelta only [rb1f4]
          sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
          have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
            rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8
          sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]) hsret]
          exact Entails.rfl))
  · exfalso; simp at hbr_cmn1; exact cmn_neg2_ne hw0_ne hbr_cmn1

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some []) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv270 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x270; have hv284 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x284
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  refine get_kyber_lr_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0
    fun rb0 r140 spF bufD1 v8 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 SavedFrame post
      hsret hsret8 _ _ _ _ hspF_al _ _
      h19 h20 h21 h29 hsp_140 hsimd140 hcapD1_ne hleD1 h63D1 hneD1 hfinish => ?_
  rw [eq_regs_140 ⟨h19, h20, h21, h29, hsp_140⟩]
  let nm := decimalBytes id.toNat
  let p4 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - DIR_GET_PHYS
  let s4 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - DIR_GET_SLOTS
  rw [show dirGetOpt entries dirBytes1 ch1 nm = some [] from hget1]; dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_1, _, _, hpad1⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]; unfold RustVecU8Own; sym_open_inv as ⟨capB1, bufB1, _, _, h63B1, hneB1, _⟩
  simp only [List.length_nil, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps; sym_bind_regs rbFree
  refine reaches_bind_framed (nextPc := pl.atomAddr getKyberPreKeyPollAtom.id + 0x274#64)
    (A := ctx ∗ regsOwn rbFree ∗ StackBelow spF _ ∗
      (if capB1 = 0 then emp else ptsTo bufB1 .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB1 + 0#64) capB1 ∗ m.Block bufB1 capB1)) ∗ m.Heap p4 s4)
    (Q := ∃ₛ rF : MachineRegs, ⌜CalleeSavedPreserved rbFree rF⌝ ∗ regsOwn rF ∗ StackBelow spF _ ∗ m.Heap p4 s4)
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hcbz
      · have hc0 : capB1 = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hcbz)
        dsimp only [rbFree]; simp only [hc0, ↓reduceIte]; sym_pack_post []
      · have hc_ne : capB1 ≠ 0 := fun h0 => by subst h0; simp at hcbz
        dsimp only [rbFree]; simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufB1 capB1 [] (Nat.zero_le capB1) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB1 capB1 p4 s4 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_pack_post []) ?_
  sym_open_inv as ⟨rF, hcsF⟩; rw [eq_restore_gpr_cs hcsF]
  sym_steps; free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, p4, s4)
  sym_steps to 0x1f4; sym_bind_regs rb1f4
  have hsimd_tr : SimdCsEq rb0 rb1f4 := by
    unfold SimdCsEq at hsimd140 ⊢; repeat cases ‹CalleeSavedPreserved _ _›
    dsimp +zetaDelta only [rbFree, rb1f4] at *
    exact { d8_eq := by simp only [*], d9_eq := by simp only [*], d10_eq := by simp only [*], d11_eq := by simp only [*],
            d12_eq := by simp only [*], d13_eq := by simp only [*], d14_eq := by simp only [*], d15_eq := by simp only [*] }
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  let LocalRest :=
    ptsToU64 (spF + 8#64) .full v8 ∗
    (ptsToU128 (spF + 64#64) .full q7 ∗ ptsToU128 (spF + 80#64) .full q8 ∗ ptsToU128 (spF + 96#64) .full q9 ∗
      ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
    (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
      ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
    (ptsToU128 (spF + 192#64) .full q7 ∗ ptsToU128 (spF + 208#64) .full q8 ∗ ptsToU128 (spF + 224#64) .full q9) ∗
    (ptsToU64 (spF + 240#64) .full resultOkNeg2Word ∗ ptsToU64 (spF + 248#64) .full (BitVec.ofNat 64 capB1) ∗
      ptsToU64 (spF + 256#64) .full bufB1 ∗ ptsToU64 (spF + 264#64) .full 0#64 ∗
      ptsTo ((spF + 240#64) + 32#64) .full pad16_1 ∗ ptsToUninit (spF + 288#64) 40)
  refine Reaches.mono_pre (by
    have hm := m.Heap_mono (phys := p4) (slots := s4) (phys' := pEnd) (slots' := sEnd) bud2_p4_end bud2_p4_end
    sep_rw [hm]
    dsimp only [LocalRest, pEnd, sEnd]; sep_perm)
    (hfinish rb1f4 q1 q2 q3 emp LocalRest rfl rfl rfl hsimd_tr
      (bupd_local_336_rest spF v8 _ _ _ q7 q8 q9 q7 q8 q9 q7 q8 q9 (bupd_s240_empty_vec spF _ _ _ _ hpad1))
      (by
        dsimp +zetaDelta only [rb1f4, rbFree]
        sep_rw [spe_copy_tag_15_sret8 m.Block sretPtr hsret8]; sep_rw [fuse_32_sret56 sretPtr]
        sep_rw [pack_spk_err m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]) hsret]
        sep_cancel))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b1 : BitVec 8) (bs1 : List (BitVec 8)) (err : _) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) = .error err) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv1dc := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1dc; have hv1f0 := hpl.no_veneers getKyberPreKeyPollAtom.id 0x1f0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  refine get_kyber_lr_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 physAvail slotsAvail hget0 hget1
    fun rb0 r168 spF bufD1 bufB1 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 capB1 SavedFrame post
      hsret hsret8 hspF_al _ h248_bnd h19 h20 h21 h22 h29 hsp_168 hsimd168
      hcapD1_ne hleD1 h63D1 hneD1 hcapB1_ne hleB1 h63B1 hneB1 hfinish => ?_
  rw [eq_regs_168 ⟨h19, h20, h21, h22, h29, hsp_168⟩]
  let nm := decimalBytes id.toNat
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  rw [hdec1]; dsimp only [KyberPreKeyResultOwn]; sym_open_inv as ⟨tail32, _, ht32⟩
  rw [show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 240#64) + 56#64 = spF + 296#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_rw [speOwn_to_any]; sep_rw [headRelocatable_speAnyOwn m.Block (spF + 248#64) h248_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
  rw [ptsTo_split40_at _ (spF + 264#64) (spF + 272#64) (spF + 280#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 248#64) + 8#64 = spF + 256#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; free_ne_vec_cbz (bufB1, capB1, (b1 :: bs1), hcapB1_ne, hleB1, pEnd, sEnd)
  sym_steps; free_ne_vec_cbz (bufD1, capD1, nm, hcapD1_ne, hleD1, pEnd, sEnd)
  sym_bind_regs rb1f4
  have hsimd_tr : SimdCsEq rb0 rb1f4 := by
    unfold SimdCsEq at hsimd168 ⊢; repeat cases ‹CalleeSavedPreserved _ _›
    dsimp +zetaDelta only [rb1f4]
    exact { d8_eq := by simp only [*], d9_eq := by simp only [*], d10_eq := by simp only [*], d11_eq := by simp only [*],
            d12_eq := by simp only [*], d13_eq := by simp only [*], d14_eq := by simp only [*], d15_eq := by simp only [*] }
  let LocalRest :=
    ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB1) ∗
    (ptsToU128 (spF + 64#64) .full q4 ∗ ptsToU128 (spF + 80#64) .full q5 ∗ ptsToU128 (spF + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU128 (spF + 112#64) .full q7 ∗ ptsToU128 (spF + 128#64) .full q8 ∗ ptsToU128 (spF + 144#64) .full q9) ∗
    (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
      ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
    (ptsToU128 (spF + 192#64) .full q10 ∗ ptsToU128 (spF + 208#64) .full q11 ∗ ptsToU128 (spF + 224#64) .full q12) ∗
    (ptsToU64 (spF + 240#64) .full vecNoneNicheWord ∗ ptsToU64 (spF + 248#64) .full w0 ∗
      ptsToU64 (spF + 256#64) .full (word64OfBytesLE bsTail 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (spF + 272#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗ ptsToU128 (spF + 280#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsTo (spF + 296#64) .full tail32)
  refine Reaches.mono_pre (by
    dsimp only [LocalRest, pEnd, sEnd]; sep_perm)
    (hfinish rb1f4 q1 q2 (word128OfBytesLE (bsTail.drop 24) 0) Hspe LocalRest rfl rfl rfl hsimd_tr
      (bupd_local_336_rest spF _ _ _ _ q4 q5 (word128OfBytesLE (bsTail.drop 24) 0) q7 q8 q9 q10 q11 q12 (bupd_s240_err_deser spF _ _ _ _ _ _ ht32))
      (by
        dsimp +zetaDelta only [rb1f4]
        sep_rw [fuse_split40_sret16 sretPtr htail_len]; sep_rw [fuse_32_sret56 sretPtr]
        have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
          rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8
        sep_rw [hspe]; sep_rw [pack_spk_err m.Block sretPtr (getKyberPreKeyOpt entries dirBytes0 dirBytes1 ch0 ch1 id) (by unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only; rw [hdec1]) hsret]
        exact Entails.rfl))

set_option maxHeartbeats 400000 in
private theorem get_kyber_poll_lr_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64)
    (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac) (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id : BitVec 32)
    (b1 : BitVec 8) (bs1 : List (BitVec 8)) (rec : KyberPreKeyRecord) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some []) (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) = some (b1 :: bs1))
    (hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) = .ok rec) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded getKyberPreKeyPollAtom pl := hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  refine get_kyber_lr_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs
    entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 physAvail slotsAvail hget0 hget1
    fun rb0 r168 spF bufD1 bufB1 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 capD1 capB1 SavedFrame post
      hsret _ hspF_al h240_bnd _ h19 h20 h21 h22 h29 hsp_168 hsimd168
      hcapD1_ne hleD1 h63D1 hneD1 hcapB1_ne hleB1 h63B1 hneB1 hfinish => ?_
  rw [eq_regs_168 ⟨h19, h20, h21, h22, h29, hsp_168⟩]
  let nm := decimalBytes id.toNat
  let pEnd := physAvail - (2 * DECIMAL_PHYS + 2 * DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + 2 * DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  rw [hdec1]; dsimp only [KyberPreKeyResultOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey (spF + 240#64) h240_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspk, hw0_ne, htail_len, hrec_spk⟩
  rw [ptsTo_split80_at _ (spF + 256#64) (spF + 264#64) (spF + 272#64) (spF + 280#64) (spF + 296#64) (spF + 312#64) htail_len
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd])
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]),
    show (spF + 240#64) + 8#64 = spF + 248#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn2
  · exfalso; simp at hbr_cmn2; exact cmn_neg1_ne hw0_ne hbr_cmn2
  · sym_steps; sym_branch hbr_cmn2'
    · sym_steps; sym_bind_regs rbF1
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (reaches_ok_0f0_to_1f4 hpl hctx hext rbF1 spF bufB1 bufD1 capB1 capD1 pEnd sEnd (b1 :: bs1) nm
          ⟨rfl, rfl, rfl, rfl⟩ hspF_al hcapB1_ne hleB1 h63B1 hneB1 hcapD1_ne hleD1 h63D1 hneD1) ?_
      sym_open_inv as ⟨r1f4, hcs1f4⟩
      have hsimd_tr : SimdCsEq rb0 r1f4 := simdCsEq_of_csp hsimd168 hcs1f4
      rw [eq_restore_gpr_cs hcs1f4]
      let LocalRest :=
        ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 capB1) ∗
        (ptsToU128 (spF + 64#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
          ptsToU128 (spF + 80#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
          ptsToU128 (spF + 96#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
          ptsToU128 (spF + 112#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
          ptsToU128 (spF + 128#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
          ptsToU128 (spF + 144#64) .full (word128OfBytesLE (bsTail.drop 32) 0)) ∗
        (ptsToU64 (spF + 168#64) .full (BitVec.ofNat 64 capD1) ∗ ptsToU64 (spF + 176#64) .full bufD1 ∗
          ptsToU64 (spF + 184#64) .full (BitVec.ofNat 64 nm.length)) ∗
        (ptsToU128 (spF + 192#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
          ptsToU128 (spF + 208#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
          ptsToU128 (spF + 224#64) .full (word128OfBytesLE (bsTail.drop 32) 0)) ∗
        (ptsToU64 (spF + 240#64) .full w0 ∗ ptsToU64 (spF + 248#64) .full (word64OfBytesLE bsTail 0) ∗
          ptsToU64 (spF + 256#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗ ptsToU64 (spF + 264#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
          ptsToU64 (spF + 272#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗ ptsToU128 (spF + 280#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
          ptsToU128 (spF + 296#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗ ptsToU128 (spF + 312#64) .full (word128OfBytesLE (bsTail.drop 64) 0))
      let r1f4' : MachineRegs := { r1f4 with x19 := rbF1.x19, x20 := rbF1.x20, x21 := rbF1.x21, x22 := rbF1.x22, x23 := rbF1.x23, x24 := rbF1.x24, x25 := rbF1.x25, x26 := rbF1.x26, x27 := rbF1.x27, x28 := rbF1.x28, x29 := rbF1.x29, sp := rbF1.sp }
      refine Reaches.mono_pre (by
        dsimp only [LocalRest, pEnd, sEnd, r1f4']; sep_perm)
        (hfinish r1f4'
          (word128OfBytesLE (bsTail.drop 48) 0) (word128OfBytesLE (bsTail.drop 64) 0) (word128OfBytesLE (bsTail.drop 32) 0)
          Hspk LocalRest rfl rfl rfl (by dsimp only [r1f4']; rw [← eq_restore_gpr_cs hcs1f4]; exact hsimd_tr)
          (bupd_local_336_rest spF _ _ _ _ _ _ _ _ _ _ _ _ _ (bupd_s240_ok_deser spF _ _ _ _ _ _ _ _))
          (by
            dsimp +zetaDelta only [rbF1]
            sep_rw [fuse_split80_sret8 sretPtr htail_len]
            unfold getKyberPreKeyOpt; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only; rw [hdec1]
            exact (by sep_perm : _ ⊢ _).trans (hrec_spk sretPtr hsret)))
    · exfalso; simp [bne] at hbr_cmn2 hbr_cmn2'; rw [hbr_cmn2'] at hbr_cmn2; exact hbr_cmn2 rfl

theorem kyber_pre_key_files_get_kyber_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl) (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 : BitVec 64) (dqOt dqLr dqPath0 dqPath1 dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getKyberPreKeyPollAtom.id) ctx
      (getKyberPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail) := by
  match hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) with
  | none => exact get_kyber_poll_ot_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0
  | some (b0 :: bs0) =>
    match hdec0 : KyberPreKeyRecord.deserialize (b0 :: bs0) with
    | .error err => exact get_kyber_poll_ot_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 err physAvail slotsAvail hget0 hdec0
    | .ok rec => exact get_kyber_poll_ot_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b0 bs0 rec physAvail slotsAvail hget0 hdec0
  | some [] =>
    match hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat) with
    | none => exact get_kyber_poll_lr_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0 hget1
    | some [] => exact get_kyber_poll_lr_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id physAvail slotsAvail hget0 hget1
    | some (b1 :: bs1) =>
      match hdec1 : KyberPreKeyRecord.deserialize (b1 :: bs1) with
      | .error err => exact get_kyber_poll_lr_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 err physAvail slotsAvail hget0 hget1 hdec1
      | .ok rec => exact get_kyber_poll_lr_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 dqOt dqLr dqPath0 dqPath1 dqFs entries dirBytes0 dirBytes1 ch0 ch1 id b1 bs1 rec physAvail slotsAvail hget0 hget1 hdec1

end LibsignalBinary.Proofs.Cli.StoresKyber2
