/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2

/-!
# `OneTimePreKeyFiles::remove_pre_key` & `SessionFiles::load_session` Poll Proofs (`Cli.StoresSessionPreKey3`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::remove_pre_key::{closure#0}`
and `SessionFiles::load_session::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey3

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent
  Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  sepConj_mono sepConj_mono_left bupd_intro bupd_mono bupd_trans bupd_frame_r sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos addressTextBytes CliAddressRef)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirUpsert
  SessionRecordDeserResultOwn PollReadyUnitResultOwn LoadSessionPollResultOwn
  BoxedFuture16IdOwn BoxedFuture24AddrOwn decimalSpec_frameX16 decimalSpec_frameX30
  addressTextSpec_frameX16 addressTextSpec_frameX30 dirGetSpec_frameX16 dirGetSpec_frameX30
  dirPutStringSpec_frameX16 dirPutStringSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (sessionRecordDeserializeSpec_frameX16
  sessionRecordDeserializeSpec_frameX30 CliStoresPlacement CliStoresCodeCtxPart1
  CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (loadSessionPollAtom removePreKeyPollAtom
  mov_w_id dirGetOpt_length_le_file_cap reaches_materialize_uninit headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (headRelocatable_sessionRecordRawOwn
  ptsTo_split40 ptsTo_split48 empty_vec_hdr_to_own addressTextBytes_length_pos
  reaches_init_u64 reaches_init_u128 reaches_reset_dir_get_slot cmn_neg2_ne cmn_neg1_ne)

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  decimalSpec_frameX16 decimalSpec_frameX30 addressTextSpec_frameX16 addressTextSpec_frameX30
  dirGetSpec_frameX16 dirGetSpec_frameX30 dirPutStringSpec_frameX16 dirPutStringSpec_frameX30
  sessionRecordDeserializeSpec_frameX16 sessionRecordDeserializeSpec_frameX30

private #derive_code_word_tree
  LibsignalBinary.Generated.Cli.rNCNvXs7_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_18OneTimePreKeyFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits11PreKeyStore14remove_pre_key0B9Atom
  LibsignalBinary.Generated.Cli.rNCNvXs5_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB7_12SessionFilesNtNtNtCsaH01afIOROt_18libsignal_protocol7storage6traits12SessionStore12load_session0B9Atom

/-! ## 0. Opaque Budget, `bupd`, SIMD, & Word Splitting Helpers -/

private theorem bud_d {a d g k : Nat} (h : d + g + k ≤ a) : d ≤ a := by omega
private theorem bud_g {a d g k : Nat} (h : d + g + k ≤ a) : g ≤ a - d := by omega
private theorem bud_k {a d g k : Nat} (h : d + g + k ≤ a) : k ≤ a - d - g := by omega
private theorem bud_p2_end {a d g k : Nat} : a - (d + g + k) ≤ a - d - g := by omega
private theorem bud2_d {a d g p : Nat} (h : 2 * d + g + p ≤ a) : d ≤ a := by omega
private theorem bud2_g {a d g p : Nat} (h : 2 * d + g + p ≤ a) : g ≤ a - d := by omega
private theorem bud2_d2 {a d g p : Nat} (h : 2 * d + g + p ≤ a) : d ≤ a - d - g := by omega
private theorem bud2_p {a d g p : Nat} (h : 2 * d + g + p ≤ a) : p ≤ a - d - g - d := by omega
private theorem bud2_idle {a d g p : Nat} : a - (2 * d + g + p) ≤ a - d - g := by omega
private theorem bud2_end_eq {a d g p : Nat} : a - d - g - d - p = a - (2 * d + g + p) := by omega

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

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl
private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice Arm64.leBytes64; rfl
private theorem ldp_pair_fst (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [readSlice_leBytes64_pair]; simp
private theorem ldp_pair_snd (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [readSlice_leBytes64_pair]; simp

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd
private theorem ptsTo_leBytes64_pair (p : BitVec 64) (a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) := by
  simpa using ptsTo_append_full p (leBytes64 a) (leBytes64 b) (by simp only [leBytes64_len]; decide)
private theorem ptsTo_add_assoc (p a b : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (p + a + b) dq bs = ptsTo (p + (a + b)) dq bs := by rw [BitVec.add_assoc]
set_option hygiene false in
local macro "norm_epilogue" : tactic => `(tactic| (
  try simp only [ldp_pair_fst, ldp_pair_snd, ptsTo_leBytes64_pair, ptsTo_add_assoc, BitVec.reduceAdd]))
private theorem bv_add_ofNat (p : BitVec 64) (m n : Nat) :
    (p + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = p + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
private theorem fuse_split40_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 8#64) .full (leBytes64 (word64OfBytesLE bs 0)) ∗
      ptsTo (p + 16#64) .full (leBytes64 (word64OfBytesLE (bs.drop 8) 0)) ∗
      ptsTo (p + 24#64) .full (leBytes64 (word64OfBytesLE (bs.drop 16) 0)) ∗
      ptsTo (p + 32#64) .full (leBytes128 (word128OfBytesLE (bs.drop 24) 0))) ⊢ ptsTo (p + 8#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [ptsTo_add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40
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

private theorem fuse_40_sret (p : BitVec 64) {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 16#64) .full (leBytes64 w2) ∗
      ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 8#64) .full (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 48 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 8#64) _ (leBytes128 q4) (hb (by simp)),
    show (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (hb (by simp)),
    show ((leBytes64 w1 ++ leBytes64 w2) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 8#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem fuse_48_sret (p : BitVec 64) {w0 w1 w2 w3 : BitVec 64} {q4 : BitVec 128} :
    (ptsTo (p + 8#64) .full (leBytes64 w0) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
      ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗
      ptsTo (p + 40#64) .full (leBytes128 q4)) ⊢
      ptsTo (p + 8#64) .full ((((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4) := by
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 48 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  rw [ptsTo_append_full (p + 8#64) _ (leBytes128 q4) (hb (by simp)),
    show ((((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) : List _).length = 32 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w3) (hb (by simp)),
    show (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) : List _).length = 24 from rfl,
    ptsTo_append_full (p + 8#64) _ (leBytes64 w2) (hb (by simp)),
    show ((leBytes64 w0 ++ leBytes64 w1) : List _).length = 16 from rfl,
    ptsTo_append_full (p + 8#64) (leBytes64 w0) (leBytes64 w1) (hb (by simp)), leBytes64_len]
  simp only [bv_add_ofNat, Nat.reduceAdd]; sep_perm

private theorem of_bne_zero_false {x : BitVec 64} (h : (x != 0#64) = false) : (x == 0#64) = true := by
  cases h0 : (x == 0#64) <;> simp [bne, h0] at h ⊢

private theorem pack_unit_ok_40 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {q4 : BitVec 128} (hp : p.toNat + 48 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
      ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗
      ptsTo (p + 32#64) .full (leBytes128 q4)) ⊢ PollReadyUnitResultOwn block p true := by
  sep_rw [fuse_40_sret p]; unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4))
  exact pure_sepConj_intro_left ⟨hp, rfl⟩ (by sep_perm)

private theorem pack_load_none_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)))
    {w0 w1 w2 w3 : BitVec 64} {q4 : BitVec 128} {u : List (BitVec 8)}
    (hres : res = some none) (hp : p.toNat + 368 ≤ 2 ^ 64) (hu : u.length = 312) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full (leBytes64 w0) ∗
      ptsTo (p + 16#64) .full (leBytes64 w1) ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
      ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full (leBytes128 q4) ∗
      ptsTo (p + 56#64) .full u) ⊢ LoadSessionPollResultOwn block p res := by
  subst hres; sep_rw [fuse_48_sret p]
  let b48 := (((leBytes64 w0 ++ leBytes64 w1) ++ leBytes64 w2) ++ leBytes64 w3) ++ leBytes128 q4
  have ha := (ptsTo_append_full (p + 8#64) b48 u (by simp [b48, hu])).symm
  rw [show b48.length = 48 from rfl, show (p + 8#64) + BitVec.ofNat 64 48 = p + 56#64 by rw [BitVec.add_assoc]; rfl] at ha
  sep_rw [ha]; unfold LoadSessionPollResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (b48 ++ u))
  exact pure_sepConj_intro_left ⟨hp, by simp [b48, hu]⟩ (by sep_perm)

private theorem uninit_24_of_3x8 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) ⊢ ptsToUninit a 24 := by
  have h : ptsToUninit a 24 = (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8) := by
    rw [ptsToUninit_add (addr := a) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := a + 8#64) (m := 8) (n := 8) (by decide),
      show (a + 8#64) + 8#64 = a + 16#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_u64_3 (a w0 w1 w2 : BitVec 64) :
    (ptsToU64 a .full w0 ∗ ptsToU64 (a + 8#64) .full w1 ∗ ptsToU64 (a + 16#64) .full w2) ⊢
      |==> ptsToUninit a 24 :=
  Entails.trans (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (u64_to_uninit _ _)))
    (bupd_mono (uninit_24_of_3x8 a))

/-! ## 1. `OneTimePreKeyFiles::remove_pre_key::{closure#0}` -/

@[expose] def removePreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead entries dirBytes changed nm ∧ growReq ≤ MAX_MALLOC_REQ ∧
      2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys ≤ physAvail ∧
      2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    (match dirGetOpt entries dirBytes changed nm with
     | none => PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some [] => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some (_ :: _) => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full (dirUpsert changed nm [])) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
      (slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots))

#derive_abi_frames removePreKeyPollSpec

private theorem stack96_merge (spF : BitVec 64) :
    (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 8 ∗ ptsToUninit (spF + 24#64) 72) ⊢ ptsToUninit spF 96 := by
  have h : ptsToUninit spF 96 = (ptsToUninit spF 16 ∗ ptsToUninit (spF + 16#64) 8 ∗ ptsToUninit (spF + 24#64) 72) := by
    rw [ptsToUninit_add (addr := spF) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := spF + 16#64) (m := 8) (n := 72) (by decide),
      show (spF + 16#64) + 8#64 = spF + 24#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_rm_24_split40 (spF w0 w1 w2 w3 : BitVec 64) (q4 : BitVec 128) (d0 d1 d2 : BitVec 64) :
    ((ptsToU64 (spF + 24#64) .full w0 ∗ ptsToU64 (spF + 32#64) .full w1 ∗
      ptsToU64 (spF + 40#64) .full w2 ∗ ptsToU64 (spF + 48#64) .full w3 ∗
      ptsToU128 (spF + 56#64) .full q4) ∗
      (ptsToU64 (spF + 72#64) .full d0 ∗ ptsToU64 (spF + 80#64) .full d1 ∗ ptsToU64 (spF + 88#64) .full d2)) ⊢
      |==> ptsToUninit (spF + 24#64) 72 := by
  have h48 : ptsToUninit (spF + 24#64) 48 =
      (ptsToUninit (spF + 24#64) 8 ∗ ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 8 ∗
        ptsToUninit (spF + 48#64) 8 ∗ ptsToUninit (spF + 56#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 8) (n := 40) (by decide),
      show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 32#64) (m := 8) (n := 32) (by decide),
      show (spF + 32#64) + 8#64 = spF + 40#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 40#64) (m := 8) (n := 24) (by decide),
      show (spF + 40#64) + 8#64 = spF + 48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 48#64) (m := 8) (n := 16) (by decide),
      show (spF + 48#64) + 8#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl]
  have h72 : ptsToUninit (spF + 24#64) 72 = (ptsToUninit (spF + 24#64) 48 ∗ ptsToUninit (spF + 72#64) 24) := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 48) (n := 24) (by decide),
      show (spF + 24#64) + 48#64 = spF + 72#64 by rw [BitVec.add_assoc]; rfl]
  have hd := bupd_u64_3 (spF + 72#64) d0 d1 d2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd
  have hL : (ptsToU64 (spF + 24#64) .full w0 ∗ ptsToU64 (spF + 32#64) .full w1 ∗
      ptsToU64 (spF + 40#64) .full w2 ∗ ptsToU64 (spF + 48#64) .full w3 ∗
      ptsToU128 (spF + 56#64) .full q4) ⊢ |==> ptsToUninit (spF + 24#64) 48 :=
    Entails.trans (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (u128_to_uninit _ _))))) (bupd_mono (Entails.of_eq h48.symm))
  exact Entails.trans (bupd_sep hL hd) (bupd_mono (Entails.of_eq h72.symm))

private theorem bupd_rm_24_empty (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16)
    (d0 d1 d2 : BitVec 64) :
    ((ptsToU64 (spF + 24#64) .full w0 ∗ ptsToU64 (spF + 32#64) .full w1 ∗
      ptsToU64 (spF + 40#64) .full w2 ∗ ptsToU64 (spF + 48#64) .full w3 ∗
      ptsTo ((spF + 24#64) + 32#64) .full pad16) ∗
      (ptsToU64 (spF + 72#64) .full d0 ∗ ptsToU64 (spF + 80#64) .full d1 ∗ ptsToU64 (spF + 88#64) .full d2)) ⊢
      |==> ptsToUninit (spF + 24#64) 72 := by
  rw [show (spF + 24#64) + 32#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl]
  have h48 : ptsToUninit (spF + 24#64) 48 =
      (ptsToUninit (spF + 24#64) 8 ∗ ptsToUninit (spF + 32#64) 8 ∗ ptsToUninit (spF + 40#64) 8 ∗
        ptsToUninit (spF + 48#64) 8 ∗ ptsToUninit (spF + 56#64) 16) := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 8) (n := 40) (by decide),
      show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 32#64) (m := 8) (n := 32) (by decide),
      show (spF + 32#64) + 8#64 = spF + 40#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 40#64) (m := 8) (n := 24) (by decide),
      show (spF + 40#64) + 8#64 = spF + 48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 48#64) (m := 8) (n := 16) (by decide),
      show (spF + 48#64) + 8#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl]
  have h72 : ptsToUninit (spF + 24#64) 72 = (ptsToUninit (spF + 24#64) 48 ∗ ptsToUninit (spF + 72#64) 24) := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 48) (n := 24) (by decide),
      show (spF + 24#64) + 48#64 = spF + 72#64 by rw [BitVec.add_assoc]; rfl]
  have hd := bupd_u64_3 (spF + 72#64) d0 d1 d2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd
  have hL : (ptsToU64 (spF + 24#64) .full w0 ∗ ptsToU64 (spF + 32#64) .full w1 ∗
      ptsToU64 (spF + 40#64) .full w2 ∗ ptsToU64 (spF + 48#64) .full w3 ∗
      ptsTo (spF + 56#64) .full pad16) ⊢ |==> ptsToUninit (spF + 24#64) 48 :=
    Entails.trans (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (pts_to_uninit_len hpad))))) (bupd_mono (Entails.of_eq h48.symm))
  exact Entails.trans (bupd_sep hL hd) (bupd_mono (Entails.of_eq h72.symm))

private theorem bupd_rm_24_nonempty (spF w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16) :
    (ptsToUninit (spF + 24#64) 24 ∗ ptsToU64 (spF + 48#64) .full w3 ∗
      ptsTo ((spF + 24#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 72#64) 24) ⊢
      |==> ptsToUninit (spF + 24#64) 72 := by
  rw [show (spF + 24#64) + 32#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl]
  have h72 : ptsToUninit (spF + 24#64) 72 =
      (ptsToUninit (spF + 24#64) 24 ∗ ptsToUninit (spF + 48#64) 8 ∗ ptsToUninit (spF + 56#64) 16 ∗ ptsToUninit (spF + 72#64) 24) := by
    rw [ptsToUninit_add (addr := spF + 24#64) (m := 24) (n := 48) (by decide),
      show (spF + 24#64) + 24#64 = spF + 48#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 48#64) (m := 8) (n := 40) (by decide),
      show (spF + 48#64) + 8#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 56#64) (m := 16) (n := 24) (by decide),
      show (spF + 56#64) + 16#64 = spF + 72#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (bupd_intro _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (pts_to_uninit_len hpad) (bupd_intro _))))
    (bupd_mono (Entails.of_eq h72.symm))

private abbrev RemovePreKeyEpilogueKont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    (m : MallocngIface onExit pl) (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqPath dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let growReq := 48 * rawVecGrowOneCap changed.length
  let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
  let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
  let nm := decimalBytes id.toNat
  let stackCap := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 192
  let pEnd := physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys)
  let sEnd := slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots)
  ∀ (rb108 : MachineRegs) (q0 : BitVec 128) (SretExtra LocalRest : SepProp),
    rb108.x19 = pinBoxPtr → rb108.x20 = sretPtr → rb108.x28 = rb0.x28 → rb108.sp = spF → SimdCsEq rb0 rb108 →
    (LocalRest ⊢ |==> ptsToUninit (spF + 24#64) 72) →
    ((ptsTo sretPtr .full (leBytes64 rb108.x26) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb108.x24) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 rb108.x25) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb108.x27) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes128 q0) ∗ SretExtra) ⊢
      (match dirGetOpt entries dirBytes changed nm with
       | none => PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
       | some [] => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
       | some (_ :: _) => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full (dirUpsert changed nm []))) →
    Reaches onExit (pl.atomAddr removePreKeyPollAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb108 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
        ptsToU128 spF .full q0 ∗ LocalRest ∗ SretExtra ∗ ptsToUninit sretPtr 48 ∗
        ptsTo pathPtr dqPath dirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post

set_option maxHeartbeats 400000 in
private theorem remove_pre_key_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hk : ∀ (rb0 r058 : MachineRegs) (spF bufD : BitVec 64) (q0 : BitVec 128) (capD : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let growReq := 48 * rawVecGrowOneCap changed.length
      let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
      let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
      let nm := decimalBytes id.toNat
      let stackCap := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 192
      let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 48 ≤ 2 ^ 64 → growReq ≤ MAX_MALLOC_REQ →
      2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys ≤ physAvail →
      2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots ≤ slotsAvail →
      spF.toNat % 16 = 0 → (spF + 24#64).toNat + 48 ≤ 2 ^ 64 → (spF + 72#64).toNat + 24 ≤ 2 ^ 64 →
      r058.x19 = pinBoxPtr → r058.x20 = sretPtr → r058.x21 = bufD → r058.x22 = selfPtr →
      r058.x23 = BitVec.zeroExtend 64 id → r058.x28 = rb0.x28 → r058.x29 = spF + 96#64 → r058.sp = spF →
      SimdCsEq rb0 r058 → capD ≠ 0 → nm.length ≤ capD → capD < 2 ^ 63 → bufD ≠ 0#64 →
      RemovePreKeyEpilogueKont ctx m rb0 spF sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs
        entries dirBytes changed id physAvail slotsAvail SavedFrame post →
      Reaches onExit (pl.atomAddr removePreKeyPollAtom.id + 0x058#64)
        (ctx ∗ regsOwn r058 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU128 spF .full q0 ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 24#64) .full (dirGetOpt entries dirBytes changed nm) ∗
          ptsToU64 (spF + 72#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (spF + 80#64) .full bufD ∗
          ptsToU64 (spF + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsToUninit sretPtr 48 ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗
          ptsTo pathPtr dqPath dirBytes ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2) post) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv40 := hpl.no_veneers removePreKeyPollAtom.id 0x40; have hv54 := hpl.no_veneers removePreKeyPollAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [removePreKeyPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hvread, hgrow, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture16IdOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 192; sym_steps
  let spF := rb.sp - 192#64
  have hspF : spF.toNat + 192 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 192 + 192 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_init_u128 spF (by sep_frame; exact Entails.rfl) fun q0 => ?_
  have h72_bnd : (spF + 72#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 72 < _; omega)]; change spF.toNat + 72 + 24 ≤ _; omega
  have hdec1_pre : (spF + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ physAvail ∧ DECIMAL_SLOTS ≤ slotsAvail :=
    ⟨h72_bnd, bud2_d hphys, bud2_d hslots⟩
  have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
  rw [show spF + 96#64 - 24#64 = spF + 72#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  sym_call (hintra.decimal_ok (spF + 72#64) id physAvail slotsAvail)
  let nm := decimalBytes id.toNat
  unfold RustVecU8Own; sym_open_inv as ⟨capD, bufD, _, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; omega
  simp only [hcapD_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h24_bnd : (spF + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 24 < _; omega)]; change spF.toNat + 24 + 48 ≤ _; omega
  have hget_pre : (spF + 24#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufD.toNat + nm.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed nm ∧
      DIR_GET_PHYS ≤ physAvail - DECIMAL_PHYS ∧ DIR_GET_SLOTS ≤ slotsAvail - DECIMAL_SLOTS :=
    ⟨h24_bnd, hpath, by dsimp +zetaDelta only at *; omega, hvread, bud2_g hphys, bud2_g hslots⟩
  sym_call (hintra.dir_get_ok (spF + 24#64) selfPtr pathPtr bufD .full dqPath .full dqFs entries dirBytes changed nm
    (physAvail - DECIMAL_PHYS) (slotsAvail - DECIMAL_SLOTS))
  rw [show (spF + 72#64) + 8#64 = spF + 80#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 72#64) + 16#64 = spF + 88#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs r058
  have hsimd058 : SimdCsEq rb r058 := by close_simd_cs
  refine Reaches.mono_pre (by sep_perm) (hk rb r058 spF bufD q0 capD
    (ptsToUninit (spF + 16#64) 8 ∗
      ptsTo (spF + 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsToU64 (spF + 112#64) .full rb.x27 ∗ ptsToUninit (spF + 120#64) 8 ∗
      ptsTo (spF + 128#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
      ptsTo (spF + 144#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spF + 160#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spF + 176#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
      ptsToU64 rb.x0 .full selfPtr ∗ ptsToU32 (rb.x0 + 8#64) .full id ∗
      ptsToU8 (rb.x0 + 12#64) .full 0#8 ∗ ptsToUninit (rb.x0 + 13#64) 3 ∗ m.Block rb.x0 16) _
    hsret hgrow hphys hslots hspF_al h24_bnd h72_bnd
    rfl rfl rfl rfl rfl rfl rfl rfl hsimd058 hcapD_ne hleD h63D hneD ?_)
  intro rb108 q0' SretExtra LocalRest h19 h20 h28 hsp1 hsimd1 hloc hsret_pack
  have hrb108 : rb108 = { rb108 with x19 := rb.x0, x20 := rb.x8, x28 := rb.x28, sp := spF } := by
    cases rb108; dsimp only at *; rw [h19, h20, h28, hsp1]
  rw [hrb108]; dsimp only [SimdCsEq] at hsimd1
  sym_steps to 0x120
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ LocalRest ∗ _)
    (Entails.trans (sepConj_mono_left _ hloc) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU128 spF .full q0' ∗ _)
    (Entails.trans (sepConj_mono_left _ (u128_to_uninit spF q0')) (bupd_frame_r _ _))) ?_
  refine Reaches.mono_pre (by
    norm_epilogue
    sep_rw [stack96_merge spF]
    sep_rw [hsret_pack]; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  dsimp only [spF]; rw [BitVec.sub_add_cancel]
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

private theorem eq_regs_rm {r : MachineRegs} {x19v x20v x21v x22v x23v x28v x29v spv : BitVec 64}
    (h1 : r.x19 = x19v) (h2 : r.x20 = x20v) (h3 : r.x21 = x21v) (h4 : r.x22 = x22v)
    (h5 : r.x23 = x23v) (h6 : r.x28 = x28v) (h7 : r.x29 = x29v) (h8 : r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x22 := x22v, x23 := x23v, x28 := x28v, x29 := x29v, sp := spv } := by
  cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8]

set_option maxHeartbeats 400000 in
private theorem remove_pre_key_poll_no_put_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat)
    (hno : ∀ b bs, dirGetOpt entries dirBytes changed (decimalBytes id.toNat) ≠ some (b :: bs)) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine remove_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail ?_
  intro rb0 r058 spF bufD q0 capD SavedFrame post growReq putPhys putSlots nm stackCap p2 s2
    hsret _hgrow _hphys _hslots hspF_al h24_bnd _h72_bnd
    h19 h20 h21 h22 h23 h28 h29 hsp hsimd058 hcapD_ne hleD h63D hneD hkont
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hvd8 := hpl.no_veneers removePreKeyPollAtom.id 0xd8; have hvf0 := hpl.no_veneers removePreKeyPollAtom.id 0xf0
  have hv104 := hpl.no_veneers removePreKeyPollAtom.id 0x104
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_rm h19 h20 h21 h22 h23 h28 h29 hsp]
  have hmono_idle := m.Heap_mono (phys := p2) (slots := s2)
    (phys' := physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
    (slots' := slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots)) bud2_idle bud2_idle
  cases hget : dirGetOpt entries dirBytes changed nm with
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 24#64) h24_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
    rw [ptsTo_split40 ((spF + 24#64) + 8#64) htail_len,
      show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 32#64) + 8#64 = spF + 40#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 32#64) + 16#64 = spF + 48#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 32#64) + 24#64 = spF + 56#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps; sym_branch hbr_cmn
    · sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_steps to 0x108; sym_bind_regs rEnd
        have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd058 (by assumption)
        refine Reaches.mono_pre (by sep_rw [hmono_idle]; dsimp only [stackCap, putPhys, putSlots, growReq]; sep_cancel)
          (hkont rEnd _ (Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed) _ rfl rfl rfl rfl hsimdEnd
            (bupd_rm_24_split40 spF _ _ _ _ _ _ _ _) ?_)
        dsimp only [rEnd]; rw [hget]; dsimp only; sep_rw [fuse_split40_sret8 sretPtr htail_len]
        have hunit : (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full bsTail ∗ Hspe) ⊢ PollReadyUnitResultOwn m.Block sretPtr false := by
          unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec_spe sretPtr hsret
        sep_rw [hunit]; sep_perm
    · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn
  | some bytes =>
    cases bytes with
    | cons b0 bsRest => exact False.elim (hno b0 bsRest hget)
    | nil =>
      dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
      rw [show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl]
      unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
      sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
      sym_bind_regs r0e0
      refine reaches_bind_framed (nextPc := pl.atomAddr removePreKeyPollAtom.id + 0x0f4#64)
        (A := ctx ∗ regsOwn r0e0 ∗ StackBelow spF stackCap ∗
          (if capB = 0 then emp else ptsTo bufB .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB + 0#64) capB ∗ m.Block bufB capB)) ∗
          m.Heap p2 s2)
        (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved r0e0 r1⌝ ∗ regsOwn r1 ∗ StackBelow spF stackCap ∗ m.Heap p2 s2)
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
          x19 := pinBoxPtr, x20 := sretPtr, x21 := bufD, x24 := BitVec.ofNat 64 capB,
          x25 := bufB, x26 := resultOkNeg2Word, x27 := 0#64, x28 := rb0.x28, x29 := spF + 96#64, sp := spF } := by
        have h19' := hcs1.x19_eq; have h20' := hcs1.x20_eq; have h21' := hcs1.x21_eq; have h24' := hcs1.x24_eq
        have h25' := hcs1.x25_eq; have h26' := hcs1.x26_eq; have h27' := hcs1.x27_eq; have h28' := hcs1.x28_eq; have h29' := hcs1.x29_eq; have hsp' := hcs1.sp_eq
        cases r1; dsimp only [r0e0] at *; rw [h19', h20', h21', h24', h25', h26', h27', h28', h29', hsp']
      rw [hr1]; sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_bind_regs rEnd
        have hsimd1 : SimdCsEq rb0 r1 := simdCsEq_of_csp hsimd058 hcs1
        have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd1 hcs
        refine Reaches.mono_pre (by sep_rw [hmono_idle]; dsimp only [stackCap, putPhys, putSlots, growReq]; simp only [Nat.reduceAdd]; sep_cancel)
          (hkont rEnd q0 (DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed) _ rfl rfl rfl rfl hsimdEnd
            (bupd_rm_24_empty spF _ _ _ _ hpad16 _ _ _) ?_)
        dsimp only [rEnd]; rw [hget]; dsimp only; sep_rw [pack_unit_ok_40 m.Block sretPtr hsret]; sep_perm

set_option maxHeartbeats 400000 in
private theorem remove_pre_key_poll_nonempty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (b0 : BitVec 8) (bsRest : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest)) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  refine remove_pre_key_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs
    entries dirBytes changed id physAvail slotsAvail ?_
  intro rb0 r058 spF bufD q0 capD SavedFrame post growReq putPhys putSlots nm stackCap p2 s2
    hsret hgrow hphys hslots hspF_al h24_bnd h72_bnd
    h19 h20 h21 h22 h23 h28 h29 hsp hsimd058 hcapD_ne hleD h63D hneD hkont
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv7c := hpl.no_veneers removePreKeyPollAtom.id 0x7c; have hv90 := hpl.no_veneers removePreKeyPollAtom.id 0x90
  have hv9c := hpl.no_veneers removePreKeyPollAtom.id 0x9c; have hvb8 := hpl.no_veneers removePreKeyPollAtom.id 0xb8
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_rm h19 h20 h21 h22 h23 h28 h29 hsp]
  rw [show dirGetOpt entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · sym_branch hbr_capB
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB))
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        refine reaches_forget_vecHdr24 (spF + 72#64) _ _ _ (by
          rw [show (spF + 72#64) + 8#64 = spF + 80#64 by rw [BitVec.add_assoc]; rfl,
            show (spF + 72#64) + 16#64 = spF + 88#64 by rw [BitVec.add_assoc]; rfl]; sep_frame; exact Entails.rfl) ?_
        sym_steps; rw [show spF + 96#64 - 24#64 = spF + 72#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
        have hdec2_pre : (spF + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ DECIMAL_PHYS ≤ p2 ∧ DECIMAL_SLOTS ≤ s2 :=
          ⟨h72_bnd, bud2_d2 hphys, bud2_d2 hslots⟩
        dsimp only [stackCap]
        sym_call (hintra.decimal_ok (spF + 72#64) id p2 s2)
        let p3 := p2 - DECIMAL_PHYS; let s3 := s2 - DECIMAL_SLOTS
        sym_steps; rw [show spF + 96#64 - 24#64 = spF + 72#64 by rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
        refine Reaches.mono_pre (by
          have hev := empty_vec_hdr_to_own m.Block (spF + 24#64) (by omega)
          rw [show (spF + 24#64) + 8#64 = spF + 32#64 by rw [BitVec.add_assoc]; rfl,
            show (spF + 24#64) + 16#64 = spF + 40#64 by rw [BitVec.add_assoc]; rfl] at hev
          sep_rw [hev]; exact Entails.rfl) ?_
        have hput_pre : growReq ≤ MAX_MALLOC_REQ ∧ putPhys ≤ p3 ∧ putSlots ≤ s3 :=
          ⟨hgrow, bud2_p hphys, bud2_p hslots⟩
        sym_call (hintra.dir_put_string_ok trivial selfPtr pathPtr (spF + 72#64) (spF + 24#64)
          dirBytes.length changed nm [] p3 s3)
        sym_steps to 0x108; sym_bind_regs rEnd
        have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
        refine Reaches.mono_pre (by
          rw [show p3 - putPhys = physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys) from bud2_end_eq,
            show s3 - putSlots = slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots) from bud2_end_eq]
          dsimp only [stackCap, putPhys, putSlots, growReq]; simp only [Nat.reduceAdd]; sep_cancel)
          (hkont rEnd q0 (DirOwn m.Block selfPtr pathPtr dirBytes.length .full (dirUpsert changed nm [])) _ rfl rfl rfl rfl hsimdEnd
            (bupd_rm_24_nonempty spF _ hpad16) ?_)
        dsimp only [rEnd]; rw [hget]; dsimp only; sep_rw [pack_unit_ok_40 m.Block sretPtr hsret]; sep_perm

theorem one_time_pre_key_files_remove_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail) := by
  cases hget : dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact remove_pre_key_poll_no_put_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail (by simp [hget])
  | some bytes =>
    cases bytes with
    | nil => exact remove_pre_key_poll_no_put_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id physAvail slotsAvail (by simp [hget])
    | cons b0 bsRest => exact remove_pre_key_poll_nonempty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs entries dirBytes changed id b0 bsRest physAvail slotsAvail hget

/-! ## 2. `SessionFiles::load_session::{closure#0}` -/

@[expose] def loadSessionRes
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)) :=
  match dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => none | some [] => some none | some (b :: bs) => (sessDec (b :: bs)).map some

@[expose] def loadSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail sessCodecPhys sessCodecSlots : Nat) : AbiSpec where
  stackNeed := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let addrTxt := addressTextBytes nameBytes devId
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 368 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      DirValidRead entries dirBytes changed addrTxt ∧
      (∀ bs, dirGetOpt entries dirBytes changed addrTxt = some bs → bs ≠ [] → sessDeserBounded bs) ∧
      ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ physAvail ∧
      ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗ BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    openatCap ∗ fsEntries dqFs entries ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    LoadSessionPollResultOwn m.Block sretPtr
      (loadSessionRes sessDec entries dirBytes changed nameBytes devId) ∗
    BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsEntries dqFs entries ∗
    m.Heap (physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys))
      (slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots))

#derive_abi_frames loadSessionPollSpec

private theorem stack752_merge (spF : BitVec 64) :
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 312 ∗ ptsToUninit (spF + 320#64) 16 ∗
      ptsToUninit (spF + 336#64) 8 ∗ ptsToUninit (spF + 344#64) 24 ∗
      ptsToUninit (spF + 368#64) 368 ∗ ptsToUninit (spF + 736#64) 16) ⊢ ptsToUninit spF 752 := by
  have h : ptsToUninit spF 752 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 312 ∗ ptsToUninit (spF + 320#64) 16 ∗
        ptsToUninit (spF + 336#64) 8 ∗ ptsToUninit (spF + 344#64) 24 ∗
        ptsToUninit (spF + 368#64) 368 ∗ ptsToUninit (spF + 736#64) 16) := by
    rw [ptsToUninit_add (addr := spF) (m := 8) (n := 744) (by decide),
      ptsToUninit_add (addr := spF + 8#64) (m := 312) (n := 432) (by decide),
      show (spF + 8#64) + 312#64 = spF + 320#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 320#64) (m := 16) (n := 416) (by decide),
      show (spF + 320#64) + 16#64 = spF + 336#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 336#64) (m := 8) (n := 408) (by decide),
      show (spF + 336#64) + 8#64 = spF + 344#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 344#64) (m := 24) (n := 384) (by decide),
      show (spF + 344#64) + 24#64 = spF + 368#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 368#64) (m := 368) (n := 16) (by decide),
      show (spF + 368#64) + 368#64 = spF + 736#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.of_eq h.symm

private theorem bupd_ls_368_split40 (spF w0 w1 w2 w3 : BitVec 64) (q4 : BitVec 128) :
    (ptsToU64 (spF + 368#64) .full w0 ∗ ptsToU64 (spF + 376#64) .full w1 ∗
      ptsToU64 (spF + 384#64) .full w2 ∗ ptsToU64 (spF + 392#64) .full w3 ∗
      ptsToU128 (spF + 400#64) .full q4 ∗ ptsToUninit (spF + 416#64) 320) ⊢ |==> ptsToUninit (spF + 368#64) 368 := by
  have hm : ptsToUninit (spF + 368#64) 368 =
      (ptsToUninit (spF + 368#64) 8 ∗ ptsToUninit (spF + 376#64) 8 ∗ ptsToUninit (spF + 384#64) 8 ∗
        ptsToUninit (spF + 392#64) 8 ∗ ptsToUninit (spF + 400#64) 16 ∗ ptsToUninit (spF + 416#64) 320) := by
    rw [ptsToUninit_add (addr := spF + 368#64) (m := 8) (n := 360) (by decide),
      show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 376#64) (m := 8) (n := 352) (by decide),
      show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 384#64) (m := 8) (n := 344) (by decide),
      show (spF + 384#64) + 8#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 392#64) (m := 8) (n := 336) (by decide),
      show (spF + 392#64) + 8#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 400#64) (m := 16) (n := 320) (by decide),
      show (spF + 400#64) + 16#64 = spF + 416#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_ls_368_empty (spF w0 w1 w2 w3 : BitVec 64) {pad16 : List (BitVec 8)} (hpad : pad16.length = 16) :
    (ptsToU64 (spF + 368#64) .full w0 ∗ ptsToU64 (spF + 376#64) .full w1 ∗
      ptsToU64 (spF + 384#64) .full w2 ∗ ptsToU64 (spF + 392#64) .full w3 ∗
      ptsTo ((spF + 368#64) + 32#64) .full pad16 ∗ ptsToUninit (spF + 416#64) 320) ⊢ |==> ptsToUninit (spF + 368#64) 368 := by
  rw [show (spF + 368#64) + 32#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl]
  have hm : ptsToUninit (spF + 368#64) 368 =
      (ptsToUninit (spF + 368#64) 8 ∗ ptsToUninit (spF + 376#64) 8 ∗ ptsToUninit (spF + 384#64) 8 ∗
        ptsToUninit (spF + 392#64) 8 ∗ ptsToUninit (spF + 400#64) 16 ∗ ptsToUninit (spF + 416#64) 320) := by
    rw [ptsToUninit_add (addr := spF + 368#64) (m := 8) (n := 360) (by decide),
      show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 376#64) (m := 8) (n := 352) (by decide),
      show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 384#64) (m := 8) (n := 344) (by decide),
      show (spF + 384#64) + 8#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 392#64) (m := 8) (n := 336) (by decide),
      show (spF + 392#64) + 8#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 400#64) (m := 16) (n := 320) (by decide),
      show (spF + 400#64) + 16#64 = spF + 416#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (pts_to_uninit_len hpad) (bupd_intro _))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_ls_368_deser (spF w0 w1 w2 w3 w4 : BitVec 64) (q5 : BitVec 128)
    {t312 : List (BitVec 8)} (ht : t312.length = 312) :
    (ptsToU64 (spF + 368#64) .full w0 ∗ ptsToU64 (spF + 376#64) .full w1 ∗
      ptsToU64 (spF + 384#64) .full w2 ∗ ptsToU64 (spF + 392#64) .full w3 ∗
      ptsToU64 (spF + 400#64) .full w4 ∗ ptsToU128 (spF + 408#64) .full q5 ∗
      ptsTo (spF + 424#64) .full t312) ⊢ |==> ptsToUninit (spF + 368#64) 368 := by
  have hm : ptsToUninit (spF + 368#64) 368 =
      (ptsToUninit (spF + 368#64) 8 ∗ ptsToUninit (spF + 376#64) 8 ∗ ptsToUninit (spF + 384#64) 8 ∗
        ptsToUninit (spF + 392#64) 8 ∗ ptsToUninit (spF + 400#64) 8 ∗ ptsToUninit (spF + 408#64) 16 ∗
        ptsToUninit (spF + 424#64) 312) := by
    rw [ptsToUninit_add (addr := spF + 368#64) (m := 8) (n := 360) (by decide),
      show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 376#64) (m := 8) (n := 352) (by decide),
      show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 384#64) (m := 8) (n := 344) (by decide),
      show (spF + 384#64) + 8#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 392#64) (m := 8) (n := 336) (by decide),
      show (spF + 392#64) + 8#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 400#64) (m := 8) (n := 328) (by decide),
      show (spF + 400#64) + 8#64 = spF + 408#64 by rw [BitVec.add_assoc]; rfl,
      ptsToUninit_add (addr := spF + 408#64) (m := 16) (n := 312) (by decide),
      show (spF + 408#64) + 16#64 = spF + 424#64 by rw [BitVec.add_assoc]; rfl]
  exact Entails.trans
    (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _)
      (bupd_sep (u64_to_uninit _ _) (bupd_sep (u64_to_uninit _ _) (bupd_sep (u128_to_uninit _ _) (pts_to_uninit_len ht)))))))
    (bupd_mono (Entails.of_eq hm.symm))

private theorem bupd_ls_rest (spF v0 : BitVec 64) {S368 : SepProp} (h368 : S368 ⊢ |==> ptsToUninit (spF + 368#64) 368) :
    (ptsToU64 spF .full v0 ∗ S368) ⊢ |==> (ptsToUninit spF 8 ∗ ptsToUninit (spF + 368#64) 368) :=
  bupd_sep (u64_to_uninit _ _) h368

private abbrev LoadSessionEpilogueKont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (ctx : SepProp)
    (m : MallocngIface onExit pl) (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (rb0 : MachineRegs) (spF sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64)
    (dqDir dqPath dqAddr dqFs : Dfrac) (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (physAvail slotsAvail sessCodecPhys sessCodecSlots capA : Nat) (SavedFrame : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  let stackCap := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 848
  let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
  let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
  ∀ (rb0e4 : MachineRegs) (q0 : BitVec 128) (bs312 : List (BitVec 8)) (SretExtra LocalRest : SepProp),
    rb0e4.x19 = pinBoxPtr → rb0e4.x20 = sretPtr → rb0e4.x28 = spF + 320#64 → rb0e4.sp = spF → SimdCsEq rb0 rb0e4 →
    bs312.length = 312 →
    (LocalRest ⊢ |==> (ptsToUninit spF 8 ∗ ptsToUninit (spF + 368#64) 368)) →
    ((ptsTo sretPtr .full (leBytes64 rb0e4.x27) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb0e4.x26) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 rb0e4.x23) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb0e4.x25) ∗
      ptsTo (sretPtr + 32#64) .full (leBytes64 rb0e4.x22) ∗ ptsTo (sretPtr + 40#64) .full (leBytes128 q0) ∗
      ptsTo (sretPtr + 56#64) .full bs312 ∗ SretExtra) ⊢
      LoadSessionPollResultOwn m.Block sretPtr (loadSessionRes sessDec entries dirBytes changed nameBytes devId)) →
    Reaches onExit (pl.atomAddr loadSessionPollAtom.id + 0x0e4#64)
      (ctx ∗ regsOwn rb0e4 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
        ptsTo (spF + 8#64) .full bs312 ∗ ptsToU128 (spF + 320#64) .full q0 ∗
        ptsToU64 (spF + 344#64) .full (BitVec.ofNat 64 capA) ∗
        LocalRest ∗ SretExtra ∗ ptsToUninit sretPtr 56 ∗ ptsToUninit (sretPtr + 56#64) 312 ∗
        DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post

private theorem eq_regs_ls054 {r : MachineRegs} {x19v x20v x21v x25v x29v spv : BitVec 64}
    (h1 : r.x19 = x19v) (h2 : r.x20 = x20v) (h3 : r.x21 = x21v) (h4 : r.x25 = x25v) (h5 : r.x29 = x29v) (h6 : r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x25 := x25v, x29 := x29v, sp := spv } := by
  cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6]

private theorem eq_regs_ls078 {r : MachineRegs} {x19v x20v x21v x23v x24v x25v x29v spv : BitVec 64}
    (h1 : r.x19 = x19v) (h2 : r.x20 = x20v) (h3 : r.x21 = x21v) (h4 : r.x23 = x23v)
    (h5 : r.x24 = x24v) (h6 : r.x25 = x25v) (h7 : r.x29 = x29v) (h8 : r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x23 := x23v, x24 := x24v, x25 := x25v, x29 := x29v, sp := spv } := by
  cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8]

set_option maxHeartbeats 400000 in
private theorem load_session_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessCodecPhys sessCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hk : ∀ (rb0 r054 : MachineRegs) (spF bufA v0 : BitVec 64) (q0 : BitVec 128) (u312 : List (BitVec 8)) (capA : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let addrTxt := addressTextBytes nameBytes devId
      let stackCap := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 848
      let p2 := physAvail - ADDR_TEXT_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - ADDR_TEXT_SLOTS - DIR_GET_SLOTS
      sretPtr.toNat + 368 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      DirValidRead entries dirBytes changed addrTxt →
      (∀ bs, dirGetOpt entries dirBytes changed addrTxt = some bs → bs ≠ [] → sessDeserBounded bs) →
      ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ physAvail →
      ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ slotsAvail →
      spF.toNat % 16 = 0 → (spF + 8#64).toNat + 312 ≤ 2 ^ 64 → (spF + 368#64).toNat + 368 ≤ 2 ^ 64 →
      (spF + 376#64).toNat + 48 ≤ 2 ^ 64 → (spF + 424#64).toNat + 312 ≤ 2 ^ 64 →
      u312.length = 312 →
      r054.x19 = pinBoxPtr → r054.x20 = sretPtr → r054.x21 = bufA →
      r054.x25 = spF + 320#64 → r054.x29 = spF + 752#64 → r054.sp = spF →
      SimdCsEq rb0 r054 → capA ≠ 0 → addrTxt.length ≤ capA → capA < 2 ^ 63 → bufA ≠ 0#64 →
      LoadSessionEpilogueKont ctx m sessDec rb0 spF sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
        entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots capA SavedFrame post →
      Reaches onExit (pl.atomAddr loadSessionPollAtom.id + 0x054#64)
        (ctx ∗ regsOwn r054 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 spF .full v0 ∗ ptsTo (spF + 8#64) .full u312 ∗ ptsToU128 (spF + 320#64) .full q0 ∗
          ptsToU64 (spF + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (spF + 368#64) .full (dirGetOpt entries dirBytes changed addrTxt) ∗
          ptsToUninit (spF + 416#64) 320 ∗ ptsToUninit sretPtr 56 ∗ ptsToUninit (sretPtr + 56#64) 312 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap p2 s2) post) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hmemcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmemcpy_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  have hv3c := hpl.no_veneers loadSessionPollAtom.id 0x3c; have hv50 := hpl.no_veneers loadSessionPollAtom.id 0x50
  have hv104 := hpl.no_veneers loadSessionPollAtom.id 0x104
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [loadSessionPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hpath, hnm, hvread, hsdb, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture24AddrOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 848; sym_steps
  have hsp848 : rb.sp - 96#64 - 752#64 = rb.sp - 848#64 := by rw [BitVec.sub_sub]; rfl
  simp only [hsp848] at *
  let spF := rb.sp - 848#64
  have hspF : spF.toNat + 848 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 848 + 848 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_init_u64 spF (by sep_frame; exact Entails.rfl) fun v0 => ?_
  refine reaches_materialize_uninit (spF + 8#64) 312 (by sep_frame; exact Entails.rfl) fun u312 hu312 => ?_
  refine reaches_init_u128 (spF + 320#64) (by sep_frame; exact Entails.rfl) fun q0 => ?_
  have hat_pre : (spF + 344#64).toNat + 24 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      ADDR_TEXT_PHYS ≤ physAvail ∧ ADDR_TEXT_SLOTS ≤ slotsAvail := by
    refine ⟨?_, hnm, bud_d hphys, bud_d hslots⟩
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 344 < _; omega)]; change spF.toNat + 344 + 24 ≤ _; omega
  sym_call (hintra.address_text_ok (spF + 344#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail)
  let addrTxt := addressTextBytes nameBytes devId
  unfold RustVecU8Own; sym_open_inv as ⟨capA, bufA, _, hleA, h63A, hneA, hbufA⟩
  have hcapA_ne : capA ≠ 0 := by have := addressTextBytes_length_pos nameBytes devId; omega
  simp only [hcapA_ne, ↓reduceIte]; sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]
  have h368_bnd : (spF + 368#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 368 < _; omega)]; change spF.toNat + 368 + 368 ≤ _; omega
  have h376_bnd : (spF + 376#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 376 < _; omega)]; change spF.toNat + 376 + 48 ≤ _; omega
  have h424_bnd : (spF + 424#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 424 < _; omega)]; change spF.toNat + 424 + 312 ≤ _; omega
  have hsp8_bnd : (spF + 8#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 8 < _; omega)]; change spF.toNat + 8 + 312 ≤ _; omega
  have hsret56_bnd : (rb.x8 + 56#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 56 < _; omega)]; change rb.x8.toNat + 56 + 312 ≤ _; omega
  have hsret8_bnd : (rb.x8 + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change rb.x8.toNat + 8 < _; omega)]; change rb.x8.toNat + 8 + 48 ≤ _; omega
  have hget_pre : (spF + 368#64).toNat + 48 ≤ 2 ^ 64 ∧ pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      bufA.toNat + addrTxt.length ≤ 2 ^ 64 ∧ DirValidRead entries dirBytes changed addrTxt ∧
      DIR_GET_PHYS ≤ physAvail - ADDR_TEXT_PHYS ∧ DIR_GET_SLOTS ≤ slotsAvail - ADDR_TEXT_SLOTS :=
    ⟨by omega, hpath, by dsimp +zetaDelta only at *; omega, hvread, bud_g hphys, bud_g hslots⟩
  sym_call (hintra.dir_get_ok (spF + 368#64) selfPtr pathPtr bufA dqDir dqPath .full dqFs
    entries dirBytes changed addrTxt (physAvail - ADDR_TEXT_PHYS) (slotsAvail - ADDR_TEXT_SLOTS))
  rw [show (spF + 344#64) + 8#64 = spF + 352#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 344#64) + 16#64 = spF + 360#64 by rw [BitVec.add_assoc]; rfl]
  sym_bind_regs r054
  have hsp848' : rb.sp - 96#64 - 752#64 = rb.sp - 848#64 := by rw [BitVec.sub_sub]; rfl
  have h054_25 : r054.x25 = spF + 320#64 := rfl
  have h054_29 : r054.x29 = spF + 752#64 := by
    dsimp only [r054, spF]; rw [← hsp848', BitVec.sub_add_cancel]
  have hsimd054 : SimdCsEq rb r054 := by close_simd_cs
  refine Reaches.mono_pre (by
    rw [ptsToUninit_add (addr := rb.x8) (m := 56) (n := 312) (by decide),
      ptsToUninit_add (addr := spF + 416#64) (m := 320) (n := 16) (by decide),
      show (spF + 416#64) + 320#64 = spF + 736#64 by rw [BitVec.add_assoc]; rfl]; sep_perm)
    (hk rb r054 spF bufA v0 q0 u312 capA
      (ptsToUninit (spF + 336#64) 8 ∗ ptsToU64 (spF + 352#64) .full bufA ∗ ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
        ptsToUninit (spF + 736#64) 16 ∗
        ptsTo (rb.sp - 96#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (rb.sp - 96#64 + 16#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
        ptsTo (rb.sp - 96#64 + 32#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
        ptsTo (rb.sp - 96#64 + 48#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo (rb.sp - 96#64 + 64#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (rb.sp - 96#64 + 80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToU64 rb.x0 .full selfPtr ∗ ptsToU64 (rb.x0 + 8#64) .full addrPtr ∗
        ptsToU8 (rb.x0 + 16#64) .full 0#8 ∗ ptsToUninit (rb.x0 + 17#64) 7 ∗ m.Block rb.x0 24) _
      hsret hsret8_bnd hvread hsdb hphys hslots hspF_al hsp8_bnd h368_bnd h376_bnd h424_bnd hu312
      rfl rfl rfl h054_25 h054_29 rfl hsimd054 hcapA_ne hleA h63A hneA ?_)
  intro rb0e4 q0' bs312 SretExtra LocalRest h19 h20 h28 hsp1 hsimd1 hbs312 hloc hsret_pack
  have hrb0e4 : rb0e4 = { rb0e4 with x19 := rb.x0, x20 := rb.x8, x28 := spF + 320#64, sp := spF } := by
    cases rb0e4; dsimp only at *; rw [h19, h20, h28, hsp1]
  rw [hrb0e4]; dsimp only [SimdCsEq] at hsimd1
  sym_steps to 0x104
  have hmc_pure : bs312.length = (312#64 : BitVec 64).toNat ∧
      (rb.x8 + 56#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
      (spF + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hbs312, hsret56_bnd, hsp8_bnd⟩
  sym_call (hmemcpy .full bs312)
  sym_steps to 0x110
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ LocalRest ∗ _)
    (Entails.trans (sepConj_mono_left _ hloc) (bupd_frame_r _ _))) ?_
  have h344 := bupd_u64_3 (spF + 344#64) (BitVec.ofNat 64 capA) bufA (BitVec.ofNat 64 addrTxt.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h344
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    (ptsToU64 (spF + 344#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (spF + 352#64) .full bufA ∗
      ptsToU64 (spF + 360#64) .full (BitVec.ofNat 64 addrTxt.length)) ∗ _)
    (Entails.trans (sepConj_mono_left _ h344) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsTo (spF + 8#64) .full bs312 ∗ _)
    (Entails.trans (sepConj_mono_left _ (pts_to_uninit_len hbs312)) (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢ ptsToU128 (spF + 320#64) .full q0' ∗ _)
    (Entails.trans (sepConj_mono_left _ (u128_to_uninit (spF + 320#64) q0')) (bupd_frame_r _ _))) ?_
  refine Reaches.mono_pre (by
    norm_epilogue
    sep_rw [stack752_merge spF]
    sep_rw [hsret_pack]; exact Entails.rfl) ?_
  sym_steps; sym_stack_free
  rw [show spF + 848#64 = rb.sp by dsimp only [spF]; rw [BitVec.sub_add_cancel]]
  sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

set_option maxHeartbeats 400000 in
private theorem load_session_deser_prologue_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hk : ∀ (rb0 r078 : MachineRegs) (spF bufA bufB v0 : BitVec 64) (q0 : BitVec 128) (u312 : List (BitVec 8)) (capA capB : Nat)
      (SavedFrame : SepProp) (post : BitVec 64 → SepProp),
      let addrTxt := addressTextBytes nameBytes devId
      let stackCap := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 848
      let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
      let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
      sretPtr.toNat + 368 ≤ 2 ^ 64 → (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 →
      spF.toNat % 16 = 0 → (spF + 8#64).toNat + 312 ≤ 2 ^ 64 → (spF + 368#64).toNat + 368 ≤ 2 ^ 64 →
      (spF + 376#64).toNat + 48 ≤ 2 ^ 64 → (spF + 424#64).toNat + 312 ≤ 2 ^ 64 →
      u312.length = 312 →
      r078.x19 = pinBoxPtr → r078.x20 = sretPtr → r078.x21 = bufA →
      r078.x23 = BitVec.ofNat 64 capB → r078.x24 = bufB → r078.x25 = spF + 320#64 →
      r078.x29 = spF + 752#64 → r078.sp = spF →
      SimdCsEq rb0 r078 → capA ≠ 0 → addrTxt.length ≤ capA → capA < 2 ^ 63 → bufA ≠ 0#64 →
      capB ≠ 0 → (b0 :: bsRest).length ≤ capB → capB < 2 ^ 63 → bufB ≠ 0#64 →
      LoadSessionEpilogueKont ctx m sessDec rb0 spF sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
        entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots capA SavedFrame post →
      Reaches onExit (pl.atomAddr loadSessionPollAtom.id + 0x078#64)
        (ctx ∗ regsOwn r078 ∗ StackBelow spF stackCap ∗ SavedFrame ∗
          ptsToU64 spF .full v0 ∗ ptsTo (spF + 8#64) .full u312 ∗ ptsToU128 (spF + 320#64) .full q0 ∗
          ptsToU64 (spF + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
          ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
          SessionRecordDeserResultOwn m.Block (spF + 368#64) (sessDec (b0 :: bsRest)) ∗
          ptsToUninit sretPtr 56 ∗ ptsToUninit (sretPtr + 56#64) 312 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsEntries dqFs entries ∗ m.Heap pEnd sEnd) post) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  refine load_session_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
    entries dirBytes changed nameBytes devId physAvail slotsAvail ?_
  intro rb0 r054 spF bufA v0 q0 u312 capA SavedFrame post addrTxt stackCap p2 s2
    hsret hsret8_bnd hvread hsdb hphys hslots hspF_al hsp8_bnd h368_bnd h376_bnd h424_bnd hu312
    h19 h20 h21 h25 h29 hsp hsimd054 hcapA_ne hleA h63A hneA hkont
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv74 := hpl.no_veneers loadSessionPollAtom.id 0x74
  rw [eq_regs_ls054 h19 h20 h21 h25 h29 hsp]
  rw [show dirGetOpt entries dirBytes changed addrTxt = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  simp only [hcapB_ne, ↓reduceIte]
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_branch hbr_len
  · exfalso; have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using hbr_len); simp at this
  · refine reaches_reset_dir_get_slot (spF + 368#64) _ _ _ _ 320 hpad16 (by decide) (by
      rw [show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 368#64) + 16#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 368#64) + 24#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 368#64) + 32#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
        show (spF + 368#64) + 48#64 = spF + 416#64 by rw [BitVec.add_assoc]; rfl]
      sep_frame; exact Entails.rfl) ?_
    sym_steps; dsimp only [stackCap]
    have hsdb_cur : sessDeserBounded (b0 :: bsRest) := hsdb (b0 :: bsRest) hget (by simp)
    have hdes_pre : (spF + 368#64).toNat + 368 ≤ 2 ^ 64 ∧ bufB.toNat + (bsRest.length + 1) ≤ 2 ^ 64 ∧
        (b0 :: bsRest).length ≤ FILE_CAP ∧ sessDeserBounded (b0 :: bsRest) ∧ sessCodecPhys ≤ p2 ∧ sessCodecSlots ≤ s2 :=
      ⟨h368_bnd, by simp at hleB; omega, hlen_fc, hsdb_cur, bud_k hphys, bud_k hslots⟩
    sym_call (hext.session_record_deserialize_ok (spF + 368#64) bufB .full (b0 :: bsRest) p2 s2)
    sym_open_inv as ⟨paD, saD, hpaD, hsaD⟩
    let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
    let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
    refine Reaches.mono_pre (by
      sep_rw [m.Heap_mono (phys := paD) (slots := saD) (phys' := pEnd) (slots' := sEnd)
        (by dsimp +zetaDelta only at *; omega) (by dsimp +zetaDelta only at *; omega)]; exact Entails.rfl) ?_
    sym_bind_regs r078
    have hsimd078 : SimdCsEq rb0 r078 := simdCsEq_of_csp hsimd054 (by assumption)
    exact Reaches.mono_pre (by sep_perm) (hk rb0 r078 spF bufA bufB v0 q0 u312 capA capB SavedFrame post
      hsret hsret8_bnd hspF_al hsp8_bnd h368_bnd h376_bnd h424_bnd hu312
      rfl rfl rfl rfl rfl rfl rfl rfl hsimd078 hcapA_ne hleA h63A hneA hcapB_ne hleB h63B hneB hkont)

set_option maxHeartbeats 400000 in
private theorem load_session_poll_none_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId
        physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  refine load_session_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
    entries dirBytes changed nameBytes devId physAvail slotsAvail ?_
  intro rb0 r054 spF bufA v0 q0 u312 capA SavedFrame post addrTxt stackCap p2 s2
    hsret hsret8_bnd _hvread _hsdb _hphys _hslots hspF_al _hsp8_bnd h368_bnd _h376_bnd _h424_bnd hu312
    h19 h20 h21 h25 h29 hsp hsimd054 hcapA_ne hleA h63A hneA hkont
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hve0 := hpl.no_veneers loadSessionPollAtom.id 0xe0
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_ls054 h19 h20 h21 h25 h29 hsp]
  let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
  let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed addrTxt = none from hget]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 368#64) (by omega)]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 368#64) + 8#64) htail_len,
    show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 16#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 24#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_capA
    · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capA))
    · refine reaches_forget_vec_data bufA capA addrTxt hleA (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd054 (by assumption)
      refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd _ u312 Hspe _ rfl rfl rfl rfl hsimdEnd hu312
          (bupd_ls_rest spF v0 (bupd_ls_368_split40 spF _ _ _ _ _)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]
      have hres : (ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ∗
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full ∗ ptsTo (sretPtr + 56#64) .full u312) ⊢
          LoadSessionPollResultOwn m.Block sretPtr (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
        unfold loadSessionRes; rw [hget]; unfold LoadSessionPollResultOwn ptsToU64
        apply Entails.trans _ (sepExists_intro _ u312); exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
      sep_rw [hres]; exact Entails.rfl
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
private theorem load_session_poll_empty_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some []) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId
        physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  refine load_session_prologue_ok hpl hctx hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
    entries dirBytes changed nameBytes devId physAvail slotsAvail ?_
  intro rb0 r054 spF bufA v0 q0 u312 capA SavedFrame post addrTxt stackCap p2 s2
    hsret _hsret8_bnd _hvread _hsdb _hphys _hslots hspF_al _hsp8_bnd _h368_bnd _h376_bnd _h424_bnd hu312
    h19 h20 h21 h25 h29 hsp hsimd054 hcapA_ne hleA h63A hneA hkont
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hve0 := hpl.no_veneers loadSessionPollAtom.id 0xe0; have hv148 := hpl.no_veneers loadSessionPollAtom.id 0x148
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_ls054 h19 h20 h21 h25 h29 hsp]
  let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
  let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd) bud_p2_end bud_p2_end
  rw [show dirGetOpt entries dirBytes changed addrTxt = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16, _, _, hpad16⟩
  rw [show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own; sym_open_inv as ⟨capB, bufB, _, hleB, h63B, hneB, hbufB⟩
  sym_steps; simp only [ldp_pair_fst, ldp_pair_snd]; sym_steps
  sym_bind_regs r138
  refine reaches_bind_framed (nextPc := pl.atomAddr loadSessionPollAtom.id + 0x14c#64)
    (A := ctx ∗ regsOwn r138 ∗ StackBelow spF stackCap ∗
      (if capB = 0 then emp else ptsTo bufB .full ([] : List (BitVec 8)) ∗ (ptsToUninit (bufB + 0#64) capB ∗ m.Block bufB capB)) ∗
      m.Heap p2 s2)
    (Q := ∃ₛ r1 : MachineRegs, ⌜CalleeSavedPreserved r138 r1⌝ ∗ regsOwn r1 ∗ StackBelow spF stackCap ∗ m.Heap p2 s2)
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
      x19 := pinBoxPtr, x20 := sretPtr, x21 := bufA, x22 := 0#64, x25 := spF + 320#64,
      x26 := resultOkNeg2Word, x27 := vecNoneNicheWord, x28 := spF + 320#64, x29 := spF + 752#64, sp := spF } := by
    have h19' := hcs1.x19_eq; have h20' := hcs1.x20_eq; have h21' := hcs1.x21_eq; have h22' := hcs1.x22_eq
    have h25' := hcs1.x25_eq; have h26' := hcs1.x26_eq; have h27' := hcs1.x27_eq; have h28' := hcs1.x28_eq
    have h29' := hcs1.x29_eq; have hsp' := hcs1.sp_eq
    cases r1; dsimp only [r138] at *; rw [h19', h20', h21', h22', h25', h26', h27', h28', h29', hsp']; rfl
  rw [hr1]; sym_steps; sym_branch hbr_capA
  · refine reaches_forget_vec_data bufA capA addrTxt hleA (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_bind_regs rEnd
    have hsimd1 : SimdCsEq rb0 r1 := simdCsEq_of_csp hsimd054 hcs1
    have hsimdEnd : SimdCsEq rb0 rEnd := simdCsEq_of_csp hsimd1 hcs
    refine Reaches.mono_pre (by sep_rw [hmono2]; dsimp only [stackCap, pEnd, sEnd]; simp only [Nat.reduceAdd]; sep_cancel)
      (hkont rEnd q0 u312 emp _ rfl rfl rfl rfl hsimdEnd hu312
        (bupd_ls_rest spF v0 (bupd_ls_368_empty spF _ _ _ _ hpad16)) ?_)
    dsimp only [rEnd]; sep_rw [pack_load_none_48 m.Block sretPtr (loadSessionRes sessDec entries dirBytes changed nameBytes devId)
      (by unfold loadSessionRes; rw [hget]) hsret hu312]; sep_perm
  · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_capA))

set_option maxHeartbeats 400000 in
private theorem load_session_poll_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  refine load_session_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
    entries dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r078 spF bufA bufB v0 q0 u312 capA capB SavedFrame post addrTxt stackCap pEnd sEnd
    hsret hsret8_bnd hspF_al _hsp8_bnd _h368_bnd h376_bnd _h424_bnd hu312
    h19 h20 h21 h23 h24 h25 h29 hsp hsimd078 hcapA_ne hleA h63A hneA hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hve0 := hpl.no_veneers loadSessionPollAtom.id 0xe0; have hv148 := hpl.no_veneers loadSessionPollAtom.id 0x148
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_ls078 h19 h20 h21 h23 h24 h25 h29 hsp]
  rw [hdec]; dsimp only [SessionRecordDeserResultOwn]; sym_open_inv as ⟨tail312, _, ht312⟩
  rw [show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 368#64) + 56#64 = spF + 424#64 by rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 376#64) h376_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, _, htail_len, hrec_spe⟩
  rw [ptsTo_split40 ((spF + 376#64) + 8#64) htail_len,
    show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 384#64) + 8#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 384#64) + 16#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 384#64) + 24#64 = spF + 408#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cbnzB
  · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
    sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
    sym_steps; sym_branch hbr_cbnzA
    · refine reaches_forget_vec_data bufA capA addrTxt hleA (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_bind_regs rEnd
      have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
      refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
        (hkont rEnd _ u312 Hspe _ rfl rfl rfl rfl hsimdEnd hu312
          (bupd_ls_rest spF _ (bupd_ls_368_deser spF _ _ _ _ _ _ ht312)) ?_)
      dsimp only [rEnd]; sep_rw [fuse_split40_sret16 sretPtr htail_len]
      have hspe : (ptsTo (sretPtr + 8#64) .full (leBytes64 w0) ∗ ptsTo (sretPtr + 16#64) .full bsTail ∗ Hspe) ⊢
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
        rw [show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]; exact hrec_spe (sretPtr + 8#64) hsret8_bnd
      sep_rw [hspe]
      have hres : (ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ∗
          SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full ∗ ptsTo (sretPtr + 56#64) .full u312) ⊢
          LoadSessionPollResultOwn m.Block sretPtr (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
        unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; unfold LoadSessionPollResultOwn ptsToU64
        apply Entails.trans _ (sepExists_intro _ u312); exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
      sep_rw [hres]; exact Entails.rfl
    · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzA))
  · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB))

set_option maxHeartbeats 400000 in
private theorem load_session_poll_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (physAvail slotsAvail : Nat) (hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = some (prev, curr)) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  refine load_session_deser_prologue_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs
    entries dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail hget ?_
  intro rb0 r078 spF bufA bufB v0 q0 u312 capA capB SavedFrame post addrTxt stackCap pEnd sEnd
    hsret _hsret8_bnd hspF_al hsp8_bnd h368_bnd _h376_bnd h424_bnd hu312
    h19 h20 h21 h23 h24 h25 h29 hsp hsimd078 hcapA_ne hleA h63A hneA hcapB_ne hleB h63B hneB hkont
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hmemcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmemcpy_ctx (memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
  have hvb0 := hpl.no_veneers loadSessionPollAtom.id 0xb0; have hve0 := hpl.no_veneers loadSessionPollAtom.id 0xe0
  have hv148 := hpl.no_veneers loadSessionPollAtom.id 0x148
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  rw [eq_regs_ls078 h19 h20 h21 h23 h24 h25 h29 hsp]
  rw [hdec]; dsimp only [SessionRecordDeserResultOwn]
  refine Reaches.mono_pre (by
    sep_rw [headRelocatable_sessionRecordRawOwn m.Block prev curr (spF + 368#64) h368_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hsess, hw0_ne, htail_len, hrec_sess⟩
  have ht48 : (bsTail.take 48).length = 48 := by simp [htail_len]
  have hd48 : (bsTail.drop 48).length = 312 := by simp [htail_len]
  rw [show bsTail = bsTail.take 48 ++ bsTail.drop 48 from (List.take_append_drop 48 bsTail).symm] at hrec_sess ⊢
  rw [ptsTo_append_full ((spF + 368#64) + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48]),
    ht48, show (spF + 368#64) + 8#64 + BitVec.ofNat 64 48 = spF + 424#64 by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl,
    show (spF + 368#64) + 8#64 = spF + 376#64 by rw [BitVec.add_assoc]; rfl,
    ptsTo_split48 (spF + 376#64) ht48,
    show (spF + 376#64) + 8#64 = spF + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 16#64 = spF + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 24#64 = spF + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (spF + 376#64) + 32#64 = spF + 408#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps; sym_branch hbr_cmn1
  · exfalso; simp at hbr_cmn1; exact cmn_neg1_ne hw0_ne hbr_cmn1
  · refine reaches_forget_ptsTo (spF + 8#64) 312 (by sep_frame; exact Entails.rfl) hu312 ?_
    sym_steps
    have hmc1_pure : (bsTail.drop 48).length = (312#64 : BitVec 64).toNat ∧ (spF + 8#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
        (spF + 424#64).toNat + (312#64 : BitVec 64).toNat ≤ 2 ^ 64 := ⟨hd48, hsp8_bnd, h424_bnd⟩
    sym_call (hmemcpy .full (bsTail.drop 48)); sym_branch hbr_cbnzB
    · refine reaches_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB capB pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_cbnzA
      · refine reaches_forget_vec_data bufA capA addrTxt hleA (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufA capA pEnd sEnd hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_bind_regs rEnd
        have hsimdEnd : SimdCsEq rb0 rEnd := by close_simd_cs
        refine Reaches.mono_pre (by dsimp only [stackCap, pEnd, sEnd]; sep_cancel)
          (hkont rEnd _ (bsTail.drop 48) Hsess _ rfl rfl rfl rfl hsimdEnd hd48
            (bupd_ls_rest spF _ (bupd_ls_368_deser spF _ _ _ _ _ _ hd48)) ?_)
        dsimp only [rEnd]; sep_rw [fuse_split48_sret8 sretPtr ht48]
        have ha := (ptsTo_append_full (sretPtr + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48])).symm
        rw [ht48, show (sretPtr + 8#64) + BitVec.ofNat 64 48 = sretPtr + 56#64 by rw [BitVec.add_assoc]; rfl] at ha; sep_rw [ha]
        have hres : (ptsTo sretPtr .full (leBytes64 w0) ∗
            ptsTo (sretPtr + 8#64) .full (bsTail.take 48 ++ bsTail.drop 48) ∗ Hsess) ⊢
            LoadSessionPollResultOwn m.Block sretPtr (loadSessionRes sessDec entries dirBytes changed nameBytes devId) := by
          unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; dsimp only [Option.map, LoadSessionPollResultOwn]; exact hrec_sess sretPtr hsret
        sep_rw [hres]; exact Entails.rfl
      · exfalso; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzA))
    · exfalso; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (of_bne_zero_false hbr_cbnzB))

theorem session_files_load_session_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  cases hget : dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => exact load_session_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact load_session_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hdec : sessDec (b0 :: bsRest) with
      | none => exact load_session_poll_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail hget hdec
      | some sc =>
        rcases sc with ⟨prev, curr⟩
        exact load_session_poll_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs entries dirBytes changed nameBytes devId b0 bsRest prev curr physAvail slotsAvail hget hdec

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
