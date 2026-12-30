/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunReloc2
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` `Call::Init` Shared Frame/Error Helpers & Stages 1–2a (`Cli.MainRunInit2`)

ProofLib V5 helpers and Stage 1–2a proofs for `Call::Init`:
- `INIT_READ5_PHYS` / `INIT_READ5_SLOTS`, pure byte/word splitters, overlap-copy `bupd` helpers;
- `InitFrame2Gap`, `carve_init_frame2`, `bupd_merge_frame2_full`, and high-level error finishers
  (`finish_b300_ok`..`finish_b287_ok`) wrapping `MainRunInit1`;
- Stage 1 (`run_b52_to_b60_ok`: `B52 (some) → B53..B59, B71..B76, B99 → B60`, `identity-key` read & decode);
- Stage 2a (`run_b60_to_b97_ok`: `B60..B61, B91..B96, B100, B109..B110 → B97`, `registration-id` read & `u32` check).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit2

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val W Op Term wpOps)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append ptsToUninit_add fsTreeOwn bupd_mono sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (IdentityKey ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord RustVecU8Own
  IdentityKeyAt ResultNeg2Own)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes readU32LE ofLe32)
open LibsignalBinary.Proofs.Cli.StoresDefs (regIdFileBytes PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallOwn CliRunResultOwn
  StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (identityKeyDecodeSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.MainRunDefs (idKeyFileBytes BundleAllValidRead bundleReadFileOpt
  storesPathSpec CliMainRunLeafDeps VecU8Tail rustVecU8Own_open_slice speOwn_to_any)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunReloc2 (word64OfBytesLE_leBytes64_append)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair extract_malformed_words
  extract_unreadable_slices readFileBundleSpec read_file_bundle_sym_ok le128_append64)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero
  bupd_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRun1a (cliRunFnSplit runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret run_wpOps_elimBupd_call)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l bupd_elim_l bupd_merge
  bupd_forget_u64 bupd_forget_u32 bupd_forget_bytes
  elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
  cliAddressOwn_split_w128 cliAddressOwn_of_w128 bupd_cliAddressOwn_to_drop_hdr)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc)
open LibsignalBinary.Proofs.Cli.MainRun1 (extract_ro_pts_bnd)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (hrm_to_io hrm_ro_50 hrm_ro_13 hrm_ro_65 hrm_ro_67
  bupd_forget_u64_2 bupd_forget_u64_3 bupd_reclaim_init_call56 SroaSpeV5
  run_b300_ok run_b297_ok run_b295_ok run_b292_ok run_b289_ok run_b288_ok run_b287_ok)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  cst4_offcAtom
)
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

/-! ## 1. Pure Helpers, Overlap Copies, & `InitFrame2Gap` -/

@[expose] def INIT_READ5_PHYS : Nat :=
  5 * (PATH_PHYS + IO_CALL_PHYS) + 5 * mallocPhysCost 22 + 5 * mallocPhysCost 14

@[expose] def INIT_READ5_SLOTS : Nat :=
  5 * (PATH_SLOTS + IO_CALL_SLOTS) + 5 * mallocSlotsCost 22 + 5 * mallocSlotsCost 14

private theorem mri2_a_le_add3 {a b c x : Nat} (h : a + b + c ≤ x) : a ≤ x :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right (a + b) c) h)
private theorem mri2_b_le_sub_add3 {a b c x : Nat} (h : a + b + c ≤ x) : b ≤ x - a :=
  Nat.add_sub_cancel_left a b ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right (a + b) c) h) a
private theorem mri2_c_le_of_add3_sub2 {a b c x y : Nat} (h1 : a + b + c ≤ x) (h2 : x - a - b ≤ y) : c ≤ y :=
  Nat.le_trans (Nat.add_sub_cancel_left (a + b) c ▸ Nat.sub_le_sub_right h1 (a + b)) (Nat.sub_add_eq x a b ▸ h2)
private theorem mri2_sub_add_of_sub_sub {x a b y : Nat} (h : x - a - b ≤ y) : x - (a + b) ≤ y :=
  Nat.sub_add_eq x a b ▸ h
private theorem mri2_fl_of_sub2 {fl a b c x y : Nat} (h1 : fl ≤ x - (a + b + c)) (h2 : x - a - b ≤ y) : fl ≤ y - c :=
  Nat.le_trans h1 (Nat.sub_add_eq x (a + b) c ▸ Nat.sub_le_sub_right (Nat.sub_add_eq x a b ▸ h2) c)
private theorem mri2_fl_le_of_sub2 {fl a b c x y : Nat} (h1 : fl ≤ x - (a + b + c)) (h2 : x - a - b ≤ y) : fl ≤ y :=
  Nat.le_trans h1 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right (a + b) c) x) (Nat.sub_add_eq x a b ▸ h2))

theorem w64_pair_0 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a :=
  word64OfBytesLE_leBytes64_append a (leBytes64 b)

theorem w64_pair_8 (a b : BitVec 64) : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b :=
  AtomSep.Pure.word64OfBytesLE_leBytes64 b

private theorem leBytes32_split_u64 (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
  have hb (a b : BitVec 8) (h : ∀ i < 8, a.getLsbD i = b.getLsbD i) : a = b := BitVec.eq_of_getLsbD_eq h
  dsimp only [leBytes32, leBytes64, List.cons_append, List.nil_append]
  repeat refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _|_ | _|_ | _|_ | _|_ | i <;> (try omega) <;> simp) ?_
  rfl

theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w = (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [← leBytes32_split_u64 w, ptsTo_append (addr := p) (by simp)]; simp

theorem ptsTo_reg4_eq (p : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3] = ptsToU32 p .full (ofLe32 b0 b1 b2 b3) := by
  have hle : leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [hle]

theorem ptsTo_32_to_4u64 (p : BitVec 64) {bs : List (BitVec 8)} (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16) ∗ ptsToU64 (p + 24#64) .full (word64OfBytesLE bs 24)) := by
  have hcat : bs = leBytes64 (word64OfBytesLE bs 0) ++ (leBytes64 (word64OfBytesLE bs 8) ++
      (leBytes64 (word64OfBytesLE bs 16) ++ leBytes64 (word64OfBytesLE bs 24))) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
        List.drop_zero, List.take_of_length_le (l := bs.drop 24) (by simp [h32])]
    have s0 := (List.take_append_drop 8 bs).symm
    have s1 : bs.drop 8 = (bs.drop 8).take 8 ++ bs.drop 16 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 8)]); rw [List.drop_drop]
    have s2 : bs.drop 16 = (bs.drop 16).take 8 ++ bs.drop 24 := by
      (conv_lhs => rw [← List.take_append_drop 8 (bs.drop 16)]); rw [List.drop_drop]
    rw [s2] at s1; rw [s1] at s0; exact s0
  (conv_lhs => rw [hcat]); repeat rw [ptsTo_append (by simp)]
  simp only [AtomSep.length_leBytes64, BitVec.add_assoc, BitVec.reduceAdd]; rfl

theorem splitSigned_eq {file keyRaw sig : List (BitVec 8)} {id : BitVec 32}
    (h : LibsignalBinary.Proofs.Cli.ParseDefs.splitSigned file = some (id, keyRaw, sig)) :
    file = file.take 4 ++ keyRaw ++ sig ∧ (file.take 4).length = 4 ∧ sig.length = 64 ∧
      4 + keyRaw.length + 64 = file.length := by
  unfold LibsignalBinary.Proofs.Cli.ParseDefs.splitSigned at h
  rcases file with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;>
    dsimp only [LibsignalBinary.Proofs.Cli.ParseDefs.splitId] at h <;> try contradiction
  split_ifs at h with hle
  injection h with hp; injection hp with _ hp; injection hp with hk hs; subst hk hs
  refine ⟨?_, rfl, by simp; omega, by simp; omega⟩
  have hcat := List.take_append_drop (rest.length - 64) rest
  dsimp only [List.take]; simp only [List.cons_append, List.nil_append]; rw [hcat]

theorem le128_w128_le128 (q : BitVec 128) :
    leBytes128 (word128OfBytesLE (leBytes128 q) 0) = leBytes128 q := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := leBytes128 q) (off := 0) (by simp)]; simp

theorem bupd_forget_u64_6 (p : BitVec 64) {p1 p2 p3 p4 p5 : BitVec 64}
    (w0 w1 w2 w3 w4 w5 : BitVec 64)
    (hp1 : p + 8#64 = p1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp2 : p + 16#64 = p2 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp3 : p + 24#64 = p3 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp4 : p + 32#64 = p4 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp5 : p + 40#64 = p5 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
    (ptsToU64 p .full w0 ∗ ptsToU64 p1 .full w1 ∗ ptsToU64 p2 .full w2 ∗
      ptsToU64 p3 .full w3 ∗ ptsToU64 p4 .full w4 ∗ ptsToU64 p5 .full w5) ⊢
      |==> ptsToUninit p 48 := by
  subst hp1 hp2 hp3 hp4 hp5
  have hL := bupd_forget_u64_3 p (p1 := p + 8#64) (p2 := p + 16#64) w0 w1 w2 (hp1 := rfl) (hp2 := rfl)
  have hR := bupd_forget_u64_3 (p + 24#64) (p1 := p + 32#64) (p2 := p + 40#64) w3 w4 w5
    (hp1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp2 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
        (ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4 ∗ ptsToU64 (p + 40#64) .full w5)) ?_
  refine Entails.trans (sepConj_mono hL hR) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide)]; exact Entails.rfl

theorem bupd_prep_overlap14 (p : BitVec 64) {bs8 : List (BitVec 8)} (hl8 : bs8.length = 8) :
    (ptsTo p .full bs8 ∗ ptsToUninit (p + 8#64) 6) ⊢
      |==> (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 6#64) 8) := by
  have hsp : ptsTo p .full bs8 = (ptsTo p .full (bs8.take 6) ∗ ptsTo (p + 6#64) .full (bs8.drop 6)) := by
    conv_lhs => rw [← List.take_append_drop 6 bs8]
    rw [ptsTo_append (addr := p) (by simp [hl8])]; simp [hl8]
  rw [hsp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (p + 6#64) .full (bs8.drop 6) ∗ ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 8#64) 6) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (p + 6#64) (bs8.drop 6) (n := 2) (by simp [hl8])))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  have hEq : ptsToUninit (p + 6#64) 8 = ptsToUninit (p + 6#64) 2 ∗ ptsToUninit (p + 8#64) 6 := by
    rw [ptsToUninit_add (addr := p + 6#64) (m := 2) (n := 6) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hEq]; sep_perm

theorem bupd_prep_overlap22 (p : BitVec 64) {bs16 : List (BitVec 8)} (hl16 : bs16.length = 16) :
    (ptsTo p .full bs16 ∗ ptsToUninit (p + 16#64) 6) ⊢
      |==> (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 14#64) 8) := by
  have hsp : ptsTo p .full bs16 = (ptsTo p .full (bs16.take 14) ∗ ptsTo (p + 14#64) .full (bs16.drop 14)) := by
    conv_lhs => rw [← List.take_append_drop 14 bs16]
    rw [ptsTo_append (addr := p) (by simp [hl16])]; simp [hl16]
  rw [hsp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (p + 14#64) .full (bs16.drop 14) ∗ ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 16#64) 6) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (p + 14#64) (bs16.drop 14) (n := 2) (by simp [hl16])))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  have hEq : ptsToUninit (p + 14#64) 8 = ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 6 := by
    rw [ptsToUninit_add (addr := p + 14#64) (m := 2) (n := 6) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hEq]; sep_perm

theorem bupd_prep_overlap7 (p : BitVec 64) {bs4 : List (BitVec 8)} (hl4 : bs4.length = 4) :
    (ptsTo p .full bs4 ∗ ptsToUninit (p + 4#64) 3) ⊢
      |==> (ptsTo p .full (bs4.take 3) ∗ ptsToUninit (p + 3#64) 4) := by
  have hsp : ptsTo p .full bs4 = (ptsTo p .full (bs4.take 3) ∗ ptsTo (p + 3#64) .full (bs4.drop 3)) := by
    conv_lhs => rw [← List.take_append_drop 3 bs4]
    rw [ptsTo_append (addr := p) (by simp [hl4])]; simp [hl4]
  rw [hsp]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (p + 3#64) .full (bs4.drop 3) ∗ ptsTo p .full (bs4.take 3) ∗ ptsToUninit (p + 4#64) 3) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (p + 3#64) (bs4.drop 3) (n := 1) (by simp [hl4])))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  have hEq : ptsToUninit (p + 3#64) 4 = ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 3 := by
    rw [ptsToUninit_add (addr := p + 3#64) (m := 1) (n := 3) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hEq]; sep_perm

theorem pack_spe_string_detached6 {block : BitVec 64 → Nat → SepProp}
    {bufPtr w4 w5 : BitVec 64} {bs : List (BitVec 8)}
    (hlen : 0 < bs.length) (hlt : bs.length < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢
      SpeDetached6 block (speTagBaseWord + 1#64) (BitVec.ofNat 64 bs.length) bufPtr
        (BitVec.ofNat 64 bs.length) w4 w5 := by
  unfold SpeDetached6 SpeDetached
  refine Entails.trans ?_ (sepExists_intro _ (.withString 1 bs (leBytes64 w4 ++ leBytes64 w5)))
  dsimp only
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨by decide, by simp, Nat.le_refl _, hlt, hne, hbnd, rfl, ?_⟩ ?_
  · simp [List.append_assoc]
  · unfold VecU8Tail
    have hne0 : bs.length ≠ 0 := by omega
    simp only [hne0, ↓reduceIte, Nat.sub_self]
    have h0 : ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 0 = emp :=
      AtomSep.IPM.IpmLogic.ptsToUninit_zero _
    rw [h0]; sep_perm

theorem pack_overlap_spe6 {block : BitVec 64 → Nat → SepProp}
    {bufPtr w4 w5 : BitVec 64} {a b : List (BitVec 8)} {n : Nat}
    (ha : a.length = n - 8) (hb : b.length = 8) (hn8 : 8 < n) (hn63 : n < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsTo bufPtr .full a ∗ ptsTo (bufPtr + BitVec.ofNat 64 (n - 8)) .full b ∗ block bufPtr n) ⊢
      SpeDetached6 block (speTagBaseWord + 1#64) (BitVec.ofNat 64 n) bufPtr (BitVec.ofNat 64 n) w4 w5 := by
  have hlen : (a ++ b).length = n := by rw [List.length_append, ha, hb]; omega
  have happ := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := a) (bs2 := b) (by omega)
  rw [ha] at happ; rw [← sepConj_assoc, ← happ, ← hlen]
  exact pack_spe_string_detached6 (by omega) (by omega) hne (by omega)

@[expose] def InitFrame2Gap (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 304 ∗ ptsToUninit (spF + 480#64) 128 ∗
  ptsToUninit (spF + 624#64) 48 ∗ ptsToUninit (spF + 704#64) 528 ∗
  ptsToUninit (spF + 1280#64) 4688 ∗ ptsToUninit (spF + 6016#64) 3120 ∗
  ptsToUninit (spF + 9184#64) 1552

theorem carve_init_frame2 (spF : BitVec 64) :
    (ptsToUninit spF 464 ∗ ptsToUninit (spF + 480#64) 10256) ⊢
      ptsToUninit (spF + 304#64) 128 ∗ ptsToUninit (spF + 432#64) 8 ∗
      ptsToUninit (spF + 440#64) 8 ∗ ptsToUninit (spF + 448#64) 8 ∗
      ptsToUninit (spF + 456#64) 8 ∗ ptsToUninit (spF + 608#64) 16 ∗
      ptsToUninit (spF + 672#64) 32 ∗ ptsToUninit (spF + 1232#64) 48 ∗
      ptsToUninit (spF + 5968#64) 48 ∗ ptsToUninit (spF + 9136#64) 48 ∗ InitFrame2Gap spF := by
  dsimp only [InitFrame2Gap]
  rw [ptsToUninit_add (addr := spF) (m := 304) (n := 160) (by decide),
      ptsToUninit_add (addr := spF + 304#64) (m := 128) (n := 32) (by decide),
      ptsToUninit_add (addr := (spF + 304#64) + 128#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := ((spF + 304#64) + 128#64) + 8#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := (((spF + 304#64) + 128#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := spF + 480#64) (m := 128) (n := 10128) (by decide),
      ptsToUninit_add (addr := (spF + 480#64) + 128#64) (m := 16) (n := 10112) (by decide),
      ptsToUninit_add (addr := ((spF + 480#64) + 128#64) + 16#64) (m := 48) (n := 10064) (by decide),
      ptsToUninit_add (addr := (((spF + 480#64) + 128#64) + 16#64) + 48#64) (m := 32) (n := 10032) (by decide),
      ptsToUninit_add (addr := ((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) (m := 528) (n := 9504) (by decide),
      ptsToUninit_add (addr := (((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) (m := 48) (n := 9456) (by decide),
      ptsToUninit_add (addr := ((((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) (m := 4688) (n := 4768) (by decide),
      ptsToUninit_add (addr := (((((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) (m := 48) (n := 4720) (by decide),
      ptsToUninit_add (addr := ((((((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) + 48#64) (m := 3120) (n := 1600) (by decide),
      ptsToUninit_add (addr := (((((((((spF + 480#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) + 48#64) + 3120#64) (m := 48) (n := 1552) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

theorem bupd_merge_frame2_full (spF : BitVec 64) (qTail : BitVec 128) :
    (ptsToUninit (spF + 304#64) 160 ∗ ptsToUninit (spF + 464#64) 16 ∗
      ptsToU128 (spF + 608#64) .full qTail ∗ ptsToUninit (spF + 672#64) 32 ∗
      ptsToUninit (spF + 1232#64) 48 ∗ ptsToUninit (spF + 5968#64) 48 ∗
      ptsToUninit (spF + 9136#64) 48 ∗ InitFrame2Gap spF) ⊢
      |==> ptsToUninit spF 10736 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU128 (spF + 608#64) .full qTail ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes (spF + 608#64) (leBytes128 qTail) (n := 16) (by simp)))
    (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  have hEq : ptsToUninit spF 10736 =
      ptsToUninit spF 304 ∗ ptsToUninit (spF + 304#64) 160 ∗ ptsToUninit (spF + 464#64) 16 ∗
      ptsToUninit (spF + 480#64) 128 ∗ ptsToUninit (spF + 608#64) 16 ∗
      ptsToUninit (spF + 624#64) 48 ∗ ptsToUninit (spF + 672#64) 32 ∗
      ptsToUninit (spF + 704#64) 528 ∗ ptsToUninit (spF + 1232#64) 48 ∗
      ptsToUninit (spF + 1280#64) 4688 ∗ ptsToUninit (spF + 5968#64) 48 ∗
      ptsToUninit (spF + 6016#64) 3120 ∗ ptsToUninit (spF + 9136#64) 48 ∗
      ptsToUninit (spF + 9184#64) 1552 := by
    rw [ptsToUninit_add (addr := spF) (m := 304) (n := 10432) (by decide),
        ptsToUninit_add (addr := spF + 304#64) (m := 160) (n := 10272) (by decide),
        ptsToUninit_add (addr := (spF + 304#64) + 160#64) (m := 16) (n := 10256) (by decide),
        ptsToUninit_add (addr := ((spF + 304#64) + 160#64) + 16#64) (m := 128) (n := 10128) (by decide),
        ptsToUninit_add (addr := (((spF + 304#64) + 160#64) + 16#64) + 128#64) (m := 16) (n := 10112) (by decide),
        ptsToUninit_add (addr := ((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) (m := 48) (n := 10064) (by decide),
        ptsToUninit_add (addr := (((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) (m := 32) (n := 10032) (by decide),
        ptsToUninit_add (addr := ((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) (m := 528) (n := 9504) (by decide),
        ptsToUninit_add (addr := (((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) (m := 48) (n := 9456) (by decide),
        ptsToUninit_add (addr := ((((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) (m := 4688) (n := 4768) (by decide),
        ptsToUninit_add (addr := (((((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) (m := 48) (n := 4720) (by decide),
        ptsToUninit_add (addr := ((((((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) + 48#64) (m := 3120) (n := 1600) (by decide),
        ptsToUninit_add (addr := (((((((((((spF + 304#64) + 160#64) + 16#64) + 128#64) + 16#64) + 48#64) + 32#64) + 528#64) + 48#64) + 4688#64) + 48#64) + 3120#64) (m := 48) (n := 1552) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hEq]; dsimp only [InitFrame2Gap]; sep_perm

/-! ## 2. High-Level V5 Error-Unwind Finishers (`B300`, `B297`, `B295`, `B292`, `B289`, `B288`, `B287`) -/

private theorem bupd_elim_mid {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ R) ⊢ Q) : (A ∗ (|==> B) ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ (|==> B) ∗ R) ⊢ (|==> B) ∗ A ∗ R)
    (bupd_elim_l (Entails.trans (by sep_perm : (B ∗ A ∗ R) ⊢ A ∗ B ∗ R) h))

private theorem pull_fourth_r {R A B C D Q : SepProp} (h : (D ∗ A ∗ B ∗ C ∗ R) ⊢ Q) :
    (R ∗ (A ∗ B ∗ C ∗ D)) ⊢ Q :=
  Entails.trans (by sep_perm : (R ∗ (A ∗ B ∗ C ∗ D)) ⊢ D ∗ A ∗ B ∗ C ∗ R) h

theorem finish_b300_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr lPtr bPtr : BitVec 64) (lCap bCap : Nat) (qTail : BitVec 128)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 304#64) 136 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 300
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 v27, Val.int .w64 v23, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v22,
         Val.int .w64 v12, Val.int .w64 v11, Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15,
         Val.int .w64 v16] := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 300 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b300_ok m storesPtr sretPtr lPtr bPtr pPtr lCap bCap pCap
      v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 304#64) 136 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 688#64) 16 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
        InitFrame2Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 136 ∗ ptsToUninit (ab 0 + 440#64) 24) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 136 ∗ ptsToUninit (ab 0 + 440#64) 24 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 136) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  have hJoin672 : (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ⊢
      ptsToUninit (ab 0 + 672#64) 32 := by
    have hEq : ptsToUninit (ab 0 + 672#64) 32 =
        ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 136 ∗ ptsToUninit (ab 0 + 440#64) 24) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

theorem finish_b297_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr rPtr lPtr bPtr : BitVec 64) (rCap lCap bCap : Nat) (qTail : BitVec 128)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hr63 : rCap < 2 ^ 63) (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 304#64) 104 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 297
        [Val.int .w64 v22, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v23,
         Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12, Val.int .w64 v11,
         Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15, Val.int .w64 v16] := by
  have hSplit304 : ptsToUninit (ab 0 + 304#64) 104 ⊢
      ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 8 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 104 =
        ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
        ptsToUninit (ab 0 + 400#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 72) (n := 32) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 72#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 72#64) + 8#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 72#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 304#64) 104 ∗
        ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit304
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 297 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b297_ok m storesPtr sretPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap
      v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
        ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 688#64) 16 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
        InitFrame2Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 408#64) 56) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
        ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 408#64) 56 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 72) (n := 88) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 72#64) (m := 8) (n := 80) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 72#64) + 8#64) (m := 8) (n := 72) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 72#64) + 8#64) + 8#64) (m := 8) (n := 64) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 304#64) + 72#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 56) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  have hJoin672 : (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ⊢
      ptsToUninit (ab 0 + 672#64) 32 := by
    have hEq : ptsToUninit (ab 0 + 672#64) 32 =
        ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 72 ∗ ptsToUninit (ab 0 + 376#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
        ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 408#64) 56) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

theorem finish_b295_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr sPtr rPtr lPtr bPtr : BitVec 64) (sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63)
    (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 32 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 295
        [Val.int .w64 v22, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v23,
         Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12, Val.int .w64 v11,
         Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15, Val.int .w64 v16] := by
  have hSplit376 : ptsToUninit (ab 0 + 376#64) 32 ⊢
      ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 16 := by
    have hEq : ptsToUninit (ab 0 + 376#64) 32 =
        ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 376#64) + 8#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 376#64) 32 ∗
        ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit376
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 295 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b295_ok m storesPtr sretPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap
      v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
        ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack hs63 hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 56) (n := 104) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 56#64) (m := 24) (n := 80) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 56#64) + 24#64) (m := 8) (n := 72) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  have hJoin672 : (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ⊢
      ptsToUninit (ab 0 + 672#64) 32 := by
    have hEq : ptsToUninit (ab 0 + 672#64) 32 =
        ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

theorem finish_b292_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64) (kCap sCap rCap lCap bCap : Nat)
    (qTail : BitVec 128) (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 304#64) 56 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 16 ∗
      ptsToU64 (ab 0 + 392#64) .full v22 ∗
      ptsToUninit (ab 0 + 400#64) 8 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 292
        [Val.int .w64 (BitVec.ofNat 64 kCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 kPtr, Val.int .w64 v27,
         Val.int .w64 v23, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12,
         Val.int .w64 v11, Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15,
         Val.int .w64 v16] := by
  have hSplit376 : ptsToUninit (ab 0 + 376#64) 16 ⊢
      ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 376#64) 16 ∗
        ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit376
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b292_ok m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr pPtr
      kCap sCap rCap lCap bCap pCap
      v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
        ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack hk63 hs63 hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 56) (n := 104) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 56#64) (m := 24) (n := 80) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 56#64) + 24#64) (m := 8) (n := 72) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  have hJoin672 : (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ⊢
      ptsToUninit (ab 0 + 672#64) 32 := by
    have hEq : ptsToUninit (ab 0 + 672#64) 32 =
        ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

/-! ## 3. Local Symbol Address Helpers for Stages 1–2a -/

private theorem runSymAddr_3 (pl : LinkPlacement) :
    runSymAddr pl 3 = pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 3, target := .sym VerifiedLibraries.RustStd.rustNoAllocShimSym false,
            addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_4 (pl : LinkPlacement) :
    runSymAddr pl 4 = pl.symAddr VerifiedLibraries.RustStd.rustAllocSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 4, target := .sym VerifiedLibraries.RustStd.rustAllocSym false,
            addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_26 (pl : LinkPlacement) :
    runSymAddr pl 26 =
      pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 26,
            target := .atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtomId 0,
            addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_27 (pl : LinkPlacement) :
    runSymAddr pl 27 = pl.symAddr LibsignalBinary.Proofs.Cli.IoBase.readFileSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 27, target := .sym LibsignalBinary.Proofs.Cli.IoBase.readFileSym false,
            addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_28 (pl : LinkPlacement) :
    runSymAddr pl 28 = pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.identityKeyDecodeSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 28,
            target := .sym LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.identityKeyDecodeSym false,
            addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_5 (pl : LinkPlacement) :
    runSymAddr pl 5 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 5, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_18 (pl : LinkPlacement) :
    runSymAddr pl 18 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 18, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_13AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_20 (pl : LinkPlacement) :
    runSymAddr pl 20 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 20, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_50AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_30 (pl : LinkPlacement) :
    runSymAddr pl 30 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 30, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_65AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_31 (pl : LinkPlacement) :
    runSymAddr pl 31 = pl.atomAddr cst4_offcAtom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 31, target := .atom LibsignalBinary.Generated.Cli.cst4_offcAtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runArch_symAddr_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64} (sym : ProofLib.V4.SymId) :
    (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) sym = runSymAddr pl sym := rfl

private theorem trunc32_zext64_u8 (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem sroa_of_detached6_b99 (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (w1 >>> 32) w1
      (w3 >>> 56) w3 w0 w4 w5 (w3 >>> 32)
      (BitVec.zeroExtend 64 ((w3.truncate 32) >>> 8#32))
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (w2 >>> 56)))
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hsh : (w3.truncate 32 >>> 8#32 : BitVec 32) = (w3.truncate 32 >>> 8) := rfl
    rw [hsh]
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]

/-! ## 4. Stage 1 (`B52 (some) → B60`): Unpack `Call::Init`, Read & Decode `identity-key` -/

/-- `Call::Init` (`me = some`): `B52 → B53..B59, B71..B76, B99 → B60`.
Unpacks `CliCallOwn`, reads `identity-key`, decodes `IdentityKey`, and either unwinds via
`finish_b300_ok` or reaches `B60` with `ik` words stored at `ab 0 + 384, 424, 400` and in `arg[4]`. -/
theorem run_b52_to_b60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (F_sha : ShaCompress) (K : MlKem)
    (ops : CliProtocolModelOps) (ext : CliExtProtocol onExit pl ctx m F_sha K ops abortPre)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr callPtr storesPtr lPtr : BitVec 64) (lCap paCur saCur physFloor slotsFloor : Nat)
    (padMe7 : List (BitVec 8)) (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName : List (BitVec 8)) (rDev lDev : BitVec 8) (st : StoresState)
    (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (_hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64)
    (hpadMe7 : padMe7.length = 7)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ paCur)
    (hSaIn : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ saCur)
    (hPaFl : physFloor ≤ paCur - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22))
    (hSaFl : slotsFloor ≤ saCur - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hErr :
      (bundleReadFileOpt tree.entries bundleDir idKeyFileBytes = none ∨
        ∃ idBs err, bundleReadFileOpt tree.entries bundleDir idKeyFileBytes = some idBs ∧
          decodeIdentityKey idBs = .error err) →
      ∀ pa sa, physFloor ≤ pa → slotsFloor ≤ sa →
        (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hB60 :
      ∀ (idBs : List (BitVec 8)) (ik : IdentityKey) (bCap : Nat) (bPtr : BitVec 64) (pa1 sa1 : Nat),
        bundleReadFileOpt tree.entries bundleDir idKeyFileBytes = some idBs →
        decodeIdentityKey idBs = .ok ik →
        bundleDir.length ≤ bCap → bCap < 2 ^ 63 → bPtr ≠ 0#64 → bPtr.toNat + bCap ≤ 2 ^ 64 →
        paCur - (PATH_PHYS + IO_CALL_PHYS) ≤ pa1 → saCur - (PATH_SLOTS + IO_CALL_SLOTS) ≤ sa1 →
        let qTail := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToUninit (ab 0 + 408#64) 16 ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          ptsToUninit callPtr 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 60
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ ptsToUninit (ab 0) 464 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 480#64) 10256 ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 52
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 callPtr, Val.int .w64 lPtr] := by
  have hAbMin := hAb.2.1
  have hAbAl := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h5968Bnd : (ab 0 + 5968#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h9136Nz : ab 0 + 9136#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (9136#64 : BitVec 64).toNat = 9136 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h9136Al : (ab 0 + 9136#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (9136#64 : BitVec 64).toNat = 9136 from rfl,
      Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  have h9136Bnd : (ab 0 + 9136#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (9136#64 : BitVec 64).toNat = 9136 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h672Bnd : (ab 0 + 672#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (672#64 : BitVec 64).toNat = 672 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  -- Extract ROData `"identity-key"` (`sym=20`), `"unreadable bundle file"` (`sym=30`).
  have hro50 := extract_ro_pts_bnd (hrm_ro_50 hctx)
  have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
  refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl (pers_pair hro50 hro65))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id).toNat +
          lanon_003f00a79e91920624d59726495b7b90_50Atom.bytes.length ≤ 2 ^ 64⌝ ∗ _)
    (AtomSep.pure_sepConj_elim_left fun h50Bnd => ?_)
  have h50Bytes : lanon_003f00a79e91920624d59726495b7b90_50Atom.bytes = idKeyFileBytes := by decide
  rw [h50Bytes] at h50Bnd ⊢
  -- Open `CliCallOwn`, carve `ab 0`, convert `ab 0 + 464` to `qTail`.
  set qTail : BitVec 128 := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) 0
  have hqTailLen : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by simp [hpadMe7]
  have hqTailEq : leBytes128 qTail = leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 := by
    dsimp only [qTail]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have h464ToU128 : ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ⊢
      ptsToU128 (ab 0 + 464#64) .full qTail := by
    dsimp only [ptsToU128]; rw [hqTailEq]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
        (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 480#64) 10256) ∗
        ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗ _) ?_
  dsimp only [CliCallOwn]
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn m.Block callPtr .full rName rDev ∗
        (ptsToUninit (ab 0) 464 ∗ ptsToUninit (ab 0 + 480#64) 10256) ∗
        ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗ _) ?_
  refine Entails.trans (sepConj_mono (cliAddressOwn_split_w128 m.Block callPtr rName rDev)
    (sepConj_mono (carve_init_frame2 (ab 0)) (sepConj_mono_left _ h464ToU128))) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => sepExists_l fun pad7 =>
    pure_l fun ⟨_, hpLe, hp63, hpNe, hpBnd, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir)) ?_
  refine sepExists_l fun bCap => sepExists_l fun bPtr =>
    pure_l fun ⟨_, hbLe, hb63, hbNe, hbBnd, hbSlBnd⟩ => ?_
  have hPTailLen : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7).length = 16 := by simp [hpad7]
  set pq0 : BitVec 128 := pPtr ++ BitVec.ofNat 64 pCap
  set pq1 : BitVec 128 := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) 0
  have hpq1Eq : leBytes128 pq1 = leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7 := by
    dsimp only [pq1]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have hCall16ToU128 : ptsTo (callPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) ⊢
      ptsToU128 (callPtr + 16#64) .full pq1 := by
    dsimp only [ptsToU128]; rw [hpq1Eq]; exact Entails.rfl
  have hSplit672 : ptsToUninit (ab 0 + 672#64) 32 ⊢
      ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit432 : ptsToUninit (ab 0 + 432#64) 8 ⊢
      ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 432#64) (m := 4) (n := 4) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit5968 : ptsToUninit (ab 0 + 5968#64) 48 ⊢
      ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsToUninit (ab 0 + 5992#64) 24 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit9136 : ptsToUninit (ab 0 + 9136#64) 48 ⊢
      ptsToUninit (ab 0 + 9136#64) 24 ∗ ptsToUninit (ab 0 + 9160#64) 24 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (callPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) ∗
        ptsToUninit (ab 0 + 672#64) 32 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ _) ?_
  refine Entails.trans (sepConj_mono hCall16ToU128 (sepConj_mono hSplit672
    (sepConj_mono hSplit432 (sepConj_mono hSplit5968 (sepConj_mono_left _ hSplit9136))))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Step `B52`: load `pq0, pq1, bCap, bPtr`, store `pq0, pq1` at `ab 0 + 672..704`, branch on `lCap + 1 == 0` (false!).
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hlCapNeM1 : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    refine beq_false_of_ne ?_; intro h
    have hNat := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at hNat; omega
  simp only [hlCapNeM1, Bool.false_eq_true, ↓reduceIte]
  -- Split `ab 0 + 688` (stored `pq1`) so `B53` can load `rDev` at `ab 0 + 696` (`688 + 8`), then reassemble `CliAddressOwn`!
  have hUnpack688 : ptsToU128 (ab 0 + 688#64) .full pq1 ⊢
      ptsTo (ab 0 + 688#64) .full (leBytes64 (BitVec.ofNat 64 rName.length)) ∗
      ptsToU8 (ab 0 + 696#64) .full rDev ∗ ptsTo (ab 0 + 697#64) .full pad7 := by
    dsimp only [ptsToU128, ptsToU8]
    rw [hpq1Eq, ptsTo_append (addr := ab 0 + 688#64) (by simp [hpad7]),
        ptsTo_append (addr := ab 0 + 688#64) (by simp)]
    simp only [AtomSep.length_leBytes64, List.length_append, List.length_singleton,
      BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hPack688 : (ptsTo (ab 0 + 688#64) .full (leBytes64 (BitVec.ofNat 64 rName.length)) ∗
      ptsToU8 (ab 0 + 696#64) .full rDev ∗ ptsTo (ab 0 + 697#64) .full pad7) ⊢
      ptsTo (ab 0 + 688#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) := by
    dsimp only [ptsToU8]
    rw [ptsTo_append (addr := ab 0 + 688#64) (by simp [hpad7]),
        ptsTo_append (addr := ab 0 + 688#64) (by simp)]
    simp only [AtomSep.length_leBytes64, List.length_append, List.length_singleton,
      BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
    _ ⊢ ptsToU128 (ab 0 + 688#64) .full pq1 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hUnpack688) ?_
  -- Step `B53` up to `stores::path` (`sym=26, cc=15`, 27 ops before `call 26 15`).
  prog_enter
  v5_ipm_do (prog_steps 27)
  -- Reclaim `callPtr` (56 B), forget `ab 0 + 464` (16 B), and repack `CliAddressOwn` at `ab 0 + 672`!
  have hRepackAddr : (ptsToU128 (ab 0 + 672#64) .full pq0 ∗
      (ptsTo (ab 0 + 688#64) .full (leBytes64 (BitVec.ofNat 64 rName.length)) ∗
        ptsToU8 (ab 0 + 696#64) .full rDev ∗ ptsTo (ab 0 + 697#64) .full pad7) ∗
      ptsTo pPtr .full rName ∗ VecU8Tail m.Block pCap pPtr .full rName) ⊢
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev := by
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono_left _ hPack688)) ?_
    have hre := cliAddressOwn_of_w128 m.Block (dst := ab 0 + 672#64) (bufPtr := pPtr) (cap := pCap)
      (name := rName) (pad7 := pad7) (dev := rDev) h672Bnd hpLe hp63 hpNe hpBnd hpad7
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
    exact Entails.trans (by sep_perm) hre
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (ab 0 + 672#64) .full pq0 ∗
        (ptsTo (ab 0 + 688#64) .full (leBytes64 (BitVec.ofNat 64 rName.length)) ∗
          ptsToU8 (ab 0 + 696#64) .full rDev ∗ ptsTo (ab 0 + 697#64) .full pad7) ∗
        ptsTo pPtr .full rName ∗ VecU8Tail m.Block pCap pPtr .full rName) ∗
        ((ptsToU128 callPtr .full pq0 ∗ ptsToU128 (callPtr + 16#64) .full pq1 ∗
          ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (callPtr + 40#64) .full bPtr ∗
          ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length)) ∗
        ptsToU128 (ab 0 + 464#64) .full qTail) ∗ _) ?_
  refine Entails.trans (sepConj_mono hRepackAddr
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_reclaim_init_call56 callPtr pq0 pq1 (BitVec.ofNat 64 bCap) bPtr (BitVec.ofNat 64 bundleDir.length))
      (bupd_forget_bytes (ab 0 + 464#64) (leBytes128 qTail) (n := 16) (by simp))) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (run_wpOps_elimBupd_call (by decide)) ?_
  -- Call `stores::path` (`sym=26, cc=15`) for `"identity-key"`.
  have hDirLen : bundleDir.length + 1 + idKeyFileBytes.length ≤ 8192 := by
    have := hbv.1.1; dsimp only [idKeyFileBytes] at *; omega
  have hPathStk : (storesPathSpec m (ab 0 + 5968#64) bPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .full .discarded
      bundleDir idKeyFileBytes paCur saCur).stackNeed ≤ maxCallee := by
    dsimp only [storesPathSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hPathOk := deps.path_ok (ab 0 + 5968#64) bPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .full .discarded
    bundleDir idKeyFileBytes paCur saCur
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 5968#64, bPtr, BitVec.ofNat 64 bundleDir.length,
              pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id, 12#64])
      (abi := storesPathSpec m (ab 0 + 5968#64) bPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .full .discarded
        bundleDir idKeyFileBytes paCur saCur)
      26 15 5 hPathStk hPathOk (runSymAddr_26 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq,
          runSymAddr_20]; rfl) rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [storesPathSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsTo bPtr .full bundleDir ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes ∗
        m.Heap paCur saCur) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, h5968Bnd, hbSlBnd, h50Bnd, hDirLen, mri2_a_le_add3 hPaIn, mri2_a_le_add3 hSaIn⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  -- Open `RustVecU8Own` at `ab 0 + 5968` for `path`, step to `io::read_file` (`sym=27, cc=2`).
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (ab 0 + 5968#64) .full (pathBytes bundleDir idKeyFileBytes) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustVecU8Own_open_slice m.Block (ab 0 + 5968#64) .full (pathBytes bundleDir idKeyFileBytes))) ?_
  refine sepExists_l fun pathCap => sepExists_l fun pathPtr =>
    pure_l fun ⟨_, hpathLe, hpath63, hpathNe, _, hpathSlBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (prog_steps 9)
  -- Call `io::read_file` (`sym=27, cc=2`) for `"identity-key"`.
  set paP := paCur - PATH_PHYS
  set saP := saCur - PATH_SLOTS
  have hReadStk : (readFileBundleSpec m (ab 0 + 9136#64) pathPtr dqFs .full tree
      bundleDir idKeyFileBytes paP saP).stackNeed ≤ maxCallee := by
    dsimp only [readFileBundleSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hReadOk := read_file_bundle_sym_ok (onExit := onExit) m (ab 0 + 9136#64) pathPtr dqFs .full tree
    bundleDir idKeyFileBytes paP saP hpl.io (hrm_to_io hctx) hm
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 9136#64)
      (xs := [pathPtr, BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length])
      (abi := readFileBundleSpec m (ab 0 + 9136#64) pathPtr dqFs .full tree
        bundleDir idKeyFileBytes paP saP)
      27 2 2 hReadStk hReadOk (runSymAddr_27 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]; rfl)
      rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [readFileBundleSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 9136#64) 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsTo pathPtr .full (pathBytes bundleDir idKeyFileBytes) ∗ m.Heap paP saP) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, h9136Nz, h9136Al, h9136Bnd, hpathSlBnd, hbv.1, mri2_b_le_sub_add3 hPaIn, mri2_b_le_sub_add3 hSaIn⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine pull_fourth_r ?_
  -- Branch on `bundleReadFileOpt tree.entries bundleDir idKeyFileBytes`.
  cases hidRead : bundleReadFileOpt tree.entries bundleDir idKeyFileBytes with
  | none =>
    refine sepExists_l fun pa1 => sepExists_l fun sa1 => pure_l fun ⟨hpa1, hsa1⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir idKeyFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir idKeyFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir idKeyFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    simp only [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, ↓reduceIte]
    -- Forget `ab 0 + 9136..9160` (24 B) and rejoin `ptsToUninit (ab 0 + 9136) 48`.
    have hForg9136 : (ptsToU64 (ab 0 + 9136#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 9144#64) 16 ∗
        ptsToUninit (ab 0 + 9160#64) 24) ⊢ |==> ptsToUninit (ab 0 + 9136#64) 48 := by
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 9136#64) (-1#64)))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 9136#64) 48 =
          ptsToUninit (ab 0 + 9136#64) 8 ∗ ptsToUninit (ab 0 + 9144#64) 16 ∗ ptsToUninit (ab 0 + 9160#64) 24 := by
        rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := (ab 0 + 9136#64) + 8#64) (m := 16) (n := 24) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 9144#64) 16 ∗
          ptsToUninit (ab 0 + 9160#64) 24) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg9136) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 71 (by decide) _) ?_
    -- Enter `B71`: call `shim` (`sym=3`) + `alloc(22, 1)` (`sym=4`).
    prog_enter
    have hShimOk := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
    refine Entails.trans ?_
      (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := []) (abi := rustNoAllocShimSpec)
        3 3 0 (by dsimp only [rustNoAllocShimSpec]; omega) hShimOk (runSymAddr_3 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [rustNoAllocShimSpec]
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
      (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
    dsimp only [runWpOps]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
    v5_ipm_do (repeat prog_pure)
    have hAllocOk := rust_alloc_in_runtime_ctx (onExit := onExit) m pa1 sa1 hpl.hrm.runtime hrt hm
    refine Entails.trans ?_
      (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [22#64, 1#64]) (abi := rdlAllocSpec m.Heap m.Block pa1 sa1 m.mallocStackNeed)
        4 4 2 (by dsimp only [rdlAllocSpec]; omega) hAllocOk (runSymAddr_4 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [rdlAllocSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa1 sa1 ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide,
        mri2_c_le_of_add3_sub2 hPaIn hpa1,
        mri2_c_le_of_add3_sub2 hSaIn hsa1⟩ Entails.rfl)
      (AtomSep.sepForall_intro fun bufPtr => AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + (22#64).toNat ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + (22#64).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hBufNe, _, _, hBufBnd⟩ => ?_
    simp only [show (22#64 : BitVec 64).toNat = 22 from rfl] at hBufBnd ⊢
    v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    have hBufNe0 : (bufPtr == 0#64) = false := beq_false_of_ne hBufNe
    simp only [hBufNe0, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B72`: copy 22 B `"unreadable bundle file"` (`sym=30`) into `bufPtr` via overlap `w128` + `w64` at `+14`.
    have hSplitBuf : ptsToUninit bufPtr 22 ⊢ ptsToUninit bufPtr 16 ∗ ptsToUninit (bufPtr + 16#64) 6 :=
      Entails.of_eq (ptsToUninit_add (addr := bufPtr) (m := 16) (n := 6) (by decide))
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit bufPtr 22 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplitBuf) ?_
    have hRO65Words :
        (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
            (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
            ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ⊢
        (ptsToU128 (runSymAddr pl 30) .discarded
            (word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0) ∗
          ptsToU64 (runSymAddr pl 30 + 14#64) .discarded
            (word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0)) := by
      rw [runSymAddr_30 pl]
      dsimp only [ptsToU128, ptsToU64]
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by decide),
          AtomSep.Pure.leBytes64_word64OfBytesLE (off := 0) (by decide)]
      simp only [List.drop_zero]
      rw [List.take_of_length_le (l := lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) (by decide),
          List.take_of_length_le (l := (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) (by decide)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hRO65Words) ?_
    prog_enter
    -- Step up to `store .w128` (15 ops), prepare overlap (`bupd_prep_overlap22`), then finish `B72`.
    v5_ipm_do (prog_steps 15)
    -- Rewrite `runArch.symAddr ... 30` inside LHS? No, `v5_ipm_do` already evaluated `load` using `runSymAddr_30`?
    -- Wait: let's check if `symAddr 30` reduced! Use `run_wpOps_elimBupd` after `prog_steps 15`!
    set w128_65 := word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0
    set w64_65 := word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0
    refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
      _ ⊢ (ptsTo bufPtr .full (leBytes128 w128_65) ∗ ptsToUninit (bufPtr + 16#64) 6) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_prep_overlap22 bufPtr (by simp))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    dsimp only [wpOps]; prog_term
    -- Pack `SpeDetached6` (`speTagBaseWord + 1#64`, `22#64`, `bufPtr`, `22#64`, `cst4`, `4#64`),
    -- reclaim `ab 0 + 5968..5992` (24 B) -> `ptsToUninit (ab 0 + 5968) 48`, and `bPtr` vec -> `RawHeapBuf`.
    have hPackSpe : (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
        ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ⊢
        SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64
          (pl.atomAddr cst4_offcAtom.id) 4#64 :=
      pack_overlap_spe6 (n := 22) (by simp) (by simp) (by decide) (by decide) hBufNe hBufBnd
    have hForg5968 : (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
        ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
        ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
        ptsToUninit (ab 0 + 5992#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
            ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
            ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 5968#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hForg432 : (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ⊢
        |==> ptsToUninit (ab 0 + 304#64) 136 := by
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32 (ab 0 + 432#64) (rDev.zeroExtend 32)))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 304#64) 136 =
          ptsToUninit (ab 0 + 304#64) 128 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 128) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 304#64) + 128#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hEq]; sep_perm
    have hAfterB56 :
        (ptsToUninit (ab 0 + 304#64) 136 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToUninit (ab 0 + 448#64) 8 ∗ ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64
            (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full st ∗ ptsToUninit callPtr 56 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (pa1 - mallocPhysCost 22) (sa1 - mallocSlotsCost 22) ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 56
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 22#64, Val.int .w64 bufPtr, Val.int .w64 (-1#64),
             Val.int .w64 (BitVec.ofNat 64 bCap), Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 22#64, Val.int .w64 9223372036854775809#64] := by
      dsimp only [runWpBlock]; prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_store))
      dsimp only [wpOps]; prog_term
      simp only [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, ↓reduceIte]
      prog_enter
      v5_ipm_do (repeat prog_pure)
      dsimp only [wpOps]; prog_term
      rw [runArch_symAddr_eq, runSymAddr_31]
      exact Entails.trans (by sep_perm)
        (finish_b300_ok m storesPtr sretPtr lPtr bPtr lCap bCap qTail
          _ _ _ _ _ _ _ _ _ _ _
          (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
          rName lName rDev st (pa1 - mallocPhysCost 22) (sa1 - mallocSlotsCost 22)
          (ptsToUninit callPtr 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hlLe hl63 hlNe hb63
          (by
            refine ⟨rfl, by decide, by decide, rfl, ?_, by decide, by decide, by decide, by decide, rfl, rfl⟩
            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega])
          (Entails.trans (by sep_perm)
            (hErr (Or.inl hidRead) (pa1 - mallocPhysCost 22) (sa1 - mallocSlotsCost 22)
              (mri2_fl_of_sub2 hPaFl hpa1) (mri2_fl_of_sub2 hSaFl hsa1))))
    -- Branch on `pathCap != 0` (`B55` deallocs `pathPtr`, `B73` skips directly to `B56`).
    have hpath64 : pathCap < 2 ^ 64 := Nat.lt_trans hpath63 (by decide)
    by_cases hp0 : pathCap = 0
    · subst hp0
      simp only [show (BitVec.ofNat 64 0 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [rawHeapBuf_zero]
      prog_enter; dsimp only [wpOps]; prog_term
      refine Entails.trans (by dsimp only [Val.encodeLE]; rw [trunc32_zext64_u8]; sep_perm :
        _ ⊢ (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
            ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ∗
            ((ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
              ptsToUninit (ab 0 + 5992#64) 24) ∗
            (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
              ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg5968
          (Entails.trans (sepConj_mono hForg432 (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
            (bupd_merge _ _))) (bupd_merge _ _)))) ?_
      refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 56 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hAfterB56
    · have hNe : (BitVec.ofNat 64 pathCap != 0#64) = true := by
        simp only [bne_iff_ne]; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
      simp only [hNe, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
      refine pure_l fun hpPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗
            m.Heap (pa1 - mallocPhysCost 22) (sa1 - mallocSlotsCost 22) ∗ _) ?_
      refine run_call_dealloc m pathPtr pathCap (pa1 - mallocPhysCost 22) (sa1 - mallocSlotsCost 22) _
        hpl_d hrt hm (by omega) hpPtrNe rfl ?_
      dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      refine Entails.trans (by dsimp only [Val.encodeLE]; rw [trunc32_zext64_u8]; sep_perm :
        _ ⊢ (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
            ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ∗
            ((ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
              ptsToUninit (ab 0 + 5992#64) 24) ∗
            (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
              ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg5968
          (Entails.trans (sepConj_mono hForg432 (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
            (bupd_merge _ _))) (bupd_merge _ _)))) ?_
      refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 56 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hAfterB56
  | some idBs =>
    refine sepExists_l fun idCap => sepExists_l fun idPtr =>
      sepExists_l fun pa1 => sepExists_l fun sa1 =>
      pure_l fun ⟨_, _, hpa1, hsa1, hidLe, hid63, hidNe, hidBnd⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir idKeyFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir idKeyFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir idKeyFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hidCapNeM1 : (BitVec.ofNat 64 idCap + 1#64 == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at hNat; omega
    simp only [hidCapNeM1, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B54`: load `idPtr, idLen, pathCap`, branch on `pathCap == 0` (`B55` frees `pathPtr`).
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hForg5968 : (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
        ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
        ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
        ptsToUninit (ab 0 + 5992#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
            ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
            ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 5968#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hForg9136 : (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 idCap) ∗
        ptsToU64 (ab 0 + 9144#64) .full idPtr ∗
        ptsToU64 (ab 0 + 9152#64) .full (BitVec.ofNat 64 idBs.length) ∗
        ptsToUninit (ab 0 + 9160#64) 24) ⊢ |==> ptsToUninit (ab 0 + 9136#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 idCap) ∗
            ptsToU64 (ab 0 + 9144#64) .full idPtr ∗
            ptsToU64 (ab 0 + 9152#64) .full (BitVec.ofNat 64 idBs.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 9136#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 9136#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    -- Continuation at `B56` with `x12 = -2#64` (success path → `B57` `IdentityKey::decode`).
    have hB56Ok :
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 128 ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToUninit (ab 0 + 448#64) 8 ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          ptsTo idPtr .full idBs ∗ VecU8Tail m.Block idCap idPtr .full idBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          ptsToUninit callPtr 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 56
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 idCap), Val.int .w64 idPtr,
             Val.int .w64 (BitVec.ofNat 64 idCap),
             Val.int .w64 (BitVec.ofNat 64 bCap), Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (BitVec.ofNat 64 idBs.length), Val.int .w64 18446744073709551614#64] := by
      dsimp only [runWpBlock]; prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_store))
      dsimp only [wpOps]; prog_term
      simp only [hidCapNeM1, Bool.false_eq_true, ↓reduceIte]
      -- Enter `B57`: call `IdentityKey::decode` (`sym=28, cc=2`, `sret = ab 0 + 1232`).
      prog_enter; v5_ipm_do (prog_steps 5)
      have hDecOk := ext.identity_key_decode_ok (ab 0 + 1232#64) idPtr .full idBs
      refine Entails.trans ?_
        (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (sretPtr := ab 0 + 1232#64) (xs := [idPtr, BitVec.ofNat 64 idBs.length])
          (abi := identityKeyDecodeSpec m.Block (ab 0 + 1232#64) idPtr .full idBs)
          28 2 2 (by dsimp only [identityKeyDecodeSpec]; omega) hDecOk (runSymAddr_28 pl) (by decide)
          rfl rfl (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [identityKeyDecodeSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo idPtr .full idBs) ∗ _) ?_
      refine sepConj_mono (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt hidLe hid63, h1232Bnd, by omega⟩ Entails.rfl)
        (AtomSep.sepImp_intro ?_)
      dsimp only [runWpOps]
      -- Convert `idPtr` vec to `RawHeapBuf` now (done reading `idBs`).
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo idPtr .full idBs ∗ VecU8Tail m.Block idCap idPtr .full idBs) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block idCap idPtr idBs hidLe hidNe)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
      -- Branch on `decodeIdentityKey idBs`.
      cases hdec : decodeIdentityKey idBs with
      | error err =>
        refine Entails.trans (by sep_perm :
          _ ⊢ ResultNeg2Own m.Block 32 IdentityKeyAt (ab 0 + 1232#64) .full (.error err) ∗ _) ?_
        dsimp only [ResultNeg2Own]
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (speOwn_to_any m.Block (ab 0 + 1232#64) .full err)
            (speAnyOwn_detach6 m.Block (ab 0 + 1232#64)))) ?_
        refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
          sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
          pure_l fun ⟨_, hw0Ne, _⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
          refine beq_false_of_ne ?_; intro h; apply hw0Ne
          dsimp only [resultOkNeg2Word]; bv_omega
        simp only [hw0Add2, Bool.not_false, ↓reduceIte]
        -- Enter `B75`: loads `w5` from `ab 0 + 1272`, branches on `idCap == 0` (`B99` vs `B76`).
        prog_enter
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        -- Forget `ab 0 + 1232..1280`, `ab 0 + 432..436`, and convert `bundleDir` to `RawHeapBuf`.
        have hForg432 : (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
            ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ⊢
            |==> ptsToUninit (ab 0 + 304#64) 136 := by
          refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32 (ab 0 + 432#64) (rDev.zeroExtend 32)))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
          have hEq : ptsToUninit (ab 0 + 304#64) 136 =
              ptsToUninit (ab 0 + 304#64) 128 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
            rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 128) (n := 8) (by decide),
                ptsToUninit_add (addr := (ab 0 + 304#64) + 128#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hEq]; sep_perm
        have hid64 : idCap < 2 ^ 64 := Nat.lt_trans hid63 (by decide)
        by_cases hid0 : idCap = 0
        · subst hid0
          simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
          rw [rawHeapBuf_zero]
          prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
          refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
                  ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
                  ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
                (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
                  ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ∗
                (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (Entails.trans (sepConj_mono (bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5)
              (Entails.trans (sepConj_mono hForg432 (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
                (bupd_merge _ _))) (bupd_merge _ _))) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 300 (by decide) _) ?_
          exact Entails.trans (by sep_perm)
            (finish_b300_ok m storesPtr sretPtr lPtr bPtr lCap bCap qTail
              _ _ _ _ _ _ _ _ _ _ _ w0 w1 w2 w3 w4 w5 rName lName rDev st pa1 sa1
              (ptsToUninit callPtr 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ F)
              hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hlLe hl63 hlNe hb63
              (sroa_of_detached6_b99 w0 w1 w2 w3 w4 w5)
              (Entails.trans (by sep_perm) (hErr (Or.inr ⟨idBs, err, hidRead, hdec⟩) pa1 sa1 (mri2_fl_le_of_sub2 hPaFl hpa1) (mri2_fl_le_of_sub2 hSaFl hsa1))))
        · have hNe : (BitVec.ofNat 64 idCap == 0#64) = false := by
            refine beq_false_of_ne ?_; intro h
            have hNat := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid64] at hNat; exact hid0 hNat
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block idCap idPtr ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block idPtr hid0))) ?_
          refine pure_l fun hidPtrNe => ?_
          -- Split `ab 0 + 304..432` to give `B76` its spill slots `ab 0 + 408, 416, 424, 432`?
          -- Wait: `B76` writes to `408, 416, 424, 432` (`432` currently holds `rDev`! So forget `432` first!).
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
                ptsToUninit (ab 0 + 436#64) 4 ∗ ptsToUninit (ab 0 + 304#64) 128) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hForg432) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 76 (by decide) _) ?_
          have hSplit304 : ptsToUninit (ab 0 + 304#64) 136 ⊢
              ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 408#64) 8 ∗
              ptsToUninit (ab 0 + 416#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
              ptsToUninit (ab 0 + 432#64) 8 := by
            have hEq : ptsToUninit (ab 0 + 304#64) 136 =
                ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 408#64) 8 ∗
                ptsToUninit (ab 0 + 416#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 8 ∗
                ptsToUninit (ab 0 + 432#64) 8 := by
              rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 104) (n := 32) (by decide),
                  ptsToUninit_add (addr := (ab 0 + 304#64) + 104#64) (m := 8) (n := 24) (by decide),
                  ptsToUninit_add (addr := ((ab 0 + 304#64) + 104#64) + 8#64) (m := 8) (n := 16) (by decide),
                  ptsToUninit_add (addr := (((ab 0 + 304#64) + 104#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
            exact Entails.of_eq hEq
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 304#64) 136 ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ hSplit304) ?_
          prog_enter
          v5_ipm_do (prog_steps 40)
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit idPtr idCap ∗ m.Block idPtr idCap ∗ m.Heap pa1 sa1 ∗ _) ?_
          refine run_call_dealloc m idPtr idCap pa1 sa1 _ hpl_d hrt hm (by omega) hidPtrNe rfl ?_
          dsimp only [runWpOps]
          v5_ipm_do (repeat (first | prog_pure | prog_load))
          dsimp only [wpOps]; prog_term
          have hForgSpills : (ptsToU64 (ab 0 + 408#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 w3 >>> 8)) ∗
              ptsToU64 (ab 0 + 416#64) .full w3 ∗
              ptsToU64 (ab 0 + 424#64) .full w2 ∗
              ptsToU64 (ab 0 + 432#64) .full (w1 >>> 32) ∗
              ptsToUninit (ab 0 + 304#64) 104) ⊢ |==> ptsToUninit (ab 0 + 304#64) 136 := by
            refine Entails.trans (by sep_perm :
              _ ⊢ (ptsToU64 (ab 0 + 408#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 w3 >>> 8)) ∗
                    ptsToU64 (ab 0 + 416#64) .full w3) ∗
                  (ptsToU64 (ab 0 + 424#64) .full w2 ∗ ptsToU64 (ab 0 + 432#64) .full (w1 >>> 32)) ∗
                  ptsToUninit (ab 0 + 304#64) 104) ?_
            refine Entails.trans (sepConj_mono (bupd_forget_u64_2 (ab 0 + 408#64) _ _)
              (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 424#64) _ _))) ?_
            refine Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _))
              (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
            have hEq : ptsToUninit (ab 0 + 304#64) 136 =
                ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 := by
              rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 104) (n := 32) (by decide),
                  ptsToUninit_add (addr := (ab 0 + 304#64) + 104#64) (m := 16) (n := 16) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
            rw [hEq]; sep_perm
          refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
                  ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
                  ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
                (ptsToU64 (ab 0 + 408#64) .full (BitVec.zeroExtend 64 (BitVec.truncate 32 w3 >>> 8)) ∗
                  ptsToU64 (ab 0 + 416#64) .full w3 ∗
                  ptsToU64 (ab 0 + 424#64) .full w2 ∗
                  ptsToU64 (ab 0 + 432#64) .full (w1 >>> 32) ∗
                  ptsToUninit (ab 0 + 304#64) 104) ∗
                (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (Entails.trans (sepConj_mono (bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5)
              (Entails.trans (sepConj_mono hForgSpills (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
                (bupd_merge _ _))) (bupd_merge _ _))) ?_
          refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 300 (by decide) _) ?_
          exact Entails.trans (by sep_perm)
            (finish_b300_ok m storesPtr sretPtr lPtr bPtr lCap bCap qTail
              _ _ _ _ _ _ _ _ _ _ _ w0 w1 w2 w3 w4 w5 rName lName rDev st pa1 sa1
              (ptsToUninit callPtr 56 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ F)
              hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hlLe hl63 hlNe hb63
              (sroa_of_detached6_b99 w0 w1 w2 w3 w4 w5)
              (Entails.trans (by sep_perm) (hErr (Or.inr ⟨idBs, err, hidRead, hdec⟩) pa1 sa1 (mri2_fl_le_of_sub2 hPaFl hpa1) (mri2_fl_le_of_sub2 hSaFl hsa1))))
      | ok ik =>
        refine Entails.trans (by sep_perm :
          _ ⊢ ResultNeg2Own m.Block 32 IdentityKeyAt (ab 0 + 1232#64) .full (.ok ik) ∗ _) ?_
        dsimp only [ResultNeg2Own, IdentityKeyAt, Protocol.DefsLayout.PublicKeyAt]
        refine sepExists_l fun tail8 => pure_l fun ⟨_, htail8⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd, show resultOkNeg2Word = 0xfffffffffffffffe#64 from rfl]
        have hIk32 : ik.publicKey.bytes.toList.length = 32 := by simp
        rw [ptsTo_32_to_4u64 (ab 0 + 1240#64) hIk32]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        simp only [show (!(0xfffffffffffffffe#64 + 2#64 == 0#64)) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        -- Forget `ab 0 + 1232..1280` (48 B) and split `ab 0 + 304..432` for `B58` stores (`384, 400, 424`).
        have hForg1232 : (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
            ptsToU64 (ab 0 + 1240#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 1248#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU64 (ab 0 + 1256#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 16) ∗
            ptsToU64 (ab 0 + 1264#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsTo (ab 0 + 1272#64) .full tail8) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
          refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 1232#64) _)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 1256#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 1264#64) _)
                    (bupd_forget_bytes (ab 0 + 1272#64) tail8 htail8.2)))))) ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (bupd_merge _ _))))) ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
          refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
          have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
              ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
              ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
              ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
            rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
                ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 32) (by decide),
                ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
                ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
                ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          exact Entails.of_eq hEq.symm
        have hSplit304 : ptsToUninit (ab 0 + 304#64) 128 ⊢
            ptsToUninit (ab 0 + 304#64) 80 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
            ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
            ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 8 := by
          have hEq : ptsToUninit (ab 0 + 304#64) 128 =
              ptsToUninit (ab 0 + 304#64) 80 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
              ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
              ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 8 := by
            rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 80) (n := 48) (by decide),
                ptsToUninit_add (addr := (ab 0 + 304#64) + 80#64) (m := 8) (n := 40) (by decide),
                ptsToUninit_add (addr := ((ab 0 + 304#64) + 80#64) + 8#64) (m := 8) (n := 32) (by decide),
                ptsToUninit_add (addr := (((ab 0 + 304#64) + 80#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
                ptsToUninit_add (addr := ((((ab 0 + 304#64) + 80#64) + 8#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          exact Entails.of_eq hEq
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full 0xfffffffffffffffe#64 ∗
              ptsToU64 (ab 0 + 1240#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 1248#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
              ptsToU64 (ab 0 + 1256#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 16) ∗
              ptsToU64 (ab 0 + 1264#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
              ptsTo (ab 0 + 1272#64) .full tail8) ∗ ptsToUninit (ab 0 + 304#64) 128 ∗ _) ?_
        refine Entails.trans (sepConj_mono hForg1232 (sepConj_mono_left _ hSplit304)) ?_
        refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 58 (by decide) _) ?_
        -- Enter `B58`: store `ik` words at `384, 400, 424`, check `idCap == 0` (`B59` frees `idPtr`).
        prog_enter
        v5_ipm_do (repeat (first | prog_pure | prog_store))
        dsimp only [wpOps]; prog_term
        have hid64 : idCap < 2 ^ 64 := Nat.lt_trans hid63 (by decide)
        by_cases hid0 : idCap = 0
        · subst hid0
          simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
          rw [rawHeapBuf_zero]
          exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
            (hB60 idBs ik bCap bPtr pa1 sa1 hidRead hdec hbLe hb63 hbNe hbBnd (mri2_sub_add_of_sub_sub hpa1) (mri2_sub_add_of_sub_sub hsa1))
        · have hNe : (BitVec.ofNat 64 idCap == 0#64) = false := by
            refine beq_false_of_ne ?_; intro h
            have hNat := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hid64] at hNat; exact hid0 hNat
          simp only [hNe, Bool.false_eq_true, ↓reduceIte]
          refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block idCap idPtr ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block idPtr hid0))) ?_
          refine pure_l fun hidPtrNe => ?_
          prog_enter; v5_ipm_do (prog_steps 6)
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit idPtr idCap ∗ m.Block idPtr idCap ∗ m.Heap pa1 sa1 ∗ _) ?_
          refine run_call_dealloc m idPtr idCap pa1 sa1 _ hpl_d hrt hm (by omega) hidPtrNe rfl ?_
          dsimp only [runWpOps, wpOps]; prog_term
          exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
            (hB60 idBs ik bCap bPtr pa1 sa1 hidRead hdec hbLe hb63 hbNe hbBnd (mri2_sub_add_of_sub_sub hpa1) (mri2_sub_add_of_sub_sub hsa1))
    -- Finish `B54` branch on `pathCap == 0` into `hB56Ok`.
    have hpath64 : pathCap < 2 ^ 64 := Nat.lt_trans hpath63 (by decide)
    by_cases hp0 : pathCap = 0
    · subst hp0
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      rw [rawHeapBuf_zero]
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
              ptsToUninit (ab 0 + 5992#64) 24) ∗
            (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 idCap) ∗
              ptsToU64 (ab 0 + 9144#64) .full idPtr ∗
              ptsToU64 (ab 0 + 9152#64) .full (BitVec.ofNat 64 idBs.length) ∗
              ptsToUninit (ab 0 + 9160#64) 24)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForg5968 hForg9136) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 56 (by decide) _) ?_
      refine Entails.trans (by rw [trunc32_zext64_u8]; sep_perm :
        _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hB56Ok))
    · have hNe : (BitVec.ofNat 64 pathCap == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
      refine pure_l fun hpPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗ m.Heap pa1 sa1 ∗ _) ?_
      refine run_call_dealloc m pathPtr pathCap pa1 sa1 _ hpl_d hrt hm (by omega) hpPtrNe rfl ?_
      dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 pathCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 (pathBytes bundleDir idKeyFileBytes).length) ∗
              ptsToUninit (ab 0 + 5992#64) 24) ∗
            (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 idCap) ∗
              ptsToU64 (ab 0 + 9144#64) .full idPtr ∗
              ptsToU64 (ab 0 + 9152#64) .full (BitVec.ofNat 64 idBs.length) ∗
              ptsToUninit (ab 0 + 9160#64) 24)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForg5968 hForg9136) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 56 (by decide) _) ?_
      refine Entails.trans (by rw [trunc32_zext64_u8]; sep_perm :
        _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_50Atom.id) .discarded idKeyFileBytes ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hB56Ok))

/-! ## 5. Stage 2a (`B60 → B97`): Read `registration-id` & Validate `= 4` Bytes -/

private theorem run_b109_short_reg_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (sretPtr storesPtr rPtr lPtr bPtr : BitVec 64)
    (rCap lCap bCap pa2 sa2 : Nat) (qTail : BitVec 128)
    (rName bundleDir lName regBs : List (BitVec 8)) (rDev : BitVec 8)
    (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hPa14 : mallocPhysCost 14 ≤ pa2) (hSa14 : mallocSlotsCost 14 ≤ sa2)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗
        m.Heap (pa2 - mallocPhysCost 14) (sa2 - mallocSlotsCost 14) ∗ F) ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
      ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64 ∗
      m.Heap pa2 sa2 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 109
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 bPtr] := by
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hForgIkFor297 : (ptsToUninit (ab 0 + 304#64) 80 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
      ptsToUninit (ab 0 + 436#64) 4) ⊢
      |==> (ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    have hEq1 : ptsToUninit (ab 0 + 304#64) 104 =
        ptsToUninit (ab 0 + 304#64) 80 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
        ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 80) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 80#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 80#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hEq2 : ptsToUninit (ab 0 + 424#64) 16 =
        ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
      rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
          ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hEq1, hEq2]; sep_perm
  dsimp only [runWpBlock]; prog_enter
  have hShimOk := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := []) (abi := rustNoAllocShimSpec)
      3 3 0 (by dsimp only [rustNoAllocShimSpec]; omega) hShimOk (runSymAddr_3 pl) (by decide) rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rustNoAllocShimSpec]
  refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
    (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
  dsimp only [runWpOps]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
  v5_ipm_do (repeat prog_pure)
  have hAllocOk := rust_alloc_in_runtime_ctx (onExit := onExit) m pa2 sa2 hpl.hrm.runtime hrt hm
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [14#64, 1#64]) (abi := rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
      4 4 2 (by dsimp only [rdlAllocSpec]; omega) hAllocOk (runSymAddr_4 pl) (by decide) rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨by decide, by decide, by decide, by decide, hPa14, hSa14⟩ Entails.rfl)
    (AtomSep.sepForall_intro fun bufPtr => AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + (14#64).toNat ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + (14#64).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
  refine AtomSep.pure_sepConj_elim_left fun ⟨hBufNe, _, _, hBufBnd⟩ => ?_
  simp only [show (14#64 : BitVec 64).toNat = 14 from rfl] at hBufBnd ⊢
  v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  have hBufNe0 : (bufPtr == 0#64) = false := beq_false_of_ne hBufNe
  simp only [hBufNe0, Bool.false_eq_true, ↓reduceIte]
  have hSplitBuf : ptsToUninit bufPtr 14 ⊢ ptsToUninit bufPtr 8 ∗ ptsToUninit (bufPtr + 8#64) 6 :=
    Entails.of_eq (ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide))
  have hRO67Sym :
      (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
        ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64) ⊢
      (ptsToU64 (runSymAddr pl 5) .discarded 0x656d726f666c616d#64 ∗
        ptsToU64 (runSymAddr pl 5 + 6#64) .discarded 0x656c69662064656d#64) := by
    rw [runSymAddr_5 pl]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit bufPtr 14 ∗
        (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
          ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplitBuf (sepConj_mono_left _ hRO67Sym)) ?_
  prog_enter
  v5_ipm_do (prog_steps 28)
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
    _ ⊢ (ptsTo bufPtr .full (leBytes64 0x656d726f666c616d#64) ∗ ptsToUninit (bufPtr + 8#64) 6) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_prep_overlap14 bufPtr (by simp))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  rw [runArch_symAddr_eq, runSymAddr_18]
  have hPackSpe : (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
      ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64) ∗ m.Block bufPtr 14) ⊢
      SpeDetached6 m.Block (speTagBaseWord + 1#64) 14#64 bufPtr 14#64
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) 15#64 :=
    pack_overlap_spe6 (n := 14) (by simp) (by simp) (by decide) (by decide) hBufNe hBufBnd
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
    _ ⊢ (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
        ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64) ∗ m.Block bufPtr 14) ∗
        ((ptsToUninit (ab 0 + 304#64) 80 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 436#64) 4) ∗
        (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
        (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
    (Entails.trans (sepConj_mono hForgIkFor297
      (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
        (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
      (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 297 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (runSymAddr pl 5) .discarded 0x656d726f666c616d#64 ∗
        ptsToU64 (runSymAddr pl 5 + 6#64) .discarded 0x656c69662064656d#64) ∗ _) ?_
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  exact Entails.trans (by sep_perm)
    (finish_b297_ok m storesPtr sretPtr rPtr lPtr bPtr rCap lCap bCap qTail
      _ _ _ _ _ _ _ _ _ _ _
      (speTagBaseWord + 1#64) 14#64 bufPtr 14#64
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) 15#64
      rName lName rDev st (pa2 - mallocPhysCost 14) (sa2 - mallocSlotsCost 14) F
      hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hr63 hlLe hl63 hlNe hb63
      (by
        refine ⟨rfl, by decide, by decide, rfl, ?_, by decide, by decide, by decide, by decide, rfl, rfl⟩
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega])
      hRet)

/-- `Call::Init` Stage 2a (`B60..B61, B91..B96, B100, B109..B110 → B97`): reads `registration-id`,
handles missing/short errors via `finish_b300_ok` / `finish_b297_ok`, and reaches `B97`. -/
theorem run_b60_to_b97_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr storesPtr lPtr bPtr : BitVec 64) (lCap bCap pa1 sa1 physFloor slotsFloor : Nat)
    (qTail : BitVec 128) (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64) (hbBnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (mallocPhysCost 14) ≤ pa1)
    (hSaIn : PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (mallocSlotsCost 14) ≤ sa1)
    (hPaFl : physFloor ≤ pa1 - (PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (mallocPhysCost 14)))
    (hSaFl : slotsFloor ≤ sa1 - (PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (mallocSlotsCost 14)))
    (hErr :
      (bundleReadFileOpt tree.entries bundleDir regIdFileBytes = none ∨
        ∃ regBs, bundleReadFileOpt tree.entries bundleDir regIdFileBytes = some regBs ∧
          readU32LE regBs = none) →
      ∀ pa sa, physFloor ≤ pa → slotsFloor ≤ sa →
        (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hB97 :
      ∀ (regBs : List (BitVec 8)) (regId : BitVec 32) (rCap : Nat) (rPtr : BitVec 64) (pa2 sa2 : Nat),
        bundleReadFileOpt tree.entries bundleDir regIdFileBytes = some regBs →
        readU32LE regBs = some regId →
        regBs.length = 4 → regBs.length ≤ rCap → rCap < 2 ^ 63 → rPtr ≠ 0#64 → rPtr.toNat + rCap ≤ 2 ^ 64 →
        pa1 - (PATH_PHYS + IO_CALL_PHYS) ≤ pa2 → sa1 - (PATH_SLOTS + IO_CALL_SLOTS) ≤ sa2 →
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 97
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 bPtr, Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToUninit (ab 0 + 408#64) 16 ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
      ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa1 sa1 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 60
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbMin := hAb.2.1
  have hAbAl := hAb.2.2.1
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Bnd : (ab 0 + 1232#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h5968Nz : ab 0 + 5968#64 ≠ 0#64 := by
    intro h0; have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h5968Al : (ab 0 + 5968#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl,
      Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega)]; omega
  have h5968Bnd : (ab 0 + 5968#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (5968#64 : BitVec 64).toNat = 5968 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hPa22 : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa1 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hPaIn
  have hSa22 : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa1 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hSaIn
  have hPa14 : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 14 ≤ pa1 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hPaIn
  have hSa14 : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 14 ≤ sa1 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hSaIn
  have hPaFl22 : physFloor ≤ pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) :=
    Nat.le_trans hPaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_left _ _) _) _)
  have hSaFl22 : slotsFloor ≤ sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) :=
    Nat.le_trans hSaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_left _ _) _) _)
  have hPaFl14 : physFloor ≤ pa1 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 14) :=
    Nat.le_trans hPaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_right _ _) _) _)
  have hSaFl14 : slotsFloor ≤ sa1 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 14) :=
    Nat.le_trans hSaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_right _ _) _) _)
  -- Extract ROData `"registration-id"` (`sym=18`), `"unreadable bundle file"` (`sym=30`), `"malformed file"` (`sym=5`).
  have hro13 := extract_ro_pts_bnd (hrm_ro_13 hctx)
  have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
  have hro67 := Entails.trans (hrm_ro_67 hctx) (extract_malformed_words pl)
  refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl (pers_pair hro13 (pers_pair hro65 hro67)))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ⌜(pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id).toNat +
          lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes.length ≤ 2 ^ 64⌝ ∗ _)
    (AtomSep.pure_sepConj_elim_left fun h13Bnd => ?_)
  have h13Bytes : lanon_003f00a79e91920624d59726495b7b90_13Atom.bytes = regIdFileBytes := by decide
  rw [h13Bytes] at h13Bnd ⊢
  have hSplit1232 : ptsToUninit (ab 0 + 1232#64) 48 ⊢
      ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsToUninit (ab 0 + 1256#64) 24 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit5968 : ptsToUninit (ab 0 + 5968#64) 48 ⊢
      ptsToUninit (ab 0 + 5968#64) 24 ∗ ptsToUninit (ab 0 + 5992#64) 24 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit408 : ptsToUninit (ab 0 + 408#64) 16 ⊢
      ptsToUninit (ab 0 + 408#64) 8 ∗ ptsToUninit (ab 0 + 416#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 408#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 408#64) 16 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit1232 (sepConj_mono hSplit5968 (sepConj_mono_left _ hSplit408))) ?_
  -- Enter `B60`: step to `stores::path` (`sym=26, cc=15`, 10 ops).
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 10)
  have hDirLen : bundleDir.length + 1 + regIdFileBytes.length ≤ 8192 := by
    have := hbv.2.1.1; dsimp only [regIdFileBytes] at *; omega
  have hPathStk : (storesPathSpec m (ab 0 + 1232#64) bPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .full .discarded
      bundleDir regIdFileBytes pa1 sa1).stackNeed ≤ maxCallee := by
    dsimp only [storesPathSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hPathOk := deps.path_ok (ab 0 + 1232#64) bPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .full .discarded
    bundleDir regIdFileBytes pa1 sa1
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, bPtr, BitVec.ofNat 64 bundleDir.length,
              pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id, 15#64])
      (abi := storesPathSpec m (ab 0 + 1232#64) bPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .full .discarded
        bundleDir regIdFileBytes pa1 sa1)
      26 15 5 hPathStk hPathOk (runSymAddr_26 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq,
          runSymAddr_18]; rfl) rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [storesPathSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsTo bPtr .full bundleDir ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
        m.Heap pa1 sa1) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, h1232Bnd, Nat.le_trans (Nat.add_le_add_left hbLe _) hbBnd, h13Bnd, hDirLen, mri2_a_le_add3 hPa22, mri2_a_le_add3 hSa22⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (ab 0 + 1232#64) .full (pathBytes bundleDir regIdFileBytes) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustVecU8Own_open_slice m.Block (ab 0 + 1232#64) .full (pathBytes bundleDir regIdFileBytes))) ?_
  refine sepExists_l fun pathCap => sepExists_l fun pathPtr =>
    pure_l fun ⟨_, hpathLe, hpath63, hpathNe, _, hpathSlBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (prog_steps 9)
  -- Call `io::read_file` (`sym=27, cc=2`) for `"registration-id"`.
  set paP := pa1 - PATH_PHYS
  set saP := sa1 - PATH_SLOTS
  have hReadStk : (readFileBundleSpec m (ab 0 + 5968#64) pathPtr dqFs .full tree
      bundleDir regIdFileBytes paP saP).stackNeed ≤ maxCallee := by
    dsimp only [readFileBundleSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hReadOk := read_file_bundle_sym_ok (onExit := onExit) m (ab 0 + 5968#64) pathPtr dqFs .full tree
    bundleDir regIdFileBytes paP saP hpl.io (hrm_to_io hctx) hm
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 5968#64)
      (xs := [pathPtr, BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length])
      (abi := readFileBundleSpec m (ab 0 + 5968#64) pathPtr dqFs .full tree
        bundleDir regIdFileBytes paP saP)
      27 2 2 hReadStk hReadOk (runSymAddr_27 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]; rfl)
      rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [readFileBundleSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsTo pathPtr .full (pathBytes bundleDir regIdFileBytes) ∗ m.Heap paP saP) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, h5968Nz, h5968Al, h5968Bnd, hpathSlBnd, hbv.2.1, mri2_b_le_sub_add3 hPa22, mri2_b_le_sub_add3 hSa22⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine pull_fourth_r ?_
  -- Helper to forget `ab 0 + 1232..1256` + `1256..1280` -> `ptsToUninit (ab 0 + 1232) 48`.
  have hForg1232 : (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
      ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
      ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
          ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 1232#64) _ _ _))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  -- Helper to forget `ab 0 + 384, 400, 424, 432` back into `ptsToUninit (ab 0 + 304) 104` + `ab 0 + 424..440` (16 B).
  have hForgIkFor297 : (ptsToUninit (ab 0 + 304#64) 80 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
      ptsToUninit (ab 0 + 436#64) 4) ⊢
      |==> (ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
          (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    have hEq1 : ptsToUninit (ab 0 + 304#64) 104 =
        ptsToUninit (ab 0 + 304#64) 80 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
        ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 80) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 80#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 80#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hEq2 : ptsToUninit (ab 0 + 424#64) 16 =
        ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
      rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
          ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hEq1, hEq2]; sep_perm
  -- Branch on `bundleReadFileOpt tree.entries bundleDir regIdFileBytes`.
  cases hregRead : bundleReadFileOpt tree.entries bundleDir regIdFileBytes with
  | none =>
    refine sepExists_l fun pa2 => sepExists_l fun sa2 => pure_l fun ⟨hpa2, hsa2⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir regIdFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir regIdFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir regIdFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    simp only [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, ↓reduceIte]
    have hForg5968 : (ptsToU64 (ab 0 + 5968#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
        ptsToUninit (ab 0 + 5992#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 48 := by
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 5968#64) (-1#64)))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 5968#64) 48 =
          ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗ ptsToUninit (ab 0 + 5992#64) 24 := by
        rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := (ab 0 + 5968#64) + 8#64) (m := 16) (n := 24) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (-1#64) ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
          ptsToUninit (ab 0 + 5992#64) 24) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg5968) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 91 (by decide) _) ?_
    -- Enter `B91`: call `shim` (`sym=3`) + `alloc(22, 1)` (`sym=4`).
    prog_enter
    have hShimOk := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl.hrm.runtime hrt
    refine Entails.trans ?_
      (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := []) (abi := rustNoAllocShimSpec)
        3 3 0 (by dsimp only [rustNoAllocShimSpec]; omega) hShimOk (runSymAddr_3 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [rustNoAllocShimSpec]
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
      (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
    dsimp only [runWpOps]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _)) ?_
    v5_ipm_do (repeat prog_pure)
    have hAllocOk := rust_alloc_in_runtime_ctx (onExit := onExit) m pa2 sa2 hpl.hrm.runtime hrt hm
    refine Entails.trans ?_
      (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [22#64, 1#64]) (abi := rdlAllocSpec m.Heap m.Block pa2 sa2 m.mallocStackNeed)
        4 4 2 (by dsimp only [rdlAllocSpec]; omega) hAllocOk (runSymAddr_4 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [rdlAllocSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2 sa2 ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨by decide, by decide, by decide, by decide,
        mri2_c_le_of_add3_sub2 hPa22 hpa2,
        mri2_c_le_of_add3_sub2 hSa22 hsa2⟩ Entails.rfl)
      (AtomSep.sepForall_intro fun bufPtr => AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    refine Entails.trans (by sep_perm :
      _ ⊢ ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + (22#64).toNat ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + (22#64).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨hBufNe, _, _, hBufBnd⟩ => ?_
    simp only [show (22#64 : BitVec 64).toNat = 22 from rfl] at hBufBnd ⊢
    v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    have hBufNe0 : (bufPtr == 0#64) = false := beq_false_of_ne hBufNe
    simp only [hBufNe0, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B92`: copy 22 B `"unreadable bundle file"`, store `22, bufPtr` at `ab 0 + 408, 416`, jump to `B93`.
    have hSplitBuf : ptsToUninit bufPtr 22 ⊢ ptsToUninit bufPtr 16 ∗ ptsToUninit (bufPtr + 16#64) 6 :=
      Entails.of_eq (ptsToUninit_add (addr := bufPtr) (m := 16) (n := 6) (by decide))
    have hRO65Words :
        (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
            (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
            ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ⊢
        (ptsToU128 (runSymAddr pl 30) .discarded
            (word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0) ∗
          ptsToU64 (runSymAddr pl 30 + 14#64) .discarded
            (word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0)) := by
      rw [runSymAddr_30 pl]
      dsimp only [ptsToU128, ptsToU64]
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by decide),
          AtomSep.Pure.leBytes64_word64OfBytesLE (off := 0) (by decide)]
      simp only [List.drop_zero]
      rw [List.take_of_length_le (l := lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) (by decide),
          List.take_of_length_le (l := (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) (by decide)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit bufPtr 22 ∗
          (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hSplitBuf (sepConj_mono_left _ hRO65Words)) ?_
    prog_enter
    v5_ipm_do (prog_steps 11)
    set w128_65 := word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0
    set w64_65 := word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0
    refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
      _ ⊢ (ptsTo bufPtr .full (leBytes128 w128_65) ∗ ptsToUninit (bufPtr + 16#64) 6) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_prep_overlap22 bufPtr (by simp))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_store))
    dsimp only [wpOps]; prog_term
    have hPackSpe : (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
        ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ⊢
        SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64
          (pl.atomAddr cst4_offcAtom.id) 4#64 :=
      pack_overlap_spe6 (n := 22) (by simp) (by simp) (by decide) (by decide) hBufNe hBufBnd
    -- Step `B93 → (B94?) → B95 → B100 → finish_b300_ok`.
    have hAfterB95 :
        (ptsToUninit (ab 0 + 304#64) 104 ∗
          ptsToU64 (ab 0 + 408#64) .full 22#64 ∗ ptsToU64 (ab 0 + 416#64) .full bufPtr ∗
          ptsToUninit (ab 0 + 424#64) 16 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64
            (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          RawHeapBuf m.Block bCap bPtr ∗ ptsToUninit sretPtr 344 ∗
          StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 95
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 22#64, Val.int .w64 bPtr, Val.int .w64 (-1#64),
             Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16),
             Val.int .w64 9223372036854775809#64] := by
      dsimp only [runWpBlock]; prog_enter
      v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      simp only [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, ↓reduceIte]
      prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      rw [runArch_symAddr_eq, runSymAddr_31]
      have hForg408 : (ptsToUninit (ab 0 + 304#64) 104 ∗
          ptsToU64 (ab 0 + 408#64) .full 22#64 ∗ ptsToU64 (ab 0 + 416#64) .full bufPtr ∗
          ptsToUninit (ab 0 + 424#64) 16) ⊢ |==> ptsToUninit (ab 0 + 304#64) 136 := by
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 408#64) .full 22#64 ∗ ptsToU64 (ab 0 + 416#64) .full bufPtr) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 408#64) 22#64 bufPtr))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        have hEq : ptsToUninit (ab 0 + 304#64) 136 =
            ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 := by
          rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 104) (n := 32) (by decide),
              ptsToUninit_add (addr := (ab 0 + 304#64) + 104#64) (m := 16) (n := 16) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hEq]; sep_perm
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToU64 (ab 0 + 408#64) .full 22#64 ∗
            ptsToU64 (ab 0 + 416#64) .full bufPtr ∗ ptsToUninit (ab 0 + 424#64) 16) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hForg408) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 300 (by decide) _) ?_
      exact Entails.trans (by sep_perm)
        (finish_b300_ok m storesPtr sretPtr lPtr bPtr lCap bCap qTail
          _ _ _ _ _ _ _ _ _ _ _
          (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
          rName lName rDev st (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22)
          (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hlLe hl63 hlNe hb63
          (by
            refine ⟨rfl, by decide, by decide, rfl, ?_, by decide, by decide, by decide, by decide, rfl, rfl⟩
            apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega])
          (Entails.trans (by sep_perm)
            (hErr (Or.inl hregRead) (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22)
              (mri2_fl_of_sub2 hPaFl22 hpa2) (mri2_fl_of_sub2 hSaFl22 hsa2))))
    -- Enter `B93`: load `pathCap` from `ab 0 + 1232`, branch on `pathCap == 0` (`B94` frees `pathPtr`).
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hpath64 : pathCap < 2 ^ 64 := Nat.lt_trans hpath63 (by decide)
    by_cases hp0 : pathCap = 0
    · subst hp0
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      rw [rawHeapBuf_zero]
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
        _ ⊢ (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
            ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ∗
            ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToUninit (ab 0 + 304#64) 80 ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToUninit (ab 0 + 392#64) 8 ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
              ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
              ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
              ptsToUninit (ab 0 + 436#64) 4) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg1232
          (Entails.trans (sepConj_mono hForgIkFor297 (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
            (bupd_merge _ _))) (bupd_merge _ _)))) ?_
      refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 95 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hAfterB95
    · have hNe : (BitVec.ofNat 64 pathCap == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
      refine pure_l fun hpPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗
            m.Heap (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) ∗ _) ?_
      refine run_call_dealloc m pathPtr pathCap (pa2 - mallocPhysCost 22) (sa2 - mallocSlotsCost 22) _
        hpl_d hrt hm (by omega) hpPtrNe rfl ?_
      dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
        _ ⊢ (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
            ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ∗
            ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToUninit (ab 0 + 304#64) 80 ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToUninit (ab 0 + 392#64) 8 ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
              ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
              ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
              ptsToUninit (ab 0 + 436#64) 4) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg1232
          (Entails.trans (sepConj_mono hForgIkFor297 (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe))
            (bupd_merge _ _))) (bupd_merge _ _)))) ?_
      refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 95 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hAfterB95
  | some regBs =>
    refine sepExists_l fun rCap => sepExists_l fun rPtr =>
      sepExists_l fun pa2 => sepExists_l fun sa2 =>
      pure_l fun ⟨_, _, hpa2, hsa2, hrLe, hr63, hrNe, hrBnd⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir regIdFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir regIdFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir regIdFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hrCapNeM1 : (BitVec.ofNat 64 rCap + 1#64 == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at hNat; omega
    simp only [hrCapNeM1, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B61`: load `rPtr, regLen`, store `rCap, rPtr` at `ab 0 + 408, 416`, jump to `B93`.
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    dsimp only [wpOps]; prog_term
    have hForg5968 : (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 5976#64) .full rPtr ∗
        ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 regBs.length) ∗
        ptsToUninit (ab 0 + 5992#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 5976#64) .full rPtr ∗
            ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 regBs.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 5968#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    -- Continuation at `B95` with `x12 = -2#64` (success path → `B96` checks `regBs.length < 4`).
    have hB95Ok :
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          ptsToUninit (ab 0 + 464#64) 16 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
          ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2 sa2 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 95
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 regBs.length), Val.int .w64 bPtr,
             Val.int .w64 (BitVec.ofNat 64 rCap),
             Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16),
             Val.int .w64 18446744073709551614#64] := by
      dsimp only [runWpBlock]; prog_enter
      v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      simp only [hrCapNeM1, Bool.false_eq_true, ↓reduceIte]
      -- Enter `B96`: compare `regBs.length == 4` (branch to `B109` if `≠ 4`, `B97` if `= 4`).
      prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      have hreg64 : regBs.length < 2 ^ 64 := by omega
      by_cases h4 : regBs.length = 4
      · have hEq4 : (BitVec.ofNat 64 regBs.length - 4#64 == 0#64) = true := by
          rw [h4]; decide
        simp only [hEq4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hru : ∃ regId, readU32LE regBs = some regId := by
          rcases regBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at h4
          exact ⟨ofLe32 b0 b1 b2 b3, rfl⟩
        rcases hru with ⟨regId, hru⟩
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded 0x656d726f666c616d#64 ∗
              ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded 0x656c69662064656d#64) ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
        exact Entails.trans (by sep_perm)
          (hB97 regBs regId rCap rPtr pa2 sa2 hregRead hru h4 hrLe hr63 hrNe hrBnd (mri2_sub_add_of_sub_sub hpa2) (mri2_sub_add_of_sub_sub hsa2))
      · have hru : readU32LE regBs = none := by
          rcases regBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp [readU32LE] at h4 ⊢
        have hEq4 : (BitVec.ofNat 64 regBs.length - 4#64 == 0#64) = false := by
          refine beq_false_of_ne ?_; intro h
          have hNat := congrArg BitVec.toNat h
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hNat
          omega
        simp only [hEq4, Bool.not_false, ↓reduceIte]
        exact Entails.trans (by sep_perm)
          (run_b109_short_reg_ok m sretPtr storesPtr rPtr lPtr bPtr rCap lCap bCap pa2 sa2 qTail
            rName bundleDir lName regBs rDev ik st (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
            hpl hctx hrt hm hAbBnd hsret hStack hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe
            (mri2_c_le_of_add3_sub2 hPa14 hpa2) (mri2_c_le_of_add3_sub2 hSa14 hsa2)
            (Entails.trans (by sep_perm)
              (hErr (Or.inr ⟨regBs, hregRead, hru⟩) (pa2 - mallocPhysCost 14) (sa2 - mallocSlotsCost 14)
                (mri2_fl_of_sub2 hPaFl14 hpa2) (mri2_fl_of_sub2 hSaFl14 hsa2))))
    -- Enter `B93` for `some regBs`: load `pathCap`, dealloc `pathPtr` if `pathCap ≠ 0`, jump to `hB95Ok`.
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hpath64 : pathCap < 2 ^ 64 := Nat.lt_trans hpath63 (by decide)
    by_cases hp0 : pathCap = 0
    · subst hp0
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      rw [rawHeapBuf_zero]
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 rCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full rPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 regBs.length) ∗
              ptsToUninit (ab 0 + 5992#64) 24)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForg1232 hForg5968) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 95 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hB95Ok))
    · have hNe : (BitVec.ofNat 64 pathCap == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
      refine pure_l fun hpPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 6)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗ m.Heap pa2 sa2 ∗ _) ?_
      refine run_call_dealloc m pathPtr pathCap pa2 sa2 _ hpl_d hrt hm (by omega) hpPtrNe rfl ?_
      dsimp only [runWpOps]; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir regIdFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 rCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full rPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 regBs.length) ∗
              ptsToUninit (ab 0 + 5992#64) 24)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForg1232 hForg5968) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 95 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_13Atom.id) .discarded regIdFileBytes ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
              (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
            ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
              ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hB95Ok))

end LibsignalBinary.Proofs.Cli.MainRunInit2
