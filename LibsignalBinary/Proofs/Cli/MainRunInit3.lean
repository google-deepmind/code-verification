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
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunInit2 -- proof-setup: allow-public-import
import ProofLib.Core.V5
import ProofLib.Arm64.V5
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` — `Call::Init` Stage 2b (`B97 → B228`)

V5 proof of `Call::Init` Stage 2b (`signed-pre-key`, `kyber-pre-key`, `one-time-pre-key`):
- `OpkHold`, `bupd_forget_opkHold`, `InitFrame3Gap`, `carve_init_frame3`, `bupd_merge_frame3_to_2`;
- `finish_b289_ok`, `finish_b288_ok`, `finish_b287_ok`;
- `run_b97_to_b149_ok` (`B97 → B149`: reads `signed-pre-key`, `split_signed`);
- `run_b149_to_b152_ok` (`B149 → B152`: reads `kyber-pre-key`, `split_signed`, reads `one-time-pre-key`);
- `run_b152_to_b228_ok` (`B152 → B228`: optional `one-time-pre-key` `split_id`, `PublicKey::deserialize`, `OpkHold`, frees `oPtr`);
- `run_b97_to_b228_ok` (composed Stage 2b theorem entering `B228`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit3

open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val W Op Term wpOps)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append ptsToUninit_add fsTreeOwn bupd_mono sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (PublicKey IdentityKey SignalProtocolError ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.LinkBase (CliAllPlacement CliAllLoadedCtx cliAllLoadedCtx_to_storesDrop)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ResultNeg2AnyErrOwn PublicKeyAt
  resultOkNeg2Word speTagBaseWord RustVecU8Own)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (pathBytes readU32LE ofLe32 splitId splitSigned
  SplitIdResultOwn SplitSignedResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliRunResultOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurvePubKeyResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (publicKeyDeserializeSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.MainRunDefs (spkFileBytes kpkFileBytes opkFileBytes
  BundleAllValidRead bundleReadFileOpt storesPathSpec CliMainRunLeafDeps VecU8Tail
  rustVecU8Own_open_slice)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached6 speAnyOwn_detach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (pers_pair extract_unreadable_slices
  readFileBundleSpec read_file_bundle_sym_ok splitIdSpec split_id_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2 (splitSignedSpec split_signed_atom_ok
  readBundleClosureSpec read_bundle_closure_atom_ok)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero
  bupd_vecTail_to_raw)
open LibsignalBinary.Proofs.Cli.MainRun1a (runSymAddr runWpBlock runWpOps RunAbOk
  runRegsOfGprs runRegsOfSret run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l bupd_elim_l bupd_merge
  bupd_forget_u64 bupd_forget_u32 bupd_forget_bytes
  elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
  bupd_cliAddressOwn_to_drop_hdr)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_call_dealloc)
open LibsignalBinary.Proofs.Cli.MainRun1 (extract_ro_pts_bnd)
open LibsignalBinary.Proofs.Cli.MainRunInit1 (hrm_to_io hrm_ro_61 hrm_ro_62 hrm_ro_a0 hrm_ro_65
  bupd_forget_u64_2 bupd_forget_u64_3 pack_spe_copy_detached6 SroaSpeV5
  run_b289_ok run_b288_ok run_b287_ok)
open LibsignalBinary.Proofs.Cli.MainRunInit2 (ptsTo_reg4_eq splitSigned_eq
  bupd_forget_u64_6 bupd_prep_overlap22 bupd_prep_overlap7 pack_overlap_spe6
  InitFrame2Gap bupd_merge_frame2_full
  finish_b297_ok finish_b295_ok finish_b292_ok)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_61Atom
  lanon_003f00a79e91920624d59726495b7b90_62Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  cst16_offa0Atom
  cst4_offcAtom
)

/-! ## 1. `OpkHold`, `InitFrame3Gap`, `finish_b289/288/287_ok`, & Symbol Helpers -/

private theorem mri3_a_le_add3 {a b c x : Nat} (h : a + b + c ≤ x) : a ≤ x :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right (a + b) c) h)
private theorem mri3_b_le_sub_add3 {a b c x : Nat} (h : a + b + c ≤ x) : b ≤ x - a :=
  Nat.add_sub_cancel_left a b ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right (a + b) c) h) a
private theorem mri3_c_le_of_add3_sub2 {a b c x y : Nat} (h1 : a + b + c ≤ x) (h2 : x - a - b ≤ y) : c ≤ y :=
  Nat.le_trans (Nat.add_sub_cancel_left (a + b) c ▸ Nat.sub_le_sub_right h1 (a + b)) (Nat.sub_add_eq x a b ▸ h2)
private theorem mri3_sub_add3_le_sub {a b c x y : Nat} (h : x - a - b ≤ y) : x - (a + b + c) ≤ y - c :=
  Nat.sub_add_eq x (a + b) c ▸ Nat.sub_le_sub_right (Nat.sub_add_eq x a b ▸ h) c
private theorem mri3_fl_of_sub2 {fl a b c x y : Nat} (h1 : fl ≤ x - (a + b + c)) (h2 : x - a - b ≤ y) : fl ≤ y - c :=
  Nat.le_trans h1 (mri3_sub_add3_le_sub h2)
private theorem mri3_a_le_of_add4 {a b c d x : Nat} (h : a + b + c + d ≤ x) : a ≤ x :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_trans (Nat.le_add_right _ d) h))
private theorem mri3_fl_of_sub_add4 {fl a b c d x : Nat} (h : fl ≤ x - (a + b + c + d)) : fl ≤ x - a :=
  Nat.le_trans h (Nat.sub_le_sub_left (Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right _ c) (Nat.le_add_right _ d))) x)
private theorem mri3_bcd_le_sub_of_add4 {a b c d x : Nat} (h : a + b + c + d ≤ x) : b + c + d ≤ x - a := by
  rw [Nat.add_assoc a b c, Nat.add_assoc a (b + c) d] at h
  exact Nat.add_sub_cancel_left a (b + c + d) ▸ Nat.sub_le_sub_right h a
private theorem mri3_sub_add4_of_step {a b c d x y : Nat} (h : (x - a) - (b + c + d) ≤ y) : x - (a + b + c + d) ≤ y := by
  rw [Nat.add_assoc a b c, Nat.add_assoc a (b + c) d, Nat.sub_add_eq]; exact h
private theorem mri3_fl_of_sub4_step {fl a b c d x y : Nat} (h1 : fl ≤ x - (a + b + c + d)) (h2 : (x - a) - (b + c + d) ≤ y) : fl ≤ y :=
  Nat.le_trans h1 (mri3_sub_add4_of_step h2)
private theorem mri3_s1_in {c1 c2 c3 c4 x : Nat} (h : c1 + c2 + c3 + c4 ≤ x) : c1 ≤ x := mri3_a_le_of_add4 h
private theorem mri3_s1_fl {fl c1 c2 c3 c4 x : Nat} (h : fl ≤ x - (c1 + c2 + c3 + c4)) : fl ≤ x - c1 := mri3_fl_of_sub_add4 h
private theorem mri3_s2_in {c1 c1' c2 c3 c4 x y : Nat} (hle : c1' ≤ c1) (h1 : c1 + c2 + c3 + c4 ≤ x) (h2 : x - c1' ≤ y) : c2 ≤ y :=
  Nat.le_trans (Nat.add_sub_cancel_left c1 c2 ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right _ c3) (Nat.le_trans (Nat.le_add_right _ c4) h1)) c1)
    (Nat.le_trans (Nat.sub_le_sub_left hle x) h2)
private theorem mri3_s2_sub {c1 c1' c2 x y : Nat} (hle : c1' ≤ c1) (h2 : x - c1' ≤ y) : x - (c1 + c2) ≤ y - c2 :=
  Nat.sub_add_eq x c1 c2 ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.sub_le_sub_left hle x) h2) c2
private theorem mri3_s2_fl {fl c1 c1' c2 c3 c4 x y : Nat} (hle : c1' ≤ c1) (h1 : fl ≤ x - (c1 + c2 + c3 + c4)) (h2 : x - c1' ≤ y) : fl ≤ y - c2 :=
  Nat.le_trans h1 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_trans (Nat.le_add_right _ c3) (Nat.le_add_right _ c4)) x) (mri3_s2_sub hle h2))
private theorem mri3_s3_sub {c1 c1' c2 c3 x y z : Nat} (hle : c1' ≤ c1) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) : x - (c1 + c2 + c3) ≤ z - c3 :=
  Nat.sub_add_eq x (c1 + c2) c3 ▸ Nat.sub_le_sub_right (Nat.le_trans (mri3_s2_sub hle h2) h3) c3
private theorem mri3_s3_in {c1 c1' c2 c3 c4 x y z : Nat} (hle : c1' ≤ c1) (h1 : c1 + c2 + c3 + c4 ≤ x) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) : c3 ≤ z :=
  Nat.le_trans (Nat.add_sub_cancel_left (c1 + c2) c3 ▸ Nat.sub_le_sub_right (Nat.le_trans (Nat.le_add_right _ c4) h1) (c1 + c2))
    (Nat.le_trans (mri3_s2_sub hle h2) h3)
private theorem mri3_s3_fl {fl c1 c1' c2 c3 c4 x y z : Nat} (hle : c1' ≤ c1) (h1 : fl ≤ x - (c1 + c2 + c3 + c4)) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) : fl ≤ z - c3 :=
  Nat.le_trans h1 (Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ c4) x) (mri3_s3_sub hle h2 h3))
private theorem mri3_s4_in {c1 c1' c2 c3 c4 x y z w : Nat} (hle : c1' ≤ c1) (h1 : c1 + c2 + c3 + c4 ≤ x) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) (h4 : z - c3 ≤ w) : c4 ≤ w :=
  Nat.le_trans (Nat.add_sub_cancel_left (c1 + c2 + c3) c4 ▸ Nat.sub_le_sub_right h1 (c1 + c2 + c3))
    (Nat.le_trans (mri3_s3_sub hle h2 h3) h4)
private theorem mri3_s4_sub {c1 c1' c2 c3 c4 x y z w : Nat} (hle : c1' ≤ c1) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) (h4 : z - c3 ≤ w) : x - (c1 + c2 + c3 + c4) ≤ w - c4 :=
  Nat.sub_add_eq x (c1 + c2 + c3) c4 ▸ Nat.sub_le_sub_right (Nat.le_trans (mri3_s3_sub hle h2 h3) h4) c4
private theorem mri3_s4_fl {fl c1 c1' c2 c3 c4 x y z w : Nat} (hle : c1' ≤ c1) (h1 : fl ≤ x - (c1 + c2 + c3 + c4)) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) (h4 : z - c3 ≤ w) : fl ≤ w - c4 :=
  Nat.le_trans h1 (mri3_s4_sub hle h2 h3 h4)
private theorem mri3_s5_end {c1 c1' c2 c3 c4 x y z w u : Nat} (hle : c1' ≤ c1) (h2 : x - c1' ≤ y) (h3 : y - c2 ≤ z) (h4 : z - c3 ≤ w) (h5 : w - c4 ≤ u) : x - (c1 + c2 + c3 + c4) ≤ u :=
  Nat.le_trans (mri3_s4_sub hle h2 h3 h4) h5

private theorem bupd_elim_mid {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ R) ⊢ Q) : (A ∗ (|==> B) ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ (|==> B) ∗ R) ⊢ (|==> B) ∗ A ∗ R)
    (bupd_elim_l (Entails.trans (by sep_perm : (B ∗ A ∗ R) ⊢ A ∗ B ∗ R) h))

private theorem pull_fourth_r {R A B C D Q : SepProp} (h : (D ∗ A ∗ B ∗ C ∗ R) ⊢ Q) :
    (R ∗ (A ∗ B ∗ C ∗ D)) ⊢ Q :=
  Entails.trans (by sep_perm : (R ∗ (A ∗ B ∗ C ∗ D)) ⊢ D ∗ A ∗ B ∗ C ∗ R) h

/-- Scattered stack hold for the optional one-time prekey (`id` + 32-byte `PublicKey`) written by `B225`. -/
@[expose] def OpkHold (spF : BitVec 64) (optId : Option (BitVec 32)) (optPk : Option PublicKey) : SepProp :=
  match optId, optPk with
  | none, none =>
    ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 284#64) 4 ∗
    ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 952#64) 7 ∗ ptsToUninit (spF + 984#64) 6
  | some opkId, some opkPk =>
    ∃ₛ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16)
        (q15 q23 : BitVec 64) (b31 : BitVec 8),
      ⌜opkPk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++
          leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]⌝ ∗
      ptsToU32 (spF + 224#64) .full (b8.zeroExtend 32) ∗
      ptsToU32 (spF + 228#64) .full (b7.zeroExtend 32) ∗
      ptsToU64 (spF + 232#64) .full q15 ∗
      ptsToU32 (spF + 284#64) .full opkId ∗
      ptsToU64 (spF + 544#64) .full q23 ∗
      ptsToU8 (spF + 552#64) .full b31 ∗
      ptsTo (spF + 952#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
      ptsToU32 (spF + 984#64) .full w9 ∗
      ptsToU16 (spF + 988#64) .full h13
  | _, _ => ⌜False⌝

/-- Forgets an `OpkHold` back to its 5 raw uninitialized stack intervals. -/
theorem bupd_forget_opkHold (spF : BitVec 64) (optId : Option (BitVec 32)) (optPk : Option PublicKey) :
    OpkHold spF optId optPk ⊢
      |==> (ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 284#64) 4 ∗
            ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 952#64) 7 ∗
            ptsToUninit (spF + 984#64) 6) := by
  rcases optId with _ | opkId <;> rcases optPk with _ | opkPk <;> dsimp only [OpkHold]
  · exact AtomSep.bupd_intro _
  · exact AtomSep.pure_elim False.elim
  · exact AtomSep.pure_elim False.elim
  · refine AtomSep.sepExists_elim fun b0 => AtomSep.sepExists_elim fun b1 =>
      AtomSep.sepExists_elim fun b2 => AtomSep.sepExists_elim fun b3 =>
      AtomSep.sepExists_elim fun b4 => AtomSep.sepExists_elim fun b5 =>
      AtomSep.sepExists_elim fun b6 => AtomSep.sepExists_elim fun b7 =>
      AtomSep.sepExists_elim fun b8 => AtomSep.sepExists_elim fun w9 =>
      AtomSep.sepExists_elim fun h13 => AtomSep.sepExists_elim fun q15 =>
      AtomSep.sepExists_elim fun q23 => AtomSep.sepExists_elim fun b31 =>
      AtomSep.pure_sepConj_elim_left fun _ => ?_
    have h224 : (ptsToU32 (spF + 224#64) .full (b8.zeroExtend 32) ∗
        ptsToU32 (spF + 228#64) .full (b7.zeroExtend 32) ∗ ptsToU64 (spF + 232#64) .full q15) ⊢
        |==> ptsToUninit (spF + 224#64) 16 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u32 (spF + 224#64) _)
        (sepConj_mono (bupd_forget_u32 (spF + 228#64) _) (bupd_forget_u64 (spF + 232#64) _)))
        (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_)))
      have hEq : ptsToUninit (spF + 224#64) 16 =
          ptsToUninit (spF + 224#64) 4 ∗ ptsToUninit (spF + 228#64) 4 ∗ ptsToUninit (spF + 232#64) 8 := by
        rw [ptsToUninit_add (addr := spF + 224#64) (m := 4) (n := 12) (by decide),
            ptsToUninit_add (addr := (spF + 224#64) + 4#64) (m := 4) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    have h544 : (ptsToU64 (spF + 544#64) .full q23 ∗ ptsToU8 (spF + 552#64) .full b31) ⊢
        |==> ptsToUninit (spF + 544#64) 9 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (spF + 544#64) _)
        (bupd_forget_bytes (spF + 552#64) [b31] rfl)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (spF + 544#64) 9 = ptsToUninit (spF + 544#64) 8 ∗ ptsToUninit (spF + 552#64) 1 := by
        rw [ptsToUninit_add (addr := spF + 544#64) (m := 8) (n := 1) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    have h984 : (ptsToU32 (spF + 984#64) .full w9 ∗ ptsToU16 (spF + 988#64) .full h13) ⊢
        |==> ptsToUninit (spF + 984#64) 6 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u32 (spF + 984#64) _)
        (bupd_forget_bytes (spF + 988#64) (leBytes16 h13) rfl)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (spF + 984#64) 6 = ptsToUninit (spF + 984#64) 4 ∗ ptsToUninit (spF + 988#64) 2 := by
        rw [ptsToUninit_add (addr := spF + 984#64) (m := 4) (n := 2) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU32 (spF + 224#64) .full (b8.zeroExtend 32) ∗
            ptsToU32 (spF + 228#64) .full (b7.zeroExtend 32) ∗ ptsToU64 (spF + 232#64) .full q15) ∗
          ptsToU32 (spF + 284#64) .full opkId ∗
          (ptsToU64 (spF + 544#64) .full q23 ∗ ptsToU8 (spF + 552#64) .full b31) ∗
          ptsTo (spF + 952#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
          (ptsToU32 (spF + 984#64) .full w9 ∗ ptsToU16 (spF + 988#64) .full h13)) ?_
    refine Entails.trans (sepConj_mono h224 (sepConj_mono (bupd_forget_u32 (spF + 284#64) _)
      (sepConj_mono h544 (sepConj_mono (bupd_forget_bytes (spF + 952#64) _ rfl) h984)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)

/-- Remainder of `InitFrame2Gap` after carving out `224..240`, `272..304`, `544..553`, `952..959`, `984..990`. -/
@[expose] def InitFrame3Gap (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 224 ∗ ptsToUninit (spF + 240#64) 32 ∗
  ptsToUninit (spF + 480#64) 64 ∗ ptsToUninit (spF + 553#64) 55 ∗
  ptsToUninit (spF + 624#64) 48 ∗
  ptsToUninit (spF + 704#64) 248 ∗ ptsToUninit (spF + 959#64) 25 ∗ ptsToUninit (spF + 990#64) 242 ∗
  ptsToUninit (spF + 1280#64) 4688 ∗ ptsToUninit (spF + 6016#64) 3120 ∗
  ptsToUninit (spF + 9184#64) 1552

theorem carve_init_frame3 (spF : BitVec 64) :
    InitFrame2Gap spF ⊢
      ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 272#64) 8 ∗
      ptsToUninit (spF + 280#64) 4 ∗ ptsToUninit (spF + 284#64) 4 ∗
      ptsToUninit (spF + 288#64) 8 ∗ ptsToUninit (spF + 296#64) 8 ∗
      ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 952#64) 7 ∗
      ptsToUninit (spF + 984#64) 6 ∗ InitFrame3Gap spF := by
  unfold InitFrame2Gap InitFrame3Gap
  have h0 : ptsToUninit spF 304 =
      ptsToUninit spF 224 ∗ ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 240#64) 32 ∗
      ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 4 ∗ ptsToUninit (spF + 284#64) 4 ∗
      ptsToUninit (spF + 288#64) 8 ∗ ptsToUninit (spF + 296#64) 8 := by
    rw [ptsToUninit_add (addr := spF) (m := 224) (n := 80) (by decide),
        ptsToUninit_add (addr := spF + 224#64) (m := 16) (n := 64) (by decide),
        ptsToUninit_add (addr := (spF + 224#64) + 16#64) (m := 32) (n := 32) (by decide),
        ptsToUninit_add (addr := ((spF + 224#64) + 16#64) + 32#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := (((spF + 224#64) + 16#64) + 32#64) + 8#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := ((((spF + 224#64) + 16#64) + 32#64) + 8#64) + 4#64) (m := 4) (n := 16) (by decide),
        ptsToUninit_add (addr := (((((spF + 224#64) + 16#64) + 32#64) + 8#64) + 4#64) + 4#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h480 : ptsToUninit (spF + 480#64) 128 =
      ptsToUninit (spF + 480#64) 64 ∗ ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 553#64) 55 := by
    rw [ptsToUninit_add (addr := spF + 480#64) (m := 64) (n := 64) (by decide),
        ptsToUninit_add (addr := (spF + 480#64) + 64#64) (m := 9) (n := 55) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h704 : ptsToUninit (spF + 704#64) 528 =
      ptsToUninit (spF + 704#64) 248 ∗ ptsToUninit (spF + 952#64) 7 ∗
      ptsToUninit (spF + 959#64) 25 ∗ ptsToUninit (spF + 984#64) 6 ∗ ptsToUninit (spF + 990#64) 242 := by
    rw [ptsToUninit_add (addr := spF + 704#64) (m := 248) (n := 280) (by decide),
        ptsToUninit_add (addr := (spF + 704#64) + 248#64) (m := 7) (n := 273) (by decide),
        ptsToUninit_add (addr := ((spF + 704#64) + 248#64) + 7#64) (m := 25) (n := 248) (by decide),
        ptsToUninit_add (addr := (((spF + 704#64) + 248#64) + 7#64) + 25#64) (m := 6) (n := 242) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h0, h480, h704]; sep_perm

theorem merge_init_frame3_to_2 (spF : BitVec 64) :
    (ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 272#64) 8 ∗
      ptsToUninit (spF + 280#64) 4 ∗ ptsToUninit (spF + 284#64) 4 ∗
      ptsToUninit (spF + 288#64) 16 ∗
      ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 952#64) 7 ∗
      ptsToUninit (spF + 984#64) 6 ∗ InitFrame3Gap spF) ⊢ InitFrame2Gap spF := by
  unfold InitFrame2Gap InitFrame3Gap
  have h0 : ptsToUninit spF 304 =
      ptsToUninit spF 224 ∗ ptsToUninit (spF + 224#64) 16 ∗ ptsToUninit (spF + 240#64) 32 ∗
      ptsToUninit (spF + 272#64) 8 ∗ ptsToUninit (spF + 280#64) 4 ∗ ptsToUninit (spF + 284#64) 4 ∗
      ptsToUninit (spF + 288#64) 16 := by
    rw [ptsToUninit_add (addr := spF) (m := 224) (n := 80) (by decide),
        ptsToUninit_add (addr := spF + 224#64) (m := 16) (n := 64) (by decide),
        ptsToUninit_add (addr := (spF + 224#64) + 16#64) (m := 32) (n := 32) (by decide),
        ptsToUninit_add (addr := ((spF + 224#64) + 16#64) + 32#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := (((spF + 224#64) + 16#64) + 32#64) + 8#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := ((((spF + 224#64) + 16#64) + 32#64) + 8#64) + 4#64) (m := 4) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h480 : ptsToUninit (spF + 480#64) 128 =
      ptsToUninit (spF + 480#64) 64 ∗ ptsToUninit (spF + 544#64) 9 ∗ ptsToUninit (spF + 553#64) 55 := by
    rw [ptsToUninit_add (addr := spF + 480#64) (m := 64) (n := 64) (by decide),
        ptsToUninit_add (addr := (spF + 480#64) + 64#64) (m := 9) (n := 55) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h704 : ptsToUninit (spF + 704#64) 528 =
      ptsToUninit (spF + 704#64) 248 ∗ ptsToUninit (spF + 952#64) 7 ∗
      ptsToUninit (spF + 959#64) 25 ∗ ptsToUninit (spF + 984#64) 6 ∗ ptsToUninit (spF + 990#64) 242 := by
    rw [ptsToUninit_add (addr := spF + 704#64) (m := 248) (n := 280) (by decide),
        ptsToUninit_add (addr := (spF + 704#64) + 248#64) (m := 7) (n := 273) (by decide),
        ptsToUninit_add (addr := ((spF + 704#64) + 248#64) + 7#64) (m := 25) (n := 248) (by decide),
        ptsToUninit_add (addr := (((spF + 704#64) + 248#64) + 7#64) + 25#64) (m := 6) (n := 242) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h0, h480, h704]; sep_perm

/-- High-level `B289` finisher over `InitFrame3Gap` + `CliAddressOwn` + `lName`. -/
theorem finish_b289_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (v27 v15 v14 v28 v11 v12 v22 v16 v13 v23 w0 w1 w2 w3 w4 w5 : BitVec 64) (v9_32 : BitVec 32)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 (BitVec.zeroExtend 64 v9_32) v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full v9_32 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 32 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full v12 ∗
      ptsToUninit (ab 0 + 352#64) 8 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 16 ∗
      ptsToU64 (ab 0 + 392#64) .full v22 ∗ ptsToU64 (ab 0 + 400#64) .full v16 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToU64 (ab 0 + 432#64) .full v23 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 289
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 v27, Val.int .w64 v15, Val.int .w64 v14, Val.int .w64 v28, Val.int .w64 v11] := by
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
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 289 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b289_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr
      oCap kCap sCap rCap lCap bCap pCap
      v27 v15 v14 v28 v11 v12 v22 v16 v13 v23 w0 w1 w2 w3 w4 w5 v9_32 st pa sa
      (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
        ptsToUninit (ab 0 + 984#64) 6 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
      ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 32) (n := 128) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 32#64) (m := 16) (n := 112) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 32#64) + 16#64) (m := 8) (n := 104) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) (m := 24) (n := 80) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) + 24#64) (m := 8) (n := 72) (by decide)]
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
    _ ⊢ (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
        ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗ InitFrame3Gap (ab 0)) ∗
        (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono (merge_init_frame3_to_2 (ab 0))
    (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

/-- High-level `B288` finisher over `InitFrame3Gap` + `CliAddressOwn` + `lName`. -/
theorem finish_b288_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (v8 v27 v15 v14 v9 v28 v11 v12 v13 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 (v8 >>> 32)
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v28 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v12 v11 v13 v14 v15 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      w0 w1 w2 w3 w4 w5)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 32 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full v12 ∗
      ptsToUninit (ab 0 + 352#64) 8 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 32 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 288
        [Val.int .w64 v8, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v15,
         Val.int .w64 v14, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v11] := by
  have hSplit376 : ptsToUninit (ab 0 + 376#64) 32 ⊢
      ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 16 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 376#64) + 8#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 376#64) 32 ∗
        ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit376
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 288 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b288_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr
      oCap kCap sCap rCap lCap bCap pCap
      v8 v27 v15 v14 v9 v28 v11 v12 v13 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
        ptsToUninit (ab 0 + 984#64) 6 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
      ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 32) (n := 128) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 32#64) (m := 16) (n := 112) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 32#64) + 16#64) (m := 8) (n := 104) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) (m := 24) (n := 80) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) + 24#64) (m := 8) (n := 72) (by decide)]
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
    _ ⊢ (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
        ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗ InitFrame3Gap (ab 0)) ∗
        (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono (merge_init_frame3_to_2 (ab 0))
    (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

/-- High-level `B287` finisher over `InitFrame3Gap` + `CliAddressOwn` + `lName`. -/
theorem finish_b287_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap : Nat) (qTail : BitVec 128)
    (v8 v27 v15 v14 v9 v28 v11 v13 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 (v8 >>> 32)
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v28 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v9 v11 v13 v14 v15 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      w0 w1 w2 w3 w4 w5)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 32 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToUninit (ab 0 + 344#64) 16 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 32 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 287
        [Val.int .w64 v8, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v15,
         Val.int .w64 v14, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v11] := by
  have hSplit344 : ptsToUninit (ab 0 + 344#64) 16 ⊢
      ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 344#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit376 : ptsToUninit (ab 0 + 376#64) 32 ⊢
      ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 16 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (ab 0 + 376#64) + 8#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 344#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 32) ∗
        ((ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev) ∗ _) ?_
  refine Entails.trans (sepConj_mono (sepConj_mono hSplit344 hSplit376)
    (sepConj_mono_left _ (Entails.trans (sepConj_mono
      (bupd_vecTail_to_raw m.Block lCap lPtr lName hlLe hlNe)
      (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 672#64) rName rDev)) (bupd_merge _ _)))) ?_
  refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 287 (by decide) _) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ (pCap : Nat) (pPtr : BitVec 64), ⌜pCap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 672#64 + 8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗ ptsToUninit (ab 0 + 672#64 + 16#64) 16) ∗ _) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => pure_l fun hp63 => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b287_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr
      oCap kCap sCap rCap lCap bCap pCap
      v8 v27 v15 v14 v9 v28 v11 v13 w0 w1 w2 w3 w4 w5 st pa sa
      (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
        ptsToUninit (ab 0 + 984#64) 6 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗ F)
      hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsroa ?_)
  have hJoin304 : (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
      ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
      ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ⊢
      ptsToUninit (ab 0 + 304#64) 160 := by
    have hEq : ptsToUninit (ab 0 + 304#64) 160 =
        ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72 := by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 32) (n := 128) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 32#64) (m := 16) (n := 112) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 32#64) + 16#64) (m := 8) (n := 104) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) (m := 24) (n := 80) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 304#64) + 32#64) + 16#64) + 8#64) + 24#64) (m := 8) (n := 72) (by decide)]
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
    _ ⊢ (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 272#64) 8 ∗
        ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
        ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗ InitFrame3Gap (ab 0)) ∗
        (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        ptsToUninit (ab 0 + 384#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 72) ∗
        (ptsToUninit (ab 0 + 672#64) 16 ∗ ptsToUninit (ab 0 + 688#64) 16) ∗ _) ?_
  refine Entails.trans (sepConj_mono (merge_init_frame3_to_2 (ab 0))
    (sepConj_mono hJoin304 (sepConj_mono_left _ hJoin672))) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 304#64) 160 ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗ ptsToUninit (ab 0 + 672#64) 32 ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_merge_frame2_full (ab 0) qTail)) ?_
  exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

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

private theorem runSymAddr_47 (pl : LinkPlacement) :
    runSymAddr pl 47 = pl.symAddr LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.publicKeyDeserializeSym := by
  simpa [LinkPlacement.resolveTarget] using MainRun1a.runSymAddr_callee pl
    (d := { sym := 47,
            target := .sym LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout.publicKeyDeserializeSym false,
            addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv }) (by decide)

private theorem runSymAddr_48 (pl : LinkPlacement) :
    runSymAddr pl 48 = pl.atomAddr LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.splitSignedAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 48,
            target := .atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public12split_signedAtomId 0,
            addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_50 (pl : LinkPlacement) :
    runSymAddr pl 50 = pl.atomAddr LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.readBundleClosureAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 50,
            target := .atom LibsignalBinary.Generated.Cli.rNCNvNtCs1I412x8Eqqt_13libsignal_cli6public11read_bundle0B5AtomId 0,
            addend := 0, ccId := 15, stackNeed := 0, flavor := .sysv }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_52 (pl : LinkPlacement) :
    runSymAddr pl 52 = pl.atomAddr LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.splitIdAtom.id := by
  rw [MainRun1a.runSymAddr_callee pl
    (d := { sym := 52,
            target := .atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6public8split_idAtomId 0,
            addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv }) (by decide)]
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

private theorem runSymAddr_38 (pl : LinkPlacement) :
    runSymAddr pl 38 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 38, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_61AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_49 (pl : LinkPlacement) :
    runSymAddr pl 49 = pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 49, target := .atom LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_62AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runSymAddr_51 (pl : LinkPlacement) :
    runSymAddr pl 51 = pl.atomAddr cst16_offa0Atom.id := by
  rw [MainRun1a.runSymAddr_sym pl
    (d := { sym := 51, target := .atom LibsignalBinary.Generated.Cli.cst16_offa0AtomId 0,
            addend := 0 }) (by decide)]
  simp [LinkPlacement.resolveTarget]; rfl

private theorem runArch_symAddr_eq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64} (sym : ProofLib.V4.SymId) :
    (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab).symAddr
      (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) sym = runSymAddr pl sym := rfl

private theorem bupd_forget_1232_48_splitSigned (p w0 w1 w2 w4 w5 : BitVec 64)
    (id : BitVec 32) (pad4 : List (BitVec 8)) (hpad : pad4.length = 4) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU32 (p + 24#64) .full id ∗ ptsTo (p + 28#64) .full pad4 ∗
      ptsToU64 (p + 32#64) .full w4 ∗ ptsToU64 (p + 40#64) .full w5) ⊢
      |==> ptsToUninit p 48 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗
        ptsToU32 (p + 24#64) .full id ∗ ptsTo (p + 28#64) .full pad4 ∗
        (ptsToU64 (p + 32#64) .full w4 ∗ ptsToU64 (p + 40#64) .full w5)) ?_
  refine Entails.trans (sepConj_mono (bupd_forget_u64_3 p (p1 := p + 8#64) (p2 := p + 16#64) w0 w1 w2 (hp1 := rfl) (hp2 := rfl))
    (sepConj_mono (bupd_forget_u32 (p + 24#64) id)
      (sepConj_mono (bupd_forget_bytes (p + 28#64) pad4 hpad)
        (bupd_forget_u64_2 (p + 32#64) (p1 := p + 40#64) w4 w5 (hp1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have hEq : ptsToUninit p 48 =
      ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 4 ∗ ptsToUninit (p + 28#64) 4 ∗ ptsToUninit (p + 32#64) 16 := by
    rw [ptsToUninit_add (addr := p) (m := 24) (n := 24) (by decide),
        ptsToUninit_add (addr := p + 24#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := (p + 24#64) + 4#64) (m := 4) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem bupd_forget_1232_48_readVec (p w0 w1 w2 w3 : BitVec 64) (pad16 : List (BitVec 8))
    (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢
      |==> ptsToUninit p 48 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ∗
        (ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3) ∗
        ptsTo (p + 32#64) .full pad16) ?_
  refine Entails.trans (sepConj_mono (bupd_forget_u64_2 p (p1 := p + 8#64) w0 w1 (hp1 := rfl))
    (sepConj_mono (bupd_forget_u64_2 (p + 16#64) (p1 := p + 24#64) w2 w3
      (hp1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]))
      (bupd_forget_bytes (p + 32#64) pad16 hpad))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have hEq : ptsToUninit p 48 = ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 := by
    rw [ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

private theorem bupd_forget_1232_48_splitId (p w0 w2 w3 : BitVec 64)
    (id : BitVec 32) (pad4 tail16 : List (BitVec 8)) (hpad : pad4.length = 4) (htail : tail16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full id ∗ ptsTo (p + 12#64) .full pad4 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full tail16) ⊢
      |==> ptsToUninit p 48 := by
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full id ∗ ptsTo (p + 12#64) .full pad4 ∗
        (ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3) ∗
        ptsTo (p + 32#64) .full tail16) ?_
  refine Entails.trans (sepConj_mono (bupd_forget_u64 p w0)
    (sepConj_mono (bupd_forget_u32 (p + 8#64) id)
      (sepConj_mono (bupd_forget_bytes (p + 12#64) pad4 hpad)
        (sepConj_mono (bupd_forget_u64_2 (p + 16#64) (p1 := p + 24#64) w2 w3
          (hp1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]))
          (bupd_forget_bytes (p + 32#64) tail16 htail))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have hEq : ptsToUninit p 48 =
      ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 4 ∗ ptsToUninit (p + 12#64) 4 ∗
      ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 := by
    rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 36) (by decide),
        ptsToUninit_add (addr := (p + 8#64) + 4#64) (m := 4) (n := 32) (by decide),
        ptsToUninit_add (addr := ((p + 8#64) + 4#64) + 4#64) (m := 16) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

/-! ## 2. Step 2b-1 (`B97 → B149`): Read `signed-pre-key` & `split_signed` -/

private theorem run_b143_unreadable_spk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (sretPtr storesPtr rPtr lPtr bPtr pathPtr : BitVec 64)
    (rCap lCap bCap pathCap pa3 sa3 : Nat) (qTail : BitVec 128)
    (rName bundleDir lName regBs : List (BitVec 8)) (rDev : BitVec 8) (regId : BitVec 32)
    (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hpath63 : pathCap < 2 ^ 63)
    (hPa22 : mallocPhysCost 22 ≤ pa3) (hSa22 : mallocSlotsCost 22 ≤ sa3)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗
        m.Heap (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22) ∗ F) ⊢ retPost []) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 52 ∗
      ptsToU32 (ab 0 + 356#64) .full regId ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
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
      ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
      ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
      ptsToUninit (ab 0 + 1256#64) 24 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
      InitFrame2Gap (ab 0) ∗
      RawHeapBuf m.Block pathCap pathPtr ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      m.Heap pa3 sa3 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 143
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 bPtr, Val.int .w64 pathPtr, Val.int .w64 (-1#64),
         Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have hro65 := Entails.trans (hrm_ro_65 hctx) (extract_unreadable_slices pl)
  refine Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl hro65)) ?_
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
  have hAllocOk := rust_alloc_in_runtime_ctx (onExit := onExit) m pa3 sa3 hpl.hrm.runtime hrt hm
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [22#64, 1#64]) (abi := rdlAllocSpec m.Heap m.Block pa3 sa3 m.mallocStackNeed)
      4 4 2 (by dsimp only [rdlAllocSpec]; omega) hAllocOk (runSymAddr_4 pl) (by decide) rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [rdlAllocSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa3 sa3 ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨by decide, by decide, by decide, by decide, hPa22, hSa22⟩ Entails.rfl)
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
  -- Enter `B144`: copy 22 B `"unreadable bundle file"` (`sym=30`), store `22` at `ab 0 + 368`, jump to `B145`.
  have hSplitBuf : ptsToUninit bufPtr 22 ⊢ ptsToUninit bufPtr 16 ∗ ptsToUninit (bufPtr + 16#64) 6 :=
    Entails.of_eq (ptsToUninit_add (addr := bufPtr) (m := 16) (n := 6) (by decide))
  have hSplit360 : ptsToUninit (ab 0 + 360#64) 24 ⊢
      ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToUninit (ab 0 + 368#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 360#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := (ab 0 + 360#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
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
    _ ⊢ ptsToUninit bufPtr 22 ∗ ptsToUninit (ab 0 + 360#64) 24 ∗
        (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
            (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
          ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
            ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8)) ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplitBuf (sepConj_mono hSplit360 (sepConj_mono_left _ hRO65Words))) ?_
  prog_enter
  v5_ipm_do (prog_steps 13)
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
  have hForg1232 : (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
      ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
      ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
      ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
          ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 1232#64) _ _ _))
      (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
    rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  -- Shared continuation at `B147` (`-1 + 1 == 0` -> `B158` -> `finish_b297_ok`).
  have hAfterB147 :
      (ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToU64 (ab 0 + 368#64) .full 22#64 ∗
        ptsToUninit (ab 0 + 376#64) 8 ∗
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
        SpeDetached6 m.Block (speTagBaseWord + 1#64) 22#64 bufPtr 22#64
          (pl.atomAddr cst4_offcAtom.id) 4#64 ∗
        RawHeapBuf m.Block rCap rPtr ∗ RawHeapBuf m.Block bCap bPtr ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        m.Heap (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22) ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 147
          [Val.int .w64 22#64, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
           Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr, Val.int .w64 (-1#64),
           Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
           Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16),
           Val.int .w64 9223372036854775809#64] := by
    dsimp only [runWpBlock]; prog_enter
    v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    simp only [show ((-1#64 : BitVec 64) + 1#64 == 0#64) = true by decide, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    rw [runArch_symAddr_eq, runSymAddr_31]
    have hForgMid : (ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToU64 (ab 0 + 368#64) .full 22#64 ∗
        ptsToUninit (ab 0 + 376#64) 8 ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToUninit (ab 0 + 392#64) 8 ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
        ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 304#64) 104 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 356#64) .full regId ∗ ptsToU64 (ab 0 + 368#64) .full 22#64 ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 368#64) 22#64)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _)
                  (bupd_forget_u32 (ab 0 + 432#64) _))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hEq1 : ptsToUninit (ab 0 + 304#64) 104 =
          ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToUninit (ab 0 + 356#64) 4 ∗
          ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToUninit (ab 0 + 368#64) 8 ∗
          ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 52) (n := 52) (by decide),
            ptsToUninit_add (addr := (ab 0 + 304#64) + 52#64) (m := 4) (n := 48) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 304#64) + 52#64) + 4#64) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 304#64) + 52#64) + 4#64) + 8#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 304#64) + 52#64) + 4#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := (((((ab 0 + 304#64) + 52#64) + 4#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := ((((((ab 0 + 304#64) + 52#64) + 4#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hEq2 : ptsToUninit (ab 0 + 424#64) 16 =
          ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hEq1, hEq2]; sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToU64 (ab 0 + 368#64) .full 22#64 ∗
          ptsToUninit (ab 0 + 376#64) 8 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
          ptsToUninit (ab 0 + 436#64) 4) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForgMid) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 297 (by decide) _) ?_
    exact Entails.trans (by sep_perm)
      (finish_b297_ok m storesPtr sretPtr rPtr lPtr bPtr rCap lCap bCap qTail
        _ _ _ _ _ _ _ _ _ _ _
        (speTagBaseWord + 1#64) 22#64 bufPtr 22#64 (pl.atomAddr cst4_offcAtom.id) 4#64
        rName lName rDev st (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22) F
        hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hr63 hlLe hl63 hlNe hb63
        (by
          refine ⟨rfl, by decide, by decide, rfl, ?_, by decide, by decide, by decide, by decide, rfl, rfl⟩
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
        hRet)
  -- Step `B145`: check `pathCap == 0` (`B146` spills `bufPtr` at `ab 0 + 392`, frees `pathPtr`, reloads `392`).
  prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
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
            ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
            ptsToUninit (ab 0 + 1256#64) 24) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232
        (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
          (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _))) (bupd_merge _ _)))) ?_
    refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 147 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ ptsToU128 (runSymAddr pl 30) .discarded w128_65 ∗
          ptsToU64 (runSymAddr pl 30 + 14#64) .discarded w64_65) ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hAfterB147))
  · have hNe : (BitVec.ofNat 64 pathCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
    refine pure_l fun hpPtrNe => ?_
    prog_enter; v5_ipm_do (prog_steps 14)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗
          m.Heap (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22) ∗ _) ?_
    refine run_call_dealloc m pathPtr pathCap (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22) _
      hpl_d hrt hm (by omega) hpPtrNe rfl ?_
    dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo bufPtr .full ((leBytes128 w128_65).take 14) ∗
          ptsTo (bufPtr + 14#64) .full (leBytes64 w64_65) ∗ m.Block bufPtr 22) ∗
          ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
            ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
            ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
            ptsToUninit (ab 0 + 1256#64) 24) ∗
          ptsToU64 (ab 0 + 392#64) .full (-1#64) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono hPackSpe (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232
        (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 392#64) (-1#64))
          (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
            (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _))) (bupd_merge _ _)))
        (bupd_merge _ _)))) ?_
    refine @bupd_elim_mid _ _ _ _ (elimBupd_runWpBlock_of_head_ok 147 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ ptsToU128 (runSymAddr pl 30) .discarded w128_65 ∗
          ptsToU64 (runSymAddr pl 30 + 14#64) .discarded w64_65) ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) (Entails.trans (by sep_perm) hAfterB147))

private theorem sroa_split_signed_err (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (w1 >>> 32) w1
      (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32 >>> 24))
      (BitVec.zeroExtend 64 (w3.truncate 32))
      w0 w4 w5 (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32))
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8))
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (w2 >>> 56)))
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 32 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 24 + i < 32 by omega, show 24 + i < 64 by omega,
      show 32 + (24 + i) < 64 by omega, show 56 + i = 32 + (24 + i) by omega]

/-- `Call::Init` Step 2b-1 (`B97 → B149`): reads `signed-pre-key`, calls `split_signed`,
unwinds on error via `finish_b297_ok`/`finish_b295_ok`, or reaches `B149`. -/
theorem run_b97_to_b149_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr storesPtr rPtr lPtr bPtr : BitVec 64)
    (rCap lCap bCap pa2 sa2 physFloor slotsFloor : Nat) (qTail : BitVec 128) (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs : List (BitVec 8)) (rDev : BitVec 8) (regId : BitVec 32)
    (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hru : readU32LE regBs = some regId) (hreg4 : regBs.length = 4)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64) (hbBnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (2 * mallocPhysCost 14) ≤ pa2)
    (hSaIn : PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (2 * mallocSlotsCost 14) ≤ sa2)
    (hPaFl : physFloor ≤ pa2 - (PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (2 * mallocPhysCost 14)))
    (hSaFl : slotsFloor ≤ sa2 - (PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (2 * mallocSlotsCost 14)))
    (hErr :
      (bundleReadFileOpt tree.entries bundleDir spkFileBytes = none ∨
        ∃ spkFile, bundleReadFileOpt tree.entries bundleDir spkFileBytes = some spkFile ∧
          splitSigned spkFile = none) →
      ∀ pa sa, physFloor ≤ pa → slotsFloor ≤ sa →
        (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa ∗ F) ⊢ retPost [])
    (hB149 :
      ∀ (spkFile spkKeyRaw spkSig : List (BitVec 8)) (spkId : BitVec 32)
        (sCap : Nat) (sPtr : BitVec 64) (pa3 sa3 : Nat),
        bundleReadFileOpt tree.entries bundleDir spkFileBytes = some spkFile →
        splitSigned spkFile = some (spkId, spkKeyRaw, spkSig) →
        spkFile.length ≤ sCap → sCap < 2 ^ 63 → sPtr ≠ 0#64 → sPtr.toNat + sCap ≤ 2 ^ 64 →
        pa2 - (PATH_PHYS + IO_CALL_PHYS + 2 * mallocPhysCost 14) ≤ pa3 →
        sa2 - (PATH_SLOTS + IO_CALL_SLOTS + 2 * mallocSlotsCost 14) ≤ sa3 →
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 52 ∗
          ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToUninit (ab 0 + 376#64) 8 ∗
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
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1240#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToU32 (ab 0 + 1256#64) .full spkId ∗
          (∃ₛ pad4 : List (BitVec 8), ⌜pad4.length = 4⌝ ∗ ptsTo (ab 0 + 1260#64) .full pad4) ∗
          ptsToU64 (ab 0 + 1264#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 1272#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
          InitFrame2Gap (ab 0) ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa3 sa3 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 149
            [Val.int .w64 (BitVec.zeroExtend 64 spkId), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
             Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr,
             Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length), Val.int .w64 (sPtr + 4#64),
             Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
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
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hAbAl := hAb.2.2.1
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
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
  have hPa22 : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa2 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hPaIn
  have hSa22 : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa2 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hSaIn
  have hPa14 : PATH_PHYS + IO_CALL_PHYS + 2 * mallocPhysCost 14 ≤ pa2 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hPaIn
  have hSa14 : PATH_SLOTS + IO_CALL_SLOTS + 2 * mallocSlotsCost 14 ≤ sa2 :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hSaIn
  have hPaFl22 : physFloor ≤ pa2 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) :=
    Nat.le_trans hPaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_left _ _) _) _)
  have hSaFl22 : slotsFloor ≤ sa2 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) :=
    Nat.le_trans hSaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_left _ _) _) _)
  have hPaFl14 : physFloor ≤ pa2 - (PATH_PHYS + IO_CALL_PHYS + 2 * mallocPhysCost 14) :=
    Nat.le_trans hPaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_right _ _) _) _)
  have hSaFl14 : slotsFloor ≤ sa2 - (PATH_SLOTS + IO_CALL_SLOTS + 2 * mallocSlotsCost 14) :=
    Nat.le_trans hSaFl (Nat.sub_le_sub_left (Nat.add_le_add_left (Nat.le_max_right _ _) _) _)
  -- Rewrite `ptsTo rPtr .full regBs` as `ptsToU32 rPtr .full regId` so `B97` loads `regId`.
  have hRegEq : ptsTo rPtr .full regBs = ptsToU32 rPtr .full regId := by
    rcases regBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hreg4
    simp [readU32LE] at hru; subst hru; exact ptsTo_reg4_eq rPtr b0 b1 b2 b3
  have hro61 := extract_ro_pts_bnd (hrm_ro_61 hctx)
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (pers_pair Entails.rfl hro61) (Entails.of_eq (AtomSep.sepConj_comm _ _)))) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_l fun h61Bnd => ?_)
  have h61Bytes : lanon_003f00a79e91920624d59726495b7b90_61Atom.bytes = spkFileBytes := by decide
  rw [h61Bytes] at h61Bnd ⊢
  have hSplit304 : ptsToUninit (ab 0 + 304#64) 80 ⊢
      ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToUninit (ab 0 + 356#64) 4 ∗ ptsToUninit (ab 0 + 360#64) 24 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 52) (n := 28) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 52#64) (m := 4) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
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
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 304#64) 80 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 5968#64) 48 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit304 (sepConj_mono hSplit1232 (sepConj_mono_left _ hSplit5968))) ?_
  rw [hRegEq]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 12)
  -- Call `stores::path` (`sym=26, cc=15`) for `"signed-pre-key"`.
  have hDirLen : bundleDir.length + 1 + spkFileBytes.length ≤ 8192 := by
    have := hbv.2.2.1.1; dsimp only [spkFileBytes] at *; omega
  have hPathStk : (storesPathSpec m (ab 0 + 1232#64) bPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .full .discarded
      bundleDir spkFileBytes pa2 sa2).stackNeed ≤ maxCallee := by
    dsimp only [storesPathSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hPathOk := deps.path_ok (ab 0 + 1232#64) bPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .full .discarded
    bundleDir spkFileBytes pa2 sa2
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, bPtr, BitVec.ofNat 64 bundleDir.length,
              pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id, 14#64])
      (abi := storesPathSpec m (ab 0 + 1232#64) bPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .full .discarded
        bundleDir spkFileBytes pa2 sa2)
      26 15 5 hPathStk hPathOk (runSymAddr_26 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq, runSymAddr_38]; rfl)
      rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [storesPathSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 24 ∗ ptsTo bPtr .full bundleDir ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .discarded spkFileBytes ∗
        m.Heap pa2 sa2) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, by decide, by omega, by omega, h61Bnd, hDirLen, mri3_a_le_add3 hPa22, mri3_a_le_add3 hSa22⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_61Atom.id) .discarded spkFileBytes ∗ _)
    (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (ab 0 + 1232#64) .full (pathBytes bundleDir spkFileBytes) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (rustVecU8Own_open_slice m.Block (ab 0 + 1232#64) .full (pathBytes bundleDir spkFileBytes))) ?_
  refine sepExists_l fun pathCap => sepExists_l fun pathPtr =>
    pure_l fun ⟨_, hpathLe, hpath63, hpathNe, _, hpathSlBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  v5_ipm_do (prog_steps 9)
  -- Call `io::read_file` (`sym=27, cc=2`) for `"signed-pre-key"`.
  set paP := pa2 - PATH_PHYS
  set saP := sa2 - PATH_SLOTS
  have hReadStk : (readFileBundleSpec m (ab 0 + 5968#64) pathPtr dqFs .full tree
      bundleDir spkFileBytes paP saP).stackNeed ≤ maxCallee := by
    dsimp only [readFileBundleSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  have hReadOk := read_file_bundle_sym_ok (onExit := onExit) m (ab 0 + 5968#64) pathPtr dqFs .full tree
    bundleDir spkFileBytes paP saP hpl.io (hrm_to_io hctx) hm
  refine Entails.trans ?_
    (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (sretPtr := ab 0 + 5968#64)
      (xs := [pathPtr, BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length])
      (abi := readFileBundleSpec m (ab 0 + 5968#64) pathPtr dqFs .full tree
        bundleDir spkFileBytes paP saP)
      27 2 2 hReadStk hReadOk (runSymAddr_27 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]; rfl)
      rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [readFileBundleSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 5968#64) 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
        ptsTo pathPtr .full (pathBytes bundleDir spkFileBytes) ∗ m.Heap paP saP) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, h5968Nz, h5968Al, h5968Bnd, hpathSlBnd, hbv.2.2.1, mri3_b_le_sub_add3 hPa22, mri3_b_le_sub_add3 hSa22⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine pull_fourth_r ?_
  cases hspkRead : bundleReadFileOpt tree.entries bundleDir spkFileBytes with
  | none =>
    refine sepExists_l fun pa3 => sepExists_l fun sa3 => pure_l fun ⟨hpa3, hsa3⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir spkFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir spkFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir spkFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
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
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 143 (by decide) _) ?_
    rw [← hRegEq]
    exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
      (run_b143_unreadable_spk_ok m sretPtr storesPtr rPtr lPtr bPtr pathPtr
        rCap lCap bCap pathCap pa3 sa3 qTail rName bundleDir lName regBs rDev regId ik st
        (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl hctx hrt hm hAbBnd hsret hStack hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe hpath63
        (mri3_c_le_of_add3_sub2 hPa22 hpa3) (mri3_c_le_of_add3_sub2 hSa22 hsa3)
        (Entails.trans (by sep_perm)
          (hErr (Or.inl hspkRead) (pa3 - mallocPhysCost 22) (sa3 - mallocSlotsCost 22)
            (mri3_fl_of_sub2 hPaFl22 hpa3) (mri3_fl_of_sub2 hSaFl22 hsa3))))
  | some spkFile =>
    refine sepExists_l fun sCap => sepExists_l fun sPtr =>
      sepExists_l fun pa3 => sepExists_l fun sa3 =>
      pure_l fun ⟨_, _, hpa3, hsa3, hsLe, hs63, hsNe, hsBnd⟩ => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo pathPtr .full (pathBytes bundleDir spkFileBytes) ∗
          VecU8Tail m.Block pathCap pathPtr .full (pathBytes bundleDir spkFileBytes)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (bupd_vecTail_to_raw m.Block pathCap pathPtr (pathBytes bundleDir spkFileBytes) hpathLe hpathNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
    v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
    dsimp only [wpOps]; prog_term
    have hsCapNeM1 : (BitVec.ofNat 64 sCap + 1#64 == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl] at hNat; omega
    simp only [hsCapNeM1, Bool.false_eq_true, ↓reduceIte]
    rw [← hRegEq]
    -- Enter `B98`: load `sPtr, spkFile.length`, store `sCap` at `ab 0 + 368`, jump to `B145`.
    have hSplit360 : ptsToUninit (ab 0 + 360#64) 24 ⊢
        ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToUninit (ab 0 + 368#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 360#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := (ab 0 + 360#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 360#64) 24 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit360) ?_
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
        ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
        ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
        ptsToUninit (ab 0 + 1256#64) 24) ⊢ |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
            ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
            ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 1232#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hForg5968 : (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 5976#64) .full sPtr ∗
        ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 spkFile.length) ∗
        ptsToUninit (ab 0 + 5992#64) 24) ⊢ |==> ptsToUninit (ab 0 + 5968#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 sCap) ∗
            ptsToU64 (ab 0 + 5976#64) .full sPtr ∗
            ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 spkFile.length)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_3 (ab 0 + 5968#64) _ _ _))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      rw [ptsToUninit_add (addr := ab 0 + 5968#64) (m := 24) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    -- Shared continuation at `B147 → B148 (split_signed) → B159 (err) | B149 (ok)`.
    have hB147Ok :
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToUninit (ab 0 + 360#64) 8 ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToUninit (ab 0 + 376#64) 8 ∗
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
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa3 sa3 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 147
            [Val.int .w64 (BitVec.ofNat 64 spkFile.length), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
             Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr, Val.int .w64 (BitVec.ofNat 64 sCap),
             Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16),
             Val.int .w64 18446744073709551614#64] := by
      dsimp only [runWpBlock]; prog_enter
      v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
      simp only [hsCapNeM1, Bool.false_eq_true, ↓reduceIte]
      -- Enter `B148`: store `sPtr` at `ab 0 + 360`, call `split_signed` (`sym=48, cc=8`).
      prog_enter; v5_ipm_do (prog_steps 5)
      have hSplitOk := split_signed_atom_ok (onExit := onExit) m (ab 0 + 1232#64) sPtr .full spkFile pa3 sa3
        hpl.parse hpl_d (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm
      have hSplitStk : (splitSignedSpec m (ab 0 + 1232#64) sPtr .full spkFile pa3 sa3).stackNeed ≤ maxCallee := by
        dsimp only [splitSignedSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
      refine Entails.trans ?_
        (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (xs := [ab 0 + 1232#64, sPtr, BitVec.ofNat 64 spkFile.length])
          (abi := splitSignedSpec m (ab 0 + 1232#64) sPtr .full spkFile pa3 sa3)
          48 8 3 hSplitStk hSplitOk (runSymAddr_48 pl) (by decide) rfl rfl
          (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [splitSignedSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo sPtr .full spkFile ∗ m.Heap pa3 sa3) ∗ _) ?_
      refine sepConj_mono (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt hsLe hs63, h1232Bnd, by omega, mri3_c_le_of_add3_sub2 hPa14 hpa3, mri3_c_le_of_add3_sub2 hSa14 hsa3⟩ Entails.rfl)
        (AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_)
      dsimp only [runWpOps, SplitSignedResultOwn]
      cases hss : LibsignalBinary.Proofs.Cli.ParseDefs.splitSigned spkFile with
      | none =>
        dsimp only
        refine Entails.trans (by sep_perm :
          _ ⊢ Protocol.DefsLayout.SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
        refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
          sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
          pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1256#64) .full w3]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
          refine beq_false_of_ne ?_; intro h; apply hw0Ne2
          show w0 = 0xfffffffffffffffe#64; bv_omega
        simp only [hw0Add2, Bool.not_false, ↓reduceIte]
        -- Enter `B159`: load `1260 (w3 >>> 32)`, `1264 (w4)`, `1272 (w5)`, jump to `B295`.
        prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
        have hForg1232E : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
            ptsToU64 (ab 0 + 1248#64) .full w2 ∗
            ptsToU32 (ab 0 + 1256#64) .full (w3.truncate 32) ∗
            ptsToU32 (ab 0 + 1260#64) .full ((w3 >>> 32).truncate 32) ∗
            ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ⊢
            |==> ptsToUninit (ab 0 + 1232#64) 48 := by
          have hJoin := (MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1256#64) .full w3).symm
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
          refine Entails.trans (by rw [← hJoin]; sep_perm :
            _ ⊢ ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
                ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
                ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ?_
          exact bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5
        have hForgMidE : (ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToUninit (ab 0 + 376#64) 8 ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToUninit (ab 0 + 392#64) 8 ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
            ptsToUninit (ab 0 + 436#64) 4) ⊢
            |==> (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 376#64) 32 ∗
                  ptsToUninit (ab 0 + 424#64) 16) := by
          refine Entails.trans (by sep_perm :
            _ ⊢ (ptsToU32 (ab 0 + 356#64) .full regId ∗
                ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
                ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
                ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _)))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                  (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _))))))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
          have hE1 : ptsToUninit (ab 0 + 304#64) 56 = ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
            rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 52) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hE2 : ptsToUninit (ab 0 + 376#64) 32 =
              ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
              ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
            rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 24) (by decide),
                ptsToUninit_add (addr := (ab 0 + 376#64) + 8#64) (m := 8) (n := 16) (by decide),
                ptsToUninit_add (addr := ((ab 0 + 376#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hE3 : ptsToUninit (ab 0 + 424#64) 16 =
              ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
            rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
                ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hE1, hE2, hE3]; sep_perm
        refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
          _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
                ptsToU64 (ab 0 + 1248#64) .full w2 ∗
                ptsToU32 (ab 0 + 1256#64) .full (w3.truncate 32) ∗
                ptsToU32 (ab 0 + 1260#64) .full ((w3 >>> 32).truncate 32) ∗
                ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
              (ptsToUninit (ab 0 + 304#64) 52 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
                ptsToUninit (ab 0 + 376#64) 8 ∗
                ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
                ptsToUninit (ab 0 + 392#64) 8 ∗
                ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
                ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗
                ptsToUninit (ab 0 + 436#64) 4) ∗
              (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
              (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
              (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (sepConj_mono hForg1232E
            (Entails.trans (sepConj_mono hForgMidE
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                  (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
                (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
        refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 295 (by decide) _) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
        exact Entails.trans (by sep_perm)
          (finish_b295_ok m storesPtr sretPtr sPtr rPtr lPtr bPtr sCap rCap lCap bCap qTail
            _ _ _ _ _ _ _ _ _ _ _ w0 w1 w2 w3 w4 w5 rName lName rDev st
            (pa3 - 2 * mallocPhysCost 14) (sa3 - 2 * mallocSlotsCost 14)
            (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
            hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hs63 hr63 hlLe hl63 hlNe hb63
            (sroa_split_signed_err w0 w1 w2 w3 w4 w5)
            (Entails.trans (by sep_perm)
              (hErr (Or.inr ⟨spkFile, hspkRead, hss⟩)
                (pa3 - 2 * mallocPhysCost 14) (sa3 - 2 * mallocSlotsCost 14) (mri3_fl_of_sub2 hPaFl14 hpa3) (mri3_fl_of_sub2 hSaFl14 hsa3))))
      | some res =>
        rcases res with ⟨spkId, spkKeyRaw, spkSig⟩
        dsimp only
        refine Entails.trans (by sep_perm :
          _ ⊢ (∃ₛ pad4 : List (BitVec 8),
              ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
              ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 1232#64 + 8#64) .full (sPtr + 4#64) ∗
              ptsToU64 (ab 0 + 1232#64 + 16#64) .full (BitVec.ofNat 64 spkKeyRaw.length) ∗
              ptsToU32 (ab 0 + 1232#64 + 24#64) .full spkId ∗
              ptsTo (ab 0 + 1232#64 + 28#64) .full pad4 ∗
              ptsToU64 (ab 0 + 1232#64 + 32#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 1232#64 + 40#64) .full 64#64) ∗ _) ?_
        refine sepExists_l fun pad4 => pure_l fun ⟨_, hpad4⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        have hPadWrap : ptsTo (ab 0 + 1260#64) .full pad4 ⊢
            ∃ₛ pad4' : List (BitVec 8), ⌜pad4'.length = 4⌝ ∗ ptsTo (ab 0 + 1260#64) .full pad4' :=
          Entails.trans (pure_sepConj_intro_left hpad4 Entails.rfl)
            (AtomSep.sepExists_intro (fun pad4' => ⌜pad4'.length = 4⌝ ∗ ptsTo (ab 0 + 1260#64) .full pad4') pad4)
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (ab 0 + 1260#64) .full pad4 ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hPadWrap) ?_
        exact Entails.trans (by dsimp only [Val.encodeLE]; rw [← BitVec.add_assoc sPtr]; sep_perm)
          (hB149 spkFile spkKeyRaw spkSig spkId sCap sPtr
            (pa3 - 2 * mallocPhysCost 14) (sa3 - 2 * mallocSlotsCost 14)
            hspkRead hss hsLe hs63 hsNe hsBnd (mri3_sub_add3_le_sub hpa3) (mri3_sub_add3_le_sub hsa3))
    -- Enter `B145` for `some spkFile`: free `pathPtr` if `pathCap ≠ 0`, jump to `hB147Ok`.
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    have hpath64 : pathCap < 2 ^ 64 := Nat.lt_trans hpath63 (by decide)
    by_cases hp0 : pathCap = 0
    · subst hp0
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      rw [rawHeapBuf_zero]
      refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 0) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 sCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full sPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 spkFile.length) ∗
              ptsToUninit (ab 0 + 5992#64) 24)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hForg1232 hForg5968) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 147 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hB147Ok
    · have hNe : (BitVec.ofNat 64 pathCap == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpath64] at hNat; exact hp0 hNat
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pathCap pathPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block pathPtr hp0))) ?_
      refine pure_l fun hpPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 14)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit pathPtr pathCap ∗ m.Block pathPtr pathCap ∗ m.Heap pa3 sa3 ∗ _) ?_
      refine run_call_dealloc m pathPtr pathCap pa3 sa3 _ hpl_d hrt hm (by omega) hpPtrNe rfl ?_
      dsimp only [runWpOps]; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full (BitVec.ofNat 64 pathCap) ∗
              ptsToU64 (ab 0 + 1240#64) .full pathPtr ∗
              ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 (pathBytes bundleDir spkFileBytes).length) ∗
              ptsToUninit (ab 0 + 1256#64) 24) ∗
            (ptsToU64 (ab 0 + 5968#64) .full (BitVec.ofNat 64 sCap) ∗
              ptsToU64 (ab 0 + 5976#64) .full sPtr ∗
              ptsToU64 (ab 0 + 5984#64) .full (BitVec.ofNat 64 spkFile.length) ∗
              ptsToUninit (ab 0 + 5992#64) 24) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 sCap)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg1232
          (Entails.trans (sepConj_mono hForg5968 (bupd_forget_u64 (ab 0 + 392#64) (BitVec.ofNat 64 sCap))) (bupd_merge _ _)))
          (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 147 (by decide) _) ?_
      exact Entails.trans (by sep_perm) hB147Ok

/-! ## 3. Universal Copy-Tag SROA Witness & Stage 2b-2 (`B149 → B150 → B151 → B152`) -/

private theorem mask56_bit3 : ∀ j : Fin 64, (0x00ffffffffffffff#64 : BitVec 64)[j.1] = decide (j.1 < 56) := by decide

/-- For any copy-tag `SignalProtocolError` (where `SpeDetached6` is independent of `w1..w5`),
there always exist `w1..w5` satisfying `SroaSpeV5` for arbitrary SROA register inputs. -/
theorem sroaSpeV5_exists_any (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 : BitVec 64) :
    ∃ w1 w2 w3 w4 w5 : BitVec 64,
      SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 v12 w1 w2 w3 w4 w5 := by
  let w1 : BitVec 64 := BitVec.zeroExtend 64 (v9.truncate 32) ||| (v23 <<< 32)
  let w2 : BitVec 64 := (v27 &&& 0x00ffffffffffffff#64) ||| (v16 <<< 56)
  let w3 : BitVec 64 :=
    BitVec.zeroExtend 64 (v22.truncate 8) |||
    (BitVec.zeroExtend 64 (v15.truncate 24) <<< 8) |||
    (BitVec.zeroExtend 64 (v14.truncate 24) <<< 32) |||
    (v28 <<< 56)
  refine ⟨w1, w2, w3, v11, v13, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [w1, hi, show i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h4 : 32 + i - 32 = i := by omega
    simp [w1, hi, h1, h2, h4]; rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have m56 := mask56_bit3 ⟨i, hi⟩
    by_cases h56 : i < 56
    · simp [w2, hi, m56, h56]
    · simp [w2, hi, m56, h56]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 56 + i < 64 := by omega
    have m56 := mask56_bit3 ⟨56 + i, h1⟩
    have h2 : ¬ (56 + i < 56) := by omega
    have h4 : 56 + i - 56 = i := by omega
    simp [w2, hi, h1, m56, h2, h4]; rfl
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [w3, hi, show i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 8 + i < 64 := by omega
    have h2 : ¬ (8 + i < 8) := by omega
    have h4 : 8 + i - 8 = i := by omega
    have h5 : 8 + i < 32 := by omega
    have h6 : 8 + i < 56 := by omega
    simp [w3, hi, h1, h2, h4, h5, h6]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 8) := by omega
    have h3 : ¬ (32 + i < 32) := by omega
    have h4 : ¬ (32 + i - 8 < 24) := by omega
    have h6 : 32 + i - 32 = i := by omega
    have h7 : 32 + i < 56 := by omega
    simp [w3, hi, h1, h2, h3, h4, h6, h7]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : 56 + i < 64 := by omega
    have h2 : ¬ (56 + i < 8) := by omega
    have h3 : ¬ (56 + i < 32) := by omega
    have h4 : ¬ (56 + i < 56) := by omega
    have h5 : ¬ (56 + i - 8 < 24) := by omega
    have h6 : ¬ (56 + i - 32 < 24) := by omega
    have h8 : 56 + i - 56 = i := by omega
    simp [w3, hi, h1, h2, h3, h4, h5, h6, h8]; rfl

private theorem sroa_read_closure_err (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (w1 >>> 32) (BitVec.zeroExtend 64 (w1.truncate 32))
      (w3 >>> 56) w3
      w0 w4 w5 (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32))
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8))
      (BitVec.zeroExtend 64 ((w2 >>> 56).truncate 32))
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 32 + i < 64 by omega]

private theorem sroa_b189_err (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (BitVec.zeroExtend 64 ((w1 >>> 32).truncate 32)) w1
      (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32 >>> 24))
      (BitVec.zeroExtend 64 (w3.truncate 32))
      w0 w4 w5 (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32))
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8))
      (BitVec.zeroExtend 64 ((w2 >>> 56).truncate 32))
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 32 + i < 64 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 24 + i < 32 by omega, show 24 + i < 64 by omega,
      show 32 + (24 + i) < 64 by omega, show 56 + i = 32 + (24 + i) by omega]

private theorem sroa_b223_err (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    SroaSpeV5 w2 (BitVec.zeroExtend 64 ((w1 >>> 32).truncate 32)) (BitVec.zeroExtend 64 (w1.truncate 32))
      (w3 >>> 56) w3 w0 w4 w5 (w3 >>> 32)
      (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8)) (w2 >>> 56)
      w0 w1 w2 w3 w4 w5 := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show 8 + i < 32 by omega, show 8 + i < 64 by omega]

/-- `Call::Init` Step 2b-2a (`B149 → B150`): calls `read_bundle` closure for `"kyber-pre-key"`,
unwinds via `B179 → finish_b295_ok` on error, or reaches `B150`. -/
theorem run_b149_to_b150_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr storesPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (sCap rCap lCap bCap pa3 sa3 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId : BitVec 32) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hbBnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa3)
    (hSaIn : PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa3)
    (hPaFl : physFloor ≤ pa3 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22))
    (hSaFl : slotsFloor ≤ sa3 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hErr :
      bundleReadFileOpt tree.entries bundleDir kpkFileBytes = none →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB150 :
      ∀ (kpkFile : List (BitVec 8)) (kCap : Nat) (kPtr : BitVec 64) (pa4 sa4 : Nat),
        bundleReadFileOpt tree.entries bundleDir kpkFileBytes = some kpkFile →
        kpkFile.length ≤ kCap → kCap < 2 ^ 63 → kPtr ≠ 0#64 → kPtr.toNat + kCap ≤ 2 ^ 64 →
        pa3 - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa4 →
        sa3 - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa4 →
        (ctx ∗ ptsToUninit (ab 0 + 304#64) 40 ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 1248#64) .full kPtr ∗
          ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 kpkFile.length) ∗
          (∃ₛ pad16 : List (BitVec 8), ⌜pad16.length = 16⌝ ∗ ptsTo (ab 0 + 1264#64) .full pad16) ∗
          ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
          InitFrame2Gap (ab 0) ∗
          ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa4 sa4 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 150
            [Val.int .w64 (BitVec.ofNat 64 kpkFile.length), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
             Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr, Val.int .w64 kPtr,
             Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length), Val.int .w64 64#64,
             Val.int .w64 (BitVec.ofNat 64 kCap), Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 52 ∗
      ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 1240#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToU32 (ab 0 + 1256#64) .full spkId ∗
      (∃ₛ pad4 : List (BitVec 8), ⌜pad4.length = 4⌝ ∗ ptsTo (ab 0 + 1260#64) .full pad4) ∗
      ptsToU64 (ab 0 + 1264#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 1272#64) .full 64#64 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
      InitFrame2Gap (ab 0) ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa3 sa3 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 149
        [Val.int .w64 (BitVec.zeroExtend 64 spkId), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr,
         Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length), Val.int .w64 (sPtr + 4#64),
         Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hro62 := extract_ro_pts_bnd (hrm_ro_62 hctx)
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (pers_pair Entails.rfl hro62) (Entails.of_eq (AtomSep.sepConj_comm _ _)))) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_l fun h62Bnd => ?_)
  have h62Bytes : lanon_003f00a79e91920624d59726495b7b90_62Atom.bytes = kpkFileBytes := by decide
  rw [h62Bytes] at h62Bnd ⊢
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pad4 : List (BitVec 8), ⌜pad4.length = 4⌝ ∗ ptsTo (ab 0 + 1260#64) .full pad4) ∗ _) ?_
  refine sepExists_l fun pad4 => pure_l fun hpad4 => ?_
  have hSplit304 : ptsToUninit (ab 0 + 304#64) 52 ⊢
      ptsToUninit (ab 0 + 304#64) 40 ∗ ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 4 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 40) (n := 12) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 40#64) (m := 8) (n := 4) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 304#64) 52 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit304) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 20)
  -- Forget `1232..1280` (`splitSigned` result) before calling `read_bundle` closure (`sym=50, cc=15`).
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 1240#64) .full (sPtr + 4#64) ∗
        ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToU32 (ab 0 + 1256#64) .full spkId ∗
        ptsTo (ab 0 + 1260#64) .full pad4 ∗
        ptsToU64 (ab 0 + 1264#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 1272#64) .full 64#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (by
      have h := bupd_forget_1232_48_splitSigned (ab 0 + 1232#64) resultOkNeg2Word (sPtr + 4#64)
        (BitVec.ofNat 64 spkKeyRaw.length) (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) 64#64
        spkId pad4 hpad4
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
      exact Entails.trans (by rw [← BitVec.add_assoc sPtr]; sep_perm) h)) ?_
  refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
  have hRbOk := read_bundle_closure_atom_ok (onExit := onExit) m deps (ab 0 + 1232#64) bPtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .full .discarded dqFs tree
    bundleDir kpkFileBytes pa3 sa3 hpl.io hpl.parse hpl_d (hrm_to_io hctx)
    (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_parse hctx) hrt hm
  have hRbStk : (readBundleClosureSpec m (ab 0 + 1232#64) bPtr
      (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .full .discarded dqFs tree
      bundleDir kpkFileBytes pa3 sa3).stackNeed ≤ maxCallee := by
    dsimp only [readBundleClosureSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  refine Entails.trans ?_
    (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, bPtr, BitVec.ofNat 64 bundleDir.length,
              pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id, 13#64])
      (abi := readBundleClosureSpec m (ab 0 + 1232#64) bPtr
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .full .discarded dqFs tree
        bundleDir kpkFileBytes pa3 sa3)
      50 15 5 hRbStk hRbOk (runSymAddr_50 pl) (by decide)
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq, runSymAddr_49]; rfl)
      rfl (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [readBundleClosureSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo bPtr .full bundleDir ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .discarded kpkFileBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa3 sa3) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, by decide, h1232Bnd, by omega, h62Bnd, hbv.2.2.2.1, hPaIn, hSaIn⟩ Entails.rfl)
    (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps]
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
  refine sepExists_l fun pa4 => sepExists_l fun sa4 => pure_l fun ⟨hpa4, hsa4⟩ => ?_
  dsimp only [Protocol.DefsLayout.ResultNeg2AnyErrOwn]
  cases hkpkRead : bundleReadFileOpt tree.entries bundleDir kpkFileBytes with
  | none =>
    dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ Protocol.DefsLayout.SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
    refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
      sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
      pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h; apply hw0Ne2
      show w0 = 0xfffffffffffffffe#64; bv_omega
    simp only [hw0Add2, Bool.not_false, ↓reduceIte]
    -- Enter `B179`: load `1264 (w4)`, `1272 (w5)`, jump to `B295`.
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    have hForgMid : (ptsToUninit (ab 0 + 304#64) 40 ∗
        ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 376#64) 32 ∗
              ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 344#64) _)
          (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 392#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))))
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hE1 : ptsToUninit (ab 0 + 304#64) 56 =
          ptsToUninit (ab 0 + 304#64) 40 ∗ ptsToUninit (ab 0 + 344#64) 8 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 40) (n := 16) (by decide),
            ptsToUninit_add (addr := (ab 0 + 304#64) + 40#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 304#64) + 40#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE2 : ptsToUninit (ab 0 + 376#64) 32 =
          ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 ∗
          ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := (ab 0 + 376#64) + 8#64) (m := 8) (n := 16) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 376#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE3 : ptsToUninit (ab 0 + 424#64) 16 =
          ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hE1, hE2, hE3]; sep_perm
    refine Entails.trans (by dsimp only [Val.encodeLE]; rw [← BitVec.add_assoc sPtr]; sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
            ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
            ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
          (ptsToUninit (ab 0 + 304#64) 40 ∗
            ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
          (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5)
        (Entails.trans (sepConj_mono hForgMid
          (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
              (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
            (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 295 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .discarded kpkFileBytes) ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
    exact Entails.trans (by sep_perm)
      (finish_b295_ok m storesPtr sretPtr sPtr rPtr lPtr bPtr sCap rCap lCap bCap qTail
        _ _ _ _ _ _ _ _ _ _ _ w0 w1 w2 w3 w4 w5 rName lName rDev st pa4 sa4
        (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hs63 hr63 hlLe hl63 hlNe hb63
        (sroa_read_closure_err w0 w1 w2 w3 w4 w5)
        (Entails.trans (by sep_perm) (hErr hkpkRead pa4 sa4 (Nat.le_trans hPaFl hpa4) (Nat.le_trans hSaFl hsa4))))
  | some kpkFile =>
    dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad16 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          RustVecU8Own m.Block (ab 0 + 1232#64 + 8#64) .full kpkFile ∗
          ptsTo (ab 0 + 1232#64 + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
    refine sepExists_l fun pad16 => pure_l fun ⟨_, _, hpad16⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ RustVecU8Own m.Block (ab 0 + 1240#64) .full kpkFile ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (rustVecU8Own_open_slice m.Block (ab 0 + 1240#64) .full kpkFile)) ?_
    refine sepExists_l fun kCap => sepExists_l fun kPtr =>
      pure_l fun ⟨_, hkLe, hk63, hkNe, hkBnd, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    have hPadWrap : ptsTo (ab 0 + 1264#64) .full pad16 ⊢
        ∃ₛ pad16' : List (BitVec 8), ⌜pad16'.length = 16⌝ ∗ ptsTo (ab 0 + 1264#64) .full pad16' :=
      Entails.trans (pure_sepConj_intro_left hpad16 Entails.rfl)
        (AtomSep.sepExists_intro (fun pad16' => ⌜pad16'.length = 16⌝ ∗ ptsTo (ab 0 + 1264#64) .full pad16') pad16)
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1264#64) .full pad16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hPadWrap) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_62Atom.id) .discarded kpkFileBytes ∗ _)
      (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
    exact Entails.trans (by dsimp only [Val.encodeLE]; rw [← BitVec.add_assoc sPtr]; sep_perm)
      (hB150 kpkFile kCap kPtr pa4 sa4 hkpkRead hkLe hk63 hkNe hkBnd hpa4 hsa4)

/-- `Call::Init` Step 2b-2b (`B150 → B151 → B152`): calls `split_signed` on `kpkFile`,
then `read_bundle` closure for `"one-time-pre-key"`, unwinding via `B189/B190 → finish_b292_ok`
on error, or reaching `B152`. -/
theorem run_b150_to_b152_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pa4 sa4 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw kpkFile : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId : BitVec 32) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hkLe : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hkNe : kPtr ≠ 0#64) (hkBnd : kPtr.toNat + kCap ≤ 2 ^ 64)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hbBnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : 2 * mallocPhysCost 14 + PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ pa4)
    (hSaIn : 2 * mallocSlotsCost 14 + PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ sa4)
    (hPaFl : physFloor ≤ pa4 - (2 * mallocPhysCost 14 + PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22))
    (hSaFl : slotsFloor ≤ sa4 - (2 * mallocSlotsCost 14 + PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22))
    (hErr :
      (splitSigned kpkFile = none ∨
        ((∃ kpkId kpkKeyRaw kpkSig, splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig)) ∧
          bundleReadFileOpt tree.entries bundleDir opkFileBytes = none)) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB152 :
      ∀ (kpkKeyRaw kpkSig opkFile : List (BitVec 8)) (kpkId : BitVec 32)
        (oCap : Nat) (oPtr : BitVec 64) (pa5 sa5 : Nat),
        splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig) →
        bundleReadFileOpt tree.entries bundleDir opkFileBytes = some opkFile →
        opkFile.length ≤ oCap → oCap < 2 ^ 63 → oPtr ≠ 0#64 → oPtr.toNat + oCap ≤ 2 ^ 64 →
        pa4 - (2 * mallocPhysCost 14 + PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa5 →
        sa4 - (2 * mallocSlotsCost 14 + PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa5 →
        (ctx ∗
          ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
          ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗
          ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa5 sa5 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 152
            [Val.int .w64 (BitVec.ofNat 64 oCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
             Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (BitVec.ofNat 64 opkFile.length),
             Val.int .w64 kPtr, Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId), Val.int .w64 64#64,
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16), Val.int .w64 oPtr]) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 40 ∗
      ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
      ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 1248#64) .full kPtr ∗
      ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 kpkFile.length) ∗
      (∃ₛ pad16 : List (BitVec 8), ⌜pad16.length = 16⌝ ∗ ptsTo (ab 0 + 1264#64) .full pad16) ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗
      InitFrame2Gap (ab 0) ∗
      ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa4 sa4 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 150
        [Val.int .w64 (BitVec.ofNat 64 kpkFile.length), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 bPtr, Val.int .w64 kPtr,
         Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length), Val.int .w64 64#64,
         Val.int .w64 (BitVec.ofNat 64 kCap), Val.int .w64 (BitVec.ofNat 64 bundleDir.length),
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pad16 : List (BitVec 8), ⌜pad16.length = 16⌝ ∗ ptsTo (ab 0 + 1264#64) .full pad16) ∗ _) ?_
  refine sepExists_l fun pad16 => pure_l fun hpad16 => ?_
  have hSplit304 : ptsToUninit (ab 0 + 304#64) 40 ⊢
      ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 8 ∗
      ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToUninit (ab 0 + 328#64) 8 ∗ ptsToUninit (ab 0 + 336#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := (ab 0 + 304#64) + 8#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 304#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 304#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 304#64) 40 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit304) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 8)
  -- Forget `1232..1280` (`readVec` result) before calling `split_signed` (`sym=48, cc=8`).
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 1248#64) .full kPtr ∗
        ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 kpkFile.length) ∗
        ptsTo (ab 0 + 1264#64) .full pad16) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (by
      have h := bupd_forget_1232_48_readVec (ab 0 + 1232#64) resultOkNeg2Word
        (BitVec.ofNat 64 kCap) kPtr (BitVec.ofNat 64 kpkFile.length) pad16 hpad16
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
  refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
  have hSplitOk := split_signed_atom_ok (onExit := onExit) m (ab 0 + 1232#64) kPtr .full kpkFile pa4 sa4
    hpl.parse hpl_d (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm
  have hSplitStk : (splitSignedSpec m (ab 0 + 1232#64) kPtr .full kpkFile pa4 sa4).stackNeed ≤ maxCallee := by
    dsimp only [splitSignedSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
  refine Entails.trans ?_
    (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
      (xs := [ab 0 + 1232#64, kPtr, BitVec.ofNat 64 kpkFile.length])
      (abi := splitSignedSpec m (ab 0 + 1232#64) kPtr .full kpkFile pa4 sa4)
      48 8 3 hSplitStk hSplitOk (runSymAddr_48 pl) (by decide) rfl rfl
      (fun _ => rfl) (fun _ _ => rfl))
  dsimp only [splitSignedSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo kPtr .full kpkFile ∗ m.Heap pa4 sa4) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt hkLe hk63, h1232Bnd, by omega, mri3_a_le_of_add4 hPaIn, mri3_a_le_of_add4 hSaIn⟩ Entails.rfl)
    (AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps, SplitSignedResultOwn]
  cases hkss : LibsignalBinary.Proofs.Cli.ParseDefs.splitSigned kpkFile with
  | none =>
    dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ Protocol.DefsLayout.SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
    refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
      sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
      pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1256#64) .full w3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h; apply hw0Ne2
      show w0 = 0xfffffffffffffffe#64; bv_omega
    simp only [hw0Add2, Bool.not_false, ↓reduceIte]
    -- Enter `B189`: load `1260, 1264, 1272, 336 (kCap)`, overwrite `392` with `v22`, jump to `B292`.
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    have hForg1232E : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
        ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU32 (ab 0 + 1256#64) .full (w3.truncate 32) ∗
        ptsToU32 (ab 0 + 1260#64) .full ((w3 >>> 32).truncate 32) ∗
        ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      have hJoin := (MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1256#64) .full w3).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
      refine Entails.trans (by rw [← hJoin]; sep_perm :
        _ ⊢ ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
            ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
            ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ?_
      exact bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5
    have hForgMid : (ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 8 ∗
        ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
        ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
        |==> (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 376#64) 16 ∗
              ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
              ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length)) ∗
            (ptsToU32 (ab 0 + 356#64) .full regId ∗
              ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
              ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
              ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32))) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 328#64) _ _ _)
          (Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                  (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
          (bupd_merge _ _)))
        (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
      have hE1 : ptsToUninit (ab 0 + 304#64) 56 =
          ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 8 ∗
          ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToUninit (ab 0 + 328#64) 24 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 8) (n := 48) (by decide),
            ptsToUninit_add (addr := (ab 0 + 304#64) + 8#64) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 304#64) + 8#64) + 8#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 304#64) + 8#64) + 8#64) + 8#64) (m := 24) (n := 8) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 304#64) + 8#64) + 8#64) + 8#64) + 24#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE2 : ptsToUninit (ab 0 + 376#64) 16 =
          ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hE3 : ptsToUninit (ab 0 + 424#64) 16 =
          ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
            ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hE1, hE2, hE3]; sep_perm
    refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
            ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU32 (ab 0 + 1256#64) .full (w3.truncate 32) ∗
            ptsToU32 (ab 0 + 1260#64) .full ((w3 >>> 32).truncate 32) ∗
            ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
          (ptsToUninit (ab 0 + 304#64) 8 ∗ ptsToUninit (ab 0 + 312#64) 8 ∗
            ptsToUninit (ab 0 + 320#64) 8 ∗ ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
            ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
          (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
          (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
          (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
          (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232E
        (Entails.trans (sepConj_mono hForgMid
          (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
              (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
    exact Entails.trans (by dsimp only [Val.as64]; sep_perm)
      (finish_b292_ok m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail
        w2 (BitVec.zeroExtend 64 ((w1 >>> 32).truncate 32)) w1
        (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32 >>> 24))
        (BitVec.zeroExtend 64 (w3.truncate 32))
        w0 w4 w5 (BitVec.zeroExtend 64 ((w3 >>> 32).truncate 32))
        (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8))
        (BitVec.zeroExtend 64 ((w2 >>> 56).truncate 32))
        w0 w1 w2 w3 w4 w5 rName lName rDev st
        (pa4 - 2 * mallocPhysCost 14) (sa4 - 2 * mallocSlotsCost 14)
        (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hk63 hs63 hr63 hlLe hl63 hlNe hb63
        (sroa_b189_err w0 w1 w2 w3 w4 w5)
        (Entails.trans (by sep_perm)
          (hErr (Or.inl hkss) (pa4 - 2 * mallocPhysCost 14) (sa4 - 2 * mallocSlotsCost 14)
            (mri3_fl_of_sub_add4 hPaFl) (mri3_fl_of_sub_add4 hSaFl))))
  | some res =>
    rcases res with ⟨kpkId, kpkKeyRaw, kpkSig⟩
    dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad4 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4⌝ ∗
          ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 1232#64 + 16#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU32 (ab 0 + 1232#64 + 24#64) .full kpkId ∗
          ptsTo (ab 0 + 1232#64 + 28#64) .full pad4 ∗
          ptsToU64 (ab 0 + 1232#64 + 32#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 1232#64 + 40#64) .full 64#64) ∗ _) ?_
    refine sepExists_l fun pad4 => pure_l fun ⟨_, hpad4⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    -- Enter `B151`: store `kpkKeyRaw.length` at 312, `kPtr+4` at 320, `kpkSigPtr` at 304,
    -- call `read_bundle` closure for `"one-time-pre-key"` (`sym=50, cc=15`).
    have hroA0 := extract_ro_pts_bnd (hrm_ro_a0 hctx)
    refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (pers_pair Entails.rfl hroA0) (Entails.of_eq (AtomSep.sepConj_comm _ _)))) ?_
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) (pure_l fun ha0Bnd => ?_)
    have ha0Bytes : cst16_offa0Atom.bytes = opkFileBytes := by decide
    rw [ha0Bytes] at ha0Bnd ⊢
    prog_enter; v5_ipm_do (prog_steps 19)
    refine Entails.trans (by rw [← BitVec.add_assoc kPtr]; sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 1240#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU32 (ab 0 + 1256#64) .full kpkId ∗
          ptsTo (ab 0 + 1260#64) .full pad4 ∗
          ptsToU64 (ab 0 + 1264#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 1272#64) .full 64#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (by
        have h := bupd_forget_1232_48_splitSigned (ab 0 + 1232#64) resultOkNeg2Word (kPtr + 4#64)
          (BitVec.ofNat 64 kpkKeyRaw.length) (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) 64#64
          kpkId pad4 hpad4
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
        exact Entails.trans (by rw [← BitVec.add_assoc kPtr]; sep_perm) h)) ?_
    refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
    set pa4' := pa4 - 2 * mallocPhysCost 14
    set sa4' := sa4 - 2 * mallocSlotsCost 14
    have hRbOk := read_bundle_closure_atom_ok (onExit := onExit) m deps (ab 0 + 1232#64) bPtr
      (pl.atomAddr cst16_offa0Atom.id) .full .discarded dqFs tree bundleDir opkFileBytes pa4' sa4'
      hpl.io hpl.parse hpl_d (hrm_to_io hctx)
      (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_parse hctx) hrt hm
    have hRbStk : (readBundleClosureSpec m (ab 0 + 1232#64) bPtr
        (pl.atomAddr cst16_offa0Atom.id) .full .discarded dqFs tree bundleDir opkFileBytes pa4' sa4').stackNeed ≤ maxCallee := by
      dsimp only [readBundleClosureSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
    refine Entails.trans ?_
      (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [ab 0 + 1232#64, bPtr, BitVec.ofNat 64 bundleDir.length,
                pl.atomAddr cst16_offa0Atom.id, 16#64])
        (abi := readBundleClosureSpec m (ab 0 + 1232#64) bPtr
          (pl.atomAddr cst16_offa0Atom.id) .full .discarded dqFs tree bundleDir opkFileBytes pa4' sa4')
        50 15 5 hRbStk hRbOk (runSymAddr_50 pl) (by decide)
        (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet, runArch_symAddr_eq, runSymAddr_51]; rfl)
        rfl (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [readBundleClosureSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo bPtr .full bundleDir ∗
          ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded opkFileBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa4' sa4') ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, rfl, by decide, h1232Bnd, by omega, ha0Bnd, hbv.2.2.2.2, mri3_bcd_le_sub_of_add4 hPaIn, mri3_bcd_le_sub_of_add4 hSaIn⟩ Entails.rfl)
      (AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps]
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) ?_
    refine sepExists_l fun pa5 => sepExists_l fun sa5 => pure_l fun ⟨hpa5, hsa5⟩ => ?_
    dsimp only [Protocol.DefsLayout.ResultNeg2AnyErrOwn]
    cases hopkRead : bundleReadFileOpt tree.entries bundleDir opkFileBytes with
    | none =>
      dsimp only
      refine Entails.trans (by sep_perm :
        _ ⊢ Protocol.DefsLayout.SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
      refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
        sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
        pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h; apply hw0Ne2
        show w0 = 0xfffffffffffffffe#64; bv_omega
      simp only [hw0Add2, Bool.not_false, ↓reduceIte]
      -- Enter `B190`: load `1264, 1272, 336 (kCap)`, overwrite `392` with `v22`, jump to `B292`.
      prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
      have hForgMid2 : (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
          |==> (ptsToUninit (ab 0 + 304#64) 56 ∗ ptsToUninit (ab 0 + 376#64) 16 ∗
                ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
                ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
                ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
                ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length)) ∗
              (ptsToU32 (ab 0 + 356#64) .full regId ∗
                ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
                ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
                ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
                ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32))) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (sepConj_mono (bupd_forget_u64_6 (ab 0 + 304#64) _ _ _ _ _ _)
            (Entails.trans (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 384#64) _)
                  (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _)
                    (sepConj_mono (bupd_forget_u64 (ab 0 + 424#64) _) (bupd_forget_u32 (ab 0 + 432#64) _))))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))))
            (bupd_merge _ _)))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        have hE1 : ptsToUninit (ab 0 + 304#64) 56 =
            ptsToUninit (ab 0 + 304#64) 48 ∗ ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
          rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 48) (n := 8) (by decide),
              ptsToUninit_add (addr := (ab 0 + 304#64) + 48#64) (m := 4) (n := 4) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hE2 : ptsToUninit (ab 0 + 376#64) 16 =
            ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 384#64) 8 := by
          rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 8) (n := 8) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hE3 : ptsToUninit (ab 0 + 424#64) 16 =
            ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
          rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide),
              ptsToUninit_add (addr := (ab 0 + 424#64) + 8#64) (m := 4) (n := 4) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hE1, hE2, hE3]; sep_perm
      refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; rw [← BitVec.add_assoc kPtr, ← BitVec.add_assoc sPtr]; sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
              ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
              ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
            (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
              ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
              ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
              ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
              ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
              ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
              ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
              ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
            (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
            (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
            (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono (bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5)
          (Entails.trans (sepConj_mono hForgMid2
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                  (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
                (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ (ctx ∗ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded opkFileBytes) ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
      exact Entails.trans (by sep_perm)
        (finish_b292_ok m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap qTail
          _ _ _ _ _ _ _ _ _ _ _ w0 w1 w2 w3 w4 w5 rName lName rDev st pa5 sa5
          (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hpl_d hctx_d hrt hm hAbBnd hsret (by omega) hk63 hs63 hr63 hlLe hl63 hlNe hb63
          (sroa_read_closure_err w0 w1 w2 w3 w4 w5)
          (Entails.trans (by sep_perm)
            (hErr (Or.inr ⟨⟨kpkId, kpkKeyRaw, kpkSig, hkss⟩, hopkRead⟩) pa5 sa5 (mri3_fl_of_sub4_step hPaFl hpa5) (mri3_fl_of_sub4_step hSaFl hsa5))))
    | some opkFile =>
      dsimp only
      refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ pad16 : List (BitVec 8),
            ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
            ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
            RustVecU8Own m.Block (ab 0 + 1232#64 + 8#64) .full opkFile ∗
            ptsTo (ab 0 + 1232#64 + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
      refine sepExists_l fun pad16 => pure_l fun ⟨_, _, hpad16⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine Entails.trans (by sep_perm :
        _ ⊢ RustVecU8Own m.Block (ab 0 + 1240#64) .full opkFile ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (rustVecU8Own_open_slice m.Block (ab 0 + 1240#64) .full opkFile)) ?_
      refine sepExists_l fun oCap => sepExists_l fun oPtr =>
        pure_l fun ⟨_, hoLe, ho63, hoNe, hoBnd, _⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 1240#64) .full (BitVec.ofNat 64 oCap) ∗
            ptsToU64 (ab 0 + 1248#64) .full oPtr ∗
            ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 opkFile.length) ∗
            ptsTo (ab 0 + 1264#64) .full pad16) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (by
          have h := bupd_forget_1232_48_readVec (ab 0 + 1232#64) resultOkNeg2Word
            (BitVec.ofNat 64 oCap) oPtr (BitVec.ofNat 64 opkFile.length) pad16 hpad16
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 152 (by decide) _) ?_
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsTo (pl.atomAddr cst16_offa0Atom.id) .discarded opkFileBytes ∗ _)
        (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
      exact Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; rw [← BitVec.add_assoc kPtr, ← BitVec.add_assoc sPtr]; sep_perm)
        (hB152 kpkKeyRaw kpkSig opkFile kpkId oCap oPtr pa5 sa5 hkss hopkRead
          hoLe ho63 hoNe hoBnd (mri3_sub_add4_of_step hpa5) (mri3_sub_add4_of_step hsa5))

/-! ## 4. Stage 2b-3: Optional One-Time Pre-Key (`B152 → B228`) -/

private theorem ptsTo_pk32_split (p : BitVec 64) (pk : PublicKey)
    (_hbnd : (p + 1#64).toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt (p + 1#64) .full pk ⊢
      ∃ₛ (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8) (w9 : BitVec 32) (h13 : BitVec 16)
          (q15 q23 : BitVec 64) (b31 : BitVec 8),
        ⌜pk.bytes.toList = [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++
            leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31]⌝ ∗
        ptsTo (p + 1#64) .full [b0, b1, b2] ∗
        ptsToU32 (p + 4#64) .full (ofLe32 b3 b4 b5 b6) ∗
        ptsToU8 (p + 8#64) .full b7 ∗
        ptsToU8 (p + 9#64) .full b8 ∗
        ptsToU32 (p + 10#64) .full w9 ∗
        ptsToU16 (p + 14#64) .full h13 ∗
        ptsToU64 (p + 16#64) .full q15 ∗
        ptsToU64 (p + 24#64) .full q23 ∗
        ptsToU8 (p + 32#64) .full b31 := by
  rcases pk with ⟨⟨xs, hlen⟩⟩
  rcases xs with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  let w9 : BitVec 32 := ofLe32 b9 b10 b11 b12
  let h13 : BitVec 16 := word16OfBytesLE [b13, b14] 0
  let q15 : BitVec 64 := word64OfBytesLE [b15, b16, b17, b18, b19, b20, b21, b22] 0
  let q23 : BitVec 64 := word64OfBytesLE [b23, b24, b25, b26, b27, b28, b29, b30] 0
  have hw3 : leBytes32 (ofLe32 b3 b4 b5 b6) = [b3, b4, b5, b6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)
  have hw9 : leBytes32 w9 = [b9, b10, b11, b12] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b9, b10, b11, b12]) (off := 0) (by simp)
  have hh13 : leBytes16 h13 = [b13, b14] :=
    AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [b13, b14]) (off := 0) (by simp)
  have hq15 : leBytes64 q15 = [b15, b16, b17, b18, b19, b20, b21, b22] :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b15, b16, b17, b18, b19, b20, b21, b22]) (off := 0) (by simp)
  have hq23 : leBytes64 q23 = [b23, b24, b25, b26, b27, b28, b29, b30] :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [b23, b24, b25, b26, b27, b28, b29, b30]) (off := 0) (by simp)
  have hEq : (⟨⟨[b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31], by rfl⟩⟩ : PublicKey).bytes.toList =
      [b0, b1, b2, b3, b4, b5, b6] ++ [b7] ++ [b8] ++
      leBytes32 w9 ++ leBytes16 h13 ++ leBytes64 q15 ++ leBytes64 q23 ++ [b31] := by
    change [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31] = _
    rw [hw9, hh13, hq15, hq23]; rfl
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b0)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b1)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b2)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b3)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b4)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b5)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b6)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b7)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b8)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ w9)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ h13)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ q15)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ q23)
  refine Entails.trans ?_ (AtomSep.sepExists_intro _ b31)
  refine pure_sepConj_intro_left hEq ?_
  dsimp only [PublicKeyAt, List.Vector.toList]
  refine AtomSep.pure_sepConj_elim_left fun _ => ?_
  change ptsTo (p + 1#64) .full ([b0, b1, b2] ++ ([b3, b4, b5, b6] ++ ([b7] ++ ([b8] ++
    ([b9, b10, b11, b12] ++ ([b13, b14] ++ ([b15, b16, b17, b18, b19, b20, b21, b22] ++
      ([b23, b24, b25, b26, b27, b28, b29, b30] ++ [b31])))))))) ⊢ _
  rw [ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp),
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [ptsToU32, ptsToU16, ptsToU64, ptsToU8]
  rw [hw3, hw9, hh13, hq15, hq23]
  exact Entails.rfl

private theorem ptsTo_overlap3_4 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    (ptsTo p .full [b0, b1, b2] ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) =
      (ptsToU32 p .full (ofLe32 b0 b1 b2 b3) ∗ ptsTo (p + 4#64) .full [b4, b5, b6]) := by
  have hw3 : leBytes32 (ofLe32 b3 b4 b5 b6) = [b3, b4, b5, b6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)
  have hw0 : leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [hw3, hw0]
  have hL : ptsTo p .full ([b0, b1, b2] ++ [b3, b4, b5, b6]) =
      ptsTo p .full [b0, b1, b2] ∗ ptsTo (p + 3#64) .full [b3, b4, b5, b6] := by
    simpa [List.length_cons, List.length_nil] using
      ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)
  have hR : ptsTo p .full ([b0, b1, b2, b3] ++ [b4, b5, b6]) =
      ptsTo p .full [b0, b1, b2, b3] ∗ ptsTo (p + 4#64) .full [b4, b5, b6] := by
    simpa [List.length_cons, List.length_nil] using
      ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)
  rw [← hL, ← hR]; rfl

private theorem ptsTo_join3_4 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    (ptsTo p .full [b0, b1, b2] ∗ ptsToU32 (p + 3#64) .full (ofLe32 b3 b4 b5 b6)) =
      ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] := by
  have hw3 : leBytes32 (ofLe32 b3 b4 b5 b6) = [b3, b4, b5, b6] :=
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)
  dsimp only [ptsToU32]; rw [hw3]
  simpa [List.length_cons, List.length_nil] using
    (ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)).symm

private theorem bupd_forget_1232_48_pkOk (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 : BitVec 8)
    (w9 : BitVec 32) (h13 : BitVec 16) (q15 q23 : BitVec 64) (b31 : BitVec 8)
    (pad7 : List (BitVec 8)) (hpad7 : pad7.length = 7) :
    (ptsToU8 p .full 0#8 ∗ ptsToU32 (p + 1#64) .full (ofLe32 b0 b1 b2 b3) ∗
      ptsTo (p + 5#64) .full [b4, b5, b6] ∗ ptsToU8 (p + 8#64) .full b7 ∗
      ptsToU8 (p + 9#64) .full b8 ∗ ptsToU32 (p + 10#64) .full w9 ∗
      ptsToU16 (p + 14#64) .full h13 ∗ ptsToU64 (p + 16#64) .full q15 ∗
      ptsToU64 (p + 24#64) .full q23 ∗ ptsToU8 (p + 32#64) .full b31 ∗
      ptsTo (p + 33#64) .full pad7 ∗ ptsToUninit (p + 40#64) 8) ⊢
      |==> ptsToUninit p 48 := by
  refine Entails.trans (sepConj_mono (bupd_forget_bytes p [0#8] rfl)
    (sepConj_mono (bupd_forget_u32 (p + 1#64) _)
      (sepConj_mono (bupd_forget_bytes (p + 5#64) [b4, b5, b6] rfl)
        (sepConj_mono (bupd_forget_bytes (p + 8#64) [b7] rfl)
          (sepConj_mono (bupd_forget_bytes (p + 9#64) [b8] rfl)
            (sepConj_mono (bupd_forget_u32 (p + 10#64) w9)
              (sepConj_mono (bupd_forget_bytes (p + 14#64) (leBytes16 h13) rfl)
                (sepConj_mono (bupd_forget_u64 (p + 16#64) q15)
                  (sepConj_mono (bupd_forget_u64 (p + 24#64) q23)
                    (sepConj_mono (bupd_forget_bytes (p + 32#64) [b31] rfl)
                      (sepConj_mono (bupd_forget_bytes (p + 33#64) pad7 hpad7)
                        (AtomSep.bupd_intro _)))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  have hEq : ptsToUninit p 48 =
      ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 4 ∗ ptsToUninit (p + 5#64) 3 ∗
      ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 4 ∗
      ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 8 ∗
      ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 7 ∗ ptsToUninit (p + 40#64) 8 := by
    rw [ptsToUninit_add (addr := p) (m := 1) (n := 47) (by decide),
        ptsToUninit_add (addr := p + 1#64) (m := 4) (n := 43) (by decide),
        ptsToUninit_add (addr := (p + 1#64) + 4#64) (m := 3) (n := 40) (by decide),
        ptsToUninit_add (addr := ((p + 1#64) + 4#64) + 3#64) (m := 1) (n := 39) (by decide),
        ptsToUninit_add (addr := (((p + 1#64) + 4#64) + 3#64) + 1#64) (m := 1) (n := 38) (by decide),
        ptsToUninit_add (addr := ((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) (m := 4) (n := 34) (by decide),
        ptsToUninit_add (addr := (((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) + 4#64) (m := 2) (n := 32) (by decide),
        ptsToUninit_add (addr := ((((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) + 4#64) + 2#64) (m := 8) (n := 24) (by decide),
        ptsToUninit_add (addr := (((((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := ((((((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) (m := 1) (n := 15) (by decide),
        ptsToUninit_add (addr := (((((((((p + 1#64) + 4#64) + 3#64) + 1#64) + 1#64) + 4#64) + 2#64) + 8#64) + 8#64) + 1#64) (m := 7) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

/-- `B225`: packs deserialized `opkPk` from `ab 0 + 1232..1272` into `OpkHold (ab 0) (some opkId) (some opkPk)`
and jumps to `B226`. -/
private theorem run_b225_pack_opk_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (storesPtr sretPtr : BitVec 64) (lCap oLen spkKeyLen oCap : Nat)
    (kpkId opkId : BitVec 32) (ik16 : BitVec 64) (opkPk : PublicKey)
    (pad7 : List (BitVec 8)) (F : SepProp)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hpad7 : pad7.length = 7)
    (hB226 :
      (OpkHold (ab 0) (some opkId) (some opkPk) ∗
        ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 1232#64) 48 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 226
          [Val.int .w64 (BitVec.ofNat 64 oCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
           Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (BitVec.ofNat 64 oLen),
           Val.int .w64 (BitVec.ofNat 64 spkKeyLen), Val.int .w64 (BitVec.zeroExtend 64 kpkId),
           Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64, Val.int .w64 ik16]) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToU32 (ab 0 + 284#64) .full opkId ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗ PublicKeyAt (ab 0 + 1233#64) .full opkPk ∗
      ptsTo (ab 0 + 1265#64) .full pad7 ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 225
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 oLen), Val.int .w64 (BitVec.ofNat 64 spkKeyLen),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId), Val.int .w64 (ab 0 + 896#64),
         Val.int .w64 64#64, Val.int .w64 ik16] := by
  have h1233Bnd : ((ab 0 + 1232#64) + 1#64).toNat + 32 ≤ 2 ^ 64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [BitVec.toNat_add, show (1233#64 : BitVec 64).toNat = 1233 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have hSplitPk := ptsTo_pk32_split (ab 0 + 1232#64) opkPk h1233Bnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hSplitPk
  refine Entails.trans (by sep_perm : _ ⊢ PublicKeyAt (ab 0 + 1233#64) .full opkPk ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplitPk) ?_
  refine sepExists_l fun b0 => sepExists_l fun b1 => sepExists_l fun b2 => sepExists_l fun b3 =>
    sepExists_l fun b4 => sepExists_l fun b5 => sepExists_l fun b6 => sepExists_l fun b7 =>
    sepExists_l fun b8 => sepExists_l fun w9 => sepExists_l fun h13 => sepExists_l fun q15 =>
    sepExists_l fun q23 => sepExists_l fun b31 => pure_l fun hPkEq => ?_
  have hSplit224 : ptsToUninit (ab 0 + 224#64) 16 ⊢
      ptsToUninit (ab 0 + 224#64) 4 ∗ ptsToUninit (ab 0 + 228#64) 4 ∗ ptsToUninit (ab 0 + 232#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 224#64) (m := 4) (n := 12) (by decide),
          ptsToUninit_add (addr := (ab 0 + 224#64) + 4#64) (m := 4) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit544 : ptsToUninit (ab 0 + 544#64) 9 ⊢
      ptsToUninit (ab 0 + 544#64) 8 ∗ ptsToUninit (ab 0 + 552#64) 1 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 544#64) (m := 8) (n := 1) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit952 : ptsToUninit (ab 0 + 952#64) 7 ⊢
      ptsToUninit (ab 0 + 952#64) 4 ∗ ptsToUninit (ab 0 + 956#64) 3 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 952#64) (m := 4) (n := 3) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hSplit984 : ptsToUninit (ab 0 + 984#64) 6 ⊢
      ptsToUninit (ab 0 + 984#64) 4 ∗ ptsToUninit (ab 0 + 988#64) 2 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 984#64) (m := 4) (n := 2) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 544#64) 9 ∗
        ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit224 (sepConj_mono hSplit544 (sepConj_mono hSplit952 (sepConj_mono_left _ hSplit984)))) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 7)
  have hOv34 := ptsTo_overlap3_4 (ab 0 + 1233#64) b0 b1 b2 b3 b4 b5 b6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hOv34
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (ab 0 + 1233#64) .full [b0, b1, b2] ∗
        ptsToU32 (ab 0 + 1236#64) .full (ofLe32 b3 b4 b5 b6)) ∗ _) ?_
  rw [hOv34]
  v5_ipm_do (prog_steps 21)
  have hTr0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (ofLe32 b0 b1 b2 b3)) = ofLe32 b0 b1 b2 b3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr3 : BitVec.truncate 32 (BitVec.zeroExtend 64 (ofLe32 b3 b4 b5 b6)) = ofLe32 b3 b4 b5 b6 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr9 : BitVec.truncate 32 (BitVec.zeroExtend 64 w9) = w9 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr13 : BitVec.truncate 16 (BitVec.zeroExtend 64 h13) = h13 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr7 : BitVec.truncate 32 (BitVec.zeroExtend 64 b7) = BitVec.zeroExtend 32 b7 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr8 : BitVec.truncate 32 (BitVec.zeroExtend 64 b8) = BitVec.zeroExtend 32 b8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hTr31 : BitVec.truncate 8 (BitVec.zeroExtend 64 b31) = b31 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hPrep7 : (ptsToU32 (ab 0 + 952#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (ab 0 + 956#64) 3) ⊢
      |==> (ptsTo (ab 0 + 952#64) .full [b0, b1, b2] ∗ ptsToUninit (ab 0 + 955#64) 4) := by
    have hw0 : leBytes32 (ofLe32 b0 b1 b2 b3) = [b0, b1, b2, b3] :=
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)
    have h := bupd_prep_overlap7 (ab 0 + 952#64) (bs4 := [b0, b1, b2, b3]) rfl
    simp only [List.take, BitVec.add_assoc, BitVec.reduceAdd] at h
    dsimp only [ptsToU32]; rw [hw0]; exact h
  have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
  refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [hAsInt32]; sep_perm :
    _ ⊢ (ptsToU32 (ab 0 + 952#64) .full (ofLe32 b0 b1 b2 b3) ∗ ptsToUninit (ab 0 + 956#64) 3) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hPrep7) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpOps_of_pureThenBupd _ _ (by decide)) ?_
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hJoin7 := ptsTo_join3_4 (ab 0 + 952#64) b0 b1 b2 b3 b4 b5 b6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin7
  have hForg1232 := bupd_forget_1232_48_pkOk (ab 0 + 1232#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 w9 h13 q15 q23 b31 pad7 hpad7
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hForg1232
  have hPackOpk : (ptsToU32 (ab 0 + 224#64) .full (b8.zeroExtend 32) ∗
      ptsToU32 (ab 0 + 228#64) .full (b7.zeroExtend 32) ∗ ptsToU64 (ab 0 + 232#64) .full q15 ∗
      ptsToU32 (ab 0 + 284#64) .full opkId ∗ ptsToU64 (ab 0 + 544#64) .full q23 ∗
      ptsToU8 (ab 0 + 552#64) .full b31 ∗
      ptsTo (ab 0 + 952#64) .full [b0, b1, b2, b3, b4, b5, b6] ∗
      ptsToU32 (ab 0 + 984#64) .full w9 ∗ ptsToU16 (ab 0 + 988#64) .full h13) ⊢
      OpkHold (ab 0) (some opkId) (some opkPk) := by
    dsimp only [OpkHold]
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b0)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b1)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b2)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b3)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b4)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b5)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b6)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b7)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b8)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ w9)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ h13)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ q15)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ q23)
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ b31)
    exact pure_sepConj_intro_left hPkEq Entails.rfl
  have hAsInt16 : ∀ v : BitVec 16, Val.asInt W.w16 (Val.int W.w16 v) = v := fun _ => rfl
  have hAsInt8 : ∀ v : BitVec 8, Val.asInt W.w8 (Val.int W.w8 v) = v := fun _ => rfl
  refine Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; simp only [hAsInt32, hAsInt16, hAsInt8, hTr7, hTr8]; sep_perm :
    _ ⊢ ((ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
          (ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗ ptsToU32 (ab 0 + 1233#64) .full (ofLe32 b0 b1 b2 b3) ∗
            ptsTo (ab 0 + 1237#64) .full [b4, b5, b6] ∗ ptsToU8 (ab 0 + 1240#64) .full b7 ∗
            ptsToU8 (ab 0 + 1241#64) .full b8 ∗ ptsToU32 (ab 0 + 1242#64) .full w9 ∗
            ptsToU16 (ab 0 + 1246#64) .full h13 ∗ ptsToU64 (ab 0 + 1248#64) .full q15 ∗
            ptsToU64 (ab 0 + 1256#64) .full q23 ∗ ptsToU8 (ab 0 + 1264#64) .full b31 ∗
            ptsTo (ab 0 + 1265#64) .full pad7 ∗ ptsToUninit (ab 0 + 1272#64) 8)) ∗
        (ptsToU32 (ab 0 + 224#64) .full (b8.zeroExtend 32) ∗
          ptsToU32 (ab 0 + 228#64) .full (b7.zeroExtend 32) ∗ ptsToU64 (ab 0 + 232#64) .full q15 ∗
          ptsToU32 (ab 0 + 284#64) .full opkId ∗ ptsToU64 (ab 0 + 544#64) .full q23 ∗
          ptsToU8 (ab 0 + 552#64) .full b31 ∗
          (ptsTo (ab 0 + 952#64) .full [b0, b1, b2] ∗ ptsToU32 (ab 0 + 955#64) .full (ofLe32 b3 b4 b5 b6)) ∗
          ptsToU32 (ab 0 + 984#64) .full w9 ∗ ptsToU16 (ab 0 + 988#64) .full h13)) ∗ _) ?_
  rw [hJoin7]
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono (Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 272#64) _) hForg1232) (bupd_merge _ _))
      hPackOpk)) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _)) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 226 (by decide) _) ?_
  exact Entails.trans (by sep_perm) hB226

/-- `B155`: handles `PublicKey::deserialize` error on `opkKeyRaw` (`noKeyTypeIdentifier`,
`badKeyType`, `badKeyLength`), unwinding via `finish_b287_ok` or `finish_b288_ok`. -/
private theorem run_b155_opk_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap spkKeyLen : Nat)
    (kpkId opkId : BitVec 32) (qTail : BitVec 128)
    (rName lName : List (BitVec 8)) (rDev : BitVec 8) (ik : IdentityKey) (st : StoresState)
    (err : SignalProtocolError) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64) (hb63 : bCap < 2 ^ 63)
    (hRet :
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 280#64) 4 ∗ ptsToU32 (ab 0 + 284#64) .full opkId ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToUninit (ab 0 + 344#64) 16 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 32 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 952#64) 7 ∗ ptsToUninit (ab 0 + 984#64) 6 ∗
      CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ∗ ptsToUninit (ab 0 + 1272#64) 8 ∗
      ptsToUninit (ab 0 + 5968#64) 48 ∗ ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      RawHeapBuf m.Block bCap bPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 155
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 (BitVec.ofNat 64 spkKeyLen), Val.int .w64 (BitVec.zeroExtend 64 kpkId),
         Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  cases err with
  | noKeyTypeIdentifier =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail24 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 1232#64 + 16#64) .full tail24) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail24 => pure_l fun ⟨_, hpad7, htail24⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit0 : ptsToU64 (ab 0 + 1240#64) .full 0#64 =
        ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      dsimp only [ptsToU64, ptsToU8]
      simpa [leBytes64, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [0#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
    rw [hSplit0]
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- `B156 → B157 → B287`.
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsTo (ab 0 + 1248#64) .full tail24 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
            (ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
            ptsTo (ab 0 + 1248#64) .full tail24 ∗ ptsToUninit (ab 0 + 1272#64) 8) ?_
      rw [← hSplit0]
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 0#64)
            (sepConj_mono (bupd_forget_bytes (ab 0 + 1248#64) tail24 htail24) (AtomSep.bupd_intro _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 24 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) (m := 24) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
            ptsToU8 (ab 0 + 1240#64) .full 0#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            ptsTo (ab 0 + 1248#64) .full tail24 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗
          ptsToU32 (ab 0 + 284#64) .full opkId) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232 (bupd_forget_u32 (ab 0 + 284#64) opkId)) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 287 (by decide) _) ?_
    rcases sroaSpeV5_exists_any (BitVec.ofNat 64 spkKeyLen) (0#64 >>> 32)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 9223372036854775815#64 &&& 255#32)))
      64#64
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 9223372036854775815#64 &&& 255#32)))
      9223372036854775815#64 (word64OfBytesLE ik.publicKey.bytes.toList 16)
      (word64OfBytesLE ik.publicKey.bytes.toList 8) (ab 0 + 896#64) (BitVec.zeroExtend 64 kpkId)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 9223372036854775815#64 &&& 255#32)))
      with ⟨w1, w2, w3, w4, w5, hsroa⟩
    have hSpe := pack_spe_copy_detached6 m.Block (tag := 7) (by decide) w1 w2 w3 w4 w5
    rw [show Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 7 = 9223372036854775815#64 by decide] at hSpe
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hSpe) ?_)
    exact Entails.trans (by sep_perm)
      (finish_b287_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail
        0#64 (BitVec.ofNat 64 spkKeyLen) (BitVec.zeroExtend 64 kpkId) (ab 0 + 896#64)
        9223372036854775815#64 64#64 (word64OfBytesLE ik.publicKey.bytes.toList 16)
        (word64OfBytesLE ik.publicKey.bytes.toList 8)
        9223372036854775815#64 w1 w2 w3 w4 w5 rName lName rDev st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hlLe hl63 hlNe hb63 hsroa hRet)
  | badKeyType t =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail30 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsTo (ab 0 + 1232#64 + 8#64) .full [1#8, t] ∗ ptsTo (ab 0 + 1232#64 + 10#64) .full tail30) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail30 => pure_l fun ⟨_, hpad7, htail30⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit1 : ptsTo (ab 0 + 1240#64) .full [1#8, t] =
        ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t := by
      dsimp only [ptsToU8]
      simpa [BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [1#8]) (bs2 := [t]) (by simp)
    rw [hSplit1]
    have hSplit344 : ptsToUninit (ab 0 + 344#64) 16 ⊢
        ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 344#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 344#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit344) ?_
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    -- `B156 → B285 → B288`.
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t ∗
        ptsTo (ab 0 + 1242#64) .full tail30 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_bytes (ab 0 + 1240#64) [1#8] rfl)
            (sepConj_mono (bupd_forget_bytes (ab 0 + 1241#64) [t] rfl)
              (sepConj_mono (bupd_forget_bytes (ab 0 + 1242#64) tail30 htail30) (AtomSep.bupd_intro _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 1 ∗ ptsToUninit (ab 0 + 1241#64) 1 ∗
          ptsToUninit (ab 0 + 1242#64) 30 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 1) (n := 39) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 1#64) (m := 1) (n := 38) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 1#64) + 7#64) + 1#64) + 1#64) (m := 30) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
            ptsToU8 (ab 0 + 1240#64) .full 1#8 ∗ ptsToU8 (ab 0 + 1241#64) .full t ∗
            ptsTo (ab 0 + 1242#64) .full tail30 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗
          ptsToU32 (ab 0 + 284#64) .full opkId) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232 (bupd_forget_u32 (ab 0 + 284#64) opkId)) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 288 (by decide) _) ?_
    have hTag8 : Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 8 = 9223372036854775816#64 := by decide
    rcases sroaSpeV5_exists_any (BitVec.ofNat 64 spkKeyLen) (0#64 >>> 32)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 (BitVec.zeroExtend 64 t) &&& 255#32)))
      64#64
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 (BitVec.zeroExtend 64 t) &&& 255#32)))
      (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 8)
      (word64OfBytesLE ik.publicKey.bytes.toList 16)
      (word64OfBytesLE ik.publicKey.bytes.toList 8) (ab 0 + 896#64) (BitVec.zeroExtend 64 kpkId)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 ||| (BitVec.truncate 32 (BitVec.zeroExtend 64 t) &&& 255#32)))
      with ⟨w1, w2, w3, w4, w5, hsroa⟩
    have hSpe := pack_spe_copy_detached6 m.Block (tag := 8) (by decide) w1 w2 w3 w4 w5
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hSpe) ?_)
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; rw [← hTag8]; sep_perm)
      (finish_b288_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail
        0#64 (BitVec.ofNat 64 spkKeyLen) (BitVec.zeroExtend 64 kpkId) (ab 0 + 896#64)
        (BitVec.zeroExtend 64 t) 64#64 (word64OfBytesLE ik.publicKey.bytes.toList 16)
        (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 8)
        (word64OfBytesLE ik.publicKey.bytes.toList 8)
        (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 8) w1 w2 w3 w4 w5 rName lName rDev st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hlLe hl63 hlNe hb63 hsroa hRet)
  | badKeyLength n =>
    dsimp only [CurvePubKeyResultOwn]
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ pad7 tail16 : List (BitVec 8),
          ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
          ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1232#64 + 1#64) .full pad7 ∗
          ptsToU64 (ab 0 + 1232#64 + 8#64) .full 2#64 ∗
          ptsToU64 (ab 0 + 1232#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
          ptsTo (ab 0 + 1232#64 + 24#64) .full tail16) ∗ _) ?_
    refine sepExists_l fun pad7 => sepExists_l fun tail16 => pure_l fun ⟨_, hpad7, htail16⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hSplit2 : ptsToU64 (ab 0 + 1240#64) .full 2#64 =
        ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by
      dsimp only [ptsToU64, ptsToU8]
      simpa [leBytes64, BitVec.add_assoc, BitVec.reduceAdd] using
        ptsTo_append (addr := ab 0 + 1240#64) (dq := .full) (bs1 := [2#8]) (bs2 := [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) (by decide)
    rw [hSplit2]
    have hSplit344 : ptsToUninit (ab 0 + 344#64) 16 ⊢
        ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 344#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 344#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit344) ?_
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    -- `B245 → B246 → B288`.
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
    have hForg1232 : (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
        ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
        ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 n) ∗
        ptsTo (ab 0 + 1256#64) .full tail16 ∗ ptsToUninit (ab 0 + 1272#64) 8) ⊢
        |==> ptsToUninit (ab 0 + 1232#64) 48 := by
      refine Entails.trans (by sep_perm :
        _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
            (ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) ∗
            ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 n) ∗
            ptsTo (ab 0 + 1256#64) .full tail16 ∗ ptsToUninit (ab 0 + 1272#64) 8) ?_
      rw [← hSplit2]
      refine Entails.trans (sepConj_mono (bupd_forget_bytes (ab 0 + 1232#64) [1#8] rfl)
        (sepConj_mono (bupd_forget_bytes (ab 0 + 1233#64) pad7 hpad7)
          (sepConj_mono (bupd_forget_u64 (ab 0 + 1240#64) 2#64)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 1248#64) (BitVec.ofNat 64 n))
              (sepConj_mono (bupd_forget_bytes (ab 0 + 1256#64) tail16 htail16) (AtomSep.bupd_intro _)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
          ptsToUninit (ab 0 + 1232#64) 1 ∗ ptsToUninit (ab 0 + 1233#64) 7 ∗
          ptsToUninit (ab 0 + 1240#64) 8 ∗ ptsToUninit (ab 0 + 1248#64) 8 ∗
          ptsToUninit (ab 0 + 1256#64) 16 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
        rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 1) (n := 47) (by decide),
            ptsToUninit_add (addr := (ab 0 + 1232#64) + 1#64) (m := 7) (n := 40) (by decide),
            ptsToUninit_add (addr := ((ab 0 + 1232#64) + 1#64) + 7#64) (m := 8) (n := 32) (by decide),
            ptsToUninit_add (addr := (((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) (m := 8) (n := 24) (by decide),
            ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 1#64) + 7#64) + 8#64) + 8#64) (m := 16) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ ptsTo (ab 0 + 1233#64) .full pad7 ∗
            ptsToU8 (ab 0 + 1240#64) .full 2#8 ∗ ptsTo (ab 0 + 1241#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ∗
            ptsToU64 (ab 0 + 1248#64) .full (BitVec.ofNat 64 n) ∗
            ptsTo (ab 0 + 1256#64) .full tail16 ∗ ptsToUninit (ab 0 + 1272#64) 8) ∗
          ptsToU32 (ab 0 + 284#64) .full opkId) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono hForg1232 (bupd_forget_u32 (ab 0 + 284#64) opkId)) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 288 (by decide) _) ?_
    have hTag9 : Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 9 = 9223372036854775817#64 := by decide
    let nMask : BitVec 64 := BitVec.ofNat 64 n &&& 18446744073709551360#64
    rcases sroaSpeV5_exists_any (BitVec.ofNat 64 spkKeyLen) (nMask >>> 32)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 nMask ||| (BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 255#32)))
      64#64
      (BitVec.zeroExtend 64 (BitVec.truncate 32 nMask ||| (BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 255#32)))
      (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 9)
      (word64OfBytesLE ik.publicKey.bytes.toList 16)
      (word64OfBytesLE ik.publicKey.bytes.toList 8) (ab 0 + 896#64) (BitVec.zeroExtend 64 kpkId)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 nMask ||| (BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 255#32)))
      with ⟨w1, w2, w3, w4, w5, hsroa⟩
    have hSpe := pack_spe_copy_detached6 m.Block (tag := 9) (by decide) w1 w2 w3 w4 w5
    refine Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm) (Entails.trans (sepConj_mono_left _ hSpe) ?_)
    exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; rw [← hTag9]; sep_perm)
      (finish_b288_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail
        nMask (BitVec.ofNat 64 spkKeyLen) (BitVec.zeroExtend 64 kpkId) (ab 0 + 896#64)
        (BitVec.ofNat 64 n) 64#64 (word64OfBytesLE ik.publicKey.bytes.toList 16)
        (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 9)
        (word64OfBytesLE ik.publicKey.bytes.toList 8)
        (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 9) w1 w2 w3 w4 w5 rName lName rDev st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hlLe hl63 hlNe hb63 hsroa hRet)
  | _ =>
    dsimp only [CurvePubKeyResultOwn]
    exact Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) (AtomSep.pure_sepConj_elim_left False.elim)

/-- `Call::Init` Step 2b-3 (`B152 → B228`): parses optional `one-time-pre-key` (empty → `none`,
non-empty → `split_id` + `PublicKey::deserialize` → `OpkHold`), frees `oPtr`, and reaches `B228`. -/
theorem run_b152_to_b228_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs))
    (sretPtr storesPtr oPtr kPtr sPtr rPtr lPtr bPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap pa5 sa5 physFloor slotsFloor : Nat) (qTail : BitVec 128)
    (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs spkFile spkKeyRaw kpkFile kpkKeyRaw opkFile : List (BitVec 8))
    (rDev : BitVec 8) (regId spkId kpkId : BitVec 32) (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hoLe : opkFile.length ≤ oCap) (ho63 : oCap < 2 ^ 63) (hoNe : oPtr ≠ 0#64) (hoBnd : oPtr.toNat + oCap ≤ 2 ^ 64)
    (hkLe : kpkFile.length ≤ kCap) (hk63 : kCap < 2 ^ 63) (hkNe : kPtr ≠ 0#64)
    (hsLe : spkFile.length ≤ sCap) (hs63 : sCap < 2 ^ 63) (hsNe : sPtr ≠ 0#64)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64)
    (hPaIn : mallocPhysCost 14 ≤ pa5) (hSaIn : mallocSlotsCost 14 ≤ sa5)
    (hPaFl : physFloor ≤ pa5 - mallocPhysCost 14) (hSaFl : slotsFloor ≤ sa5 - mallocSlotsCost 14)
    (hErr :
      (opkFile ≠ [] ∧
        (splitId opkFile = none ∨
          ∃ opkId opkKeyRaw err, splitId opkFile = some (opkId, opkKeyRaw) ∧
            PublicKey.deserialize opkKeyRaw = .error err)) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB228 :
      ∀ (optId : Option (BitVec 32)) (optPk : Option PublicKey) (pa6 sa6 : Nat),
        ((opkFile = [] ∧ optId = none ∧ optPk = none) ∨
          (∃ opkId opkKeyRaw opkPk, opkFile ≠ [] ∧
            splitId opkFile = some (opkId, opkKeyRaw) ∧
            PublicKey.deserialize opkKeyRaw = .ok opkPk ∧
            optId = some opkId ∧ optPk = some opkPk)) →
        pa5 - mallocPhysCost 14 ≤ pa6 → sa5 - mallocSlotsCost 14 ≤ sa6 →
        (ctx ∗ OpkHold (ab 0) optId optPk ∗
          ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
          ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa6 sa6 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 228
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 opkFile.length),
             Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗
      ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
      ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
      ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
      ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
      CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
      ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame2Gap (ab 0) ∗
      ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗
      ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
      ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
      ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
      ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa5 sa5 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 152
        [Val.int .w64 (BitVec.ofNat 64 oCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (BitVec.ofNat 64 opkFile.length),
         Val.int .w64 kPtr, Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
         Val.int .w64 (BitVec.zeroExtend 64 kpkId), Val.int .w64 64#64,
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16), Val.int .w64 oPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl := cliAllLoadedCtx_to_storesDrop hctx
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have ho64 : oCap < 2 ^ 64 := Nat.lt_trans ho63 (by decide)
  -- Carve `InitFrame2Gap → InitFrame3Gap` (already provides `288 (8)` and `296 (8)`).
  refine Entails.trans (by sep_perm : _ ⊢ InitFrame2Gap (ab 0) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (carve_init_frame3 (ab 0))) ?_
  -- Shared `B226 → (B227?) → B228` finisher (frees `oPtr`, forgets `ab 0 + 288`, invokes `hB228`).
  have hFinishB226 : ∀ (optId : Option (BitVec 32)) (optPk : Option PublicKey) (pa6 sa6 : Nat),
      ((opkFile = [] ∧ optId = none ∧ optPk = none) ∨
        (∃ opkId opkKeyRaw opkPk, opkFile ≠ [] ∧
          splitId opkFile = some (opkId, opkKeyRaw) ∧
          PublicKey.deserialize opkKeyRaw = .ok opkPk ∧
          optId = some opkId ∧ optPk = some opkPk)) →
      pa5 - mallocPhysCost 14 ≤ pa6 → sa5 - mallocSlotsCost 14 ≤ sa6 →
      (ctx ∗ OpkHold (ab 0) optId optPk ∗
        ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
        ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
        ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
        ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
        ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
        ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
        ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
        ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
        ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
        ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
        ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
        ptsToU128 (ab 0 + 608#64) .full qTail ∗
        CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
        ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
        ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
        ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile ∗
        ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
        ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
        ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
        ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa6 sa6 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 226
          [Val.int .w64 (BitVec.ofNat 64 oCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
           Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (BitVec.ofNat 64 opkFile.length),
           Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
           Val.int .w64 (BitVec.zeroExtend 64 kpkId),
           Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
           Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
    intro optId optPk pa6 sa6 hOpt hpa6 hsa6
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_vecTail_to_raw m.Block oCap oPtr opkFile hoLe hoNe)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 226 (by decide) _) ?_
    dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    by_cases ho0 : oCap = 0
    · subst ho0
      simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
      rw [rawHeapBuf_zero]
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 288#64) .full oPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 288#64) oPtr)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 228 (by decide) _) ?_
      exact Entails.trans (by sep_perm) (hB228 optId optPk pa6 sa6 hOpt hpa6 hsa6)
    · have hNe : (BitVec.ofNat 64 oCap == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h
        have hNat := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho64] at hNat; exact ho0 hNat
      simp only [hNe, Bool.false_eq_true, ↓reduceIte]
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block oCap oPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block oPtr ho0))) ?_
      refine pure_l fun hoPtrNe => ?_
      prog_enter; v5_ipm_do (prog_steps 4)
      refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit oPtr oCap ∗ m.Block oPtr oCap ∗ m.Heap pa6 sa6 ∗ _) ?_
      refine run_call_dealloc m oPtr oCap pa6 sa6 _ hpl_d hrt hm (by omega) hoPtrNe rfl ?_
      dsimp only [runWpOps]; dsimp only [wpOps]; prog_term
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 288#64) .full oPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 288#64) oPtr)) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 228 (by decide) _) ?_
      exact Entails.trans (by sep_perm) (hB228 optId optPk pa6 sa6 hOpt hpa6 hsa6)
  -- Execute `B152`: store `oPtr` at 288, `kPtr` at 296, branch on `opkFile.length == 0`.
  dsimp only [runWpBlock]; prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_store)); dsimp only [wpOps]; prog_term
  by_cases hEmpty : opkFile = []
  · subst hEmpty
    simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    prog_enter; dsimp only [wpOps]; prog_term
    have hOpkNone : (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
        ptsToUninit (ab 0 + 984#64) 6) ⊢ OpkHold (ab 0) none none := Entails.rfl
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 224#64) 16 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
          ptsToUninit (ab 0 + 544#64) 9 ∗ ptsToUninit (ab 0 + 952#64) 7 ∗
          ptsToUninit (ab 0 + 984#64) 6) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hOpkNone) ?_
    exact Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; rw [← BitVec.add_assoc kPtr, ← BitVec.add_assoc sPtr]; sep_perm)
      (hFinishB226 none none pa5 sa5 (Or.inl ⟨rfl, rfl, rfl⟩) (Nat.sub_le _ _) (Nat.sub_le _ _))
  · have hLenPos : 0 < opkFile.length := List.length_pos_of_ne_nil hEmpty
    have hLenLt64 : opkFile.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hoLe ho63) (by decide)
    have hLenNe0 : (BitVec.ofNat 64 opkFile.length == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLenLt64, show (0#64 : BitVec 64).toNat = 0 from rfl] at hNat; omega
    simp only [hLenNe0, Bool.false_eq_true, ↓reduceIte]
    -- Enter `B153`: store `oCap` at `272`, call `split_id` (`sym=52, cc=8`).
    prog_enter; v5_ipm_do (prog_steps 7)
    have hSidOk := split_id_atom_ok (onExit := onExit) m (ab 0 + 1232#64) oPtr .full opkFile pa5 sa5
      hpl.parse hpl_d (LibsignalBinary.Proofs.LinkBase.cliAllLoadedCtx_to_parse hctx) hctx_d hrt hm
    have hSidStk : (splitIdSpec m (ab 0 + 1232#64) oPtr .full opkFile pa5 sa5).stackNeed ≤ maxCallee := by
      dsimp only [splitIdSpec]; clear * - hStack; simp only [Nat.max_def]; split_ifs <;> omega
    refine Entails.trans ?_
      (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
        (xs := [ab 0 + 1232#64, oPtr, BitVec.ofNat 64 opkFile.length])
        (abi := splitIdSpec m (ab 0 + 1232#64) oPtr .full opkFile pa5 sa5)
        52 8 3 hSidStk hSidOk (runSymAddr_52 pl) (by decide) rfl rfl
        (fun _ => rfl) (fun _ _ => rfl))
    dsimp only [splitIdSpec, runRegsOfGprs, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsTo oPtr .full opkFile ∗ m.Heap pa5 sa5) ∗ _) ?_
    refine sepConj_mono (pure_sepConj_intro_left
      ⟨rfl, rfl, rfl, Nat.lt_of_le_of_lt hoLe ho63, h1232Bnd, by omega, hPaIn, hSaIn⟩ Entails.rfl)
      (AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_)
    dsimp only [runWpOps, SplitIdResultOwn]
    cases hsid : LibsignalBinary.Proofs.Cli.ParseDefs.splitId opkFile with
    | none =>
      dsimp only
      refine Entails.trans (by sep_perm :
        _ ⊢ Protocol.DefsLayout.SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (speAnyOwn_detach6 m.Block (ab 0 + 1232#64))) ?_
      refine sepExists_l fun w0 => sepExists_l fun w1 => sepExists_l fun w2 =>
        sepExists_l fun w3 => sepExists_l fun w4 => sepExists_l fun w5 =>
        pure_l fun ⟨_, hw0Ne2, _⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1240#64) .full w1]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
      dsimp only [wpOps]; prog_term
      have hw0Add2 : (w0 + 2#64 == 0#64) = false := by
        refine beq_false_of_ne ?_; intro h; apply hw0Ne2
        show w0 = 0xfffffffffffffffe#64; bv_omega
      simp only [hw0Add2, Bool.not_false, ↓reduceIte]
      -- Before entering `B223`, convert `ab 0 + 432 (u32) ∗ ab 0 + 436 (uninit 4)` to `ptsToUninit (ab 0 + 432) 8`.
      have hForg432 : (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
          |==> ptsToUninit (ab 0 + 432#64) 8 := by
        refine Entails.trans (sepConj_mono_left _ (bupd_forget_u32 (ab 0 + 432#64) _))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        rw [ptsToUninit_add (addr := ab 0 + 432#64) (m := 4) (n := 4) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hForg432) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 223 (by decide) _) ?_
      -- Enter `B223`: stores `w0` at 344, `v23` at 432, `v22` at 392, `v16` at 400, `v13` at 424, jumps to `B289`.
      prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store)); dsimp only [wpOps]; prog_term
      have hForg1232E : (ptsToU64 (ab 0 + 1232#64) .full w0 ∗
          ptsToU32 (ab 0 + 1240#64) .full (w1.truncate 32) ∗
          ptsToU32 (ab 0 + 1244#64) .full ((w1 >>> 32).truncate 32) ∗
          ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
          ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ⊢
          |==> ptsToUninit (ab 0 + 1232#64) 48 := by
        have hJoin := (MainRunInit2.ptsToU64_eq_u32_pair (ab 0 + 1240#64) .full w1).symm
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
        refine Entails.trans (by rw [← hJoin]; sep_perm :
          _ ⊢ ptsToU64 (ab 0 + 1232#64) .full w0 ∗ ptsToU64 (ab 0 + 1240#64) .full w1 ∗
              ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
              ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ?_
        exact bupd_forget_u64_6 (ab 0 + 1232#64) w0 w1 w2 w3 w4 w5
      have hForg304E : (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0)) ⊢
          |==> (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 352#64) 8 ∗ ptsToUninit (ab 0 + 376#64) 16) := by
        refine Entails.trans (by sep_perm :
          _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64)) ∗
              ptsToU64 (ab 0 + 328#64) .full 64#64 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
              (ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
                ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0))) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 304#64) _ _ _)
            (sepConj_mono (bupd_forget_u64 (ab 0 + 328#64) 64#64)
              (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId) (bupd_forget_u64_2 (ab 0 + 376#64) _ _))))
            (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
              (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)))))
          (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
        have hE1 : ptsToUninit (ab 0 + 304#64) 32 = ptsToUninit (ab 0 + 304#64) 24 ∗ ptsToUninit (ab 0 + 328#64) 8 := by
          rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 24) (n := 8) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        have hE2 : ptsToUninit (ab 0 + 352#64) 8 = ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
          rw [ptsToUninit_add (addr := ab 0 + 352#64) (m := 4) (n := 4) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hE1, hE2]; sep_perm
      have hTrW1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (w1.truncate 32)) = w1.truncate 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; rw [← BitVec.add_assoc kPtr]; sep_perm :
        _ ⊢ ((ptsToU64 (ab 0 + 1232#64) .full w0 ∗
              ptsToU32 (ab 0 + 1240#64) .full (w1.truncate 32) ∗
              ptsToU32 (ab 0 + 1244#64) .full ((w1 >>> 32).truncate 32) ∗
              ptsToU64 (ab 0 + 1248#64) .full w2 ∗ ptsToU64 (ab 0 + 1256#64) .full w3 ∗
              ptsToU64 (ab 0 + 1264#64) .full w4 ∗ ptsToU64 (ab 0 + 1272#64) .full w5) ∗
            (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
              ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
              ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
              ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
              ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0)) ∗
            (ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile) ∗
            (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
            (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
            (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
            (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (sepConj_mono hForg1232E
          (Entails.trans (sepConj_mono hForg304E
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block oCap oPtr opkFile hoLe hoNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                  (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                    (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
                  (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
      refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 289 (by decide) _) ?_
      refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
      have hZext32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (w3 >>> 32)) = w3 >>> 32 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        by_cases h32 : i < 32
        · simp [hi, h32]
        · simp [hi, h32, show 32 + i ≥ 64 by omega]
      rw [hZext32]
      have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
      refine Entails.trans ?_
        (finish_b289_ok (maxCallee := maxCallee) m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap qTail
          w2 (BitVec.zeroExtend 64 (w3.truncate 32 >>> 8)) (w3 >>> 32) (w3 >>> 56) w4 w0 w3 (w2 >>> 56) w5
          (BitVec.zeroExtend 64 ((w1 >>> 32).truncate 32))
          w0 w1 w2 w3 w4 w5 (w1.truncate 32) rName lName rDev st
          (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14)
          (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
          hpl_d hctx_d hrt hm hAbBnd hsret (by omega) ho63 hk63 hs63 hr63 hlLe hl63 hlNe hb63
          (sroa_b223_err w0 w1 w2 w3 w4 w5)
          (Entails.trans (by sep_perm)
            (hErr ⟨hEmpty, Or.inl hsid⟩ (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14)
              hPaFl hSaFl)))
      dsimp only [Val.as64]; simp only [hAsInt32]
      sep_perm
    | some res =>
      rcases res with ⟨opkId, opkKeyRaw⟩
      dsimp only
      refine Entails.trans (by sep_perm :
        _ ⊢ (∃ₛ pad4 tail16 : List (BitVec 8),
            ⌜(ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 ∧ pad4.length = 4 ∧ tail16.length = 16⌝ ∗
            ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
            ptsToU32 (ab 0 + 1232#64 + 8#64) .full opkId ∗
            ptsTo (ab 0 + 1232#64 + 12#64) .full pad4 ∗
            ptsToU64 (ab 0 + 1232#64 + 16#64) .full (oPtr + 4#64) ∗
            ptsToU64 (ab 0 + 1232#64 + 24#64) .full (BitVec.ofNat 64 opkKeyRaw.length) ∗
            ptsTo (ab 0 + 1232#64 + 32#64) .full tail16) ∗ _) ?_
      refine sepExists_l fun pad4 => sepExists_l fun tail16 => pure_l fun ⟨_, hpad4, htail16⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
      dsimp only [wpOps]; prog_term
      simp only [show (!(resultOkNeg2Word + 2#64 == 0#64)) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      -- Enter `B154`: load `1248 (oPtr + 4)`, `1256 (opkKeyRaw.length)`, call `PublicKey::deserialize` (`sym=47, cc=2`).
      have hOpkSplit : ∃ b0 b1 b2 b3, opkFile = [b0, b1, b2, b3] ++ opkKeyRaw := by
        rcases opkFile with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp [LibsignalBinary.Proofs.Cli.ParseDefs.splitId] at hsid
        exact ⟨b0, b1, b2, b3, by rw [hsid.2]; rfl⟩
      rcases hOpkSplit with ⟨ob0, ob1, ob2, ob3, hOpkCons⟩
      have hOpkLen : opkFile.length = 4 + opkKeyRaw.length := by rw [hOpkCons, List.length_append]; rfl
      have hOpkKey63 : opkKeyRaw.length < 2 ^ 63 := by omega
      have hOpkKeyBnd : (oPtr + 4#64).toNat + opkKeyRaw.length ≤ 2 ^ 64 := by
        by_cases hWrap : oPtr.toNat + 4 < 2 ^ 64
        · rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt hWrap]; omega
        · have hZero : opkKeyRaw.length = 0 := by omega
          have hLt := BitVec.isLt (oPtr + 4#64)
          omega
      have h1232Bnd40 : (ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 := by omega
      prog_enter; v5_ipm_do (prog_steps 5)
      -- Forget `1232..1280` (`splitId` Ok) → `40 + 8` uninit before `PublicKey::deserialize`.
      have hSplit48 : ptsToUninit (ab 0 + 1232#64) 48 ⊢
          ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsToUninit (ab 0 + 1272#64) 8 :=
        Entails.of_eq (by
          rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 40) (n := 8) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd])
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full resultOkNeg2Word ∗
            ptsToU32 (ab 0 + 1240#64) .full opkId ∗ ptsTo (ab 0 + 1244#64) .full pad4 ∗
            ptsToU64 (ab 0 + 1248#64) .full (oPtr + 4#64) ∗
            ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 opkKeyRaw.length) ∗
            ptsTo (ab 0 + 1264#64) .full tail16) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (Entails.trans (by
          have h := bupd_forget_1232_48_splitId (ab 0 + 1232#64) resultOkNeg2Word
            (oPtr + 4#64) (BitVec.ofNat 64 opkKeyRaw.length) opkId pad4 tail16 hpad4 htail16
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h) (bupd_mono hSplit48))) ?_
      refine @bupd_elim_l _ _ _ (MainRun1a.run_wpOps_elimBupd_call (by decide)) ?_
      -- Split `ptsTo oPtr .full opkFile` into `ptsTo oPtr [ob0..ob3] ∗ ptsTo (oPtr + 4) opkKeyRaw`.
      have hPtsOpkSplit : ptsTo oPtr .full opkFile =
          ptsTo oPtr .full [ob0, ob1, ob2, ob3] ∗ ptsTo (oPtr + 4#64) .full opkKeyRaw := by
        rw [hOpkCons]
        simpa [List.length_cons, List.length_nil] using
          ptsTo_append (addr := oPtr) (dq := .full) (bs1 := [ob0, ob1, ob2, ob3]) (bs2 := opkKeyRaw)
            (by simp [List.length_cons, List.length_nil]; omega)
      rw [hPtsOpkSplit]
      have hPkOk := hpkDeser (ab 0 + 1232#64) (oPtr + 4#64) .full opkKeyRaw
      refine Entails.trans ?_
        (run_wp_abi_sret (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee) (ab := ab)
          (sretPtr := ab 0 + 1232#64) (xs := [oPtr + 4#64, BitVec.ofNat 64 opkKeyRaw.length])
          (abi := publicKeyDeserializeSpec (ab 0 + 1232#64) (oPtr + 4#64) .full opkKeyRaw)
          47 2 2 (by dsimp only [publicKeyDeserializeSpec]; omega) hPkOk (runSymAddr_47 pl) (by decide)
          rfl rfl (fun _ => rfl) (fun _ _ => rfl))
      dsimp only [publicKeyDeserializeSpec, runRegsOfSret, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 1232#64) 40 ∗ ptsTo (oPtr + 4#64) .full opkKeyRaw) ∗ _) ?_
      refine sepConj_mono (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, hOpkKey63, h1232Bnd40, hOpkKeyBnd⟩ Entails.rfl)
        (AtomSep.sepImp_intro ?_)
      dsimp only [runWpOps]
      -- Rejoin `ptsTo oPtr .full opkFile`.
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo oPtr .full [ob0, ob1, ob2, ob3] ∗ ptsTo (oPtr + 4#64) .full opkKeyRaw) ∗ _) ?_
      rw [← hPtsOpkSplit]
      have hTrOpkId : BitVec.truncate 32 (BitVec.zeroExtend 64 opkId) = opkId := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      cases hpk : PublicKey.deserialize opkKeyRaw with
      | ok opkPk =>
        dsimp only [CurvePubKeyResultOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ (∃ₛ pad7 : List (BitVec 8),
              ⌜(ab 0 + 1232#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
              ptsToU8 (ab 0 + 1232#64) .full 0#8 ∗
              PublicKeyAt (ab 0 + 1232#64 + 1#64) .full opkPk ∗
              ptsTo (ab 0 + 1232#64 + 33#64) .full pad7) ∗ _) ?_
        refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        have hAsInt32 : ∀ v : BitVec 32, Val.asInt W.w32 (Val.int W.w32 v) = v := fun _ => rfl
        exact Entails.trans (by dsimp only [Val.encodeLE, Val.as64]; simp only [hAsInt32]; sep_perm)
          (run_b225_pack_opk_ok storesPtr sretPtr lCap opkFile.length spkKeyRaw.length oCap kpkId opkId
            (word64OfBytesLE ik.publicKey.bytes.toList 16) opkPk pad7 _ hAbBnd hpad7
            (Entails.trans (by rw [← BitVec.add_assoc kPtr, ← BitVec.add_assoc sPtr]; sep_perm)
              (hFinishB226 (some opkId) (some opkPk) (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14)
                (Or.inr ⟨opkId, opkKeyRaw, opkPk, hEmpty, hsid, hpk, rfl, rfl⟩) (Nat.le_refl _) (Nat.le_refl _))))
      | error err =>
        have hErrPeek : CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ⊢
            ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗
              (ptsToU8 (ab 0 + 1232#64) .full 1#8 -∗ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err)) := by
          cases err with
          | noKeyTypeIdentifier =>
            dsimp only [CurvePubKeyResultOwn]
            refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t24 =>
              AtomSep.pure_sepConj_elim_left fun hp => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
              (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ t24)
            exact pure_sepConj_intro_left hp (by sep_perm)
          | badKeyType t =>
            dsimp only [CurvePubKeyResultOwn]
            refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t30 =>
              AtomSep.pure_sepConj_elim_left fun hp => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
              (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ t30)
            exact pure_sepConj_intro_left hp (by sep_perm)
          | badKeyLength n =>
            dsimp only [CurvePubKeyResultOwn]
            refine AtomSep.sepExists_elim fun p7 => AtomSep.sepExists_elim fun t16 =>
              AtomSep.pure_sepConj_elim_left fun hp => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗ _)
              (sepConj_mono Entails.rfl (AtomSep.sepImp_intro ?_))
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ p7)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ t16)
            exact pure_sepConj_intro_left hp (by sep_perm)
          | _ =>
            dsimp only [CurvePubKeyResultOwn]
            exact AtomSep.pure_elim False.elim
        refine Entails.trans (by sep_perm : _ ⊢ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hErrPeek) ?_
        v5_ipm_do (repeat (first | prog_pure | prog_load))
        dsimp only [wpOps]; prog_term
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU8 (ab 0 + 1232#64) .full 1#8 ∗
              (ptsToU8 (ab 0 + 1232#64) .full 1#8 -∗ CurvePubKeyResultOwn (ab 0 + 1232#64) .full (.error err))) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.sepImp_elim Entails.rfl))) ?_
        have hForgMidE : (ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
            ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
            ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
            ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
            ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
            ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
            ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ⊢
            |==> (ptsToUninit (ab 0 + 304#64) 32 ∗ ptsToUninit (ab 0 + 344#64) 16 ∗
                  ptsToUninit (ab 0 + 376#64) 32 ∗ ptsToUninit (ab 0 + 432#64) 8) := by
          refine Entails.trans (by sep_perm :
            _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
                  ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
                  ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64)) ∗
                ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
                ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
                ptsToU32 (ab 0 + 356#64) .full regId ∗
                (ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
                  ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
                  ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId)) ∗
                ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32)) ∗ _) ?_
          refine Entails.trans (sepConj_mono_left _
            (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 304#64) _ _ _)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 328#64) _)
                (sepConj_mono (bupd_forget_u64 (ab 0 + 344#64) _)
                  (sepConj_mono (bupd_forget_u32 (ab 0 + 356#64) regId)
                    (sepConj_mono (bupd_forget_u64_3 (ab 0 + 376#64) _ _ _)
                      (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) _) (bupd_forget_u32 (ab 0 + 432#64) _)))))))
              (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))))
                (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))))
                  (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))))
                    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _)))
                      (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _))))))))
            (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
          have hE1 : ptsToUninit (ab 0 + 304#64) 32 = ptsToUninit (ab 0 + 304#64) 24 ∗ ptsToUninit (ab 0 + 328#64) 8 := by
            rw [ptsToUninit_add (addr := ab 0 + 304#64) (m := 24) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hE2 : ptsToUninit (ab 0 + 344#64) 16 =
              ptsToUninit (ab 0 + 344#64) 8 ∗ ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToUninit (ab 0 + 356#64) 4 := by
            rw [ptsToUninit_add (addr := ab 0 + 344#64) (m := 8) (n := 8) (by decide),
                ptsToUninit_add (addr := (ab 0 + 344#64) + 8#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hE3 : ptsToUninit (ab 0 + 376#64) 32 = ptsToUninit (ab 0 + 376#64) 24 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
            rw [ptsToUninit_add (addr := ab 0 + 376#64) (m := 24) (n := 8) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          have hE4 : ptsToUninit (ab 0 + 432#64) 8 = ptsToUninit (ab 0 + 432#64) 4 ∗ ptsToUninit (ab 0 + 436#64) 4 := by
            rw [ptsToUninit_add (addr := ab 0 + 432#64) (m := 4) (n := 4) (by decide)]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]
          rw [hE1, hE2, hE3, hE4]; sep_perm
        refine Entails.trans (by dsimp only [Val.encodeLE]; simp only [BitVec.add_assoc]; rw [← BitVec.add_assoc kPtr, ← BitVec.add_assoc sPtr]; sep_perm :
          _ ⊢ ((ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
                ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
                ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
                ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
                ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
                ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
                ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
                ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
                ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
                ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4) ∗
              (ptsTo oPtr .full opkFile ∗ VecU8Tail m.Block oCap oPtr .full opkFile) ∗
              (ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile) ∗
              (ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile) ∗
              (ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs) ∗
              (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (Entails.trans (sepConj_mono hForgMidE
            (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block oCap oPtr opkFile hoLe hoNe)
              (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block kCap kPtr kpkFile hkLe hkNe)
                (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block sCap sPtr spkFile hsLe hsNe)
                  (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr regBs hrLe hrNe)
                    (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)) (bupd_merge _ _)))
                  (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) (bupd_merge _ _))) ?_
        refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 155 (by decide) _) ?_
        refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) (Entails.trans (AtomSep.sepConj_elim_right _ _) ?_)
        exact Entails.trans (by sep_perm)
          (run_b155_opk_err_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr
            oCap kCap sCap rCap lCap bCap spkKeyRaw.length kpkId opkId qTail rName lName rDev ik st err
            (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) (openatCap ∗ fsTreeOwn dqFs tree ∗ F)
            hpl_d hctx_d hrt hm hAbBnd hsret (by omega) ho63 hk63 hs63 hr63 hlLe hl63 hlNe hb63
            (Entails.trans (by sep_perm)
              (hErr ⟨hEmpty, Or.inr ⟨opkId, opkKeyRaw, err, hsid, hpk⟩⟩
                (pa5 - mallocPhysCost 14) (sa5 - mallocSlotsCost 14) hPaFl hSaFl)))

/-! ## 5. Stage 2b Top Composition (`B97 → B228`) -/

/-- Phys cost of Stage 2b (`B97 → B228`): `read_file` + `split_signed` (spk), `read_bundle` +
`split_signed` (kpk), `read_bundle` + `split_id` (opk). -/
@[expose] def INIT_STAGE2B_PHYS : Nat :=
  (PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (2 * mallocPhysCost 14)) +
  (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) +
  (2 * mallocPhysCost 14 + PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) +
  mallocPhysCost 14

/-- Slots cost of Stage 2b (`B97 → B228`). -/
@[expose] def INIT_STAGE2B_SLOTS : Nat :=
  (PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (2 * mallocSlotsCost 14)) +
  (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) +
  (2 * mallocSlotsCost 14 + PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) +
  mallocSlotsCost 14

set_option maxHeartbeats 400000 in
/-- Full Stage 2b (`B97 → B228`): reads and splits `signed-pre-key`, `kyber-pre-key`, and optional
`one-time-pre-key` (deserializing OPK if non-empty), freeing `oPtr`, and either unwinding cleanly
on any bundle error or reaching `B228` with `OpkHold`. -/
theorem run_b97_to_b228_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (deps : CliMainRunLeafDeps onExit pl ctx m)
    (hpkDeser : ∀ sretPtr slicePtr dqSlice bs,
      AtomSep.AbiCallOk onExit (pl.symAddr ExtDepsProtocolLayout.publicKeyDeserializeSym) ctx
        (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs))
    (sretPtr storesPtr rPtr lPtr bPtr : BitVec 64)
    (rCap lCap bCap pa2 sa2 physFloor slotsFloor : Nat) (qTail : BitVec 128) (dqFs : Dfrac) (tree : FsTree)
    (rName bundleDir lName regBs : List (BitVec 8)) (rDev : BitVec 8) (regId : BitVec 32)
    (ik : IdentityKey) (st : StoresState) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 8600 + m.mallocStackNeed + m.reallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hru : readU32LE regBs = some regId) (hreg4 : regBs.length = 4)
    (hrLe : regBs.length ≤ rCap) (hr63 : rCap < 2 ^ 63) (hrNe : rPtr ≠ 0#64)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hbLe : bundleDir.length ≤ bCap) (hb63 : bCap < 2 ^ 63) (hbNe : bPtr ≠ 0#64) (hbBnd : bPtr.toNat + bCap ≤ 2 ^ 64)
    (hbv : BundleAllValidRead tree bundleDir)
    (hPaIn : INIT_STAGE2B_PHYS ≤ pa2) (hSaIn : INIT_STAGE2B_SLOTS ≤ sa2)
    (hPaFl : physFloor ≤ pa2 - INIT_STAGE2B_PHYS) (hSaFl : slotsFloor ≤ sa2 - INIT_STAGE2B_SLOTS)
    (hErr :
      (bundleReadFileOpt tree.entries bundleDir spkFileBytes = none ∨
       (∃ spkFile, bundleReadFileOpt tree.entries bundleDir spkFileBytes = some spkFile ∧
          (splitSigned spkFile = none ∨
           ((∃ a b c, splitSigned spkFile = some (a, b, c)) ∧
            (bundleReadFileOpt tree.entries bundleDir kpkFileBytes = none ∨
             (∃ kpkFile, bundleReadFileOpt tree.entries bundleDir kpkFileBytes = some kpkFile ∧
                (splitSigned kpkFile = none ∨
                 ((∃ d e f, splitSigned kpkFile = some (d, e, f)) ∧
                  (bundleReadFileOpt tree.entries bundleDir opkFileBytes = none ∨
                   (∃ opkFile, bundleReadFileOpt tree.entries bundleDir opkFileBytes = some opkFile ∧
                      opkFile ≠ [] ∧
                      (splitId opkFile = none ∨
                        ∃ opkId opkKeyRaw err, splitId opkFile = some (opkId, opkKeyRaw) ∧
                          PublicKey.deserialize opkKeyRaw = .error err))))))))))) →
      ∀ (pa' sa' : Nat), physFloor ≤ pa' → slotsFloor ≤ sa' →
      (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗ F) ⊢
        retPost [])
    (hB228 :
      ∀ (spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile : List (BitVec 8))
        (spkId kpkId : BitVec 32) (optId : Option (BitVec 32)) (optPk : Option PublicKey)
        (kCap sCap : Nat) (kPtr sPtr : BitVec 64) (pa6 sa6 : Nat),
        bundleReadFileOpt tree.entries bundleDir spkFileBytes = some spkFile →
        splitSigned spkFile = some (spkId, spkKeyRaw, spkSig) →
        bundleReadFileOpt tree.entries bundleDir kpkFileBytes = some kpkFile →
        splitSigned kpkFile = some (kpkId, kpkKeyRaw, kpkSig) →
        bundleReadFileOpt tree.entries bundleDir opkFileBytes = some opkFile →
        ((opkFile = [] ∧ optId = none ∧ optPk = none) ∨
          (∃ opkId opkKeyRaw opkPk, opkFile ≠ [] ∧
            splitId opkFile = some (opkId, opkKeyRaw) ∧
            PublicKey.deserialize opkKeyRaw = .ok opkPk ∧
            optId = some opkId ∧ optPk = some opkPk)) →
        kpkFile.length ≤ kCap → kCap < 2 ^ 63 → kPtr ≠ 0#64 → kPtr.toNat + kCap ≤ 2 ^ 64 →
        spkFile.length ≤ sCap → sCap < 2 ^ 63 → sPtr ≠ 0#64 → sPtr.toNat + sCap ≤ 2 ^ 64 →
        pa2 - INIT_STAGE2B_PHYS ≤ pa6 → sa2 - INIT_STAGE2B_SLOTS ≤ sa6 →
        (ctx ∗ OpkHold (ab 0) optId optPk ∗
          ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 280#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 8 ∗ ptsToU64 (ab 0 + 296#64) .full kPtr ∗
          ptsToU64 (ab 0 + 304#64) .full (kPtr + 4#64 + BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 312#64) .full (BitVec.ofNat 64 kpkKeyRaw.length) ∗
          ptsToU64 (ab 0 + 320#64) .full (kPtr + 4#64) ∗
          ptsToU64 (ab 0 + 328#64) .full 64#64 ∗
          ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
          ptsToU64 (ab 0 + 344#64) .full (sPtr + 4#64 + BitVec.ofNat 64 spkKeyRaw.length) ∗
          ptsToUninit (ab 0 + 352#64) 4 ∗ ptsToU32 (ab 0 + 356#64) .full regId ∗
          ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToU64 (ab 0 + 376#64) .full (sPtr + 4#64) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (BitVec.zeroExtend 64 spkId) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
          ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
          ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
          ptsToU128 (ab 0 + 608#64) .full qTail ∗
          CliAddressOwn m.Block (ab 0 + 672#64) .full rName rDev ∗
          ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 5968#64) 48 ∗
          ptsToUninit (ab 0 + 9136#64) 48 ∗ InitFrame3Gap (ab 0) ∗
          ptsTo kPtr .full kpkFile ∗ VecU8Tail m.Block kCap kPtr .full kpkFile ∗
          ptsTo sPtr .full spkFile ∗ VecU8Tail m.Block sCap sPtr .full spkFile ∗
          ptsTo rPtr .full regBs ∗ VecU8Tail m.Block rCap rPtr .full regBs ∗
          ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir ∗
          ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
          ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa6 sa6 ∗ F) ⊢
          runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 228
            [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
             Val.int .w64 (BitVec.ofNat 64 opkFile.length),
             Val.int .w64 (BitVec.ofNat 64 spkKeyRaw.length),
             Val.int .w64 (BitVec.zeroExtend 64 kpkId),
             Val.int .w64 (ab 0 + 896#64), Val.int .w64 64#64,
             Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)]) :
    (ctx ∗ ptsToUninit (ab 0 + 304#64) 80 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 0) ∗
      ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 24) ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE ik.publicKey.bytes.toList 8) ∗
      ptsToU32 (ab 0 + 432#64) .full (rDev.zeroExtend 32) ∗ ptsToUninit (ab 0 + 436#64) 4 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗ ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗ ptsToUninit (ab 0 + 464#64) 16 ∗
      ptsToU128 (ab 0 + 608#64) .full qTail ∗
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
         Val.int .w64 (word64OfBytesLE ik.publicKey.bytes.toList 16)] := by
  dsimp only [INIT_STAGE2B_PHYS, INIT_STAGE2B_SLOTS] at hPaIn hSaIn hPaFl hSaFl hB228
  have hMP : PATH_PHYS + IO_CALL_PHYS + 2 * mallocPhysCost 14 ≤
      PATH_PHYS + IO_CALL_PHYS + Nat.max (mallocPhysCost 22) (2 * mallocPhysCost 14) :=
    Nat.add_le_add_left (Nat.le_max_right _ _) _
  have hMS : PATH_SLOTS + IO_CALL_SLOTS + 2 * mallocSlotsCost 14 ≤
      PATH_SLOTS + IO_CALL_SLOTS + Nat.max (mallocSlotsCost 22) (2 * mallocSlotsCost 14) :=
    Nat.add_le_add_left (Nat.le_max_right _ _) _
  refine run_b97_to_b149_ok m deps sretPtr storesPtr rPtr lPtr bPtr rCap lCap bCap pa2 sa2
    physFloor slotsFloor qTail dqFs tree rName bundleDir lName regBs rDev regId ik st F
    hpl hctx hrt hm hAb hsret hStack hru hreg4 hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe hbBnd hbv
    (mri3_s1_in hPaIn) (mri3_s1_in hSaIn) (mri3_s1_fl hPaFl) (mri3_s1_fl hSaFl)
    (fun hE => hErr (match hE with
      | Or.inl h => Or.inl h
      | Or.inr ⟨sf, hsf, hss⟩ => Or.inr ⟨sf, hsf, Or.inl hss⟩))
    ?_
  intro spkFile spkKeyRaw spkSig spkId sCap sPtr pa3 sa3 hspkRead hss hsLe hs63 hsNe hsBnd hpa3 hsa3
  refine run_b149_to_b150_ok m deps sretPtr storesPtr sPtr rPtr lPtr bPtr sCap rCap lCap bCap
    pa3 sa3 physFloor slotsFloor qTail dqFs tree rName bundleDir lName regBs spkFile spkKeyRaw
    rDev regId spkId ik st F hpl hctx hrt hm hAb hsret hStack hsLe hs63 hsNe hrLe hr63 hrNe
    hlLe hl63 hlNe hbLe hb63 hbNe hbBnd hbv
    (mri3_s2_in hMP hPaIn hpa3) (mri3_s2_in hMS hSaIn hsa3) (mri3_s2_fl hMP hPaFl hpa3) (mri3_s2_fl hMS hSaFl hsa3)
    (fun hkE => hErr (Or.inr ⟨spkFile, hspkRead, Or.inr ⟨⟨spkId, spkKeyRaw, spkSig, hss⟩, Or.inl hkE⟩⟩))
    ?_
  intro kpkFile kCap kPtr pa4 sa4 hkpkRead hkLe hk63 hkNe hkBnd hpa4 hsa4
  refine run_b150_to_b152_ok m deps sretPtr storesPtr kPtr sPtr rPtr lPtr bPtr kCap sCap rCap lCap bCap
    pa4 sa4 physFloor slotsFloor qTail dqFs tree rName bundleDir lName regBs spkFile spkKeyRaw kpkFile
    rDev regId spkId ik st F hpl hctx hrt hm hAb hsret hStack hkLe hk63 hkNe hkBnd hsLe hs63 hsNe
    hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe hbBnd hbv
    (mri3_s3_in hMP hPaIn hpa3 hpa4) (mri3_s3_in hMS hSaIn hsa3 hsa4)
    (mri3_s3_fl hMP hPaFl hpa3 hpa4) (mri3_s3_fl hMS hSaFl hsa3 hsa4)
    (fun hE => hErr (Or.inr ⟨spkFile, hspkRead, Or.inr ⟨⟨spkId, spkKeyRaw, spkSig, hss⟩,
      Or.inr ⟨kpkFile, hkpkRead, match hE with
        | Or.inl h => Or.inl h
        | Or.inr ⟨hk, ho⟩ => Or.inr ⟨hk, Or.inl ho⟩⟩⟩⟩))
    ?_
  intro kpkKeyRaw kpkSig opkFile kpkId oCap oPtr pa5 sa5 hkss hopkRead hoLe ho63 hoNe hoBnd hpa5 hsa5
  refine run_b152_to_b228_ok m hpkDeser sretPtr storesPtr oPtr kPtr sPtr rPtr lPtr bPtr oCap kCap sCap rCap lCap bCap
    pa5 sa5 physFloor slotsFloor qTail dqFs tree rName bundleDir lName regBs spkFile spkKeyRaw kpkFile kpkKeyRaw opkFile
    rDev regId spkId kpkId ik st F hpl hctx hrt hm hAb hsret hStack hoLe ho63 hoNe hoBnd hkLe hk63 hkNe
    hsLe hs63 hsNe hrLe hr63 hrNe hlLe hl63 hlNe hbLe hb63 hbNe
    (mri3_s4_in hMP hPaIn hpa3 hpa4 hpa5) (mri3_s4_in hMS hSaIn hsa3 hsa4 hsa5)
    (mri3_s4_fl hMP hPaFl hpa3 hpa4 hpa5) (mri3_s4_fl hMS hSaFl hsa3 hsa4 hsa5)
    (fun ⟨hNe, hE⟩ => hErr (Or.inr ⟨spkFile, hspkRead, Or.inr ⟨⟨spkId, spkKeyRaw, spkSig, hss⟩,
      Or.inr ⟨kpkFile, hkpkRead, Or.inr ⟨⟨kpkId, kpkKeyRaw, kpkSig, hkss⟩,
        Or.inr ⟨opkFile, hopkRead, hNe, hE⟩⟩⟩⟩⟩))
    ?_
  intro optId optPk pa6 sa6 hOpt hpa6 hsa6
  exact hB228 spkFile spkKeyRaw spkSig kpkFile kpkKeyRaw kpkSig opkFile spkId kpkId optId optPk
    kCap sCap kPtr sPtr pa6 sa6 hspkRead hss hkpkRead hkss hopkRead hOpt
    hkLe hk63 hkNe hkBnd hsLe hs63 hsNe hsBnd
    (mri3_s5_end hMP hpa3 hpa4 hpa5 hpa6) (mri3_s5_end hMS hsa3 hsa4 hsa5 hsa6)

end LibsignalBinary.Proofs.Cli.MainRunInit3
