/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Cli.Io -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDropSpe -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Runtime.AllocShims
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5PublicSplitSigned1Decomp
import GeneratedLean.VDec.CliV5PublicSplitSigned2Decomp

/-!
# `public::{split_signed, read_bundle::{closure#0}}` Contracts (`Cli.MainRunBundleLeaves2`)

Proves `0-sorry` contracts `split_signed_atom_ok` (`92i`) and `read_bundle_closure_atom_ok` (`54i`)
for `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk Reaches MachineRegs
  regsOwn StackBelow
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  fdCredit fsTreeOwn roDataAtomLoaded_noRelocs
  bupd_intro bupd_mono sepExists_intro sepExists_elim
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord
  RustVecU8Own SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn
)
open LibsignalBinary.Proofs.Cli.IoBase (IoPlacement IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (IO_CALL_PHYS IO_CALL_SLOTS)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  splitId splitSigned pathBytes SplitIdResultOwn SplitSignedResultOwn
  CliParsePlacement CliParseLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDefs (PATH_PHYS PATH_SLOTS)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30
  cli_drop_glue_spe_any_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  BundleFileValidRead bundleReadFileOpt
  storesPathSpec_frameX16 storesPathSpec_frameX30 CliMainRunLeafDeps
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice pack_spe_invalid_state
)
open LibsignalBinary.Proofs.Cli.MainRunReloc (speAnyOwn_detach6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  splitSignedAtom readBundleClosureAtom
  pers_pair reaches_drop_ro len_leBytes32 len_leBytes64 len_leBytes128 le128_append64
  ze64_tr32_4 ze64_tr32_6 ze64_tr32_14 ze64_tr32_22
  reaches_pull_pure_4 reaches_mat_uninit aligned_off_props ptsToU64_pair_eq
  reaches_prep_overlap14 reaches_prep_overlap22 extract_malformed_words extract_unreadable_slices
  readFileBundleSpec_frameX16 readFileBundleSpec_frameX30 read_file_bundle_sym_ok
  splitIdSpec_frameX16 splitIdSpec_frameX30 split_id_atom_ok
)
open LibsignalBinary.Generated.Cli (
  cst4_offcAtom cst16_off0Atom cst16_off20Atom
  lanon_003f00a79e91920624d59726495b7b90_64Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom
)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5PublicSplitSigned1Decomp (
  cliPublicSplitSigned1_ccTable cliPublicSplitSigned1_hints
  cliPublicSplitSigned1_l1 cliPublicSplitSigned1_l2
  cliPublicSplitSigned1_atom_ok cliPublicSplitSigned1_no_tpidr
)
open GeneratedLean.VDec.CliV5PublicSplitSigned2Decomp (
  cliPublicSplitSigned2_ccTable cliPublicSplitSigned2_hints cliPublicSplitSigned2_l2
  cliPublicSplitSigned2_lowerSoundWith
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeAnySpec_frameX16 dropGlueSpeAnySpec_frameX30

theorem reaches_stack_bound {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B rest : SepProp} {sp : BitVec 64} {cap : Nat} {post : BitVec 64 → SepProp}
    (hk : cap ≤ sp.toNat → Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ StackBelow sp cap ∗ rest) post := by
  have hdup : StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
    unfold StackBelow
    exact Entails.trans (sepConj_mono_left _ (pers_pair Entails.rfl Entails.rfl))
      (Entails.of_eq (sepConj_assoc _ _ _))
  refine Reaches.mono_pre (by sep_rw [hdup]; sep_perm) (Reaches.pure_left hk)

private theorem leBytes32_split_u64 (w : BitVec 64) :
    leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) = leBytes64 w := by
  have hb (a b : BitVec 8)
      (h : ∀ i < 8, a.getLsbD i = b.getLsbD i) : a = b :=
    BitVec.eq_of_getLsbD_eq h
  dsimp only [leBytes32, leBytes64, List.cons_append, List.nil_append]
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) ?_
  refine congrArg₂ List.cons (hb _ _ fun i hi => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;> (try omega) <;> simp) rfl

private theorem ptsToU64_eq_u32_pair (p : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsToU64 p dq w =
      (ptsToU32 p dq (w.truncate 32) ∗ ptsToU32 (p + 4#64) dq ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [← leBytes32_split_u64 w, ptsTo_append (addr := p) (by simp)]
  simp

private theorem splitId_rest_le {bs rest : List (BitVec 8)} {id : BitVec 32}
    (h : splitId bs = some (id, rest)) : rest.length + 4 = bs.length := by
  rcases bs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, r⟩⟩⟩⟩ <;> simp [splitId] at h
  rcases h with ⟨_, rfl⟩; simp

private theorem pack_malf14_cst20_spe {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst bufPtr : BitVec 64)
    (hdst48 : dst.toNat + 48 ≤ 2 ^ 64) (hbuf_ne : bufPtr ≠ 0#64)
    (hbuf_bnd : bufPtr.toNat + 14 ≤ 2 ^ 64) :
    (ptsTo dst .full (leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0)) ∗
      ptsTo (dst + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
      ptsTo (dst + 32#64) .full
        (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
          leBytes64 6#64) ∗
      (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
        ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ∗
      m.Block bufPtr 14) ⊢
    SignalProtocolErrorAnyOwn m.Block dst .full := by
  have hcst_eq : leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0) =
      leBytes64 (speTagBaseWord + 1#64) ++ leBytes64 14#64 := by decide
  have hbuf14 : (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
      ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) =
      ptsTo bufPtr .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
    have h := ptsTo_append (addr := bufPtr) (dq := .full)
      (bs1 := (leBytes64 0x656d726f666c616d#64).take 6)
      (bs2 := leBytes64 0x656c69662064656d#64) (by decide)
    simpa using h.symm
  have hhdr24 : (dst + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hvec : (ptsToU64 (dst + 8#64) .full 14#64 ∗
      ptsTo (dst + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) ∗
      ptsTo bufPtr .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) ∗
      m.Block bufPtr 14) ⊢
      RustVecU8Own m.Block (dst + 8#64) .full
        ((leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64) := by
    rw [← ptsToU64_pair_eq (dst + 16#64) bufPtr 14#64]
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ 14)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [show (14 : Nat) ≠ 0 by decide, ↓reduceIte,
      show ((leBytes64 0x656d726f666c616d#64).take 6 ++
        leBytes64 0x656c69662064656d#64).length = 14 by decide,
      Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hhdr24, Nat.le_refl _, by decide, hbuf_ne, hbuf_bnd⟩
      (by sep_cancel)
  rw [hcst_eq, ← ptsToU64_pair_eq dst (speTagBaseWord + 1#64) 14#64, hbuf14]
  sep_rw [hvec]
  exact Entails.trans (by sep_perm)
    (pack_spe_invalid_state m.Block
      (msgBs := (leBytes64 0x656d726f666c616d#64).take 6 ++ leBytes64 0x656c69662064656d#64)
      (tail16 := leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
        leBytes64 6#64)
      hdst48 rfl)

private theorem bupd_prep_overlap14 {bs8 : List (BitVec 8)} (p : BitVec 64) (hl8 : bs8.length = 8) :
    (ptsTo p .full bs8 ∗ ptsToUninit (p + 8#64) 6) ⊢
      |==> (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 6#64) 8) := by
  have hsplit : ptsTo p .full bs8 =
      (ptsTo p .full (bs8.take 6) ∗ ptsTo (p + 6#64) .full (bs8.drop 6)) := by
    conv_lhs => rw [← List.take_append_drop 6 bs8]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := bs8.take 6) (bs2 := bs8.drop 6) (by simp [hl8])
    rwa [show (bs8.take 6).length = 6 by simp [hl8]] at h
  rw [hsplit]
  have hdrop := ProofLib.Core.V5.entails_ptsTo_to_uninit_frame AtomSep.IPM.instIpmLogicAtomSep
    (ptsTo (p + 6#64) .full (bs8.drop 6) ∗ (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 8#64) 6))
    (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 8#64) 6) (p + 6#64) (bs8.drop 6) 2 rfl
    (by simp [hl8])
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (p + 6#64) .full (bs8.drop 6) ∗ (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 8#64) 6)) ?_
  refine Entails.trans hdrop (bupd_mono ?_)
  have hmerge : ptsToUninit (p + 6#64) 8 = (ptsToUninit (p + 6#64) 2 ∗ ptsToUninit (p + 8#64) 6) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := p + 6#64) (m := 2) (n := 6) (by decide)
  rw [hmerge]
  change (ptsToUninit (p + 6#64) 2 ∗ (ptsTo p .full (bs8.take 6) ∗ ptsToUninit (p + 8#64) 6)) ⊢ _
  sep_perm

private theorem bupd_prep_overlap22 {bs16 : List (BitVec 8)} (p : BitVec 64) (hl16 : bs16.length = 16) :
    (ptsTo p .full bs16 ∗ ptsToUninit (p + 16#64) 6) ⊢
      |==> (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 14#64) 8) := by
  have hsplit : ptsTo p .full bs16 =
      (ptsTo p .full (bs16.take 14) ∗ ptsTo (p + 14#64) .full (bs16.drop 14)) := by
    conv_lhs => rw [← List.take_append_drop 14 bs16]
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := bs16.take 14) (bs2 := bs16.drop 14) (by simp [hl16])
    rwa [show (bs16.take 14).length = 14 by simp [hl16]] at h
  rw [hsplit]
  have hdrop := ProofLib.Core.V5.entails_ptsTo_to_uninit_frame AtomSep.IPM.instIpmLogicAtomSep
    (ptsTo (p + 14#64) .full (bs16.drop 14) ∗ (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 16#64) 6))
    (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 16#64) 6) (p + 14#64) (bs16.drop 14) 2 rfl
    (by simp [hl16])
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (p + 14#64) .full (bs16.drop 14) ∗ (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 16#64) 6)) ?_
  refine Entails.trans hdrop (bupd_mono ?_)
  have hmerge : ptsToUninit (p + 14#64) 8 = (ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 6) := by
    simpa [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToUninit_add (addr := p + 14#64) (m := 2) (n := 6) (by decide)
  rw [hmerge]
  change (ptsToUninit (p + 14#64) 2 ∗ (ptsTo p .full (bs16.take 14) ∗ ptsToUninit (p + 16#64) 6)) ⊢ _
  sep_perm

private theorem wp_bupd_frame {P Q F G : SepProp}
    [hElim : @AtomSep.IPM.ElimBupd SepProp AtomSep.IPM.instIpmLogicAtomSep G]
    (hUpd : P ⊢ |==> Q) (hPre : (Q ∗ F) ⊢ G) : (P ∗ F) ⊢ G :=
  Entails.trans (sepConj_mono_left F hUpd)
    (Entails.trans (AtomSep.bupd_frame_r Q F)
      (Entails.trans (bupd_mono hPre) hElim.elim_bupd))

private theorem bupd_ptsTo_to_uninit (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  have h1 := ProofLib.Core.V5.entails_ptsTo_to_uninit_frame AtomSep.IPM.instIpmLogicAtomSep
    (ptsTo p .full bs ∗ emp) emp p bs n rfl h
  refine Entails.trans (by sep_perm : ptsTo p .full bs ⊢ ptsTo p .full bs ∗ emp)
    (Entails.trans h1 (bupd_mono ?_))
  change (ptsToUninit p n ∗ emp) ⊢ ptsToUninit p n
  sep_perm

private theorem bupd_forget_splitId_ok48 (p w0 w2 w3 : BitVec 64) (id : BitVec 32)
    (pad4 tail16 : List (BitVec 8)) (hpad4 : pad4.length = 4) (htail16 : tail16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU32 (p + 8#64) .full id ∗ ptsTo (p + 12#64) .full pad4 ∗
      ptsToU64 (p + 16#64) .full w2 ∗ ptsToU64 (p + 24#64) .full w3 ∗
      ptsTo (p + 32#64) .full tail16) ⊢
    |==> ptsToUninit p 48 := by
  have h1 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := bupd_ptsTo_to_uninit p _ 8 rfl
  have h2 : ptsToU32 (p + 8#64) .full id ⊢ |==> ptsToUninit (p + 8#64) 4 :=
    bupd_ptsTo_to_uninit (p + 8#64) _ 4 rfl
  have h3 : ptsTo (p + 12#64) .full pad4 ⊢ |==> ptsToUninit (p + 12#64) 4 :=
    bupd_ptsTo_to_uninit (p + 12#64) _ 4 hpad4
  have h4 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 :=
    bupd_ptsTo_to_uninit (p + 16#64) _ 8 rfl
  have h5 : ptsToU64 (p + 24#64) .full w3 ⊢ |==> ptsToUninit (p + 24#64) 8 :=
    bupd_ptsTo_to_uninit (p + 24#64) _ 8 rfl
  have h6 : ptsTo (p + 32#64) .full tail16 ⊢ |==> ptsToUninit (p + 32#64) 16 :=
    bupd_ptsTo_to_uninit (p + 32#64) _ 16 htail16
  have hall := ProofLib.Arm64.V5.bupd_sep_pair h1
    (ProofLib.Arm64.V5.bupd_sep_pair h2
      (ProofLib.Arm64.V5.bupd_sep_pair h3
        (ProofLib.Arm64.V5.bupd_sep_pair h4
          (ProofLib.Arm64.V5.bupd_sep_pair h5 h6))))
  refine Entails.trans hall (bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 4) (n := 36) (by decide),
      ptsToUninit_add (addr := (p + 8#64) + 4#64) (m := 4) (n := 32) (by decide),
      ptsToUninit_add (addr := ((p + 8#64) + 4#64) + 4#64) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := (((p + 8#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

private theorem cli_drop_glue_spe_any_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (physAvail slotsAvail : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id) ctx
      { stackNeed := 32 + m.freeStackNeed
        pre := fun rb => SignalProtocolErrorAnyOwn m.Block rb.x0 .full ∗ m.Heap physAvail slotsAvail
        post := fun rb _ => ptsToUninit rb.x0 48 ∗ m.Heap physAvail slotsAvail } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  have h := cli_drop_glue_spe_any_atom_ok m rb.x0 physAvail slotsAvail hpl_d hctx_d hrt hm
    rb (32 + m.freeStackNeed) hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.StoresDropSpe.dropGlueSpeAnySpec] at h
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true rfl] at h
  dsimp only
  exact Reaches.mono_pre (by sep_frame) h

private theorem rust_alloc_fixed_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sz physAvail slotsAvail : Nat)
    (hsz_lo : 1 ≤ sz) (hsz_hi : sz ≤ MAX_MALLOC_REQ)
    (hpl_rt : LibsignalBinary.Proofs.Runtime.Spec.RuntimePlacement pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
      { stackNeed := m.mallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 sz ∧ rb.x1 = 1#64 ∧
            mallocPhysCost sz ≤ physAvail ∧ mallocSlotsCost sz ≤ slotsAvail⌝ ∗
          m.Heap physAvail slotsAvail
        post := fun _ rb' =>
          ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
            rb'.x0.toNat + sz ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + sz ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb'.x0 sz ∗ m.Block rb'.x0 sz ∗
          m.Heap (physAvail - mallocPhysCost sz) (slotsAvail - mallocSlotsCost sz) } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx0, hx1, hphys, hslots⟩
  have h := rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl_rt hrt hm
    rb m.mallocStackNeed hsp (Nat.le_refl _)
  dsimp only [VerifiedLibraries.RustStd.rdlAllocSpec] at h
  have hsz_lt : sz < 2 ^ 64 := Nat.lt_of_le_of_lt hsz_hi (by decide)
  have hx0_tn : rb.x0.toNat = sz := by rw [hx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt]
  have hx1_tn : rb.x1.toNat = 1 := by rw [hx1]; rfl
  rw [hx0_tn] at h
  have hpure : 1 ≤ sz ∧ sz ≤ MAX_MALLOC_REQ ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ sz ∧
      mallocPhysCost sz ≤ physAvail ∧ mallocSlotsCost sz ≤ slotsAvail :=
    ⟨hsz_lo, hsz_hi, by omega, by omega, hphys, hslots⟩
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true hpure] at h
  dsimp only
  exact Reaches.mono_pre (by sep_frame) h

private def SplitIdPrePure (dst fp fl filePtr : BitVec 64) (fileBs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : Prop :=
  fp = filePtr ∧ fl = BitVec.ofNat 64 fileBs.length ∧
    fileBs.length < 2 ^ 63 ∧ dst.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
    mallocPhysCost 14 ≤ physAvail ∧ mallocSlotsCost 14 ≤ slotsAvail

private theorem split_id_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (filePtr : BitVec 64) (dqFile : Dfrac) (fileBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_p : ctx ⊢ CliParseLoadedCtx pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.splitIdAtom.id) ctx
      { stackNeed := 96 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)
        pre := fun rb =>
          ⌜SplitIdPrePure rb.x0 rb.x1 rb.x2 filePtr fileBs physAvail slotsAvail⌝ ∗
          ptsToUninit rb.x0 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
        post := fun rb _ =>
          SplitIdResultOwn m.Block rb.x0 filePtr fileBs ∗
          ptsTo filePtr dqFile fileBs ∗
          m.Heap (physAvail - mallocPhysCost 14) (slotsAvail - mallocSlotsCost 14) } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx1, hx2, hlen63, hx048, hf_bnd, hphys, hslots⟩
  have h := split_id_atom_ok m rb.x0 filePtr dqFile fileBs physAvail slotsAvail
    hpl_p hpl_d hctx_p hctx_d hrt hm rb (96 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed))
    hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.splitIdSpec] at h
  have hpure : rb.x0 = rb.x0 ∧ rb.x1 = filePtr ∧ rb.x2 = BitVec.ofNat 64 fileBs.length ∧
      fileBs.length < 2 ^ 63 ∧ rb.x0.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
      mallocPhysCost 14 ≤ physAvail ∧ mallocSlotsCost 14 ≤ slotsAvail :=
    ⟨rfl, hx1, hx2, hlen63, hx048, hf_bnd, hphys, hslots⟩
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true hpure] at h
  dsimp only
  exact Reaches.mono_pre (by sep_frame) h

/-! ## 1. `public::split_signed` (`splitSignedAtom`, `92i`) -/

@[expose] def splitSignedSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr filePtr : BitVec 64) (dqFile : Dfrac)
    (fileBs : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 192 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = filePtr ∧ rb.x2 = BitVec.ofNat 64 fileBs.length ∧
      fileBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
      2 * mallocPhysCost 14 ≤ physAvail ∧ 2 * mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    SplitSignedResultOwn m.Block sretPtr filePtr fileBs ∗
    ptsTo filePtr dqFile fileBs ∗
    m.Heap (physAvail - 2 * mallocPhysCost 14) (slotsAvail - 2 * mallocSlotsCost 14)

#derive_abi_frames splitSignedSpec

theorem split_signed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr filePtr : BitVec 64) (dqFile : Dfrac) (fileBs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_p : ctx ⊢ CliParseLoadedCtx pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr splitSignedAtom.id) ctx
      (splitSignedSpec m sretPtr filePtr dqFile fileBs physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded splitSignedAtom pl :=
    Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded splitSignedAtom pl :=
    Entails.trans (by sep_cancel)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl_p.no_veneers splitSignedAtom.id))
  have hro_malf : ctx ⊢
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
        0x656d726f666c616d#64 ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
        0x656c69662064656d#64 :=
    Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
      (extract_malformed_words pl)
  have hro_cst20 : ctx ⊢
      AtomSep.ptsToU128 (pl.atomAddr cst16_off20Atom.id) .discarded
        ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) := by
    have h0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off20Atom.id) .discarded cst16_off20Atom.bytes :=
      Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
        (roDataAtomLoaded_noRelocs rfl (by decide))
    have heq : cst16_off20Atom.bytes = leBytes128 ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) := by
      decide
    simpa [AtomSep.ptsToU128, heq] using h0
  let pa1 := physAvail - mallocPhysCost 14
  let sa1 := slotsAvail - mallocSlotsCost 14
  let pa2 := pa1 - mallocPhysCost 14
  let sa2 := sa1 - mallocSlotsCost 14
  have hsid_ok := split_id_poly_ok m filePtr dqFile fileBs physAvail slotsAvail
    hpl_p hpl_d hctx_p hctx_d hrt hm
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_p.runtime hrt
  have halloc := rust_alloc_fixed_ok m 14 pa1 sa1 (by decide) (by decide) hpl_p.runtime hrt hm
  have hdrop := cli_drop_glue_spe_any_poly_ok m pa2 sa2 hpl_d hctx_d hrt hm
  let callees : List (Arm64ExtCallee onExit ctx cliPublicSplitSigned2_ccTable .sysv) :=
    [ Arm64ExtCallee.ofAbiCallOk 0 1 3 1
        (pl.atomAddr LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.splitIdAtom.id)
        (fun xs => match xs with
          | [dst, fp, fl] =>
            ⌜SplitIdPrePure dst fp fl filePtr fileBs physAvail slotsAvail⌝ ∗
            ptsToUninit dst 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [dst, _, _] =>
            SplitIdResultOwn m.Block dst filePtr fileBs ∗
            ptsTo filePtr dqFile fileBs ∗ m.Heap pa1 sa1
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hsid_ok,
      Arm64ExtCallee.ofAbiCallOk 1 2 0 0 (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
      Arm64ExtCallee.ofAbiCallOk 2 3 2 1 (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym)
        (fun xs => match xs with
          | [sz, al] =>
            ⌜sz = 14#64 ∧ al = 1#64 ∧ mallocPhysCost 14 ≤ pa1 ∧ mallocSlotsCost 14 ≤ sa1⌝ ∗
            m.Heap pa1 sa1
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [bufPtr] =>
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 14 ≤ USER_VA_LIMIT ∧
              bufPtr.toNat + 14 ≤ 2 ^ 64⌝ ∗
            ptsToUninit bufPtr 14 ∗ m.Block bufPtr 14 ∗ m.Heap pa2 sa2
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc,
      Arm64ExtCallee.ofAbiCallOk 6 4 1 1
        (pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id)
        (fun xs => match xs with
          | [p] => SignalProtocolErrorAnyOwn m.Block p .full ∗ m.Heap pa2 sa2
          | _ => ⌜False⌝)
        (fun xs _ => match xs with
          | [p] => ptsToUninit p 48 ∗ m.Heap pa2 sa2
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdrop ]
  let extraSymAddr : SymId → BitVec 64 := fun s =>
    if s == 3 then pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id
    else if s == 4 then pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id
    else if s == 5 then pl.atomAddr cst16_off20Atom.id
    else 0#64
  let maxCS := 96 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)
  have hLinked := arm64ProgLinked_midFn_ext
    (entrySym := 100) (entryCcId := 0) (entryAddr := pl.atomAddr splitSignedAtom.id)
    (entryStack := 96 + maxCS) (cc := aapcs64CallConv 3 1 0 0 false)
    (fn := cliPublicSplitSigned2_l2)
    (callees := callees) (extraSymAddr := extraSymAddr)
    (by decide)
    (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk]; decide)
    (fun envCtx hSym hInd hConv hEnvCalls => by
      refine cliPublicSplitSigned2_lowerSoundWith onExit pl ctx envCtx maxCS
        (fun d => Arm64ExtCallee.stackOf 100 (96 + maxCS) callees d.sym)
        hcode hven
        (by
          intro d hd
          simp only [cliPublicSplitSigned2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · simp only [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              List.foldr_cons, List.foldr_nil, maxCS]
            exact Nat.le_refl _
          · simp only [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              List.foldr_cons, List.foldr_nil, VerifiedLibraries.RustStd.rustNoAllocShimSpec, maxCS]
            exact Nat.zero_le _
          · simp only [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              List.foldr_cons, List.foldr_nil, maxCS]
            exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_left _ _)
          · simp only [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
              List.foldr_cons, List.foldr_nil, maxCS]
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _))
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd
          simp only [cliPublicSplitSigned2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]; rfl⟩
          · exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                LinkPlacement.resolveTarget, VerifiedLibraries.RustStd.rustNoAllocShimSym]⟩
          · exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                LinkPlacement.resolveTarget, VerifiedLibraries.RustStd.rustAllocSym]⟩
          · exact ⟨rfl, rfl, by
              simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk]; rfl⟩))
        (by
          intro d hd
          simp only [cliPublicSplitSigned2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rw [hSym]
          rcases hd with rfl | rfl <;>
            simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSymAddr] <;>
            rfl)
        (by
          intro d hd
          simp only [cliPublicSplitSigned2_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rw [hSym]
          rcases hd with rfl
          simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk, extraSymAddr]
          rfl))
  have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 100) (ccId := 0)
    (nArgs := 3) (nRets := 1) (abiSpec := splitSignedSpec m sretPtr filePtr dqFile fileBs physAvail slotsAvail)
    hLinked
    (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
    (by
      simp only [Arm64ExtCallee.stackOf, callees, Arm64ExtCallee.ofAbiCallOk,
        List.foldr_cons, List.foldr_nil, splitSignedSpec, maxCS]
      change 96 + (96 + Nat.max m.mallocStackNeed (32 + m.freeStackNeed)) ≤ _
      omega)
    (fun xs => match xs with
      | [a0, a1, a2] =>
        ⌜a0 = sretPtr ∧ a1 = filePtr ∧ a2 = BitVec.ofNat 64 fileBs.length ∧
          fileBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
          2 * mallocPhysCost 14 ≤ physAvail ∧ 2 * mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun _ _ =>
      SplitSignedResultOwn m.Block sretPtr filePtr fileBs ∗
      ptsTo filePtr dqFile fileBs ∗
      m.Heap (physAvail - 2 * mallocPhysCost 14) (slotsAvail - 2 * mallocSlotsCost 14))
    (fun _ => Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun xs hLen => by
      match xs with
      | [a0, a1, a2] =>
        have hadd_ro : ctx ⊢
            (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
              0x656d726f666c616d#64 ∗
             ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
              0x656c69662064656d#64) ∗
            AtomSep.ptsToU128 (pl.atomAddr cst16_off20Atom.id) .discarded
              ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) :=
          pers_pair hro_malf hro_cst20
        refine Entails.trans (sepConj_mono_left _ hadd_ro) ?_
        dsimp only
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜a0 = sretPtr ∧ a1 = filePtr ∧ a2 = BitVec.ofNat 64 fileBs.length ∧
            fileBs.length < 2 ^ 63 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ filePtr.toNat + fileBs.length ≤ 2 ^ 64 ∧
            2 * mallocPhysCost 14 ≤ physAvail ∧ 2 * mallocSlotsCost 14 ≤ slotsAvail⌝ ∗
          (ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id) .discarded
              0x656d726f666c616d#64 ∗
           ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_67Atom.id + 6#64) .discarded
              0x656c69662064656d#64 ∗
           AtomSep.ptsToU128 (pl.atomAddr cst16_off20Atom.id) .discarded
              ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) ∗
           ptsToUninit sretPtr 48 ∗ ptsTo filePtr dqFile fileBs ∗ m.Heap physAvail slotsAvail)) ?_
        apply pure_sepConj_elim_left
        rintro ⟨rfl, rfl, rfl, hlen63, hsret48, hf_bnd, hphys2, hslots2⟩
        have hpa_sub : pa2 = physAvail - 2 * mallocPhysCost 14 := by dsimp [pa2, pa1]; omega
        have hsa_sub : sa2 = slotsAvail - 2 * mallocSlotsCost 14 := by dsimp [sa2, sa1]; omega
        rw [ptsToUninit_add (addr := a0) (m := 28) (n := 20) (by decide),
            ptsToUninit_add (addr := a0 + 28#64) (m := 4) (n := 16) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_materialize (a0 + 28#64)
        intro pad4' hpad4'
        have hre_a0 : (ptsToUninit a0 28 ∗ ptsTo (a0 + 28#64) .full pad4' ∗ ptsToUninit (a0 + 32#64) 16) ⊢
            |==> ptsToUninit a0 48 := by
          refine Entails.trans (by sep_perm : _ ⊢
            ptsTo (a0 + 28#64) .full pad4' ∗ (ptsToUninit a0 28 ∗ ptsToUninit (a0 + 32#64) 16)) ?_
          refine Entails.trans (sepConj_mono_left _ (bupd_ptsTo_to_uninit (a0 + 28#64) pad4' 4 hpad4')) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
          rw [ptsToUninit_add (addr := a0) (m := 28) (n := 20) (by decide),
              ptsToUninit_add (addr := a0 + 28#64) (m := 4) (n := 16) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        prog_inline
        intro ab hab
        prog_alloca_split (ab 0) into [48]
        prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢
          ⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗ _) ?_
        apply pure_sepConj_elim_left; intro hab0_bnd
        have hab0_48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := hab0_bnd
        have hphys1 : mallocPhysCost 14 ≤ physAvail := by omega
        have hslots1 : mallocSlotsCost 14 ≤ slotsAvail := by omega
        have hsid_pure : SplitIdPrePure (ab 0) a1 (BitVec.ofNat 64 fileBs.length) a1 fileBs
            physAvail slotsAvail := ⟨rfl, rfl, hlen63, hab0_48, hf_bnd, hphys1, hslots1⟩
        refine wpProgOps_call_ext_gpr1 (xs := [ab 0, a1, BitVec.ofNat 64 fileBs.length])
          rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
          (by
            dsimp only
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit (ab 0) 48 ∗ ptsTo a1 dqFile fileBs ∗ m.Heap physAvail slotsAvail) ∗ _)
              (sepConj_mono_left _ (pure_sepConj_intro_left hsid_pure Entails.rfl)))
          (fun _sidRet => by
            dsimp only
            cases hsid : splitId fileBs with
            | none =>
              have hss_none : splitSigned fileBs = none := by simp [splitSigned, hsid]
              dsimp only [SplitIdResultOwn]; rw [hsid]; dsimp only
              sep_rw [speAnyOwn_detach6 m.Block (ab 0)]
              simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
              apply sepExists_elim; intro w0; apply sepExists_elim; intro w1
              apply sepExists_elim; intro w2; apply sepExists_elim; intro w3
              apply sepExists_elim; intro w4; apply sepExists_elim; intro w5
              apply pure_sepConj_elim_left; rintro ⟨_, hw0_ne2, _⟩
              rw [ptsToU64_eq_u32_pair (ab 0 + 8#64) .full w1]
              prog_steps_block
              have hw0_ne : (w0 + 2#64 != 0#64) = true := by
                simp only [bne_iff_ne]; intro h; apply hw0_ne2
                dsimp [resultOkNeg2Word]; bv_omega
              simp only [hw0_ne, ↓reduceIte]
              have hp45 : (ptsToU64 (ab 0 + 32#64) .full w4 ∗ ptsToU64 (ab 0 + 40#64) .full w5) =
                  AtomSep.ptsToU128 (ab 0 + 32#64) .full (w5 ++ w4) := by
                dsimp only [AtomSep.ptsToU128]; rw [le128_append64]
                simpa [BitVec.add_assoc, BitVec.reduceAdd] using ptsToU64_pair_eq (ab 0 + 32#64) w4 w5
              sep_rw [Entails.of_eq hp45]
              rw [ptsToUninit_add (addr := a0) (m := 8) (n := 20) (by decide),
                  ptsToUninit_add (addr := a0 + 8#64) (m := 8) (n := 12) (by decide),
                  ptsToUninit_add (addr := (a0 + 8#64) + 8#64) (m := 8) (n := 4) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              prog_steps_block
              have hre_a0_24 : (ptsToUninit (a0 + 24#64) 4 ∗ ptsTo (a0 + 28#64) .full pad4') ⊢
                  |==> ptsToUninit (a0 + 24#64) 8 := by
                refine Entails.trans (by sep_perm : _ ⊢
                  ptsTo (a0 + 28#64) .full pad4' ∗ ptsToUninit (a0 + 24#64) 4) ?_
                refine Entails.trans (sepConj_mono_left _ (bupd_ptsTo_to_uninit (a0 + 28#64) pad4' 4 hpad4')) ?_
                refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
                rw [ptsToUninit_add (addr := a0 + 24#64) (m := 4) (n := 4) (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToUninit (a0 + 24#64) 4 ∗ ptsTo (a0 + 28#64) .full pad4') ∗ _) ?_
              refine wp_bupd_frame hre_a0_24 ?_
              prog_steps_block
              have hre_ab0 : (ptsToU64 (ab 0) .full w0 ∗
                  ptsToU32 (ab 0 + 8#64) .full (BitVec.truncate 32 w1) ∗
                  ptsToU32 (ab 0 + 12#64) .full (BitVec.truncate 32 (w1 >>> 32)) ∗
                  ptsToU64 (ab 0 + 16#64) .full w2 ∗ ptsToU64 (ab 0 + 24#64) .full w3 ∗
                  AtomSep.ptsToU128 (ab 0 + 32#64) .full (w5 ++ w4)) ⊢
                  |==> ptsToUninit (ab 0) 48 := by
                have h1 : ptsToU64 (ab 0) .full w0 ⊢ |==> ptsToUninit (ab 0) 8 :=
                  bupd_ptsTo_to_uninit (ab 0) _ 8 rfl
                have h2 : ptsToU32 (ab 0 + 8#64) .full (BitVec.truncate 32 w1) ⊢
                    |==> ptsToUninit (ab 0 + 8#64) 4 := bupd_ptsTo_to_uninit (ab 0 + 8#64) _ 4 rfl
                have h3 : ptsToU32 (ab 0 + 12#64) .full (BitVec.truncate 32 (w1 >>> 32)) ⊢
                    |==> ptsToUninit (ab 0 + 12#64) 4 := bupd_ptsTo_to_uninit (ab 0 + 12#64) _ 4 rfl
                have h4 : ptsToU64 (ab 0 + 16#64) .full w2 ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 :=
                  bupd_ptsTo_to_uninit (ab 0 + 16#64) _ 8 rfl
                have h5 : ptsToU64 (ab 0 + 24#64) .full w3 ⊢ |==> ptsToUninit (ab 0 + 24#64) 8 :=
                  bupd_ptsTo_to_uninit (ab 0 + 24#64) _ 8 rfl
                have h6 : AtomSep.ptsToU128 (ab 0 + 32#64) .full (w5 ++ w4) ⊢
                    |==> ptsToUninit (ab 0 + 32#64) 16 := bupd_ptsTo_to_uninit (ab 0 + 32#64) _ 16 rfl
                refine Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h1
                  (ProofLib.Arm64.V5.bupd_sep_pair h2
                    (ProofLib.Arm64.V5.bupd_sep_pair h3
                      (ProofLib.Arm64.V5.bupd_sep_pair h4
                        (ProofLib.Arm64.V5.bupd_sep_pair h5 h6))))) (bupd_mono ?_)
                rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 40) (by decide),
                    ptsToUninit_add (addr := ab 0 + 8#64) (m := 4) (n := 36) (by decide),
                    ptsToUninit_add (addr := (ab 0 + 8#64) + 4#64) (m := 4) (n := 32) (by decide),
                    ptsToUninit_add (addr := ((ab 0 + 8#64) + 4#64) + 4#64) (m := 8) (n := 24) (by decide),
                    ptsToUninit_add (addr := (((ab 0 + 8#64) + 4#64) + 4#64) + 8#64) (m := 8) (n := 16) (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
              have hw1_ins : bvInsertBits 32 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w1))
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 (w1 >>> 32))) = w1 := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                rw [ProofLib.V4.bvInsertBits_getLsbD _ _ _ _ hi]
                simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
                  BitVec.getLsbD_ushiftRight]
                by_cases h32 : i < 32
                · simp [h32, hi, show ¬ (32 ≤ i) by omega]
                · simp [hi, show 32 ≤ i by omega, show i - 32 < 32 by omega,
                    show i - 32 < 64 by omega, show 32 + (i - 32) = i by omega]
              rw [hw1_ins]
              have hmono := m.Heap_mono
                (phys := pa1) (phys' := physAvail - 2 * mallocPhysCost 14)
                (slots := sa1) (slots' := slotsAvail - 2 * mallocSlotsCost 14)
                (by dsimp [pa1]; omega) (by dsimp [sa1]; omega)
              sep_rw [hmono]
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToU64 (ab 0) .full w0 ∗
                  ptsToU32 (ab 0 + 8#64) .full (BitVec.truncate 32 w1) ∗
                  ptsToU32 (ab 0 + 12#64) .full (BitVec.truncate 32 (w1 >>> 32)) ∗
                  ptsToU64 (ab 0 + 16#64) .full w2 ∗ ptsToU64 (ab 0 + 24#64) .full w3 ∗
                  AtomSep.ptsToU128 (ab 0 + 32#64) .full (w5 ++ w4)) ∗ _) ?_
              refine Entails.trans (sepConj_mono_left _ hre_ab0) ?_
              refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
              refine Entails.trans (bupd_mono ?_) (by rw [AtomSep.bupd_trans]; exact Entails.rfl)
              prog_reclaim
              dsimp only [matchGprList, SplitSignedResultOwn, Val.encodeLE, Val.as64]
              rw [hss_none]; dsimp only
              rw [le128_append64, ← ptsToU64_pair_eq (a0 + 32#64) w4 w5]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              have hre := speAnyOwn_reattach6 m.Block (dst := a0)
                (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) hsret48
              change _ ⊢ SignalProtocolErrorAnyOwn m.Block a0 .full ∗ ptsTo a1 dqFile fileBs ∗
                m.Heap (physAvail - 2 * mallocPhysCost 14) (slotsAvail - 2 * mallocSlotsCost 14)
              sep_rw [hre]; sep_cancel
            | some p =>
              rcases p with ⟨id, rest⟩
              have hrest_eq := splitId_rest_le hsid
              have hrest_tn : (BitVec.ofNat 64 rest.length).toNat = rest.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              dsimp only [SplitIdResultOwn]; rw [hsid]; dsimp only
              simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
              apply sepExists_elim; intro pad4; apply sepExists_elim; intro tail16
              apply pure_sepConj_elim_left; rintro ⟨_, hpad4, htail16⟩
              prog_steps_block
              have hok_eq : (resultOkNeg2Word + 2#64 != 0#64) = false := by decide
              simp only [hok_eq, Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              split_ifs with h64bv
              · -- `64 ≤ rest.length`
                have h64 : 64 ≤ rest.length := by
                  simp only [BitVec.ule, decide_eq_true_eq] at h64bv
                  rw [hrest_tn] at h64bv; exact h64bv
                have hss_ok : splitSigned fileBs =
                    some (id, rest.take (rest.length - 64), rest.drop (rest.length - 64)) := by
                  simp [splitSigned, hsid, h64]
                prog_steps_block
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 (ab 0) .full resultOkNeg2Word ∗ ptsToU32 (ab 0 + 8#64) .full id ∗
                    ptsTo (ab 0 + 12#64) .full pad4 ∗ ptsToU64 (ab 0 + 16#64) .full (a1 + 4#64) ∗
                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
                    ptsTo (ab 0 + 32#64) .full tail16) ∗ _) ?_
                refine wp_bupd_frame (bupd_forget_splitId_ok48 (ab 0) _ _ _ _ pad4 tail16 hpad4 htail16) ?_
                prog_ext_call! => _
                prog_steps_block
                have hpa1_ge : mallocPhysCost 14 ≤ pa1 := by dsimp [pa1]; omega
                have hsa1_ge : mallocSlotsCost 14 ≤ sa1 := by dsimp [sa1]; omega
                refine wpProgOps_call_ext_gpr1 (xs := [14#64, 1#64])
                  rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl
                  (by
                    dsimp only
                    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa1 sa1 ∗ _)
                      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hpa1_ge, hsa1_ge⟩ Entails.rfl)))
                  (fun bufPtr => by
                    dsimp only
                    simp only [sepConj_assoc]
                    apply pure_sepConj_elim_left; rintro ⟨hbuf_ne, _, _, hbuf_bnd⟩
                    prog_steps_block
                    simp only [beq_iff_eq, hbuf_ne, ↓reduceIte]
                    rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide)]
                    prog_steps_block
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToU64 bufPtr .full 0x656d726f666c616d#64 ∗ ptsToUninit (bufPtr + 8#64) 6) ∗ _) ?_
                    refine wp_bupd_frame (bupd_prep_overlap14 bufPtr rfl) ?_
                    rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 32) (by decide),
                        ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 24) (by decide),
                        ptsToUninit_add (addr := (ab 0 + 16#64) + 8#64) (m := 8) (n := 16) (by decide),
                        ptsToUninit_add (addr := ((ab 0 + 16#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    prog_steps_block
                    have hcst20_val : Val.encodeLE MemW.w128 (Val.v128 ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64))) =
                        leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0) := by decide
                    have hsym3 :
                        (progArch arm64V4Arch LeakModel.erased
                          (Arm64ExtCallee.progOf 100 0 cliPublicSplitSigned2_l2
                            (FrameChunksAbLayout cliPublicSplitSigned2_hints.frameSize
                              cliPublicSplitSigned2_hints.chunks))
                          (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr splitSignedAtom.id) callees extraSymAddr)
                          {} (fun o _ => onExit o)).symAddr
                        (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr splitSignedAtom.id) callees extraSymAddr) 3 =
                        pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id := by
                      dsimp only [progArch, arm64V4Arch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf,
                        callees, Arm64ExtCallee.ofAbiCallOk, extraSymAddr]
                      rfl
                    have hpack_ab0 :
                        (ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)))) ∗
                         ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 bufPtr)) ∗
                         ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 14#64)) ∗
                         ptsTo (ab 0 + 32#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                         ptsTo (ab 0 + 40#64) .full (leBytes64 6#64) ∗
                         ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
                         ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64) ∗
                         m.Block bufPtr 14) ⊢
                        SignalProtocolErrorAnyOwn m.Block (ab 0) .full := by
                      rw [hcst20_val]
                      dsimp only [Val.encodeLE]
                      have h16_1 : (ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr) ∗
                          ptsTo (ab 0 + 24#64) .full (leBytes64 14#64)) =
                          ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr ++ leBytes64 14#64) := by
                        simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
                          ptsToU64_pair_eq (ab 0 + 16#64) bufPtr 14#64
                      have h16_2 : (ptsTo (ab 0 + 32#64) .full
                            (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                          ptsTo (ab 0 + 40#64) .full (leBytes64 6#64)) =
                          ptsTo (ab 0 + 32#64) .full
                            (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ++
                              leBytes64 6#64) := by
                        simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
                          ptsToU64_pair_eq (ab 0 + 32#64)
                            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) 6#64
                      refine Entails.trans (by sep_perm : _ ⊢
                        ptsTo (ab 0) .full (leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0)) ∗
                        (ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr) ∗
                          ptsTo (ab 0 + 24#64) .full (leBytes64 14#64)) ∗
                        (ptsTo (ab 0 + 32#64) .full
                            (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                          ptsTo (ab 0 + 40#64) .full (leBytes64 6#64)) ∗
                        (ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
                          ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64)) ∗
                        m.Block bufPtr 14) ?_
                      rw [h16_1, h16_2]
                      exact pack_malf14_cst20_spe m (ab 0) bufPtr hab0_48 hbuf_ne hbuf_bnd
                    rw [hsym3]
                    refine wpProgOps_call_ext_gpr1 (xs := [ab 0])
                      rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) rfl rfl
                      (by
                        dsimp only
                        refine Entails.trans (by sep_perm : _ ⊢
                          ((ptsTo (ab 0) .full (Val.encodeLE MemW.w128 (Val.v128 ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)))) ∗
                            ptsTo (ab 0 + 16#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 bufPtr)) ∗
                            ptsTo (ab 0 + 24#64) .full (Val.encodeLE MemW.w64 (Val.int W.w64 14#64)) ∗
                            ptsTo (ab 0 + 32#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                            ptsTo (ab 0 + 40#64) .full (leBytes64 6#64) ∗
                            ptsTo bufPtr .full ((leBytes64 0x656d726f666c616d#64).take 6) ∗
                            ptsTo (bufPtr + 6#64) .full (leBytes64 0x656c69662064656d#64) ∗
                            m.Block bufPtr 14) ∗ m.Heap pa2 sa2) ∗ _)
                          (sepConj_mono_left _ (sepConj_mono_left _ hpack_ab0)))
                      (fun _dropRet => by
                        dsimp only
                        rw [ptsToUninit_add (addr := a0) (m := 8) (n := 20) (by decide),
                            ptsToUninit_add (addr := a0 + 8#64) (m := 8) (n := 12) (by decide),
                            ptsToUninit_add (addr := (a0 + 8#64) + 8#64) (m := 8) (n := 4) (by decide),
                            ptsToUninit_add (addr := a0 + 32#64) (m := 8) (n := 8) (by decide)]
                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                        prog_steps_block
                        prog_reclaim
                        dsimp only [matchGprList, SplitSignedResultOwn, Val.encodeLE, Val.as64, Val.asInt]
                        rw [hss_ok]; dsimp only
                        have htake_len : (rest.take (rest.length - 64)).length = rest.length - 64 := by simp
                        have hsub64 : BitVec.ofNat 64 rest.length - 64#64 =
                            BitVec.ofNat 64 (rest.take (rest.length - 64)).length := by
                          rw [htake_len]
                          apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_sub_of_le (by
                              rw [BitVec.le_def, hrest_tn]
                              change 64 ≤ rest.length; omega),
                            hrest_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rw [hsub64, ← hpa_sub, ← hsa_sub]
                        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad4'))
                        refine Entails.trans ?_ (sepConj_mono_left _
                          (pure_sepConj_intro_left ⟨hsret48, hpad4'⟩ Entails.rfl))
                        dsimp only [ptsToU64, ptsToU32, resultOkNeg2Word]
                        sep_cancel))
              · -- `rest.length < 64`
                have hlt64 : ¬ 64 ≤ rest.length := by
                  simp only [BitVec.ule, decide_eq_true_eq] at h64bv
                  rw [hrest_tn] at h64bv; exact h64bv
                have hss_none : splitSigned fileBs = none := by simp [splitSigned, hsid, hlt64]
                prog_steps_block
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToU64 (ab 0) .full resultOkNeg2Word ∗ ptsToU32 (ab 0 + 8#64) .full id ∗
                    ptsTo (ab 0 + 12#64) .full pad4 ∗ ptsToU64 (ab 0 + 16#64) .full (a1 + 4#64) ∗
                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 rest.length) ∗
                    ptsTo (ab 0 + 32#64) .full tail16) ∗ _) ?_
                refine wp_bupd_frame (bupd_forget_splitId_ok48 (ab 0) _ _ _ _ pad4 tail16 hpad4 htail16) ?_
                prog_ext_call! => _
                prog_steps_block
                have hpa1_ge : mallocPhysCost 14 ≤ pa1 := by dsimp [pa1]; omega
                have hsa1_ge : mallocSlotsCost 14 ≤ sa1 := by dsimp [sa1]; omega
                refine wpProgOps_call_ext_gpr1 (xs := [14#64, 1#64])
                  rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl
                  (by
                    dsimp only
                    refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa1 sa1 ∗ _)
                      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hpa1_ge, hsa1_ge⟩ Entails.rfl)))
                  (fun bufPtr => by
                    dsimp only
                    simp only [sepConj_assoc]
                    apply pure_sepConj_elim_left; rintro ⟨hbuf_ne, _, _, hbuf_bnd⟩
                    prog_steps_block
                    simp only [beq_iff_eq, hbuf_ne, ↓reduceIte]
                    rw [ptsToUninit_add (addr := bufPtr) (m := 8) (n := 6) (by decide)]
                    prog_steps_block
                    have hsym3 :
                        (progArch arm64V4Arch LeakModel.erased
                          (Arm64ExtCallee.progOf 100 0 cliPublicSplitSigned2_l2
                            (FrameChunksAbLayout cliPublicSplitSigned2_hints.frameSize
                              cliPublicSplitSigned2_hints.chunks))
                          (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr splitSignedAtom.id) callees extraSymAddr)
                          {} (fun o _ => onExit o)).symAddr
                        (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr splitSignedAtom.id) callees extraSymAddr) 3 =
                        pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id := by
                      dsimp only [progArch, arm64V4Arch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf,
                        callees, Arm64ExtCallee.ofAbiCallOk, extraSymAddr]
                      rfl
                    rw [hsym3]
                    have hp_ab16 : (ptsTo (ab 0 + 16#64) .full (leBytes64 bufPtr) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 14#64)) =
                        AtomSep.ptsToU128 (ab 0 + 16#64) .full ((14#64 : BitVec 64) ++ bufPtr) := by
                      dsimp only [AtomSep.ptsToU128]; rw [le128_append64]
                      simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
                        ptsToU64_pair_eq (ab 0 + 16#64) bufPtr 14#64
                    have hp_ab32 : (ptsTo (ab 0 + 32#64) .full
                          (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                        ptsTo (ab 0 + BitVec.ofNat 64 (32 + 8)) .full (leBytes64 6#64)) =
                        AtomSep.ptsToU128 (ab 0 + 32#64) .full
                          ((6#64 : BitVec 64) ++ pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) := by
                      dsimp only [AtomSep.ptsToU128]; rw [le128_append64]
                      simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
                        ptsToU64_pair_eq (ab 0 + 32#64)
                          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) 6#64
                    sep_rw [Entails.of_eq hp_ab16, Entails.of_eq hp_ab32]
                    prog_steps_block
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToU64 bufPtr .full 0x656d726f666c616d#64 ∗ ptsToUninit (bufPtr + 8#64) 6) ∗ _) ?_
                    refine wp_bupd_frame (bupd_prep_overlap14 bufPtr rfl) ?_
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToUninit a0 28 ∗ ptsTo (a0 + 28#64) .full pad4' ∗ ptsToUninit (a0 + 32#64) 16) ∗ _) ?_
                    refine wp_bupd_frame hre_a0 ?_
                    rw [ptsToUninit_add (addr := a0) (m := 16) (n := 32) (by decide),
                        ptsToUninit_add (addr := a0 + 16#64) (m := 16) (n := 16) (by decide)]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    prog_steps_block
                    have hre_ab0 : (ptsToUninit (ab 0) 16 ∗
                        AtomSep.ptsToU128 (ab 0 + 16#64) .full ((14#64 : BitVec 64) ++ bufPtr) ∗
                        AtomSep.ptsToU128 (ab 0 + 32#64) .full
                          ((6#64 : BitVec 64) ++ pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ⊢
                        |==> ptsToUninit (ab 0) 48 := by
                      have h1 : AtomSep.ptsToU128 (ab 0 + 16#64) .full ((14#64 : BitVec 64) ++ bufPtr) ⊢
                          |==> ptsToUninit (ab 0 + 16#64) 16 :=
                        bupd_ptsTo_to_uninit (ab 0 + 16#64) _ 16 rfl
                      have h2 : AtomSep.ptsToU128 (ab 0 + 32#64) .full
                            ((6#64 : BitVec 64) ++ pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id) ⊢
                          |==> ptsToUninit (ab 0 + 32#64) 16 :=
                        bupd_ptsTo_to_uninit (ab 0 + 32#64) _ 16 rfl
                      refine Entails.trans (by sep_perm : _ ⊢
                        (AtomSep.ptsToU128 (ab 0 + 16#64) .full ((14#64 : BitVec 64) ++ bufPtr) ∗
                         AtomSep.ptsToU128 (ab 0 + 32#64) .full
                           ((6#64 : BitVec 64) ++ pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗
                        ptsToUninit (ab 0) 16) ?_
                      refine Entails.trans (sepConj_mono_left _ (ProofLib.Arm64.V5.bupd_sep_pair h1 h2)) ?_
                      refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
                      rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 32) (by decide),
                          ptsToUninit_add (addr := ab 0 + 16#64) (m := 16) (n := 16) (by decide)]
                      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsToUninit (ab 0) 16 ∗
                       AtomSep.ptsToU128 (ab 0 + 16#64) .full ((14#64 : BitVec 64) ++ bufPtr) ∗
                       AtomSep.ptsToU128 (ab 0 + 32#64) .full
                         ((6#64 : BitVec 64) ++ pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_64Atom.id)) ∗ _) ?_
                    refine Entails.trans (sepConj_mono_left _ hre_ab0) ?_
                    refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                    refine Entails.trans (bupd_mono ?_) (by rw [AtomSep.bupd_trans]; exact Entails.rfl)
                    prog_reclaim
                    dsimp only [matchGprList, SplitSignedResultOwn, Val.encodeLE, Val.as64]
                    rw [hss_none]; dsimp only
                    have hcst20_val : leBytes128 ((14#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) =
                        leBytes128 (word128OfBytesLE cst16_off20Atom.bytes 0) := by decide
                    rw [hcst20_val, le128_append64, le128_append64, ← hpa_sub, ← hsa_sub]
                    have hpack_a0 := pack_malf14_cst20_spe m a0 bufPtr hsret48 hbuf_ne hbuf_bnd
                    sep_rw [hpack_a0]
                    sep_cancel)))
  simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
    Arm64ExtCallee.ofAbiCallOk] using hRes

/-! ## 2. `public::read_bundle::{closure#0}` (`readBundleClosureAtom`, `54i`) -/

@[expose] def readBundleClosureSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr dirPtr namePtr : BitVec 64)
    (dqDir dqName dqFs : Dfrac) (tree : FsTree)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 80 + 8496 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dirPtr ∧ rb.x2 = BitVec.ofNat 64 dirBytes.length ∧
      rb.x3 = namePtr ∧ rb.x4 = BitVec.ofNat 64 nameBytes.length ∧
      sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
      BundleFileValidRead tree dirBytes nameBytes ∧
      PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ physAvail ∧
      PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ (pa' sa' : Nat),
      ⌜physAvail - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa' ∧
        slotsAvail - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa'⌝ ∗
      ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
        (bundleReadFileOpt tree.entries dirBytes nameBytes) ∗
      ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa'

#derive_abi_frames readBundleClosureSpec

private def StoresPathPrePure (dst dPtr dLen nPtr nLen dirPtr namePtr : BitVec 64)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) : Prop :=
  dPtr = dirPtr ∧ dLen = BitVec.ofNat 64 dirBytes.length ∧
  nPtr = namePtr ∧ nLen = BitVec.ofNat 64 nameBytes.length ∧
  dst.toNat + 24 ≤ 2 ^ 64 ∧
  dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
  dirBytes.length + 1 + nameBytes.length ≤ 8192 ∧
  PATH_PHYS ≤ physAvail ∧ PATH_SLOTS ≤ slotsAvail

private theorem stores_path_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id) ctx
      { stackNeed := 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)
        pre := fun rb =>
          ⌜StoresPathPrePure rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 dirPtr namePtr dirBytes nameBytes
            physAvail slotsAvail⌝ ∗
          ptsToUninit rb.x0 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          m.Heap physAvail slotsAvail
        post := fun rb _ =>
          RustVecU8Own m.Block rb.x0 .full (pathBytes dirBytes nameBytes) ∗
          ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          m.Heap (physAvail - PATH_PHYS) (slotsAvail - PATH_SLOTS) } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx1, hx2, hx3, hx4, hdst, hd, hn, h8192, hpp, hps⟩
  have h := deps.path_ok rb.x0 dirPtr namePtr dqDir dqName dirBytes nameBytes physAvail slotsAvail
    rb (240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed)) hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunDefs.storesPathSpec] at h
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true
    ⟨rfl, hx1, hx2, hx3, hx4, hdst, hd, hn, h8192, hpp, hps⟩] at h
  exact Reaches.mono_pre (by sep_frame) h

private def ReadFileBundlePrePure (dst pPtr pLen : BitVec 64) (tree : FsTree)
    (dirBytes nameBytes : List (BitVec 8)) (pa sa : Nat) : Prop :=
  pLen = BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length ∧
  dst ≠ 0#64 ∧ dst.toNat % 8 = 0 ∧ dst.toNat + 24 ≤ 2 ^ 64 ∧
  pPtr.toNat + (pathBytes dirBytes nameBytes).length ≤ 2 ^ 64 ∧
  BundleFileValidRead tree dirBytes nameBytes ∧
  IO_CALL_PHYS ≤ pa ∧ IO_CALL_SLOTS ≤ sa

private theorem read_file_bundle_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqFs : Dfrac) (tree : FsTree) (dirBytes nameBytes : List (BitVec 8)) (pa sa : Nat)
    (hpl_io : IoPlacement pl) (hctx_io : ctx ⊢ IoLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr LibsignalBinary.Proofs.Cli.IoBase.readFileSym) ctx
      { stackNeed := 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
        pre := fun rb =>
          ⌜ReadFileBundlePrePure rb.x8 rb.x0 rb.x1 tree dirBytes nameBytes pa sa⌝ ∗
          ptsToUninit rb.x8 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          ptsTo rb.x0 .full (pathBytes dirBytes nameBytes) ∗ m.Heap pa sa
        post := fun rb _ =>
          openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo rb.x0 .full (pathBytes dirBytes nameBytes) ∗
          match bundleReadFileOpt tree.entries dirBytes nameBytes with
          | some outBs =>
            ∃ₛ (fCap : Nat) (fPtr : BitVec 64) (pa' sa' : Nat),
              ⌜outBs.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                fCap ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                pa - IO_CALL_PHYS ≤ pa' ∧ sa - IO_CALL_SLOTS ≤ sa' ∧
                outBs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fPtr ≠ 0#64 ∧ fPtr.toNat + fCap ≤ 2 ^ 64⌝ ∗
              ptsToU64 rb.x8 .full (BitVec.ofNat 64 fCap) ∗
              ptsToU64 (rb.x8 + 8#64) .full fPtr ∗
              ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
              ptsTo fPtr .full outBs ∗
              VecU8Tail m.Block fCap fPtr .full outBs ∗
              m.Heap pa' sa'
          | none =>
            ∃ₛ (pa' sa' : Nat),
              ⌜pa - IO_CALL_PHYS ≤ pa' ∧ sa - IO_CALL_SLOTS ≤ sa'⌝ ∗
              ptsToU64 rb.x8 .full (-1#64) ∗
              ptsToUninit (rb.x8 + 8#64) 16 ∗
              m.Heap pa' sa' } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine reaches_pull_pure_4 ?_
  rintro ⟨hx1, hnz, hal, hdst, hp, hvalid, hpa, hsa⟩
  have h := read_file_bundle_sym_ok m rb.x8 rb.x0 dqFs .full tree dirBytes nameBytes pa sa
    hpl_io hctx_io hm rb
    (8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)) hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.MainRunBundleLeaves.readFileBundleSpec] at h
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true
    ⟨rfl, rfl, hx1, hnz, hal, hdst, hp, hvalid, hpa, hsa⟩] at h
  exact Reaches.mono_pre (by sep_frame) h

private theorem rust_dealloc_poly_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pa sa : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym) ctx
      { stackNeed := m.freeStackNeed
        pre := fun rb =>
          ⌜rb.x0 ≠ 0#64⌝ ∗ ptsToUninit rb.x0 rb.x1.toNat ∗ m.Block rb.x0 rb.x1.toNat ∗ m.Heap pa sa
        post := fun _ _ => m.Heap pa sa } := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine reaches_pull_pure_4 ?_
  intro hnz
  have h := dealloc_no_refund_in_runtime_ctx m rb.x0 rb.x1.toNat pa sa hpl_d hrt hm
    rb m.freeStackNeed hsp (Nat.le_refl _)
  dsimp only [LibsignalBinary.Proofs.Cli.StoresDrop1.freeBlockNoRefundSpec] at h
  rw [LibsignalBinary.Proofs.Cli.StoresDrop1.pure_eq_true ⟨rfl, hnz⟩] at h
  exact Reaches.mono_pre (by sep_frame) h

theorem read_bundle_closure_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (deps : CliMainRunLeafDeps onExit pl ctx m)
    (sretPtr dirPtr namePtr : BitVec 64)
    (dqDir dqName dqFs : Dfrac) (tree : FsTree)
    (dirBytes nameBytes : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl_io : IoPlacement pl) (hpl_p : CliParsePlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_io : ctx ⊢ IoLoadedCtx pl) (hctx_p : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr readBundleClosureAtom.id) ctx
      (readBundleClosureSpec m sretPtr dirPtr namePtr dqDir dqName dqFs tree
        dirBytes nameBytes physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded readBundleClosureAtom pl :=
    Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded readBundleClosureAtom pl :=
    Entails.trans (by sep_cancel)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl_p.no_veneers readBundleClosureAtom.id))
  have hro_unr : ctx ⊢
      AtomSep.ptsToU128 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
        (word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0) ∗
      ptsToU64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
        (word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0) := by
    have hraw : ctx ⊢
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id) .discarded
          (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) ∗
        ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id + 14#64) .discarded
          ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) :=
      Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
        (extract_unreadable_slices pl)
    have h16 : lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16 =
        leBytes128 (word128OfBytesLE (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0) := by
      decide
    have h8 : (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8 =
        leBytes64 (word64OfBytesLE ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0) := by
      decide
    dsimp only [AtomSep.ptsToU128, ptsToU64]
    rw [← h16, ← h8]; exact hraw
  have hro_cst0 : ctx ⊢
      AtomSep.ptsToU128 (pl.atomAddr cst16_off0Atom.id) .discarded
        ((22#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) := by
    have hraw : ctx ⊢ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded cst16_off0Atom.bytes :=
      Entails.trans (Entails.trans hctx_p (by unfold CliParseLoadedCtx; sep_cancel))
        (roDataAtomLoaded_noRelocs rfl (by decide))
    have hbytes : cst16_off0Atom.bytes = leBytes128 ((22#64 : BitVec 64) ++ (speTagBaseWord + 1#64)) := by
      decide
    dsimp only [AtomSep.ptsToU128]; rw [← hbytes]; exact hraw
  let pa1 := physAvail - PATH_PHYS
  let sa1 := slotsAvail - PATH_SLOTS
  let pa2_min := pa1 - IO_CALL_PHYS
  let sa2_min := sa1 - IO_CALL_SLOTS
  let pa3_min := pa2_min - mallocPhysCost 22
  let sa3_min := sa2_min - mallocSlotsCost 22
  have hpath_ok := stores_path_poly_ok m deps dirPtr namePtr dqDir dqName dirBytes nameBytes
    physAvail slotsAvail
  have hread_ok := read_file_bundle_poly_ok m dqFs tree dirBytes nameBytes pa1 sa1 hpl_io hctx_io hm
  have hdealloc_ok := rust_dealloc_poly_ok m pa3_min sa3_min hpl_d hrt hm
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hpl_p.runtime hrt
  have halloc := rust_alloc_fixed_ok m 22 pa2_min sa2_min (by decide) (by decide)
    hpl_p.runtime hrt hm
  let callees : List (Arm64ExtCallee onExit ctx cliPublicSplitSigned1_ccTable) := [
    Arm64ExtCallee.ofAbiCallOk 0 1 5 0
      (pl.atomAddr rNvNtCs1I412x8Eqqt_13libsignal_cli6stores4pathAtom.id)
      (fun xs => match xs with
        | [dst, dp, dl, np, nl] =>
          ⌜StoresPathPrePure dst dp dl np nl dirPtr namePtr dirBytes nameBytes physAvail slotsAvail⌝ ∗
          ptsToUninit dst 24 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          m.Heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun xs _ => match xs with
        | [dst, _, _, _, _] =>
          RustVecU8Own m.Block dst .full (pathBytes dirBytes nameBytes) ∗
          ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          m.Heap pa1 sa1
        | _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hpath_ok,
    Arm64ExtCallee.ofAbiCallOkSret 1 2 2
      (pl.symAddr LibsignalBinary.Proofs.Cli.IoBase.readFileSym)
      (fun sret xs => match xs with
        | [pp, pln] =>
          ⌜ReadFileBundlePrePure sret pp pln tree dirBytes nameBytes pa1 sa1⌝ ∗
          ptsToUninit sret 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          ptsTo pp .full (pathBytes dirBytes nameBytes) ∗ m.Heap pa1 sa1
        | _ => ⌜False⌝)
      (fun sret xs => match xs with
        | [pp, _] =>
          openatCap ∗ fsTreeOwn dqFs tree ∗ ptsTo pp .full (pathBytes dirBytes nameBytes) ∗
          match bundleReadFileOpt tree.entries dirBytes nameBytes with
          | some outBs =>
            ∃ₛ (fCap : Nat) (fPtr : BitVec 64) (pa' sa' : Nat),
              ⌜outBs.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                fCap ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                pa1 - IO_CALL_PHYS ≤ pa' ∧ sa1 - IO_CALL_SLOTS ≤ sa' ∧
                outBs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fPtr ≠ 0#64 ∧ fPtr.toNat + fCap ≤ 2 ^ 64⌝ ∗
              ptsToU64 sret .full (BitVec.ofNat 64 fCap) ∗
              ptsToU64 (sret + 8#64) .full fPtr ∗
              ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
              ptsTo fPtr .full outBs ∗
              VecU8Tail m.Block fCap fPtr .full outBs ∗
              m.Heap pa' sa'
          | none =>
            ∃ₛ (pa' sa' : Nat),
              ⌜pa1 - IO_CALL_PHYS ≤ pa' ∧ sa1 - IO_CALL_SLOTS ≤ sa'⌝ ∗
              ptsToU64 sret .full (-1#64) ∗
              ptsToUninit (sret + 8#64) 16 ∗
              m.Heap pa' sa'
        | _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hread_ok,
    Arm64ExtCallee.ofAbiCallOk 2 3 3 0
      (pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym)
      (fun xs => match xs with
        | [p, sz, _] =>
          ⌜p ≠ 0#64⌝ ∗ ptsToUninit p sz.toNat ∗ m.Block p sz.toNat ∗ m.Heap pa3_min sa3_min
        | _ => ⌜False⌝)
      (fun _ _ => m.Heap pa3_min sa3_min)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hdealloc_ok,
    Arm64ExtCallee.ofAbiCallOk 3 4 0 0
      (pl.symAddr VerifiedLibraries.RustStd.rustNoAllocShimSym)
      (fun _ => emp) (fun _ _ => emp)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim,
    Arm64ExtCallee.ofAbiCallOk 4 5 2 1
      (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym)
      (fun xs => match xs with
        | [sz, al] =>
          ⌜sz = 22#64 ∧ al = 1#64 ∧ mallocPhysCost 22 ≤ pa2_min ∧ mallocSlotsCost 22 ≤ sa2_min⌝ ∗
          m.Heap pa2_min sa2_min
        | _ => ⌜False⌝)
      (fun _ rs => match rs with
        | [bufPtr] =>
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + 22 ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + 22 ≤ 2 ^ 64⌝ ∗
          ptsToUninit bufPtr 22 ∗ m.Block bufPtr 22 ∗ m.Heap pa3_min sa3_min
        | _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  ]
  let extraSymAddr : SymId → BitVec 64 := fun s =>
    if s == 5 then pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_65Atom.id
    else if s == 6 then pl.atomAddr cst16_off0Atom.id
    else if s == 7 then pl.atomAddr cst4_offcAtom.id
    else 0#64
  let maxCS : Nat := 8496 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
  by_cases hMax : 80 + maxCS ≤ 0xfffffffffffffff0
  · have hLinked : Arm64ProgLinked onExit ctx
        (Arm64ExtCallee.progOf 100 0 cliPublicSplitSigned1_l2
          (FrameChunksAbLayoutMin (80 + maxCS) 80 cliPublicSplitSigned1_hints.chunks))
        (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr readBundleClosureAtom.id) callees extraSymAddr)
        (Arm64ExtCallee.stackOf 100 (80 + maxCS) callees) :=
      arm64ProgLinked_midFn_ext (cc := aapcs64CallConv 5 0 0 0 false)
        (by decide)
        (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
        (by dsimp only [callees, List.map, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret]; decide)
        (fun envCtx hSym _hInd _hConv hEnv => by
          have hMin1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWithMin onExit readBundleClosureAtom pl ctx
            cliPublicSplitSigned1_ccTable (aapcs64CallConv 5 0 0 0 false)
            cliPublicSplitSigned1_hints cliPublicSplitSigned1_l1 envCtx maxCS
            (fun d => Arm64ExtCallee.stackOf 100 (80 + maxCS) callees d.sym)
            (by decide) (by intro l hl; exact hl) hcode hven
            cliPublicSplitSigned1_atom_ok cliPublicSplitSigned1_no_tpidr
            (by
              intro d hd
              simp only [cliPublicSplitSigned1_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl
              · change 240 + Nat.max 64 (Nat.max m.mallocStackNeed m.reallocStackNeed) ≤ maxCS
                dsimp only [maxCS]; simp only [Nat.max_def]; split_ifs <;> omega
              · change 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ maxCS
                dsimp only [maxCS]; omega
              · change m.freeStackNeed ≤ maxCS
                dsimp only [maxCS]; omega
              · change 0 ≤ maxCS
                exact Nat.zero_le _
              · change m.mallocStackNeed ≤ maxCS
                dsimp only [maxCS]; omega)
            (by
              refine Arm64ExtCallee.lowerCallsBridge (ccTable := cliPublicSplitSigned1_ccTable)
                (symAddr := Arm64ExtCallee.symAddrOf 100 (pl.atomAddr readBundleClosureAtom.id)
                  callees extraSymAddr)
                (stackOf := Arm64ExtCallee.stackOf 100 (80 + maxCS) callees)
                (fun s cId c sig sp hLk hSig hCall => hEnv s cId c sig sp hLk hSig hCall) ?_
              intro desc hMem
              simp only [cliPublicSplitSigned1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl | rfl | rfl | rfl
              · refine ⟨rfl, rfl, ?_⟩
                simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl
              · refine ⟨rfl, rfl, ?_⟩
                simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl
              · refine ⟨rfl, rfl, ?_⟩
                simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, AtomSep.ObjLink.LinkPlacement.resolveTarget,
                  VerifiedLibraries.RustStd.rustDeallocSym]
              · refine ⟨rfl, rfl, ?_⟩
                simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, AtomSep.ObjLink.LinkPlacement.resolveTarget,
                  VerifiedLibraries.RustStd.rustNoAllocShimSym]
              · refine ⟨rfl, rfl, ?_⟩
                simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, AtomSep.ObjLink.LinkPlacement.resolveTarget,
                  VerifiedLibraries.RustStd.rustAllocSym])
            (by
              intro desc hMem
              simp only [cliPublicSplitSigned1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl
              rw [hSym]
              simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                Arm64ExtCallee.ofAbiCallOkSret, extraSymAddr,
                AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl)
            (by intro _ _ _ _ h; cases h)
            (by intro _ h; cases h)
            (by
              intro desc hMem
              simp only [cliPublicSplitSigned1_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl <;>
                (rw [hSym]; simp [Arm64ExtCallee.symAddrOf, callees, Arm64ExtCallee.ofAbiCallOk,
                  Arm64ExtCallee.ofAbiCallOkSret, extraSymAddr,
                  AtomSep.ObjLink.LinkPlacement.resolveTarget]; rfl))
          have hPersEmp : arm64V4Arch.logic.Persistent emp := by
            change SepPersistent emp; infer_instance
          exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
            (ctxRef := emp) (hPers := hPersEmp) (by decide)
            (by sep_cancel)
            (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hPersEmp
              cliPublicSplitSigned1_l1 {} (fun _ _ h => by cases h) (fun _ _ h => by cases h))
            hMin1)
    have hRes := abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 100) (ccId := 0)
      (nArgs := 5) (nRets := 0)
      (abiSpec := readBundleClosureSpec m sretPtr dirPtr namePtr dqDir dqName dqFs tree
        dirBytes nameBytes physAvail slotsAvail)
      hLinked
      (by rw [Arm64ExtCallee.envCtxOf_callConvs]; decide)
      (by
        change 80 + maxCS ≤ 80 + 8496 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed)
        dsimp only [maxCS]; omega)
      (fun xs => match xs with
        | [a0, a1, a2, a3, a4] =>
          ⌜a0 = sretPtr ∧ a1 = dirPtr ∧ a2 = BitVec.ofNat 64 dirBytes.length ∧
            a3 = namePtr ∧ a4 = BitVec.ofNat 64 nameBytes.length ∧
            sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
            dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
            BundleFileValidRead tree dirBytes nameBytes ∧
            PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ physAvail ∧
            PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 48 ∗ ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun _ _ =>
        ∃ₛ (pa' sa' : Nat),
          ⌜physAvail - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa' ∧
            slotsAvail - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa'⌝ ∗
          ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) sretPtr .full
            (bundleReadFileOpt tree.entries dirBytes nameBytes) ∗
          ptsTo dirPtr dqDir dirBytes ∗ ptsTo namePtr dqName nameBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa')
      (fun _ => Entails.rfl)
      (fun _ _ => Entails.rfl)
      (fun xs hLen => by
        match xs with
        | [a0, a1, a2, a3, a4] =>
          have hadd_ro := pers_pair hro_unr hro_cst0
          refine Entails.trans (sepConj_mono_left _ hadd_ro) ?_
          dsimp only
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜a0 = sretPtr ∧ a1 = dirPtr ∧ a2 = BitVec.ofNat 64 dirBytes.length ∧
              a3 = namePtr ∧ a4 = BitVec.ofNat 64 nameBytes.length ∧
              sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
              dirPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
              BundleFileValidRead tree dirBytes nameBytes ∧
              PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22 ≤ physAvail ∧
              PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22 ≤ slotsAvail⌝ ∗ _) ?_
          apply pure_sepConj_elim_left
          rintro ⟨rfl, rfl, rfl, rfl, rfl, hsret48, hdir_bnd, hname_bnd, hvalid, hphys, hslots⟩
          rw [ptsToUninit_add (addr := a0) (m := 32) (n := 16) (by decide)]
          prog_materialize (a0 + 32#64)
          intro pad16 hpad16
          have hre_a0_32 : ptsTo (a0 + 32#64) .full pad16 ⊢ |==> ptsToUninit (a0 + 32#64) 16 :=
            bupd_ptsTo_to_uninit (a0 + 32#64) pad16 16 hpad16
          prog_inline
          intro ab hab
          have hab_min : FrameChunksAbLayoutMin (80 + maxCS) 80 cliPublicSplitSigned1_hints.chunks ab := hab
          have hab0_ne : ab 0 ≠ 0#64 :=
            FrameChunksAbLayoutMin.ab_ne_zero hab_min (by decide) (by dsimp [maxCS]; omega) hMax
          have hab0_al : (ab 0).toNat % 8 = 0 := by
            rcases hab_min with ⟨sp0, hsp0_al, hsp0_min, hab_eq⟩
            have hsp0_ge : 80 + maxCS ≤ sp0.toNat := hsp0_min hMax
            have hab0_eq : ab 0 = sp0 - 80#64 := by
              rw [hab_eq]
              change sp0 + BitVec.ofInt 64 (-80) = sp0 - 80#64
              bv_omega
            rw [hab0_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ sp0.toNat; omega)]
            change (sp0.toNat - 80) % 8 = 0; omega
          prog_alloca_split (ab 0) into [24, 24]
          prog_steps_block
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗ _) ?_
          apply pure_sepConj_elim_left; intro hab0_bnd
          have hab0_48 : (ab 0).toNat + 48 ≤ 2 ^ 64 := hab0_bnd
          have hab0_24 : (ab 0).toNat + 24 ≤ 2 ^ 64 := by omega
          have hab24_24 : (ab 0 + 24#64).toNat + 24 ≤ 2 ^ 64 := by
            rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hsp_pure : StoresPathPrePure (ab 0 + 24#64) a1 (BitVec.ofNat 64 dirBytes.length)
              a3 (BitVec.ofNat 64 nameBytes.length) a1 a3 dirBytes nameBytes physAvail slotsAvail :=
            ⟨rfl, rfl, rfl, rfl, hab24_24, hdir_bnd, hname_bnd, hvalid.1, by omega, by omega⟩
          refine wpProgOps_call_ext_gpr0
            (xs := [ab 0 + 24#64, a1, BitVec.ofNat 64 dirBytes.length, a3,
              BitVec.ofNat 64 nameBytes.length])
            rfl (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl
            (by
              dsimp only
              refine Entails.trans (by sep_perm : _ ⊢
                (ptsToUninit (ab 0 + 24#64) 24 ∗ ptsTo a1 dqDir dirBytes ∗
                  ptsTo a3 dqName nameBytes ∗ m.Heap physAvail slotsAvail) ∗ _)
                (sepConj_mono_left _ (pure_sepConj_intro_left hsp_pure Entails.rfl)))
            (by
              dsimp only
              sep_rw [rustVecU8Own_open_slice m.Block (ab 0 + 24#64) .full (pathBytes dirBytes nameBytes)]
              simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
              apply sepExists_elim; intro pCap; apply sepExists_elim; intro pPtr
              apply pure_sepConj_elim_left
              rintro ⟨_, hp_le, hp_c63, hp_ne, hp_bnd, hp_len_bnd⟩
              have hp_pos : 1 ≤ (pathBytes dirBytes nameBytes).length := by
                simp [pathBytes]; omega
              have hp_cap_ne0 : pCap ≠ 0 := by omega
              have hp_cap_bv_ne0 : BitVec.ofNat 64 pCap ≠ 0#64 := by
                intro h
                have ht := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                exact hp_cap_ne0 ht
              have hp_cap_tn : (BitVec.ofNat 64 pCap).toNat = pCap := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              prog_steps_block
              have hrf_pure : ReadFileBundlePrePure (ab 0) pPtr
                  (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
                  tree dirBytes nameBytes pa1 sa1 :=
                ⟨rfl, hab0_ne, hab0_al, hab0_24, hp_len_bnd, hvalid, by dsimp [pa1]; omega,
                  by dsimp [sa1]; omega⟩
              refine wpProgOps_call_ext_sret (nArgs := 2) (sretPtr := ab 0)
                (xs := [pPtr, BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length])
                rfl
                (by
                  dsimp only [Arm64ExtCallee.envCtxOf, ProofLib.Arm64.V5.Arm64EnvCtx.withCall, callees,
                    Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret, List.foldr_cons]
                  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
                rfl rfl
                (by
                  dsimp only
                  refine Entails.trans (by sep_perm : _ ⊢
                    (ptsToUninit (ab 0) 24 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
                      ptsTo pPtr .full (pathBytes dirBytes nameBytes) ∗ m.Heap pa1 sa1) ∗ _)
                    (sepConj_mono_left _ (pure_sepConj_intro_left hrf_pure Entails.rfl)))
                (by
                  dsimp only
                  have hpa3_ge : physAvail - (PATH_PHYS + IO_CALL_PHYS + mallocPhysCost 22) ≤ pa3_min := by
                    dsimp [pa3_min, pa2_min, pa1]; omega
                  have hsa3_ge : slotsAvail - (PATH_SLOTS + IO_CALL_SLOTS + mallocSlotsCost 22) ≤ sa3_min := by
                    dsimp [sa3_min, sa2_min, sa1]; omega
                  have hp_tail_eq : VecU8Tail m.Block pCap pPtr .full (pathBytes dirBytes nameBytes) =
                      (ptsToUninit (pPtr + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
                        (pCap - (pathBytes dirBytes nameBytes).length) ∗ m.Block pPtr pCap) := by
                    unfold VecU8Tail; simp only [hp_cap_ne0, ↓reduceIte]
                  rw [hp_tail_eq]
                  have hre_pbuf : (ptsTo pPtr .full (pathBytes dirBytes nameBytes) ∗
                      ptsToUninit (pPtr + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
                        (pCap - (pathBytes dirBytes nameBytes).length)) ⊢
                      |==> ptsToUninit pPtr pCap := by
                    refine Entails.trans (sepConj_mono_left _
                      (bupd_ptsTo_to_uninit pPtr (pathBytes dirBytes nameBytes)
                        (pathBytes dirBytes nameBytes).length rfl)) ?_
                    refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
                    have hsum : (pathBytes dirBytes nameBytes).length +
                        (pCap - (pathBytes dirBytes nameBytes).length) = pCap := by omega
                    have hadd := ptsToUninit_add (addr := pPtr)
                      (m := (pathBytes dirBytes nameBytes).length)
                      (n := pCap - (pathBytes dirBytes nameBytes).length) (by omega)
                    rw [hsum] at hadd; rw [hadd]; exact Entails.rfl
                  cases hbopt : bundleReadFileOpt tree.entries dirBytes nameBytes with
                  | some outBs =>
                    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
                    apply sepExists_elim; intro fCap; apply sepExists_elim; intro fPtr
                    apply sepExists_elim; intro pa2; apply sepExists_elim; intro sa2
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜outBs.length ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                        fCap ≤ LibsignalBinary.Proofs.Cli.IoDefs.FILE_CAP ∧
                        pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2 ∧
                        outBs.length ≤ fCap ∧ fCap < 2 ^ 63 ∧ fPtr ≠ 0#64 ∧ fPtr.toNat + fCap ≤ 2 ^ 64⌝ ∗ _) ?_
                    apply pure_sepConj_elim_left
                    rintro ⟨_, _, hpa2_ge, hsa2_ge, hout_le, hfcap63, hfptr_ne, hfptr_bnd⟩
                    have hmono := m.Heap_mono (phys := pa2) (phys' := pa3_min)
                      (slots := sa2) (slots' := sa3_min)
                      (by dsimp [pa3_min, pa2_min]; omega) (by dsimp [sa3_min, sa2_min]; omega)
                    sep_rw [hmono]
                    prog_steps_block
                    have hfcap_ne_neg1 : (BitVec.ofNat 64 fCap + 1#64 == 0#64) = false := by
                      simp only [beq_eq_false_iff_ne]
                      intro h
                      have ht := congrArg BitVec.toNat h
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                        show (1#64 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
                      change fCap + 1 = 0 at ht; omega
                    simp only [hfcap_ne_neg1, Bool.false_eq_true, ↓reduceIte]
                    have hp_ab0 : (ptsToU64 (ab 0) .full (BitVec.ofNat 64 fCap) ∗
                        ptsToU64 (ab 0 + 8#64) .full fPtr) =
                        AtomSep.ptsToU128 (ab 0) .full (fPtr ++ BitVec.ofNat 64 fCap) := by
                      dsimp only [AtomSep.ptsToU128]; rw [le128_append64]
                      simpa [BitVec.add_assoc, BitVec.reduceAdd] using
                        ptsToU64_pair_eq (ab 0) (BitVec.ofNat 64 fCap) fPtr
                    sep_rw [Entails.of_eq hp_ab0]
                    rw [ptsToUninit_add (addr := a0) (m := 8) (n := 24) (by decide),
                        ptsToUninit_add (addr := a0 + 8#64) (m := 16) (n := 8) (by decide)]
                    simp only [BitVec.add_assoc, BitVec.reduceAdd]
                    prog_steps_block
                    simp only [beq_iff_eq, hp_cap_bv_ne0, ↓reduceIte]
                    prog_steps_block
                    refine Entails.trans (by sep_perm : _ ⊢
                      (ptsTo pPtr .full (pathBytes dirBytes nameBytes) ∗
                        ptsToUninit (pPtr + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
                          (pCap - (pathBytes dirBytes nameBytes).length)) ∗ _) ?_
                    refine wp_bupd_frame hre_pbuf ?_
                    refine wpProgOps_call_ext_gpr0 (xs := [pPtr, BitVec.ofNat 64 pCap, 1#64])
                      rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl
                      (by
                        dsimp only; rw [hp_cap_tn]
                        refine Entails.trans (by sep_perm : _ ⊢
                          (ptsToUninit pPtr pCap ∗ m.Block pPtr pCap ∗ m.Heap pa3_min sa3_min) ∗ _)
                          (sepConj_mono_left _ (pure_sepConj_intro_left hp_ne Entails.rfl)))
                      (by
                        prog_steps_block
                        have hre_ab0 : (AtomSep.ptsToU128 (ab 0) .full (fPtr ++ BitVec.ofNat 64 fCap) ∗
                            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
                            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ∗
                            ptsToU64 (ab 0 + 32#64) .full pPtr ∗
                            ptsToU64 (ab 0 + 40#64) .full
                              (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)) ⊢
                            |==> ptsToUninit (ab 0) 48 := by
                          have h1 : AtomSep.ptsToU128 (ab 0) .full (fPtr ++ BitVec.ofNat 64 fCap) ⊢
                              |==> ptsToUninit (ab 0) 16 := bupd_ptsTo_to_uninit (ab 0) _ 16 rfl
                          have h2 : ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outBs.length) ⊢
                              |==> ptsToUninit (ab 0 + 16#64) 8 :=
                            bupd_ptsTo_to_uninit (ab 0 + 16#64) _ 8 rfl
                          have h3 : ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ⊢
                              |==> ptsToUninit (ab 0 + 24#64) 8 :=
                            bupd_ptsTo_to_uninit (ab 0 + 24#64) _ 8 rfl
                          have h4 : ptsToU64 (ab 0 + 32#64) .full pPtr ⊢
                              |==> ptsToUninit (ab 0 + 32#64) 8 :=
                            bupd_ptsTo_to_uninit (ab 0 + 32#64) _ 8 rfl
                          have h5 : ptsToU64 (ab 0 + 40#64) .full
                                (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length) ⊢
                              |==> ptsToUninit (ab 0 + 40#64) 8 :=
                            bupd_ptsTo_to_uninit (ab 0 + 40#64) _ 8 rfl
                          refine Entails.trans (ProofLib.Arm64.V5.bupd_sep_pair h1
                            (ProofLib.Arm64.V5.bupd_sep_pair h2
                              (ProofLib.Arm64.V5.bupd_sep_pair h3
                                (ProofLib.Arm64.V5.bupd_sep_pair h4 h5)))) (bupd_mono ?_)
                          rw [ptsToUninit_add (addr := ab 0) (m := 16) (n := 32) (by decide),
                              ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 24) (by decide),
                              ptsToUninit_add (addr := (ab 0 + 16#64) + 8#64) (m := 8) (n := 16) (by decide),
                              ptsToUninit_add (addr := ((ab 0 + 16#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
                          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                        refine Entails.trans (by sep_perm : _ ⊢
                          (AtomSep.ptsToU128 (ab 0) .full (fPtr ++ BitVec.ofNat 64 fCap) ∗
                            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 outBs.length) ∗
                            ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ∗
                            ptsToU64 (ab 0 + 32#64) .full pPtr ∗
                            ptsToU64 (ab 0 + 40#64) .full
                              (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)) ∗ _) ?_
                        refine Entails.trans (sepConj_mono_left _ hre_ab0) ?_
                        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                        refine Entails.trans (bupd_mono ?_) (by rw [AtomSep.bupd_trans]; exact Entails.rfl)
                        prog_reclaim
                        dsimp only [matchGprList, ResultNeg2AnyErrOwn, Val.encodeLE, Val.as64]
                        rw [le128_append64, ← ptsToU64_pair_eq (a0 + 8#64) (BitVec.ofNat 64 fCap) fPtr]
                        simp only [BitVec.add_assoc, BitVec.reduceAdd]
                        have ha08_24 : (a0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
                          rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega)]; omega
                        have hvec := rustVecU8Own_close_slice m.Block (hdrPtr := a0 + 8#64)
                          (bufPtr := fPtr) (cap := fCap) (dq := .full) (bs := outBs)
                          ha08_24 hout_le hfcap63 hfptr_ne hfptr_bnd
                        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hvec
                        refine Entails.trans ?_ (sepExists_intro _ pa3_min)
                        refine Entails.trans ?_ (sepExists_intro _ sa3_min)
                        refine pure_sepConj_intro_left ⟨hpa3_ge, hsa3_ge⟩ ?_
                        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pad16))
                        refine Entails.trans ?_ (sepConj_mono_left _
                          (pure_sepConj_intro_left ⟨hsret48, by decide, hpad16⟩ Entails.rfl))
                        dsimp only [ptsToU64, resultOkNeg2Word] at hvec ⊢
                        sep_rw [hvec]; sep_cancel)
                  | none =>
                    simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
                    apply sepExists_elim; intro pa2; apply sepExists_elim; intro sa2
                    refine Entails.trans (by sep_perm : _ ⊢
                      ⌜pa1 - IO_CALL_PHYS ≤ pa2 ∧ sa1 - IO_CALL_SLOTS ≤ sa2⌝ ∗ _) ?_
                    apply pure_sepConj_elim_left; rintro ⟨hpa2_ge, hsa2_ge⟩
                    have hmono := m.Heap_mono (phys := pa2) (phys' := pa2_min)
                      (slots := sa2) (slots' := sa2_min)
                      (by dsimp [pa2_min]; omega) (by dsimp [sa2_min]; omega)
                    sep_rw [hmono]
                    prog_steps_block
                    have hneg1 : ((-1#64 : BitVec 64) + 1#64 == 0#64) = true := by decide
                    simp only [hneg1, ↓reduceIte]
                    prog_steps_block
                    refine wpProgOps_call_ext_gpr0 (xs := [])
                      rfl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))) rfl rfl
                      (by sep_perm)
                      (by
                        prog_steps_block
                        have hpa2_22 : mallocPhysCost 22 ≤ pa2_min := by dsimp [pa2_min, pa1]; omega
                        have hsa2_22 : mallocSlotsCost 22 ≤ sa2_min := by dsimp [sa2_min, sa1]; omega
                        refine wpProgOps_call_ext_gpr1 (xs := [22#64, 1#64])
                          rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))) rfl rfl
                          (by
                            dsimp only
                            refine Entails.trans (by sep_perm : _ ⊢ m.Heap pa2_min sa2_min ∗ _)
                              (sepConj_mono_left _
                                (pure_sepConj_intro_left ⟨rfl, rfl, hpa2_22, hsa2_22⟩ Entails.rfl)))
                          (fun errBuf => by
                            dsimp only
                            simp only [sepConj_assoc]
                            apply pure_sepConj_elim_left; rintro ⟨herr_ne, _, _, herr_bnd⟩
                            prog_steps_block
                            simp only [beq_iff_eq, herr_ne, ↓reduceIte]
                            rw [ptsToUninit_add (addr := errBuf) (m := 16) (n := 6) (by decide)]
                            prog_steps_block
                            refine Entails.trans (by sep_perm : _ ⊢
                              (ptsTo errBuf .full
                                  (Val.encodeLE MemW.w128 (Val.v128
                                    (word128OfBytesLE
                                      (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0))) ∗
                                ptsToUninit (errBuf + 16#64) 6) ∗ _) ?_
                            refine wp_bupd_frame (bupd_prep_overlap22 errBuf rfl) ?_
                            refine Entails.trans (by sep_perm : _ ⊢ ptsTo (a0 + 32#64) .full pad16 ∗ _) ?_
                            refine wp_bupd_frame hre_a0_32 ?_
                            rw [ptsToUninit_add (addr := a0) (m := 16) (n := 16) (by decide),
                                ptsToUninit_add (addr := a0 + 16#64) (m := 8) (n := 8) (by decide),
                                ptsToUninit_add (addr := a0 + 32#64) (m := 8) (n := 8) (by decide)]
                            simp only [BitVec.add_assoc, BitVec.reduceAdd]
                            prog_steps_block
                            have hp_cap_bne : (BitVec.ofNat 64 pCap != 0#64) = true :=
                              bne_iff_ne.mpr hp_cap_bv_ne0
                            simp only [hp_cap_bne, ↓reduceIte]
                            prog_steps_block
                            refine Entails.trans (by sep_perm : _ ⊢
                              (ptsTo pPtr .full (pathBytes dirBytes nameBytes) ∗
                                ptsToUninit (pPtr + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
                                  (pCap - (pathBytes dirBytes nameBytes).length)) ∗ _) ?_
                            refine wp_bupd_frame hre_pbuf ?_
                            refine wpProgOps_call_ext_gpr0 (xs := [pPtr, BitVec.ofNat 64 pCap, 1#64])
                              rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl
                              (by
                                dsimp only; rw [hp_cap_tn]
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (ptsToUninit pPtr pCap ∗ m.Block pPtr pCap ∗ m.Heap pa3_min sa3_min) ∗ _)
                                  (sepConj_mono_left _ (pure_sepConj_intro_left hp_ne Entails.rfl)))
                              (by
                                prog_steps_block
                                have hre_ab0 : (ptsToU64 (ab 0) .full (-1#64) ∗
                                    ptsToUninit (ab 0 + 8#64) 16 ∗
                                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ∗
                                    ptsToU64 (ab 0 + 32#64) .full pPtr ∗
                                    ptsToU64 (ab 0 + 40#64) .full
                                      (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)) ⊢
                                    |==> ptsToUninit (ab 0) 48 := by
                                  have h1 : ptsToU64 (ab 0) .full (-1#64) ⊢ |==> ptsToUninit (ab 0) 8 :=
                                    bupd_ptsTo_to_uninit (ab 0) _ 8 rfl
                                  have h2 : ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ⊢
                                      |==> ptsToUninit (ab 0 + 24#64) 8 :=
                                    bupd_ptsTo_to_uninit (ab 0 + 24#64) _ 8 rfl
                                  have h3 : ptsToU64 (ab 0 + 32#64) .full pPtr ⊢
                                      |==> ptsToUninit (ab 0 + 32#64) 8 :=
                                    bupd_ptsTo_to_uninit (ab 0 + 32#64) _ 8 rfl
                                  have h4 : ptsToU64 (ab 0 + 40#64) .full
                                        (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length) ⊢
                                      |==> ptsToUninit (ab 0 + 40#64) 8 :=
                                    bupd_ptsTo_to_uninit (ab 0 + 40#64) _ 8 rfl
                                  refine Entails.trans (by sep_perm : _ ⊢
                                    (ptsToU64 (ab 0) .full (-1#64) ∗
                                      ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ∗
                                      ptsToU64 (ab 0 + 32#64) .full pPtr ∗
                                      ptsToU64 (ab 0 + 40#64) .full
                                        (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)) ∗
                                    ptsToUninit (ab 0 + 8#64) 16) ?_
                                  refine Entails.trans (sepConj_mono_left _
                                    (ProofLib.Arm64.V5.bupd_sep_pair h1
                                      (ProofLib.Arm64.V5.bupd_sep_pair h2
                                        (ProofLib.Arm64.V5.bupd_sep_pair h3 h4)))) ?_
                                  refine Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_)
                                  rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 40) (by decide),
                                      ptsToUninit_add (addr := ab 0 + 8#64) (m := 16) (n := 24) (by decide),
                                      ptsToUninit_add (addr := (ab 0 + 8#64) + 16#64) (m := 8) (n := 16) (by decide),
                                      ptsToUninit_add (addr := ((ab 0 + 8#64) + 16#64) + 8#64) (m := 8) (n := 8) (by decide)]
                                  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
                                refine Entails.trans (by sep_perm : _ ⊢
                                  (ptsToU64 (ab 0) .full (-1#64) ∗
                                    ptsToUninit (ab 0 + 8#64) 16 ∗
                                    ptsToU64 (ab 0 + 24#64) .full (BitVec.ofNat 64 pCap) ∗
                                    ptsToU64 (ab 0 + 32#64) .full pPtr ∗
                                    ptsToU64 (ab 0 + 40#64) .full
                                      (BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)) ∗ _) ?_
                                refine Entails.trans (sepConj_mono_left _ hre_ab0) ?_
                                refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                                refine Entails.trans (bupd_mono ?_) (by rw [AtomSep.bupd_trans]; exact Entails.rfl)
                                prog_reclaim
                                dsimp only [matchGprList, ResultNeg2AnyErrOwn, Val.encodeLE, Val.as64]
                                rw [le128_append64, ← ptsToU64_pair_eq a0 (speTagBaseWord + 1#64) 22#64]
                                let msg22 :=
                                  (leBytes128 (word128OfBytesLE
                                    (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0)).take 14 ++
                                  leBytes64 (word64OfBytesLE
                                    ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0)
                                have hmsg22_len : msg22.length = 22 := by decide
                                have hbuf22 : (ptsTo errBuf .full
                                      ((leBytes128 (word128OfBytesLE
                                        (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0)).take 14) ∗
                                    ptsTo (errBuf + 14#64) .full
                                      (leBytes64 (word64OfBytesLE
                                        ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0))) =
                                    ptsTo errBuf .full msg22 := by
                                  have h := ptsTo_append (addr := errBuf) (dq := .full)
                                    (bs1 := (leBytes128 (word128OfBytesLE
                                      (lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.take 16) 0)).take 14)
                                    (bs2 := leBytes64 (word64OfBytesLE
                                      ((lanon_003f00a79e91920624d59726495b7b90_65Atom.bytes.drop 14).take 8) 0))
                                    (by decide)
                                  simpa [msg22] using h.symm
                                have ha08_24 : (a0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
                                  rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]; omega
                                have hvec : (ptsToU64 (a0 + 8#64) .full 22#64 ∗
                                    ptsToU64 (a0 + 16#64) .full errBuf ∗
                                    ptsToU64 (a0 + 24#64) .full 22#64 ∗
                                    ptsTo errBuf .full msg22 ∗ m.Block errBuf 22) ⊢
                                    RustVecU8Own m.Block (a0 + 8#64) .full msg22 := by
                                  unfold RustVecU8Own
                                  refine Entails.trans ?_ (sepExists_intro _ 22)
                                  refine Entails.trans ?_ (sepExists_intro _ errBuf)
                                  simp only [show (22 : Nat) ≠ 0 by decide, ↓reduceIte, hmsg22_len,
                                    Nat.sub_self, ptsToUninit_zero]
                                  exact pure_sepConj_intro_left ⟨ha08_24, Nat.le_refl _, by decide, herr_ne, herr_bnd⟩
                                    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
                                have htail16 : (ptsTo (a0 + 32#64) .full
                                      (leBytes64 (pl.atomAddr cst4_offcAtom.id)) ∗
                                    ptsTo (a0 + 40#64) .full (leBytes64 4#64)) =
                                    ptsTo (a0 + 32#64) .full
                                      (leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64) := by
                                  simpa [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] using
                                    ptsToU64_pair_eq (a0 + 32#64) (pl.atomAddr cst4_offcAtom.id) 4#64
                                have hsym7 : (progArch arm64V4Arch LeakModel.erased
                                    (Arm64ExtCallee.progOf 100 0 cliPublicSplitSigned1_l2
                                      (FrameChunksAbLayoutMin (80 + maxCS) 80 cliPublicSplitSigned1_hints.chunks))
                                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr readBundleClosureAtom.id) callees extraSymAddr)
                                    {} (fun o _ => onExit o)).symAddr
                                    (Arm64ExtCallee.envCtxOf 100 (pl.atomAddr readBundleClosureAtom.id) callees extraSymAddr) 7 =
                                    pl.atomAddr cst4_offcAtom.id := by
                                  dsimp only [progArch, arm64V4Arch, Arm64ExtCallee.envCtxOf, Arm64ExtCallee.symAddrOf,
                                    callees, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret, extraSymAddr]
                                  rfl
                                rw [hsym7]
                                have hpack := pack_spe_invalid_state m.Block (ptr := a0) (msgBs := msg22)
                                  (tail16 := leBytes64 (pl.atomAddr cst4_offcAtom.id) ++ leBytes64 4#64)
                                  hsret48 (by simp)
                                refine Entails.trans ?_ (sepExists_intro _ pa3_min)
                                refine Entails.trans ?_ (sepExists_intro _ sa3_min)
                                refine pure_sepConj_intro_left ⟨hpa3_ge, hsa3_ge⟩ ?_
                                dsimp only [ptsToU64] at hvec hpack ⊢
                                sep_rw [Entails.of_eq hbuf22, Entails.of_eq htail16]
                                sep_rw [hvec, hpack]; sep_cancel))))))
    simpa [Arm64ExtCallee.envCtxOf_symAddr, Arm64ExtCallee.symAddrOf, callees,
      Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.ofAbiCallOkSret] using hRes
  · intro rb cap hsp hcap
    dsimp only [readBundleClosureSpec] at hcap
    have hfalse : StackBelow rb.sp cap ⊢ ⌜False⌝ ∗ StackBelow rb.sp cap := by
      refine Entails.trans (AtomSep.stackBelow_alloc (Nat.le_refl cap)) ?_
      apply pure_sepConj_elim_left; intro hle
      have hsp_lt : rb.sp.toNat < 2 ^ 64 := rb.sp.isLt
      have hcontra : False := by dsimp [maxCS] at hMax; omega
      exact False.elim hcontra
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜False⌝ ∗ emp))
      (by sep_rw [hfalse]; sep_cancel)
      (reaches_pull_pure_4 fun hf => False.elim hf)

end LibsignalBinary.Proofs.Cli.MainRunBundleLeaves2
