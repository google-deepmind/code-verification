/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresKyber3a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.CliAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresMarkKpkPollDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` Branches 1–4 (`Cli.StoresKyber3`)

Proves the `0-sorry` ProofLib V5 `AbiCallOk` branch contracts `mark_poll_ot_none_ok`,
`mark_poll_ot_some_ok`, `mark_poll_lr_none_ok`, and `mark_poll_lr_mod37_err_ok` for
`KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber3
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep (
  AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails
  emp fsTreeOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro
)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustNoAllocShimSpec rdlAllocSpec doReserveGrowSpec
  rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_le_of_bounds
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word speTagBaseWord PublicKeyAt ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData
)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step
)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  decimalBytes decimalBytes_length_pos decimalBytes_u32_length_le_ten
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap cliDoReserveAtom)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  CliExactByteVecOwn cliSliceConcatAtom cliSliceConcat2ExactSpec optAllocPhysCost optAllocSlotsCost
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  DirOwn CliStoresDropPlacement freeBlockNoRefundSpec dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDefs (
  DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes
  DirValidRead dirGetOpt dirUpsert BoxSliceRegsOwn PollReadyUnitResultOwn BoxedFuture32MarkKyberOwn
  decimalSpec dirGetSpec dirPutStringSpec
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  publicKeySerializeSym publicKeySerializeSpec
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (
  dirGetOpt_length_le_file_cap pers_pair headRelocatable_speAnyOwn
)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (empty_vec_hdr_to_own cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (
  markKyberPreKeyUsedPollAtom malformedFileBytes
  rodata_base_keys_word8 rodata_malformed_file_words
  stores_do_reserve_grow_ok stores_slice_concat2_ne_ok
)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (
  MARK_KYBER_AUX_PHYS MARK_KYBER_AUX_SLOTS markKyberUsedRes markKyberPreKeyUsedPollSpec
  mallocPhysCost_le_two_io_step reallocPhysCost_le_two_io_step
  ptsTo_append_full ptsTo_leBytes64_pair ptsTo_add_assoc bv_add_ofNat ptsTo_split40_unaligned
  pack_sret48_ok pack_sret48_with_string fuse_split40_sret8
  bv_repack_b0 bv_repack_v32 bv_repack_v16 bv_repack_b7
  bupd_prep_overlap merge_malformed_bytes merge_base_keys_suffix msub_mod37
)
open ProofLib.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.Arm64.V5
open AtomSep.ABI.V2 (FnSpecAt)
open GeneratedLean.VDec.CliV5StoresMarkKpkPollDecomp (
  cliStoresMarkKpkPoll_cc cliStoresMarkKpkPoll_ccTable cliStoresMarkKpkPoll_hints
  cliStoresMarkKpkPoll_l2 cliStoresMarkKpkPoll_lowerSoundWith
)

/-! ## 1. Private SL & V5 Helpers -/

private theorem entails_sep_pure_l {P A R : SepProp} {φ : Prop}
    (hφ : φ) (h : P ⊢ A ∗ R) : P ⊢ (⌜φ⌝ ∗ A) ∗ R :=
  Entails.trans h (AtomSep.sepConj_mono (pure_sepConj_intro_left hφ Entails.rfl) Entails.rfl)

private theorem sepConj_pure_l {φ : Prop} {A B : SepProp} :
    ((⌜φ⌝ ∗ A) ∗ B) = (⌜φ⌝ ∗ (A ∗ B)) := AtomSep.sepConj_assoc _ _ _

private theorem sepConj_pure_r {φ : Prop} {A B : SepProp} :
    (A ∗ (⌜φ⌝ ∗ B)) = (⌜φ⌝ ∗ (A ∗ B)) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm A ⌜φ⌝, AtomSep.sepConj_assoc]

private theorem sepConj_pure_end {φ : Prop} {A : SepProp} :
    (A ∗ ⌜φ⌝) = (⌜φ⌝ ∗ A) := AtomSep.sepConj_comm _ _

local macro "open_pure1 " h:ident : tactic => `(tactic| (
  simp only [sepConj_pure_l, sepConj_pure_r, sepConj_pure_end]
  refine pure_sepConj_elim_left fun $h => ?_))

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

private theorem bupd_reset_dir_get_slot (p w0 w1 w2 w3 : BitVec 64) (pad16 : List (BitVec 8))
    (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢ |==> ptsToUninit p 48 := by
  have h0 := AtomSep.ptsToU64_to_uninit p w0
  have h1 := AtomSep.ptsToU64_to_uninit (p + 8#64) w1
  have h2 := AtomSep.ptsToU64_to_uninit (p + 16#64) w2
  have h3 := AtomSep.ptsToU64_to_uninit (p + 24#64) w3
  have h4 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := bupd_forget_ptsTo _ pad16 16 hpad
  refine Entails.trans (AtomSep.bupd_pair h0 (AtomSep.bupd_pair h1 (AtomSep.bupd_pair h2 (AtomSep.bupd_pair h3 h4)))) (AtomSep.bupd_mono ?_)
  rw [ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide),
    ptsToUninit_add (addr := p) (m := 24) (n := 8) (by decide),
    ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
    ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide),
    show BitVec.ofNat 64 8 = 8#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
    show BitVec.ofNat 64 24 = 24#64 from rfl, show BitVec.ofNat 64 32 = 32#64 from rfl]
  sep_perm

private theorem reclaim_144 {ab : AllocaId → BitVec 64} {P Q : SepProp}
    (hab : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (h : P ⊢ |==> (ptsToUninit (ab 0) 144 ∗ Q)) :
    P ⊢ |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresMarkKpkPoll_l2.allocas ab ∗ Q) := by
  refine Entails.trans h (AtomSep.bupd_mono ?_)
  change ptsToUninit (ab 0) 144 ∗ Q ⊢ (⌜(ab 0).toNat + 144 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 144 ∗ AtomSep.emp) ∗ Q
  exact AtomSep.sepConj_mono (pure_sepConj_intro_left hab (by sep_perm)) Entails.rfl

private theorem wpOps_bupd_call {Pprog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {P Q Q' R : SepProp}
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

private theorem wpOps_bupd_store {Pprog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {P Q Q' R : SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    (hb : Q ⊢ |==> Q') (hperm : P ⊢ Q ∗ R)
    (hk : Q' ∗ R ⊢ wpOps (progArch arm64V4Arch .erased Pprog ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased Pprog ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k := by
  refine Entails.trans hperm ?_
  refine Entails.trans (AtomSep.sepConj_mono hb Entails.rfl) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  exact Entails.trans (AtomSep.bupd_mono hk)
    (@AtomSep.IPM.ElimBupd.elim_bupd SepProp _ _
      (ProofLib.Core.V5.instElimBupdWpOpsStore
        (progArch arm64V4Arch .erased Pprog ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k))

private theorem encode_w8 (v : BitVec 8) : Val.encodeLE .w8 (.int .w8 v) = [v] := rfl
private theorem encode_w16 (v : BitVec 16) : Val.encodeLE .w16 (.int .w16 v) = leBytes16 v := rfl
private theorem encode_w32 (v : BitVec 32) : Val.encodeLE .w32 (.int .w32 v) = leBytes32 v := rfl
private theorem encode_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := rfl
private theorem encode_w128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem ptsToUninit_144_split (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 40 ∗
       ptsToUninit (p + 64#64) 48 ∗ ptsToUninit (p + 112#64) 24 ∗ ptsToUninit (p + 136#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 120) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 24) (m := 40) (n := 80) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 24 + BitVec.ofNat 64 40) (m := 48) (n := 32) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 24 + BitVec.ofNat 64 40 + BitVec.ofNat 64 48) (m := 24) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToUninit_48_sret_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 4 ∗
       ptsToUninit (p + 37#64) 2 ∗ ptsToUninit (p + 39#64) 1 ∗ ptsToUninit (p + 40#64) 8) := by
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8) (m := 8) (n := 32) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 8) (n := 24) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 8) (n := 16) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) (m := 1) (n := 15) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 1) (m := 4) (n := 11) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 1 + BitVec.ofNat 64 4) (m := 2) (n := 9) (by decide),
    ptsToUninit_add (addr := p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 1 + BitVec.ofNat 64 4 + BitVec.ofNat 64 2) (m := 1) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem matchGprList_1_elim {P Q : SepProp} {rets : List Val} {f : List (BitVec 64) → SepProp}
    (h : ∀ x0 : BitVec 64, rets = [.int .w64 x0] → f [x0] ∗ P ⊢ Q) :
    Bridges.matchGprList 1 rets f ∗ P ⊢ Q := by
  rcases rets with _ | ⟨v0, _ | _⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w x0 => cases w <;> first | exact pure_sepConj_elim_left False.elim | exact h x0 rfl
    | _ => exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

private theorem matchGprList_2_elim {P Q : SepProp} {rets : List Val} {f : List (BitVec 64) → SepProp}
    (h : ∀ x0 x1 : BitVec 64, rets = [.int .w64 x0, .int .w64 x1] → f [x0, x1] ∗ P ⊢ Q) :
    Bridges.matchGprList 2 rets f ∗ P ⊢ Q := by
  rcases rets with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
  · exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 x0 =>
      cases w0 <;> (try exact pure_sepConj_elim_left False.elim)
      cases v1 with
      | int w1 x1 => cases w1 <;> first | exact pure_sepConj_elim_left False.elim | exact h x0 x1 rfl
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim
  · cases v0 with
    | int w0 _ =>
      cases w0 <;> (try exact pure_sepConj_elim_left False.elim)
      cases v1 with
      | int w1 _ => cases w1 <;> exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    | _ => exact pure_sepConj_elim_left False.elim

private theorem bv_repack_v32_v5 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    ((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 v16) |||
      ((BitVec.zeroExtend 32 b7) <<< 16))) <<< 32)).truncate 32 = v32 := by
  have h1 : BitVec.zeroExtend 32 v16 = BitVec.truncate 32 (BitVec.zeroExtend 64 v16) := by bv_omega
  have h2 : BitVec.zeroExtend 32 b7 = BitVec.truncate 32 (BitVec.zeroExtend 64 b7) := by bv_omega
  rw [h1, h2]; exact bv_repack_v32 v32 v16 b7

private theorem bv_repack_v16_v5 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 v16) |||
      ((BitVec.zeroExtend 32 b7) <<< 16))) <<< 32)) >>> 32).truncate 16 = v16 := by
  have h1 : BitVec.zeroExtend 32 v16 = BitVec.truncate 32 (BitVec.zeroExtend 64 v16) := by bv_omega
  have h2 : BitVec.zeroExtend 32 b7 = BitVec.truncate 32 (BitVec.zeroExtend 64 b7) := by bv_omega
  rw [h1, h2]; exact bv_repack_v16 v32 v16 b7

private theorem bv_repack_b7_v5 (v32 : BitVec 32) (v16 : BitVec 16) (b7 : BitVec 8) :
    (((BitVec.zeroExtend 64 v32) ||| ((BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 v16) |||
      ((BitVec.zeroExtend 32 b7) <<< 16))) <<< 32)) >>> 48).truncate 8 = b7 := by
  have h1 : BitVec.zeroExtend 32 v16 = BitVec.truncate 32 (BitVec.zeroExtend 64 v16) := by bv_omega
  have h2 : BitVec.zeroExtend 32 b7 = BitVec.truncate 32 (BitVec.zeroExtend 64 b7) := by bv_omega
  rw [h1, h2]; exact bv_repack_b7 v32 v16 b7

/-! ## 2. V5 `MidProg` Environment & Linking -/

private abbrev markKpkPollSym : SymId := 21

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement) (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  if s = markKpkPollSym then entry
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
  | [x0, x1, x2, x3, x4] => { (default : MachineRegs) with x0, x1, x2, x3, x4 }
  | _ => default

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  Bridges.mkV4GprSpec ccId nArgs nRets
    (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) (regsOfGprList rs))

private def markKpkPollProg : MidProg :=
  MidProg.empty.add markKpkPollSym
    { fn := cliStoresMarkKpkPoll_l2, cc := 0,
      abPred := FrameChunksAbLayout cliStoresMarkKpkPoll_hints.frameSize cliStoresMarkKpkPoll_hints.chunks }

private def markKpkPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def markKpkPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => markKpkPollMaxCalleeStack m
  | 1 => markKpkPollMaxCalleeStack m
  | 2 => m.freeStackNeed
  | 3 => markKpkPollMaxCalleeStack m
  | 5 => 32 + m.mallocStackNeed
  | 6 => markKpkPollMaxCalleeStack m
  | 8 => 0
  | 9 => m.mallocStackNeed
  | 14 => markKpkPollMaxCalleeStack m
  | 21 => 240 + markKpkPollMaxCalleeStack m
  | _ => 0

private def markKpkPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Arm64EnvCtx where
  symAddr := symAddrOfHints cliStoresMarkKpkPoll_hints pl (pl.atomAddr markKyberPreKeyUsedPollAtom.id)
  callConvs := cliStoresMarkKpkPoll_ccTable
  calls := fun sym ccId sp =>
    (sym = 0 ∧ ccId = 1 ∧ ∃ sretPtr id pa sa, sp = abiToV4Gpr 1 2 0 (decimalSpec m sretPtr id pa sa)) ∨
    (sym = 1 ∧ ccId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (sym = 2 ∧ ccId = 3 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) ∨
    (sym = 3 ∧ ccId = 3 ∧ ∃ dirPtr pathPtr kPtr vPtr plLen ch nm v pa sa,
      sp = abiToV4Gpr 3 3 0 (dirPutStringSpec m dirPtr pathPtr kPtr vPtr plLen ch nm v pa sa)) ∨
    (sym = 5 ∧ ccId = 4 ∧ ∃ pkPtr dqPk pk pa sa,
      sp = abiToV4Gpr 4 1 2 (publicKeySerializeSpec m pkPtr dqPk pk pa sa)) ∨
    (sym = 6 ∧ ccId = 5 ∧ ∃ sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa,
      s0.length ≠ 0 ∧ s1.length ≠ 0 ∧
      sp = abiToV4Gpr 5 3 1 (cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa m.mallocStackNeed)) ∨
    (sym = 8 ∧ ccId = 6 ∧ sp = abiToV4Gpr 6 0 0 rustNoAllocShimSpec) ∨
    (sym = 9 ∧ ccId = 7 ∧ ∃ pa sa,
      sp = abiToV4Gpr 7 2 1 (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)) ∨
    (sym = 14 ∧ ccId = 8 ∧ ∃ selfPtr oldPtr elemAlign elemSize oldCap bs pa sa,
      sp = abiToV4Gpr 8 5 0 (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs pa sa (Nat.max 64 m.reallocStackNeed)))
  callsInd := fun _ _ _ => False

set_option maxHeartbeats 600000 in
private theorem markKpkPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m) :
    Arm64ProgLinked onExit ctx markKpkPollProg (markKpkPollExt m) (markKpkPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded markKyberPreKeyUsedPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers markKyberPreKeyUsedPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExtSound : Arm64ExtSound onExit ctx (markKpkPollExt m) (markKpkPollStackOf m) .sysv := by
    intro sym ccId cc sig sp hCall hLk hSig
    rcases hCall with ⟨rfl, rfl, sretPtr, id, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sretPtr, dirPtr, pathPtr, namePtr, dqD, dqP, dqN, dqF, tree, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dirPtr, pathPtr, kPtr, vPtr, plLen, ch, nm, v, pa, sa, rfl⟩ |
      ⟨rfl, rfl, pkPtr, dqPk, pk, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sret, slicesPtr, p0, p1, dqArr, dq0, dq1, s0, s1, pa, sa, hz0, hz1, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, pa, sa, rfl⟩ |
      ⟨rfl, rfl, selfPtr, oldPtr, elemAlign, elemSize, oldCap, bs, pa, sa, rfl⟩
    · have hcc : cc = aapcs64CallConv 2 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 2 0 (markKpkPollStackOf m 0) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 2) (nRets := 0) (markKpkPollStackOf m 0) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 0 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 2) (nRets := 0)
        (by change (decimalSpec m sretPtr id pa sa).stackNeed ≤ markKpkPollMaxCalleeStack m
            simp only [decimalSpec, markKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
        (fun _ => by dsimp only [decimalSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [decimalSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.decimal_ok sretPtr id pa sa)
    · have hcc : cc = aapcs64CallConv 4 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 4 0 (markKpkPollStackOf m 1) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 4) (nRets := 0) (markKpkPollStackOf m 1) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 1 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 4) (nRets := 0)
        (by change (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa).stackNeed ≤ markKpkPollMaxCalleeStack m
            dsimp only [dirGetSpec, markKpkPollMaxCalleeStack]; omega)
        (fun _ => by dsimp only [dirGetSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [dirGetSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.dir_get_ok sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (markKpkPollStackOf m 2) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 3) (nRets := 0) (markKpkPollStackOf m 2) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 2 = pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [freeBlockNoRefundSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 0 (markKpkPollStackOf m 3) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 3) (nRets := 0) (markKpkPollStackOf m 3) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 3 = pl.atomAddr LibsignalBinary.Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 0)
        (by change (dirPutStringSpec m dirPtr pathPtr kPtr vPtr plLen ch nm v pa sa).stackNeed ≤ markKpkPollMaxCalleeStack m
            dsimp only [dirPutStringSpec, markKpkPollMaxCalleeStack]; omega)
        (fun _ => by dsimp only [dirPutStringSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [dirPutStringSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hintra.dir_put_string_ok trivial dirPtr pathPtr kPtr vPtr plLen ch nm v pa sa)
    · have hcc : cc = aapcs64CallConv 1 2 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 4 = some (aapcs64CallConv 1 2 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 1 2 (markKpkPollStackOf m 5) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 1) (nRets := 2) (markKpkPollStackOf m 5) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 5 = pl.symAddr publicKeySerializeSym := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints, publicKeySerializeSym]
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 1) (nRets := 2) (Nat.le_refl _)
        (fun _ => by dsimp only [publicKeySerializeSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [publicKeySerializeSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (hext.public_key_serialize_ok pkPtr dqPk pk pa sa)
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 5 = some (aapcs64CallConv 3 1 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 3 1 (markKpkPollStackOf m 6) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 3) (nRets := 1) (markKpkPollStackOf m 6) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 6 = pl.atomAddr cliSliceConcatAtom.id := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints, cliSliceConcatAtom]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 3) (nRets := 1)
        (by change (cliSliceConcat2ExactSpec m.Heap m.Block sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 pa sa m.mallocStackNeed).stackNeed ≤ markKpkPollMaxCalleeStack m
            simp only [cliSliceConcat2ExactSpec, markKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
        (fun _ => by dsimp only [cliSliceConcat2ExactSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [cliSliceConcat2ExactSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (stores_slice_concat2_ne_ok hpl hctx hext sret slicesPtr p0 p1 dqArr dq0 dq1 s0 s1 hz0 hz1 pa sa)
    · have hcc : cc = aapcs64CallConv 0 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 6 = some (aapcs64CallConv 0 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 0 0 (markKpkPollStackOf m 8) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 0) (nRets := 0) (markKpkPollStackOf m 8) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 8 = pl.symAddr rustNoAllocShimSym := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints, rustNoAllocShimSym]
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 0) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp only [rustNoAllocShimSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rustNoAllocShimSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx)
    · have hcc : cc = aapcs64CallConv 2 1 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 7 = some (aapcs64CallConv 2 1 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 2 1 (markKpkPollStackOf m 9) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 2) (nRets := 1) (markKpkPollStackOf m 9) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 9 = pl.symAddr rustAllocSym := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints, rustAllocSym]
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 2) (nRets := 1) (Nat.le_refl _)
        (fun _ => by dsimp only [rdlAllocSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rdlAllocSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hext.runtimeCtx hext.mallocCtx)
    · have hcc : cc = aapcs64CallConv 5 0 0 0 false := by
        have : cliStoresMarkKpkPoll_ccTable.lookup 8 = some (aapcs64CallConv 5 0 0 0 false) := by decide
        rw [markKpkPollExt] at hLk; exact Option.some.inj (hLk.symm.trans this)
      subst hcc; have hsig_eq : sig = AtomSep.ABI.V2.CallSig.c 5 0 (markKpkPollStackOf m 14) .sysv := by
        have := callConvToCallSig?_aapcs64C (nArgs := 5) (nRets := 0) (markKpkPollStackOf m 14) .sysv (by decide) (by decide)
        exact Option.some.inj (hSig.symm.trans this)
      subst hsig_eq
      have haddr : (markKpkPollExt m).symAddr 14 = pl.atomAddr cliDoReserveAtom.id := by
        simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints, cliDoReserveAtom]; rfl
      rw [haddr]
      exact FnSpecAt.ofAbiCallOk (nArgs := 5) (nRets := 0)
        (by change (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs pa sa (Nat.max 64 m.reallocStackNeed)).stackNeed ≤ markKpkPollMaxCalleeStack m
            simp only [doReserveGrowSpec, markKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
        (fun _ => by dsimp only [doReserveGrowSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (fun _ _ => by dsimp only [doReserveGrowSpec, aapcs64GprVals, regsOfGprList]; exact Entails.rfl)
        (stores_do_reserve_grow_ok hpl hctx hext selfPtr oldPtr elemAlign elemSize oldCap bs pa sa)
  refine (arm64ProgLinked_empty hExtSound).add (sym := markKpkPollSym)
    (mf := ({ fn := cliStoresMarkKpkPoll_l2, cc := 0,
              abPred := FrameChunksAbLayout cliStoresMarkKpkPoll_hints.frameSize cliStoresMarkKpkPoll_hints.chunks } : MidFn))
    (cc := cliStoresMarkKpkPoll_cc) (by dsimp only [markKpkPollExt]; decide) ?_
  intro envCtx hSym _hInd _hConv hEnv
  have hLow := cliStoresMarkKpkPoll_lowerSoundWith onExit pl ctx envCtx (markKpkPollMaxCalleeStack m)
    (fun d => markKpkPollStackOf m d.sym) hcode hven
    (by intro d hd; simp [cliStoresMarkKpkPoll_hints] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [markKpkPollStackOf, markKpkPollMaxCalleeStack, show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega))
    (fun desc calleeCc sig spec hMem hLk hSig hCall => by
      have hT : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
          pl.resolveTarget desc.target desc.addend = (markKpkPollExt m).symAddr desc.sym := by
        simp [cliStoresMarkKpkPoll_hints] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨rfl, rfl, by simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]⟩
      refine ⟨hT.2.1, ?_⟩
      rw [hT.2.2]
      exact hEnv desc.sym desc.ccId calleeCc sig spec hLk (by rw [← hT.1]; exact hSig) hCall)
    (by intro d hd; simp [cliStoresMarkKpkPoll_hints] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [hSym]; simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]))
  simpa [markKpkPollExt, symAddrOfHints, markKpkPollStackOf, cliStoresMarkKpkPoll_hints] using hLow

/-! ## 3. Shared V5 Block Helpers -/

private abbrev markKpkPollBlk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (progArch arm64V4Arch .erased markKpkPollProg (markKpkPollExt m) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (markKpkPollExt m) { tlsBase := 0#64 }
    cliStoresMarkKpkPoll_l2 ab post tailPost (fun o _ => onExit o) blkId args

private abbrev markKpkPollPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64)
    (dqPath0 dqPath1 dqBk dqFs : Dfrac) (tree : FsTree)
    (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresMarkKpkPoll_l2.allocas ab ∗
      Bridges.matchGprList 0 rets fun _ =>
        let grow0 := 48 * rawVecGrowOneCap ch0.length
        let grow1 := 48 * rawVecGrowOneCap ch1.length
        let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
        let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
        let (ok, ch0', ch1') := markKyberUsedRes tree.entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
        PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
        DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
        DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
        ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗
        m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots)))

private theorem wp_blk41_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr w0 w1 w2 w3 w40 vMid b0 : BitVec 64} {P R : SepProp}
    (hPre : P ⊢ ptsToUninit sretPtr 48 ∗ ptsToU8 (pinBoxPtr + 24#64) .full 0#8 ∗ R)
    (hFinish : (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full [b0.truncate 8] ∗
      ptsTo (sretPtr + 33#64) .full (leBytes32 (vMid.truncate 32)) ∗
      ptsTo (sretPtr + 37#64) .full (leBytes16 ((vMid >>> 32).truncate 16)) ∗
      ptsTo (sretPtr + 39#64) .full [(vMid >>> 48).truncate 8] ∗
      ptsTo (sretPtr + 40#64) .full (leBytes64 w40) ∗
      ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗ R) ⊢ post []) :
    P ⊢ markKpkPollBlk m ab post tailPost 41
      [Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 w0, Val.int .w64 w3,
       Val.int .w64 w2, Val.int .w64 w1, Val.int .w64 vMid, Val.int .w64 w40, Val.int .w64 b0] := by
  refine Entails.trans hPre ?_
  rw [ptsToUninit_48_sret_split sretPtr]
  unfold markKpkPollBlk
  prog_steps_block
  refine Entails.trans ?_ hFinish
  unfold ptsToU8
  simp only [encode_w8, encode_w16, encode_w32, encode_w64]
  sep_perm

private theorem wp_blk40_free_buf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {buf pinBoxPtr sretPtr w0 w1 w2 w3 w40 vMid b0 : BitVec 64}
    {cap pa sa : Nat} {bs : List (BitVec 8)} {P R : SepProp}
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) (hne : buf ≠ 0#64)
    (hPre : P ⊢ ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      m.Block buf cap ∗ ptsToUninit sretPtr 48 ∗ ptsToU8 (pinBoxPtr + 24#64) .full 0#8 ∗ m.Heap pa sa ∗ R)
    (hFinish : (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 w1) ∗
      ptsTo (sretPtr + 16#64) .full (leBytes64 w2) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 w3) ∗
      ptsTo (sretPtr + 32#64) .full [b0.truncate 8] ∗
      ptsTo (sretPtr + 33#64) .full (leBytes32 (vMid.truncate 32)) ∗
      ptsTo (sretPtr + 37#64) .full (leBytes16 ((vMid >>> 32).truncate 16)) ∗
      ptsTo (sretPtr + 39#64) .full [(vMid >>> 48).truncate 8] ∗
      ptsTo (sretPtr + 40#64) .full (leBytes64 w40) ∗
      ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗ m.Heap pa sa ∗ R) ⊢ post []) :
    P ⊢ markKpkPollBlk m ab post tailPost 40
      [Val.int .w64 buf, Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr, Val.int .w64 w0,
       Val.int .w64 w3, Val.int .w64 w2, Val.int .w64 w1, Val.int .w64 vMid,
       Val.int .w64 w40, Val.int .w64 b0, Val.int .w64 (BitVec.ofNat 64 cap)] := by
  refine Entails.trans hPre ?_
  unfold markKpkPollBlk
  prog_steps_block
  refine wpOps_bupd_call (bupd_forget_vec_data buf cap bs hle (by omega)) (by sep_frame; exact Entails.rfl) ?_
  have hFree : (markKpkPollExt m).calls 2 3
      (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block buf cap pa sa m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, buf, cap, pa, sa, rfl⟩))
  prog_ext_call hFree
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, hne⟩
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD]
  apply wp_blk41_ret
  · sep_frame; exact Entails.rfl
  exact Entails.trans (by sep_perm) hFinish

/-! ## 4. Public Branch Theorems (`ot_none`, `ot_some`, `lr_none`, `lr_mod37_err`) -/

set_option maxHeartbeats 600000 in
theorem mark_poll_ot_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  have hLinked := markKpkPoll_hLinked hpl hctx hext hintra
  let nm := decimalBytes id.toNat
  let grow0 := 48 * rawVecGrowOneCap ch0.length
  let grow1 := 48 * rawVecGrowOneCap ch1.length
  let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
  let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [pin] =>
      ⌜sret = sretPtr ∧ pin = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
        pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
        grow0 ≤ MAX_MALLOC_REQ ∧ grow1 ≤ MAX_MALLOC_REQ ∧
        DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 (nm ++ baseKeysSuffixBytes) ∧
        MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail ∧ MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 48 ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 0#8 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    let (ok, ch0', ch1') := markKyberUsedRes tree.entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
    PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))
  have hAddrEntry : pl.atomAddr markKyberPreKeyUsedPollAtom.id = (markKpkPollExt m).symAddr markKpkPollSym := rfl
  rw [hAddrEntry]
  refine abiCallOk_of_wpProgCall_sret_first (sym := markKpkPollSym) (ccId := 0) (cc := cliStoresMarkKpkPoll_cc)
    (nArgs := 1) (tp := 0#64) hLinked (by dsimp only [markKpkPollExt]; decide)
    (by change 240 + markKpkPollMaxCalleeStack m ≤ _
        dsimp only [markKpkPollMaxCalleeStack, markKyberPreKeyUsedPollSpec]
        simp only [show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
    preFn postFn
    (fun rb => by dsimp only [markKyberPreKeyUsedPollSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [markKyberPreKeyUsedPollSpec, postFn]; exact Entails.rfl)
    ?_
  intro sret xs hxs
  match xs, hxs with
  | [pin], _ =>
    dsimp only [preFn]
    rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hPre => ?_
    rcases hPre with ⟨hsretEq, hpinEq, hsret, hself, hp0, hp1, hgrow0, hgrow1, hvr0, hvr1, hphys, hslots⟩
    subst hsretEq hpinEq
    have hnm_pos := decimalBytes_length_pos id.toNat
    unfold BoxedFuture32MarkKyberOwn
    open_pure ⟨hfut_ne, hfut_al, hfut_bnd⟩
    prog_inline; intro ab _; dsimp only
    prog_alloca_split (ab 0) into [24, 40, 48, 24, 8]
    open_pure1 hab144
    have hab144' : (ab 0).toNat + 144 ≤ 2 ^ 64 := hab144
    -- BLK 0 → BLK 1: check tag == 0#8, load id, signedId, selfPtr; call decimal (sym 0)
    prog_steps_block
    prog_steps_block
    have hdecCall : (markKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 112#64) id physAvail slotsAvail)) :=
      Or.inl ⟨rfl, rfl, ab 0 + 112#64, id, physAvail, slotsAvail, rfl⟩
    prog_ext_call hdecCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, by bv_omega, by bv_omega, by dsimp [MARK_KYBER_AUX_PHYS] at hphys; omega,
          by dsimp [MARK_KYBER_AUX_SLOTS] at hslots; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    unfold RustVecU8Own
    open_ex2 capD bufD, ⟨_, hleD, h63D, hneD, hbufD⟩
    have hcapD_ne : capD ≠ 0 := by omega
    simp only [hcapD_ne, ↓reduceIte]
    rw [show ab 0 + 112#64 + 8#64 = ab 0 + 120#64 by bv_omega,
        show ab 0 + 112#64 + 16#64 = ab 0 + 128#64 by bv_omega]
    -- BLK 1 cont: call OT dir_get (sym 1)
    prog_steps_block
    set p1 := physAvail - DECIMAL_PHYS
    set s1 := slotsAvail - DECIMAL_SLOTS
    have hdgCall : (markKpkPollExt m).calls 1 2
        (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 64#64) selfPtr pathPtr0 bufD .full dqPath0 .full dqFs tree dirBytes0 ch0 nm p1 s1)) :=
      Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 64#64, selfPtr, pathPtr0, bufD, .full, dqPath0, .full, dqFs, tree, dirBytes0, ch0, nm, p1, s1, rfl⟩)
    prog_ext_call hdgCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, rfl, rfl, rfl, by bv_omega, hp0, by dsimp [nm]; omega, hvr0,
          by dsimp [p1, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega,
          by dsimp [s1, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    rw [hget0]; dsimp only [ResultNeg2AnyErrOwn]
    have h64_bnd : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
    refine Entails.trans (by sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 64#64) h64_bnd]; exact Entails.rfl) ?_
    open_ex3 w0 bsTail Hspe, ⟨hw0_ne, htail_len, hrec_spe⟩
    rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega, ptsTo_split40_unaligned (ab 0 + 72#64) htail_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- BLK 1 end: load w0, branch on w0 + 2 != 0 (true!)
    prog_steps_block
    prog_branch_true by simp [cmn_neg2_ne hw0_ne]
    -- BLK 9: load error fields from ab 0 + 64..112, branch on capD == 0 (false!)
    prog_steps_block
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro h0; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
    -- BLK 10 → BLK 40 → BLK 41
    prog_steps_block
    set p2 := p1 - DIR_GET_PHYS
    set s2 := s1 - DIR_GET_SLOTS
    apply wp_blk40_free_buf (pa := p2) (sa := s2) hleD h63D hneD
    · sep_frame; exact Entails.rfl
    -- Reclaim ab 0 (144B) and pack post
    dsimp only [Bridges.matchGprList, postFn]
    refine reclaim_144 hab144' ?_
    have hpack_sret :
        (ptsTo sret .full (leBytes64 w0) ∗ ptsTo (sret + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
         ptsTo (sret + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
         ptsTo (sret + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
         ptsTo (sret + 32#64) .full [bsTail.getD 24 0#8] ∗
         ptsTo (sret + 33#64) .full (leBytes32 (word32OfBytesLE (bsTail.drop 25) 0)) ∗
         ptsTo (sret + 37#64) .full (leBytes16 (word16OfBytesLE (bsTail.drop 29) 0)) ∗
         ptsTo (sret + 39#64) .full [bsTail.getD 31 0#8] ∗
         ptsTo (sret + 40#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 32) 0)) ∗ Hspe) ⊢
        PollReadyUnitResultOwn m.Block sret false := by
      refine Entails.trans (by sep_rw [fuse_split40_sret8 sret htail_len]; exact Entails.rfl) ?_
      refine Entails.trans (by sep_rw [hrec_spe sret hsret]; exact Entails.rfl) ?_
      unfold PollReadyUnitResultOwn; exact Entails.rfl
    rw [bv_repack_b0, bv_repack_v32_v5, bv_repack_v16_v5, bv_repack_b7_v5]
    refine Entails.trans (by sep_rw [hpack_sret]; exact Entails.rfl) ?_
    have hm := m.Heap_mono (phys := p2) (slots := s2)
      (phys' := physAvail - (MARK_KYBER_AUX_PHYS + putPhys))
      (slots' := slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))
      (by dsimp [p2, p1, MARK_KYBER_AUX_PHYS] at *; omega)
      (by dsimp [s2, s1, MARK_KYBER_AUX_SLOTS] at *; omega)
    have hbox : (ptsToU64 pin .full selfPtr ∗ ptsToU64 (pin + 8#64) .full baseKeyPtr ∗
        ptsToU32 (pin + 16#64) .full id ∗ ptsToU32 (pin + 20#64) .full signedId ∗
        ptsToU8 (pin + 24#64) .full 1#8 ∗ ptsToUninit (pin + 25#64) 7 ∗ m.Block pin 32) ⊢
        BoxedFuture32MarkKyberOwn m.Block pin selfPtr baseKeyPtr id signedId 1#8 :=
      pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl
    refine Entails.trans (by sep_rw [hm, hbox]; exact Entails.rfl) ?_
    unfold markKyberUsedRes; dsimp only; rw [hget0]
    prog_reclaim
    sep_cancel

set_option maxHeartbeats 600000 in
theorem mark_poll_ot_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  have hLinked := markKpkPoll_hLinked hpl hctx hext hintra
  let nm := decimalBytes id.toNat
  let grow0 := 48 * rawVecGrowOneCap ch0.length
  let grow1 := 48 * rawVecGrowOneCap ch1.length
  let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
  let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [pin] =>
      ⌜sret = sretPtr ∧ pin = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
        pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
        grow0 ≤ MAX_MALLOC_REQ ∧ grow1 ≤ MAX_MALLOC_REQ ∧
        DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 (nm ++ baseKeysSuffixBytes) ∧
        MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail ∧ MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 48 ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 0#8 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    let (ok, ch0', ch1') := markKyberUsedRes tree.entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
    PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))
  have hAddrEntry : pl.atomAddr markKyberPreKeyUsedPollAtom.id = (markKpkPollExt m).symAddr markKpkPollSym := rfl
  rw [hAddrEntry]
  refine abiCallOk_of_wpProgCall_sret_first (sym := markKpkPollSym) (ccId := 0) (cc := cliStoresMarkKpkPoll_cc)
    (nArgs := 1) (tp := 0#64) hLinked (by dsimp only [markKpkPollExt]; decide)
    (by change 240 + markKpkPollMaxCalleeStack m ≤ _
        dsimp only [markKpkPollMaxCalleeStack, markKyberPreKeyUsedPollSpec]
        simp only [show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
    preFn postFn
    (fun rb => by dsimp only [markKyberPreKeyUsedPollSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [markKyberPreKeyUsedPollSpec, postFn]; exact Entails.rfl)
    ?_
  intro sret xs hxs
  match xs, hxs with
  | [pin], _ =>
    dsimp only [preFn]
    rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hPre => ?_
    rcases hPre with ⟨hsretEq, hpinEq, hsret, hself, hp0, hp1, hgrow0, hgrow1, hvr0, hvr1, hphys, hslots⟩
    subst hsretEq hpinEq
    have hnm_pos := decimalBytes_length_pos id.toNat
    unfold BoxedFuture32MarkKyberOwn
    open_pure ⟨hfut_ne, hfut_al, hfut_bnd⟩
    prog_inline; intro ab _; dsimp only
    prog_alloca_split (ab 0) into [24, 40, 48, 24, 8]
    open_pure1 hab144
    have hab144' : (ab 0).toNat + 144 ≤ 2 ^ 64 := hab144
    -- BLK 0 → BLK 1: decimal (sym 0)
    prog_steps_block
    prog_steps_block
    have hdecCall : (markKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 112#64) id physAvail slotsAvail)) :=
      Or.inl ⟨rfl, rfl, ab 0 + 112#64, id, physAvail, slotsAvail, rfl⟩
    prog_ext_call hdecCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, by bv_omega, by bv_omega, by dsimp [MARK_KYBER_AUX_PHYS] at hphys; omega,
          by dsimp [MARK_KYBER_AUX_SLOTS] at hslots; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    unfold RustVecU8Own
    open_ex2 capD bufD, ⟨_, hleD, h63D, hneD, hbufD⟩
    have hcapD_ne : capD ≠ 0 := by omega
    simp only [hcapD_ne, ↓reduceIte]
    rw [show ab 0 + 112#64 + 8#64 = ab 0 + 120#64 by bv_omega,
        show ab 0 + 112#64 + 16#64 = ab 0 + 128#64 by bv_omega]
    -- BLK 1 cont: OT dir_get (sym 1)
    prog_steps_block
    set p1 := physAvail - DECIMAL_PHYS
    set s1 := slotsAvail - DECIMAL_SLOTS
    have hdgCall : (markKpkPollExt m).calls 1 2
        (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 64#64) selfPtr pathPtr0 bufD .full dqPath0 .full dqFs tree dirBytes0 ch0 nm p1 s1)) :=
      Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 64#64, selfPtr, pathPtr0, bufD, .full, dqPath0, .full, dqFs, tree, dirBytes0, ch0, nm, p1, s1, rfl⟩)
    prog_ext_call hdgCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, rfl, rfl, rfl, by bv_omega, hp0, by dsimp [nm]; omega, hvr0,
          by dsimp [p1, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega,
          by dsimp [s1, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    rw [hget0]; dsimp only [ResultNeg2AnyErrOwn]
    open_ex1 pad16_0, ⟨_, _, hpad0⟩
    rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
        show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 96#64 by bv_omega]
    unfold RustVecU8Own
    open_ex2 capB0 bufB0, ⟨_, hleB0, h63B0, hneB0, hbufB0⟩
    have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
    simp only [hcapB0_ne, ↓reduceIte]
    rw [show ab 0 + 72#64 + 8#64 = ab 0 + 80#64 by bv_omega,
        show ab 0 + 72#64 + 16#64 = ab 0 + 88#64 by bv_omega]
    -- BLK 1 end → BLK 2 (lenB0 != 0) → BLK 3 (capB0 != 0) → BLK 4 (free bufB0)
    prog_steps_block
    prog_branch_false by unfold resultOkNeg2Word; decide
    prog_steps_block
    have hlenB0_ne : (b0 :: bs0).length ≠ 0 := by simp
    have hlenB0_lt : (b0 :: bs0).length < 2 ^ 63 := by omega
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro h0; exact hlenB0_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
    prog_steps_block
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro h0; exact hcapB0_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
    prog_steps_block
    set p2 := p1 - DIR_GET_PHYS
    set s2 := s1 - DIR_GET_SLOTS
    refine wpOps_bupd_call (bupd_forget_vec_data bufB0 capB0 (b0 :: bs0) hleB0 (by omega)) (by sep_frame; exact Entails.rfl) ?_
    have hfreeB0 : (markKpkPollExt m).calls 2 3
        (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB0 capB0 p2 s2 m.freeStackNeed)) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bufB0, capB0, p2, s2, rfl⟩))
    prog_ext_call hfreeB0
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l ⟨rfl, hneB0⟩
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    -- BLK 5 (capD != 0) → BLK 6 (free bufD)
    prog_steps_block
    prog_branch_false by
      rw [Bool.eq_false_iff]; intro h0; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
    prog_steps_block
    refine wpOps_bupd_call (bupd_forget_vec_data bufD capD nm hleD (by omega)) (by sep_frame; exact Entails.rfl) ?_
    have hfreeD : (markKpkPollExt m).calls 2 3
        (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed)) :=
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩))
    prog_ext_call hfreeD
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l ⟨rfl, hneD⟩
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    -- BLK 7: call decimal (sym 0) into ab 0 + 112 & store empty Vec into ab 0 + 64..88
    prog_steps_block
    refine wpOps_bupd_call (bupd_forget_vecHdr24 (ab 0 + 112#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 nm.length))
      (by sep_frame; exact Entails.rfl) ?_
    refine wpOps_bupd_call (bupd_reset_dir_get_slot (ab 0 + 64#64) resultOkNeg2Word (BitVec.ofNat 64 capB0) bufB0
        (BitVec.ofNat 64 (b0 :: bs0).length) pad16_0 hpad0)
      (by sep_frame; exact Entails.rfl) ?_
    have hdec2 : (markKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 112#64) id p2 s2)) :=
      Or.inl ⟨rfl, rfl, ab 0 + 112#64, id, p2, s2, rfl⟩
    prog_ext_call hdec2
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, by bv_omega, by bv_omega,
          by dsimp [p2, p1, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega,
          by dsimp [s2, s1, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    rw [ptsToUninit_add (addr := ab 0 + 64#64) (m := 16) (n := 32) (by decide),
        ptsToUninit_add (addr := ab 0 + 64#64 + BitVec.ofNat 64 16) (m := 8) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- BLK 7 cont → BLK 8: store empty Vec at ab 0 + 64..88, call Dir::put (sym 3)
    prog_steps_block
    prog_steps_block
    set p3 := p2 - DECIMAL_PHYS
    set s3 := s2 - DECIMAL_SLOTS
    have hempty_vec :
        (ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (0x00000000000000010000000000000000#128))) ∗
         ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w64 (.int .w64 0#64))) ⊢
        RustVecU8Own m.Block (ab 0 + 64#64) .full [] := by
      simp only [encode_w64, encode_w128]
      rw [show leBytes128 0x00000000000000010000000000000000#128 = leBytes64 0#64 ++ leBytes64 1#64 from rfl,
          ptsTo_leBytes64_pair]
      have h := empty_vec_hdr_to_own m.Block (ab 0 + 64#64) (by bv_omega)
      unfold ptsToU64 at h
      rw [show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 by bv_omega] at h
      exact Entails.trans (by sep_perm) h
    refine Entails.trans (by sep_rw [hempty_vec]; exact Entails.rfl) ?_
    have hput : (markKpkPollExt m).calls 3 3
        (abiToV4Gpr 3 3 0 (dirPutStringSpec m selfPtr pathPtr0 (ab 0 + 112#64) (ab 0 + 64#64) dirBytes0.length ch0 nm [] p3 s3)) :=
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, selfPtr, pathPtr0, ab 0 + 112#64, ab 0 + 64#64, dirBytes0.length, ch0, nm, [], p3, s3, rfl⟩)))
    prog_ext_call hput
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirPutStringSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, rfl, rfl, hgrow0,
          by simp only [p3, p2, p1, putPhys, grow0, MARK_KYBER_AUX_PHYS,
               show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl] at hphys ⊢; omega,
          by simp only [s3, s2, s1, putSlots, grow0, MARK_KYBER_AUX_SLOTS,
               show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl] at hslots ⊢; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirPutStringSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD, Option.getD]
    apply wp_blk41_ret
    · sep_frame; exact Entails.rfl
    dsimp only [Bridges.matchGprList, postFn]
    refine reclaim_144 hab144' ?_
    have hm := m.Heap_mono
      (phys := p3 - Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap ch0.length)))
      (slots := s3 - Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap ch0.length)))
      (phys' := physAvail - (MARK_KYBER_AUX_PHYS + putPhys))
      (slots' := slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))
      (by simp only [p3, p2, p1, putPhys, grow0, MARK_KYBER_AUX_PHYS,
            show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl] at hphys ⊢; omega)
      (by simp only [s3, s2, s1, putSlots, grow0, MARK_KYBER_AUX_SLOTS,
            show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl] at hslots ⊢; omega)
    have hbox : (ptsToU64 pin .full selfPtr ∗ ptsToU64 (pin + 8#64) .full baseKeyPtr ∗
        ptsToU32 (pin + 16#64) .full id ∗ ptsToU32 (pin + 20#64) .full signedId ∗
        ptsToU8 (pin + 24#64) .full 1#8 ∗ ptsToUninit (pin + 25#64) 7 ∗ m.Block pin 32) ⊢
        BoxedFuture32MarkKyberOwn m.Block pin selfPtr baseKeyPtr id signedId 1#8 :=
      pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl
    refine Entails.trans (by sep_rw [pack_sret48_ok m.Block sret hsret, hm, hbox]; exact Entails.rfl) ?_
    unfold markKyberUsedRes; dsimp only; rw [hget0]
    prog_reclaim
    sep_cancel

/-! ## 5. Last-Resort Path Helpers & `lr_none` / `lr_mod37_err` Theorems -/

private theorem wp_blk17_lr_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr selfPtr pathPtr1 bkBuf : BitVec 64}
    {dqPath1 dqFs : Dfrac} {tree : FsTree} {dirBytes1 : List (BitVec 8)}
    {ch1 : List (List (BitVec 8) × List (BitVec 8))} {id signedId : BitVec 32}
    {bkCap p3 s3 : Nat} {P R : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hab144 : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes))
    (hget1 : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = none)
    (hbk_ge : (decimalBytes id.toNat).length + 10 ≤ bkCap)
    (hbk_63 : bkCap < 2 ^ 63) (hbk_ne : bkBuf ≠ 0#64) (hbk_bnd : bkBuf.toNat + bkCap ≤ 2 ^ 64)
    (hp3 : DIR_GET_PHYS ≤ p3) (hs3 : DIR_GET_SLOTS ≤ s3)
    (hPre : P ⊢ ctx ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 bkCap)) ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 bkCap) ∗
      ptsToU64 (ab 0 + 72#64) .full bkBuf ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToUninit (ab 0 + 88#64) 24 ∗
      ptsTo bkBuf .full (decimalBytes id.toNat) ∗
      ptsToUninit (bkBuf + BitVec.ofNat 64 (decimalBytes id.toNat).length) (bkCap - (decimalBytes id.toNat).length) ∗
      m.Block bkBuf bkCap ∗
      ptsToUninit sretPtr 48 ∗ ptsToU8 (pinBoxPtr + 24#64) .full 0#8 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
      ptsTo pathPtr1 dqPath1 dirBytes1 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p3 s3 ∗ R)
    (hFinish : ∀ (w0 : BitVec 64) (bsTail : List (BitVec 8)), bsTail.length = 40 →
      (ctx ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 bkBuf) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 bkCap)) ∗
       ptsToU64 (ab 0 + 64#64) .full w0 ∗ ptsTo (ab 0 + 72#64) .full bsTail ∗
       PollReadyUnitResultOwn m.Block sretPtr false ∗ ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗
       DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
       ptsTo pathPtr1 dqPath1 dirBytes1 ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
       m.Heap (p3 - DIR_GET_PHYS) (s3 - DIR_GET_SLOTS) ∗ R) ⊢ post []) :
    P ⊢ markKpkPollBlk m ab post tailPost 17
      [Val.int .w64 (ab 0 + 144#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
       Val.int .w64 selfPtr, Val.int .w64 (BitVec.zeroExtend 64 signedId),
       Val.int .w64 (BitVec.ofNat 64 (decimalBytes id.toNat).length)] := by
  refine Entails.trans hPre ?_
  have hro29 : ctx ⊢ ctx ∗ ptsToU64 ((markKpkPollExt m).symAddr 4) .discarded 0x656b2d657361622e#64 := by
    have haddr4 : (markKpkPollExt m).symAddr 4 = pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_29Atom.id := by
      simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
    rw [haddr4]; exact pers_pair Entails.rfl (hctx.trans (rodata_base_keys_word8 pl))
  refine Entails.trans (by sep_rw [hro29]; exact Entails.rfl) ?_
  set nm := decimalBytes id.toNat
  have hnm_10 := decimalBytes_u32_length_le_ten id.isLt
  have hbk_split :
      ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) (bkCap - nm.length) =
      (ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) 8 ∗
       ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length + 8#64) 2 ∗
       ptsToUninit (bkBuf + BitVec.ofNat 64 (nm ++ baseKeysSuffixBytes).length) (bkCap - (nm ++ baseKeysSuffixBytes).length)) := by
    have hlen10 : (nm ++ baseKeysSuffixBytes).length = nm.length + 10 := by simp [baseKeysSuffixBytes]
    rw [hlen10]
    have h1 := ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length) (m := 8) (n := bkCap - nm.length - 8) (by omega)
    have h2 := ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length + BitVec.ofNat 64 8) (m := 2) (n := bkCap - (nm.length + 10)) (by omega)
    rw [show 8 + (bkCap - nm.length - 8) = bkCap - nm.length by omega] at h1
    rw [show 2 + (bkCap - (nm.length + 10)) = bkCap - nm.length - 8 by omega] at h2
    rw [h1, h2, show BitVec.ofNat 64 8 = 8#64 from rfl]
    have ha : bkBuf + BitVec.ofNat 64 nm.length + 8#64 + BitVec.ofNat 64 2 = bkBuf + BitVec.ofNat 64 (nm.length + 10) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add]
    rw [ha]
  rw [hbk_split]
  unfold markKpkPollBlk
  prog_steps_block
  have hmerge := merge_base_keys_suffix bkBuf nm (by omega)
  simp only [encode_w16, encode_w64]
  refine Entails.trans (by sep_rw [hmerge]; exact Entails.rfl) ?_
  have hreset64 :
      (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (ab 0 + 72#64) .full bkBuf ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsToUninit (ab 0 + 88#64) 24) ⊢
      |==> ptsToUninit (ab 0 + 64#64) 48 := by
    have h24 := bupd_forget_vecHdr24 (ab 0 + 64#64) (BitVec.ofNat 64 bkCap) bkBuf (BitVec.ofNat 64 nm.length)
    rw [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
        show ab 0 + 64#64 + 16#64 = ab 0 + 80#64 by bv_omega] at h24
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.bupd_pair h24 (bupd_intro (ptsToUninit (ab 0 + 88#64) 24))) (AtomSep.bupd_mono ?_))
    rw [ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide),
        show ab 0 + 64#64 + BitVec.ofNat 64 24 = ab 0 + 88#64 by bv_omega]
    exact Entails.rfl
  refine wpOps_bupd_call hreset64 (by sep_frame; exact Entails.rfl) ?_
  set bkFile := nm ++ baseKeysSuffixBytes
  have hbk_len : bkFile.length = nm.length + 10 := by simp [bkFile, baseKeysSuffixBytes]
  have hdgCall : (markKpkPollExt m).calls 1 2
      (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 64#64) (selfPtr + 40#64) pathPtr1 bkBuf .full dqPath1 .full dqFs tree dirBytes1 ch1 bkFile p3 s3)) :=
    Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 64#64, selfPtr + 40#64, pathPtr1, bkBuf, .full, dqPath1, .full, dqFs, tree, dirBytes1, ch1, bkFile, p3, s3, rfl⟩)
  prog_ext_call hdgCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l (by
      refine ⟨rfl, rfl, rfl, ?_, by bv_omega, hp1, by omega, hvr1, hp3, hs3⟩
      rw [hbk_len, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add])
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  rw [hget1]; dsimp only [ResultNeg2AnyErrOwn]
  have h64_bnd : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine Entails.trans (by sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 64#64) h64_bnd]; exact Entails.rfl) ?_
  open_ex3 w0 bsTail Hspe, ⟨hw0_ne, htail_len, hrec_spe⟩
  rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega, ptsTo_split40_unaligned (ab 0 + 72#64) htail_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Finish BLK 17 → branch true to BLK 29
  prog_steps_block
  prog_branch_true by simp [cmn_neg2_ne hw0_ne]
  -- BLK 29: load error fields, branch bkCap != 0 (true → BLK 39!)
  prog_steps_block
  have hbk_ne0 : bkCap ≠ 0 := by omega
  prog_branch_true by
    simp only [bne_iff_ne]
    intro h0; exact hbk_ne0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h0))
  -- BLK 39 → BLK 40 → BLK 41
  prog_steps_block
  apply wp_blk40_free_buf (pa := p3 - DIR_GET_PHYS) (sa := s3 - DIR_GET_SLOTS) (bs := bkFile) (by omega) hbk_63 hbk_ne
  · sep_frame; exact Entails.rfl
  have hpack_sret :
      (ptsTo sretPtr .full (leBytes64 w0) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
       ptsTo (sretPtr + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
       ptsTo (sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
       ptsTo (sretPtr + 32#64) .full [bsTail.getD 24 0#8] ∗
       ptsTo (sretPtr + 33#64) .full (leBytes32 (word32OfBytesLE (bsTail.drop 25) 0)) ∗
       ptsTo (sretPtr + 37#64) .full (leBytes16 (word16OfBytesLE (bsTail.drop 29) 0)) ∗
       ptsTo (sretPtr + 39#64) .full [bsTail.getD 31 0#8] ∗
       ptsTo (sretPtr + 40#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 32) 0)) ∗ Hspe) ⊢
      PollReadyUnitResultOwn m.Block sretPtr false := by
    refine Entails.trans (by sep_rw [fuse_split40_sret8 sretPtr htail_len]; exact Entails.rfl) ?_
    refine Entails.trans (by sep_rw [hrec_spe sretPtr hsret]; exact Entails.rfl) ?_
    unfold PollReadyUnitResultOwn; exact Entails.rfl
  rw [bv_repack_b0, bv_repack_v32_v5, bv_repack_v16_v5, bv_repack_b7_v5]
  have hfuse_ab :
      (ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE bsTail 0) ∗
       ptsToU64 (ab 0 + 80#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
       ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
       ptsToU8 (ab 0 + 96#64) .full (bsTail.getD 24 0#8) ∗
       ptsToU32 (ab 0 + 97#64) .full (word32OfBytesLE (bsTail.drop 25) 0) ∗
       AtomSep.ptsToU16 (ab 0 + 101#64) .full (word16OfBytesLE (bsTail.drop 29) 0) ∗
       ptsToU8 (ab 0 + 103#64) .full (bsTail.getD 31 0#8) ∗
       ptsToU64 (ab 0 + 104#64) .full (word64OfBytesLE (bsTail.drop 32) 0)) ⊢
      ptsTo (ab 0 + 72#64) .full bsTail := by
    have h40 := (ptsTo_split40_unaligned (ab 0 + 72#64) htail_len).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40
    exact Entails.of_eq h40
  refine Entails.trans (by sep_rw [hpack_sret, hfuse_ab]; exact Entails.rfl) ?_
  exact Entails.trans (by sep_perm) (hFinish w0 bsTail htail_len)

set_option maxHeartbeats 600000 in
private theorem wp_mark_poll_lr_prefix {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : List (BitVec 8)) (ch0 ch1 : List (List (BitVec 8) × List (BitVec 8)))
    (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hBlk17 : ∀ (ab : AllocaId → BitVec 64) (capD : Nat) (bufD : BitVec 64) (bkCap : Nat) (bkBuf : BitVec 64),
      let nm := decimalBytes id.toNat
      let grow0 := 48 * rawVecGrowOneCap ch0.length
      let grow1 := 48 * rawVecGrowOneCap ch1.length
      let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
      let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
      let p3 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - IO_STEP_PHYS
      let s3 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - IO_STEP_SLOTS
      (ab 0).toNat + 144 ≤ 2 ^ 64 → sretPtr.toNat + 48 ≤ 2 ^ 64 → selfPtr.toNat + 80 ≤ 2 ^ 64 →
      pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 → pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 →
      grow0 ≤ MAX_MALLOC_REQ → grow1 ≤ MAX_MALLOC_REQ →
      DirValidRead tree dirBytes0 ch0 nm → DirValidRead tree dirBytes1 ch1 (nm ++ baseKeysSuffixBytes) →
      MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail → MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail →
      pinBoxPtr ≠ 0#64 → pinBoxPtr.toNat % 8 = 0 → pinBoxPtr.toNat + 32 ≤ 2 ^ 64 →
      nm.length + 10 ≤ bkCap → bkCap < 2 ^ 63 → bkBuf ≠ 0#64 → bkBuf.toNat + bkCap ≤ 2 ^ 64 →
      (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
       ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 bkCap)) ∗
       ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
       ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (ab 0 + 72#64) .full bkBuf ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsToUninit (ab 0 + 88#64) 24 ∗
       ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (ab 0 + 120#64) .full bufD ∗
       ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 nm.length) ∗
       ptsToUninit (ab 0 + 136#64) 4 ∗ ptsToUninit (ab 0 + 140#64) 4 ∗
       ptsTo bkBuf .full nm ∗ ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) (bkCap - nm.length) ∗ m.Block bkBuf bkCap ∗
       ptsToUninit sretPtr 48 ∗
       ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗
       ptsToU32 (pinBoxPtr + 16#64) .full id ∗ ptsToU32 (pinBoxPtr + 20#64) .full signedId ∗
       ptsToU8 (pinBoxPtr + 24#64) .full 0#8 ∗ ptsToUninit (pinBoxPtr + 25#64) 7 ∗ m.Block pinBoxPtr 32 ∗
       DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
       DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
       ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
       PublicKeyAt baseKeyPtr dqBk baseKey ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p3 s3) ⊢
      markKpkPollBlk m ab
        (markKpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail ab)
        (markKpkPollPost m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail ab)
        17
        [Val.int .w64 (ab 0 + 144#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
         Val.int .w64 selfPtr, Val.int .w64 (BitVec.zeroExtend 64 signedId),
         Val.int .w64 (BitVec.ofNat 64 nm.length)]) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  have hLinked := markKpkPoll_hLinked hpl hctx hext hintra
  let nm := decimalBytes id.toNat
  let bkFile := nm ++ baseKeysSuffixBytes
  let grow0 := 48 * rawVecGrowOneCap ch0.length
  let grow1 := 48 * rawVecGrowOneCap ch1.length
  let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
  let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sret xs =>
    match xs with
    | [pin] =>
      ⌜sret = sretPtr ∧ pin = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64 ∧
        pathPtr0.toNat + dirBytes0.length ≤ 2 ^ 64 ∧ pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64 ∧
        grow0 ≤ MAX_MALLOC_REQ ∧ grow1 ≤ MAX_MALLOC_REQ ∧
        DirValidRead tree dirBytes0 ch0 nm ∧ DirValidRead tree dirBytes1 ch1 bkFile ∧
        MARK_KYBER_AUX_PHYS + putPhys ≤ physAvail ∧ MARK_KYBER_AUX_SLOTS + putSlots ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 48 ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 0#8 ∗
      DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
      ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    let (ok, ch0', ch1') := markKyberUsedRes tree.entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey
    PollReadyUnitResultOwn m.Block sretPtr ok ∗ BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 ∗
    DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0' ∗
    DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1' ∗
    ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (MARK_KYBER_AUX_PHYS + putPhys)) (slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots))
  have hAddrEntry : pl.atomAddr markKyberPreKeyUsedPollAtom.id = (markKpkPollExt m).symAddr markKpkPollSym := rfl
  rw [hAddrEntry]
  refine abiCallOk_of_wpProgCall_sret_first (sym := markKpkPollSym) (ccId := 0) (cc := cliStoresMarkKpkPoll_cc)
    (nArgs := 1) (tp := 0#64) hLinked (by dsimp only [markKpkPollExt]; decide)
    (by change 240 + markKpkPollMaxCalleeStack m ≤ _
        dsimp only [markKpkPollMaxCalleeStack, markKyberPreKeyUsedPollSpec]
        simp only [show ∀ a b : Nat, a.max b = max a b from fun _ _ => rfl]; omega)
    preFn postFn
    (fun rb => by dsimp only [markKyberPreKeyUsedPollSpec, preFn, aapcs64GprVals]; exact Entails.rfl)
    (fun _ _ => by dsimp only [markKyberPreKeyUsedPollSpec, postFn]; exact Entails.rfl)
    ?_
  intro sret xs hxs
  match xs, hxs with
  | [pin], _ =>
    dsimp only [preFn]
    rw [AtomSep.sepConj_comm ctx, AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hPre => ?_
    rcases hPre with ⟨hsretEq, hpinEq, hsret, hself, hp0, hp1, hgrow0, hgrow1, hvr0, hvr1, hphys, hslots⟩
    subst hsretEq hpinEq
    have hnm_pos := decimalBytes_length_pos id.toNat
    have hnm_10 := decimalBytes_u32_length_le_ten id.isLt
    unfold BoxedFuture32MarkKyberOwn
    open_pure ⟨hfut_ne, hfut_al, hfut_bnd⟩
    prog_inline; intro ab _; dsimp only
    prog_alloca_split (ab 0) into [24, 8, 8, 8, 8, 8, 48, 24, 4, 4]
    open_pure1 hab144
    have hab144' : (ab 0).toNat + 144 ≤ 2 ^ 64 := hab144
    prog_steps_block
    prog_steps_block
    have hdecCall : (markKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 112#64) id physAvail slotsAvail)) :=
      Or.inl ⟨rfl, rfl, ab 0 + 112#64, id, physAvail, slotsAvail, rfl⟩
    prog_ext_call hdecCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, by bv_omega, by bv_omega, by dsimp [MARK_KYBER_AUX_PHYS] at hphys; omega,
          by dsimp [MARK_KYBER_AUX_SLOTS] at hslots; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    unfold RustVecU8Own
    open_ex2 capD bufD, ⟨_, hleD, h63D, hneD, hbufD⟩
    have hcapD_ne : capD ≠ 0 := by omega
    simp only [hcapD_ne, ↓reduceIte]
    rw [show ab 0 + 112#64 + 8#64 = ab 0 + 120#64 by bv_omega,
        show ab 0 + 112#64 + 16#64 = ab 0 + 128#64 by bv_omega]
    prog_steps_block
    set p1 := physAvail - DECIMAL_PHYS
    set s1 := slotsAvail - DECIMAL_SLOTS
    have hdgCall : (markKpkPollExt m).calls 1 2
        (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 64#64) selfPtr pathPtr0 bufD .full dqPath0 .full dqFs tree dirBytes0 ch0 nm p1 s1)) :=
      Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 64#64, selfPtr, pathPtr0, bufD, .full, dqPath0, .full, dqFs, tree, dirBytes0, ch0, nm, p1, s1, rfl⟩)
    prog_ext_call hdgCall
    · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
        ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
      apply entails_sep_pure_l (by
        refine ⟨rfl, rfl, rfl, rfl, by bv_omega, hp0, by dsimp [nm]; omega, hvr0,
          by dsimp [p1, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega,
          by dsimp [s1, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega⟩)
      sep_frame; exact Entails.rfl
    intro rets; rcases rets with _ | ⟨_, _⟩
    swap; · exact pure_sepConj_elim_left False.elim
    dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
      List.reverse_nil, List.nil_append]
    rw [hget0]; dsimp only [ResultNeg2AnyErrOwn]
    open_ex1 pad16_0, ⟨_, _, hpad0⟩
    rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
        show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 96#64 by bv_omega]
    unfold RustVecU8Own
    open_ex2 capB0 bufB0, ⟨_, _, h63B0, hneB0, hbufB0⟩
    rw [show ab 0 + 72#64 + 8#64 = ab 0 + 80#64 by bv_omega,
        show ab 0 + 72#64 + 16#64 = ab 0 + 88#64 by bv_omega]
    prog_steps_block
    prog_branch_false by unfold resultOkNeg2Word; decide
    prog_steps_block
    set p2 := p1 - DIR_GET_PHYS
    set s2 := s1 - DIR_GET_SLOTS
    have hBlk13 :
        (ctx ∗ ptsToUninit (ab 0) 24 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 8 ∗
         ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
         ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capB0) ∗
         ptsToU64 (ab 0 + 80#64) .full bufB0 ∗ ptsToU64 (ab 0 + 88#64) .full 0#64 ∗ ptsTo (ab 0 + 96#64) .full pad16_0 ∗
         ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (ab 0 + 120#64) .full bufD ∗
         ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 nm.length) ∗
         ptsToUninit (ab 0 + 136#64) 4 ∗ ptsToUninit (ab 0 + 140#64) 4 ∗
         ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
         ptsToUninit sret 48 ∗
         ptsToU64 pin .full selfPtr ∗ ptsToU64 (pin + 8#64) .full baseKeyPtr ∗
         ptsToU32 (pin + 16#64) .full id ∗ ptsToU32 (pin + 20#64) .full signedId ∗
         ptsToU8 (pin + 24#64) .full 0#8 ∗ ptsToUninit (pin + 25#64) 7 ∗ m.Block pin 32 ∗
         DirOwn m.Block selfPtr pathPtr0 dirBytes0.length .full ch0 ∗
         DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
         ptsTo pathPtr0 dqPath0 dirBytes0 ∗ ptsTo pathPtr1 dqPath1 dirBytes1 ∗
         PublicKeyAt baseKeyPtr dqBk baseKey ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p2 s2) ⊢
        markKpkPollBlk m ab
          (markKpkPollPost m sret pin selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail ab)
          (markKpkPollPost m sret pin selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail ab)
          13
          [Val.int .w64 (ab 0 + 144#64), Val.int .w64 pin, Val.int .w64 sret, Val.int .w64 bufD,
           Val.int .w64 (BitVec.zeroExtend 64 id), Val.int .w64 selfPtr,
           Val.int .w64 (BitVec.zeroExtend 64 signedId)] := by
      unfold markKpkPollBlk
      prog_steps_block
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro h0; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
      prog_steps_block
      refine wpOps_bupd_call (bupd_forget_vec_data bufD capD nm hleD (by omega)) (by sep_frame; exact Entails.rfl) ?_
      have hfreeD : (markKpkPollExt m).calls 2 3
          (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed)) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩))
      prog_ext_call hfreeD
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
        apply entails_sep_pure_l ⟨rfl, hneD⟩
        sep_frame; exact Entails.rfl
      intro rets; rcases rets with _ | ⟨_, _⟩
      swap; · exact pure_sepConj_elim_left False.elim
      dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
        List.reverse_nil, List.nil_append]
      prog_steps_block
      refine wpOps_bupd_call (bupd_reset_dir_get_slot (ab 0 + 64#64) resultOkNeg2Word (BitVec.ofNat 64 capB0) bufB0 0#64 pad16_0 hpad0)
        (by sep_frame; exact Entails.rfl) ?_
      rw [ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide),
          show ab 0 + 64#64 + BitVec.ofNat 64 24 = ab 0 + 88#64 by bv_omega]
      have hdec2 : (markKpkPollExt m).calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 64#64) id p2 s2)) :=
        Or.inl ⟨rfl, rfl, ab 0 + 64#64, id, p2, s2, rfl⟩
      prog_ext_call hdec2
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
        apply entails_sep_pure_l (by
          refine ⟨rfl, by bv_omega, by bv_omega,
            by dsimp [p2, p1, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega,
            by dsimp [s2, s1, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega⟩)
        sep_frame; exact Entails.rfl
      intro rets; rcases rets with _ | ⟨_, _⟩
      swap; · exact pure_sepConj_elim_left False.elim
      dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, decimalSpec, regsOfGprList, Bridges.matchGprList,
        List.reverse_nil, List.nil_append]
      unfold RustVecU8Own
      open_ex2 capN bufN, ⟨_, hleN, h63N, hneN, hbufN⟩
      have hcapN_ne : capN ≠ 0 := by omega
      simp only [hcapN_ne, ↓reduceIte]
      rw [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
          show ab 0 + 64#64 + 16#64 = ab 0 + 80#64 by bv_omega]
      set p3 := p2 - DECIMAL_PHYS - IO_STEP_PHYS
      set s3 := s2 - DECIMAL_SLOTS - IO_STEP_SLOTS
      prog_steps_block
      by_cases hcap_lt : capN - nm.length < 10
      · prog_branch_true by
          rw [ParseConcat2.ofNat64_sub hleN (by omega)]
          simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]
          dsimp [nm] at hcap_lt ⊢; omega
        prog_steps_block
        let newCap := rawVecGrowCapGen 1 capN (nm.length + 10)
        have hcapN_le19 : capN ≤ 19 := by dsimp [nm] at hcap_lt hnm_10 ⊢; omega
        have hnew_le38 : newCap ≤ 38 := rawVecGrowCapGen_le_of_bounds (by dsimp [nm] at hnm_10 ⊢; omega) (by omega) (by decide)
        have hnew_ge : nm.length + 10 ≤ newCap := rawVecGrowCapGen_ge_req (1 : Nat) capN (nm.length + 10)
        have hresCall : (markKpkPollExt m).calls 14 8
            (abiToV4Gpr 8 5 0 (doReserveGrowSpec m.Heap m.Block (ab 0 + 64#64) bufN 1 1 capN nm
              (p2 - DECIMAL_PHYS) (s2 - DECIMAL_SLOTS) (Nat.max 64 m.reallocStackNeed))) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 64#64, bufN, 1, 1, capN, nm,
            p2 - DECIMAL_PHYS, s2 - DECIMAL_SLOTS, rfl⟩)))))))
        rw [show m.Block bufN capN = m.Block bufN (1 * capN) by rw [Nat.one_mul]]
        prog_ext_call hresCall
        · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, doReserveGrowSpec, regsOfGprList,
            ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
          have hnm_toNat : (BitVec.ofNat 64 (decimalBytes id.toNat).length).toNat = nm.length :=
            by dsimp [nm]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have h10_toNat : (10#64 : BitVec 64).toNat = 10 := rfl
          apply entails_sep_pure_l (by
            refine ⟨rfl, by bv_omega, rfl, rfl, by decide, by decide, by decide, by omega, hneN,
              by dsimp [nm]; omega, ?_, ?_, ?_⟩
            · rw [hnm_toNat, h10_toNat, Nat.one_mul]; dsimp [MAX_MALLOC_REQ]; omega
            · rw [hnm_toNat, h10_toNat, Nat.one_mul]
              have hrc := reallocPhysCost_le_io_step (req := newCap) (by dsimp [FILE_CAP]; omega)
              dsimp [newCap, p2, p1, MARK_KYBER_AUX_PHYS] at hrc hphys ⊢; omega
            · rw [hnm_toNat, h10_toNat, Nat.one_mul]
              have hsc := reallocSlotsCost_le_io_step newCap
              dsimp [newCap, s2, s1, MARK_KYBER_AUX_SLOTS] at hsc hslots ⊢; omega)
          sep_frame; exact Entails.rfl
        intro rets; rcases rets with _ | ⟨_, _⟩
        swap; · exact pure_sepConj_elim_left False.elim
        dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, doReserveGrowSpec, regsOfGprList, Bridges.matchGprList,
          List.reverse_nil, List.nil_append]
        open_ex1 newPtr, ⟨hnew_ne, _, _, hnew_bnd⟩
        have hnm_toNat : (BitVec.ofNat 64 (decimalBytes id.toNat).length).toNat = nm.length :=
          by dsimp [nm]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [hnm_toNat, show (10#64 : BitVec 64).toNat = 10 from rfl, Nat.one_mul] at hnew_bnd ⊢
        rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega]
        prog_steps_block
        simp only [encode_w64]
        have hm3 := m.Heap_mono
          (phys := p2 - DECIMAL_PHYS - reallocPhysCost newCap + VerifiedLibraries.Mallocng.Pure.freePhysRefund capN)
          (slots := s2 - DECIMAL_SLOTS - reallocSlotsCost newCap) (phys' := p3) (slots' := s3)
          (by have := reallocPhysCost_le_io_step (req := newCap) (by dsimp [FILE_CAP]; omega); dsimp [p3]; omega)
          (by have := reallocSlotsCost_le_io_step newCap; dsimp [s3]; omega)
        refine Entails.trans (by sep_rw [hm3]; exact Entails.rfl) ?_
        exact Entails.trans (by sep_perm)
          (hBlk17 ab capD bufD newCap newPtr hab144' hsret hself hp0 hp1 hgrow0 hgrow1 hvr0 hvr1 hphys hslots
            hfut_ne hfut_al hfut_bnd hnew_ge (by omega) hnew_ne hnew_bnd)
      · prog_branch_false by
          rw [ParseConcat2.ofNat64_sub hleN (by omega)]
          simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_false_iff_not]
          dsimp [nm] at hcap_lt ⊢; omega
        prog_steps_block
        simp only [encode_w64]
        have hm3 := m.Heap_mono (phys := p2 - DECIMAL_PHYS) (slots := s2 - DECIMAL_SLOTS) (phys' := p3) (slots' := s3)
          (by dsimp [p3]; omega) (by dsimp [s3]; omega)
        refine Entails.trans (by sep_rw [hm3]; exact Entails.rfl) ?_
        exact Entails.trans (by sep_perm)
          (hBlk17 ab capD bufD capN bufN hab144' hsret hself hp0 hp1 hgrow0 hgrow1 hvr0 hvr1 hphys hslots
            hfut_ne hfut_al hfut_bnd (by dsimp [nm] at hcap_lt ⊢; omega) h63N hneN hbufN)
    prog_steps_block
    by_cases hcB0 : capB0 = 0
    · subst hcB0
      simp only [↓reduceIte]
      prog_branch_true by decide
      exact Entails.trans (by sep_perm) hBlk13
    · simp only [hcB0, ↓reduceIte]
      prog_branch_false by
        rw [Bool.eq_false_iff]; intro h0; exact hcB0 ((ofNat64_eq_zero_iff (by omega)).mp h0)
      prog_steps_block
      refine wpOps_bupd_call (bupd_forget_vec_data bufB0 capB0 [] (Nat.zero_le capB0) (by omega)) (by sep_frame; exact Entails.rfl) ?_
      have hfreeB0 : (markKpkPollExt m).calls 2 3
          (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block bufB0 capB0 p2 s2 m.freeStackNeed)) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bufB0, capB0, p2, s2, rfl⟩))
      prog_ext_call hfreeB0
      · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
          ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
        apply entails_sep_pure_l ⟨rfl, hneB0⟩
        sep_frame; exact Entails.rfl
      intro rets; rcases rets with _ | ⟨_, _⟩
      swap; · exact pure_sepConj_elim_left False.elim
      dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
        List.reverse_nil, List.nil_append]
      simp only [wpOps, wpTerm, envGetList, List.map, envGet, List.getD, Option.getD]
      exact Entails.trans (by sep_perm) hBlk13

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = none) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  refine wp_mark_poll_lr_prefix hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
    dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail hget0 ?_
  intro ab capD bufD bkCap bkBuf
  dsimp only
  intro hab144 hsret _ _ hp1 _ _ _ hvr1 hphys hslots hfut_ne hfut_al hfut_bnd hbk_ge hbk_63 hbk_ne hbk_bnd
  set p3 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - IO_STEP_PHYS
  set s3 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - IO_STEP_SLOTS
  apply wp_blk17_lr_none (p3 := p3) (s3 := s3) hctx hab144 hsret hp1 hvr1 hget1 hbk_ge hbk_63 hbk_ne hbk_bnd
    (by dsimp [p3, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega)
    (by dsimp [s3, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega)
  · sep_frame; exact Entails.rfl
  intro w0 bsTail htail_len
  dsimp only [markKpkPollPost, Bridges.matchGprList]
  refine reclaim_144 hab144 ?_
  have hm := m.Heap_mono (phys := p3 - DIR_GET_PHYS) (slots := s3 - DIR_GET_SLOTS)
    (phys' := physAvail - (MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap ch0.length)) (reallocPhysCost (48 * rawVecGrowOneCap ch1.length)))))
    (slots' := slotsAvail - (MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap ch0.length)) (reallocSlotsCost (48 * rawVecGrowOneCap ch1.length)))))
    (by dsimp [p3, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega)
    (by dsimp [s3, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega)
  have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗
      ptsToU32 (pinBoxPtr + 16#64) .full id ∗ ptsToU32 (pinBoxPtr + 20#64) .full signedId ∗
      ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 25#64) 7 ∗ m.Block pinBoxPtr 32) ⊢
      BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 :=
    pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl
  refine Entails.trans (by sep_rw [hm, hbox]; exact Entails.rfl) ?_
  unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]
  prog_reclaim
  sep_cancel

set_option maxHeartbeats 600000 in
private theorem wp_blk17_lr_mod37_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {pinBoxPtr sretPtr selfPtr pathPtr1 baseKeyPtr bkBuf : BitVec 64}
    {dqPath1 dqBk dqFs : Dfrac} {tree : FsTree} {dirBytes1 seen : List (BitVec 8)}
    {ch1 : List (List (BitVec 8) × List (BitVec 8))} {id signedId : BitVec 32} {baseKey : PublicKey}
    {capD bkCap p3 s3 : Nat} {bufD : BitVec 64} {P R : SepProp}
    (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hab144 : (ab 0).toNat + 144 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hp1 : pathPtr1.toNat + dirBytes1.length ≤ 2 ^ 64)
    (hvr1 : DirValidRead tree dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes))
    (hget1 : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some seen)
    (hmod : (seen.length % 37 != 0) = true)
    (hbk_ge : (decimalBytes id.toNat).length + 10 ≤ bkCap)
    (hbk_63 : bkCap < 2 ^ 63) (hbk_ne : bkBuf ≠ 0#64) (hbk_bnd : bkBuf.toNat + bkCap ≤ 2 ^ 64)
    (hp3 : DIR_GET_PHYS + 3 * IO_STEP_PHYS ≤ p3) (hs3 : DIR_GET_SLOTS + 3 * IO_STEP_SLOTS ≤ s3)
    (hPre : P ⊢ ctx ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 bkCap)) ∗
      ptsToUninit (ab 0 + 40#64) 8 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗ ptsToUninit (ab 0 + 56#64) 8 ∗
      ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 bkCap) ∗
      ptsToU64 (ab 0 + 72#64) .full bkBuf ∗
      ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToUninit (ab 0 + 88#64) 24 ∗
      ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 120#64) .full bufD ∗
      ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (decimalBytes id.toNat).length) ∗
      ptsToUninit (ab 0 + 140#64) 4 ∗
      ptsTo bkBuf .full (decimalBytes id.toNat) ∗
      ptsToUninit (bkBuf + BitVec.ofNat 64 (decimalBytes id.toNat).length) (bkCap - (decimalBytes id.toNat).length) ∗
      m.Block bkBuf bkCap ∗
      ptsToUninit sretPtr 48 ∗ ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗ ptsToU8 (pinBoxPtr + 24#64) .full 0#8 ∗
      DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
      ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p3 s3 ∗ R)
    (hFinish : ∀ (pkPtr usedBuf : BitVec 64) (seenCap : Nat) (seenBuf : BitVec 64) (pad16_1 : List (BitVec 8)),
      pad16_1.length = 16 →
      (ctx ∗ ptsTo (ab 0 + 24#64) .full (leBytes64 bkBuf) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.ofNat 64 bkCap)) ∗
       ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 seenCap)) ∗
       ptsTo (ab 0 + 48#64) .full (leBytes64 seenBuf) ∗
       ptsTo (ab 0 + 56#64) .full (leBytes64 (BitVec.ofNat 64 seen.length)) ∗
       ptsToU64 (ab 0 + 64#64) .full (ab 0 + 140#64) ∗
       ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 (leBytes32 signedId).length) ∗
       ptsToU64 (ab 0 + 80#64) .full pkPtr ∗
       ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 baseKey.serialize.length) ∗
       ptsTo (ab 0 + 96#64) .full pad16_1 ∗
       ptsToU64 (ab 0 + 112#64) .full 37#64 ∗
       ptsToU64 (ab 0 + 120#64) .full usedBuf ∗
       ptsToU64 (ab 0 + 128#64) .full 37#64 ∗
       ptsTo (ab 0 + 140#64) .full (leBytes32 signedId) ∗
       PollReadyUnitResultOwn m.Block sretPtr false ∗
       ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗ ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗
       DirOwn m.Block (selfPtr + 40#64) pathPtr1 dirBytes1.length .full ch1 ∗
       ptsTo pathPtr1 dqPath1 dirBytes1 ∗ PublicKeyAt baseKeyPtr dqBk baseKey ∗
       openatCap ∗ fsTreeOwn dqFs tree ∗
       m.Heap (p3 - DIR_GET_PHYS - 3 * IO_STEP_PHYS) (s3 - DIR_GET_SLOTS - 3 * IO_STEP_SLOTS) ∗ R) ⊢ post []) :
    P ⊢ markKpkPollBlk m ab post tailPost 17
      [Val.int .w64 (ab 0 + 144#64), Val.int .w64 pinBoxPtr, Val.int .w64 sretPtr,
       Val.int .w64 selfPtr, Val.int .w64 (BitVec.zeroExtend 64 signedId),
       Val.int .w64 (BitVec.ofNat 64 (decimalBytes id.toNat).length)] := by
  refine Entails.trans hPre ?_
  have hro29 : ctx ⊢ ctx ∗ ptsToU64 ((markKpkPollExt m).symAddr 4) .discarded 0x656b2d657361622e#64 := by
    have haddr4 : (markKpkPollExt m).symAddr 4 = pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_29Atom.id := by
      simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
    rw [haddr4]; exact pers_pair Entails.rfl (hctx.trans (rodata_base_keys_word8 pl))
  refine Entails.trans (by sep_rw [hro29]; exact Entails.rfl) ?_
  set nm := decimalBytes id.toNat
  have hnm_10 := decimalBytes_u32_length_le_ten id.isLt
  have hbk_split :
      ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) (bkCap - nm.length) =
      (ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length) 8 ∗
       ptsToUninit (bkBuf + BitVec.ofNat 64 nm.length + 8#64) 2 ∗
       ptsToUninit (bkBuf + BitVec.ofNat 64 (nm ++ baseKeysSuffixBytes).length) (bkCap - (nm ++ baseKeysSuffixBytes).length)) := by
    have hlen10 : (nm ++ baseKeysSuffixBytes).length = nm.length + 10 := by simp [baseKeysSuffixBytes]
    rw [hlen10]
    have h1 := ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length) (m := 8) (n := bkCap - nm.length - 8) (by omega)
    have h2 := ptsToUninit_add (addr := bkBuf + BitVec.ofNat 64 nm.length + BitVec.ofNat 64 8) (m := 2) (n := bkCap - (nm.length + 10)) (by omega)
    rw [show 8 + (bkCap - nm.length - 8) = bkCap - nm.length by omega] at h1
    rw [show 2 + (bkCap - (nm.length + 10)) = bkCap - nm.length - 8 by omega] at h2
    rw [h1, h2, show BitVec.ofNat 64 8 = 8#64 from rfl]
    have ha : bkBuf + BitVec.ofNat 64 nm.length + 8#64 + BitVec.ofNat 64 2 = bkBuf + BitVec.ofNat 64 (nm.length + 10) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 2 = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add]
    rw [ha]
  rw [hbk_split]
  unfold markKpkPollBlk
  prog_steps_block
  have hmerge := merge_base_keys_suffix bkBuf nm (by omega)
  simp only [encode_w16, encode_w64]
  refine Entails.trans (by sep_rw [hmerge]; exact Entails.rfl) ?_
  have hreset64 :
      (ptsToU64 (ab 0 + 64#64) .full (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (ab 0 + 72#64) .full bkBuf ∗
       ptsToU64 (ab 0 + 80#64) .full (BitVec.ofNat 64 nm.length) ∗ ptsToUninit (ab 0 + 88#64) 24) ⊢
      |==> ptsToUninit (ab 0 + 64#64) 48 := by
    have h24 := bupd_forget_vecHdr24 (ab 0 + 64#64) (BitVec.ofNat 64 bkCap) bkBuf (BitVec.ofNat 64 nm.length)
    rw [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
        show ab 0 + 64#64 + 16#64 = ab 0 + 80#64 by bv_omega] at h24
    refine Entails.trans (by sep_perm) (Entails.trans (AtomSep.bupd_pair h24 (bupd_intro (ptsToUninit (ab 0 + 88#64) 24))) (AtomSep.bupd_mono ?_))
    rw [ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide),
        show ab 0 + 64#64 + BitVec.ofNat 64 24 = ab 0 + 88#64 by bv_omega]
    exact Entails.rfl
  refine wpOps_bupd_call hreset64 (by sep_frame; exact Entails.rfl) ?_
  set bkFile := nm ++ baseKeysSuffixBytes
  have hbk_len : bkFile.length = nm.length + 10 := by simp [bkFile, baseKeysSuffixBytes]
  have hdgCall : (markKpkPollExt m).calls 1 2
      (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 64#64) (selfPtr + 40#64) pathPtr1 bkBuf .full dqPath1 .full dqFs tree dirBytes1 ch1 bkFile p3 s3)) :=
    Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 64#64, selfPtr + 40#64, pathPtr1, bkBuf, .full, dqPath1, .full, dqFs, tree, dirBytes1, ch1, bkFile, p3, s3, rfl⟩)
  prog_ext_call hdgCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l (by
      refine ⟨rfl, rfl, rfl, ?_, by bv_omega, hp1, by omega, hvr1, by omega, by omega⟩
      rw [hbk_len, show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, ← BitVec.ofNat_add])
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, dirGetSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  have hseen_fc : seen.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvr1 hget1
  rw [hget1]; dsimp only [ResultNeg2AnyErrOwn]
  open_ex1 pad16_1, ⟨_, _, hpad1⟩
  rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
      show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 96#64 by bv_omega]
  unfold RustVecU8Own
  open_ex2 seenCap seenBuf, ⟨_, hseen_le, hseen_63, hseen_ne, hseen_bnd⟩
  rw [show ab 0 + 72#64 + 8#64 = ab 0 + 80#64 by bv_omega,
      show ab 0 + 72#64 + 16#64 = ab 0 + 88#64 by bv_omega]
  -- Finish BLK 17 → branch false to BLK 18
  prog_steps_block
  prog_branch_false by unfold resultOkNeg2Word; decide
  -- BLK 18: store seenCap/seenBuf/seenLen to ab 0 + 40..64, signedId to ab 0 + 140, call PublicKey::serialize (sym 5)
  prog_steps_block
  set p4 := p3 - DIR_GET_PHYS
  set s4 := s3 - DIR_GET_SLOTS
  have hp33 := mallocPhysCost_le_io_step (req := 33) (by dsimp [FILE_CAP]; decide)
  have hs33 := mallocSlotsCost_le_io_step 33
  have hp37 := mallocPhysCost_le_io_step (req := 37) (by dsimp [FILE_CAP]; decide)
  have hs37 := mallocSlotsCost_le_io_step 37
  have hp14 := mallocPhysCost_le_io_step (req := 14) (by dsimp [FILE_CAP]; decide)
  have hs14 := mallocSlotsCost_le_io_step 14
  have hpkCall : (markKpkPollExt m).calls 5 4
      (abiToV4Gpr 4 1 2 (publicKeySerializeSpec m baseKeyPtr dqBk baseKey p4 s4)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, baseKeyPtr, dqBk, baseKey, p4, s4, rfl⟩))))
  prog_ext_call hpkCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, publicKeySerializeSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, by dsimp [p4]; omega, by dsimp [s4]; omega⟩
    sep_frame; exact Entails.rfl
  intro rets
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec]
  refine matchGprList_2_elim fun pkPtr pkLen hrets => ?_
  subst hrets
  dsimp only [publicKeySerializeSpec, regsOfGprList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold BoxSliceRegsOwn
  open_pure ⟨_, hpk_ne, hpk_bnd, hpk_len_eq⟩
  have hpk_len : baseKey.serialize.length = 33 := by simp [PublicKey.serialize]
  rw [hpk_len] at hpk_len_eq hpk_bnd ⊢
  simp only [show (33 : Nat) ≠ 0 by decide, ↓reduceIte]
  subst hpk_len_eq
  prog_steps_block
  -- Reset ab 0 + 112..136 to 24B for cliSliceConcatAtom sret
  refine wpOps_bupd_call (bupd_forget_vecHdr24 (ab 0 + 112#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 nm.length))
    (by sep_frame; exact Entails.rfl) ?_
  simp only [encode_w32, encode_w64]
  have hconcatCall : (markKpkPollExt m).calls 6 5
      (abiToV4Gpr 5 3 1 (cliSliceConcat2ExactSpec m.Heap m.Block (ab 0 + 112#64) (ab 0 + 64#64) (ab 0 + 140#64) pkPtr
        .full .full .full (leBytes32 signedId) baseKey.serialize
        (p4 - mallocPhysCost 33) (s4 - mallocSlotsCost 33) m.mallocStackNeed)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 112#64, ab 0 + 64#64, ab 0 + 140#64, pkPtr,
      .full, .full, .full, leBytes32 signedId, baseKey.serialize, p4 - mallocPhysCost 33, s4 - mallocSlotsCost 33,
      by simp [leBytes32], by rw [hpk_len]; decide, rfl⟩)))))
  prog_ext_call hconcatCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, cliSliceConcat2ExactSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    have h4_eq : (4#64 : BitVec 64) = BitVec.ofNat 64 (leBytes32 signedId).length := rfl
    have h33_eq : (33#64 : BitVec 64) = BitVec.ofNat 64 baseKey.serialize.length := by rw [hpk_len]
    rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
        show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 by bv_omega,
        show (ab 0 + 64#64) + 24#64 = ab 0 + 88#64 by bv_omega, ← h4_eq, ← h33_eq]
    apply entails_sep_pure_l (by
      refine ⟨by bv_omega, rfl, rfl, by bv_omega, by bv_omega,
        by rw [show (leBytes32 signedId).length = 4 from rfl]; bv_omega,
        by rw [hpk_len]; exact hpk_bnd, ?_, ?_, ?_⟩
      · rw [show (leBytes32 signedId).length = 4 from rfl, hpk_len]; dsimp [MAX_MALLOC_REQ]; decide
      · rw [show (leBytes32 signedId).length = 4 from rfl, hpk_len]
        dsimp [optAllocPhysCost, p4]; omega
      · rw [show (leBytes32 signedId).length = 4 from rfl, hpk_len]
        dsimp [optAllocSlotsCost, s4]; omega)
    unfold ptsToU64; sep_frame; exact Entails.rfl
  intro rets
  change Bridges.matchGprList 1 rets _ ∗ _ ⊢ _
  refine matchGprList_1_elim fun _ hrets => ?_
  subst hrets
  dsimp only [cliSliceConcat2ExactSpec, regsOfGprList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  unfold CliExactByteVecOwn
  open_ex1 usedBuf, ⟨_, _, hused_ne, hused_bnd⟩
  set used := leBytes32 signedId ++ baseKey.serialize
  have hused_len : used.length = 37 := by simp [used, leBytes32, hpk_len]
  rw [hused_len] at hused_bnd ⊢
  simp only [show (37 : Nat) ≠ 0 by decide, ↓reduceIte]
  rw [show ab 0 + 112#64 + 8#64 = ab 0 + 120#64 by bv_omega,
      show ab 0 + 112#64 + 16#64 = ab 0 + 128#64 by bv_omega]
  -- BLK 18 end → auto-branched to BLK 19 (free pkPtr 33)
  prog_steps_block
  prog_steps_block
  set p5 := p4 - 2 * IO_STEP_PHYS
  set s5 := s4 - 2 * IO_STEP_SLOTS
  have hm5 := m.Heap_mono
    (phys := p4 - mallocPhysCost 33 - optAllocPhysCost ((leBytes32 signedId).length + baseKey.serialize.length))
    (slots := s4 - mallocSlotsCost 33 - optAllocSlotsCost ((leBytes32 signedId).length + baseKey.serialize.length))
    (phys' := p5) (slots' := s5)
    (by rw [show (leBytes32 signedId).length = 4 from rfl, hpk_len]; dsimp [optAllocPhysCost, p5]; omega)
    (by rw [show (leBytes32 signedId).length = 4 from rfl, hpk_len]; dsimp [optAllocSlotsCost, s5]; omega)
  refine Entails.trans (by sep_rw [hm5]; exact Entails.rfl) ?_
  refine wpOps_bupd_call (bupd_forget_ptsTo pkPtr baseKey.serialize 33 hpk_len) (by sep_frame; exact Entails.rfl) ?_
  have hfreePk : (markKpkPollExt m).calls 2 3
      (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block pkPtr 33 p5 s5 m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, pkPtr, 33, p5, s5, rfl⟩))
  prog_ext_call hfreePk
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, hpk_ne⟩
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  -- BLK 19 → BLK 20 (37 == 0 auto-false!) → BLK 21 (seen.length % 37 != 0 true!) → BLK 32
  prog_steps_block
  prog_steps_block
  have hmod_ne : seen.length % 37 ≠ 0 := by simpa [bne_iff_ne] using hmod
  prog_branch_true by
    have hms := msub_mod37 hseen_fc
    have hne : BitVec.ofNat 64 seen.length - BitVec.ofNat 64 seen.length / 37#64 * 37#64 ≠ 0#64 := by
      rw [hms]; intro h0; exact hmod_ne ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr h0))
    simp only [evalBinOp, bne_iff_ne, show ((37#64 : BitVec 64).toNat == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    intro heq; exact hne (by rw [← heq]; bv_omega)
  -- BLK 32: rustNoAllocShim (sym 8) + __rust_alloc (sym 9, 14B)
  prog_steps_block
  have hshimCall : (markKpkPollExt m).calls 8 6 (abiToV4Gpr 6 0 0 rustNoAllocShimSpec) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
  prog_ext_call hshimCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, rustNoAllocShimSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, Option.getD, Bridges.matchGprList]
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, rustNoAllocShimSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  prog_steps_block
  have hallocCall : (markKpkPollExt m).calls 9 7 (abiToV4Gpr 7 2 1 (rdlAllocSpec m.Heap m.Block p5 s5 m.mallocStackNeed)) :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p5, s5, rfl⟩)))))))
  prog_ext_call hallocCall
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, rdlAllocSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨by decide, by dsimp [MAX_MALLOC_REQ]; decide, by decide, by decide,
      by dsimp [p5, p4]; omega, by dsimp [s5, s4]; omega⟩
    sep_frame; exact Entails.rfl
  intro rets
  change Bridges.matchGprList 1 rets _ ∗ _ ⊢ _
  refine matchGprList_1_elim fun strPtr hrets => ?_
  subst hrets
  dsimp only [rdlAllocSpec, regsOfGprList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  open_pure ⟨hstr_ne, _, _, hstr_bnd⟩
  simp only [show (14#64 : BitVec 64).toNat = 14 from rfl] at hstr_bnd ⊢
  -- BLK 32 end: strPtr == 0 is false → BLK 33 ("malformed file")
  prog_steps_block
  prog_branch_false by simp [hstr_ne]
  have hro67 : ctx ⊢ ctx ∗
      ptsToU64 ((markKpkPollExt m).symAddr 11) .discarded 0x656d726f666c616d#64 ∗
      ptsToU64 ((markKpkPollExt m).symAddr 11 + 6#64) .discarded 0x656c69662064656d#64 := by
    have haddr11 : (markKpkPollExt m).symAddr 11 = pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_67Atom.id := by
      simp [markKpkPollExt, symAddrOfHints, cliStoresMarkKpkPoll_hints]; rfl
    rw [haddr11]; exact pers_pair Entails.rfl (hctx.trans (rodata_malformed_file_words pl))
  refine Entails.trans (by sep_rw [hro67]; exact Entails.rfl) ?_
  rw [ptsToUninit_add (addr := strPtr) (m := 8) (n := 6) (by decide), show BitVec.ofNat 64 8 = 8#64 from rfl]
  prog_steps_block
  simp only [encode_w64]
  refine wpOps_bupd_store (bupd_prep_overlap strPtr 0x656d726f666c616d#64 6 (by decide)) (by sep_frame; exact Entails.rfl) ?_
  prog_steps_block
  simp only [encode_w64]
  refine Entails.trans (by sep_rw [merge_malformed_bytes strPtr]; exact Entails.rfl) ?_
  -- BLK 34 (auto-false!) → BLK 35 (free usedBuf 37) → 36 → (37 free seenBuf) → 38 → 39 → 40 (free bkBuf) → 41
  prog_steps_block
  prog_steps_block
  set p6 := p5 - IO_STEP_PHYS
  set s6 := s5 - IO_STEP_SLOTS
  have hm6 := m.Heap_mono (phys := p5 - mallocPhysCost 14) (slots := s5 - mallocSlotsCost 14) (phys' := p6) (slots' := s6)
    (by dsimp [p6]; omega) (by dsimp [s6]; omega)
  refine Entails.trans (by sep_rw [hm6]; exact Entails.rfl) ?_
  refine wpOps_bupd_call (bupd_forget_ptsTo usedBuf used 37 hused_len) (by sep_frame; exact Entails.rfl) ?_
  have hfreeUsed : (markKpkPollExt m).calls 2 3
      (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block usedBuf 37 p6 s6 m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, usedBuf, 37, p6, s6, rfl⟩))
  prog_ext_call hfreeUsed
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, hused_ne⟩
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  have hseen_cap_ne : seenCap ≠ 0 := by omega
  simp only [hseen_cap_ne, ↓reduceIte]
  prog_steps_block
  prog_branch_false by
    rw [Bool.eq_false_iff]; intro h0; exact hseen_cap_ne ((ofNat64_eq_zero_iff (by omega)).mp h0)
  prog_steps_block
  refine wpOps_bupd_call (bupd_forget_vec_data seenBuf seenCap seen hseen_le (by omega)) (by sep_frame; exact Entails.rfl) ?_
  have hfreeSeen : (markKpkPollExt m).calls 2 3
      (abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block seenBuf seenCap p6 s6 m.freeStackNeed)) :=
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl, seenBuf, seenCap, p6, s6, rfl⟩))
  prog_ext_call hfreeSeen
  · dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList,
      ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Bridges.matchGprList]
    apply entails_sep_pure_l ⟨rfl, hseen_ne⟩
    sep_frame; exact Entails.rfl
  intro rets; rcases rets with _ | ⟨_, _⟩
  swap; · exact pure_sepConj_elim_left False.elim
  dsimp only [abiToV4Gpr, Bridges.mkV4GprSpec, freeBlockNoRefundSpec, regsOfGprList, Bridges.matchGprList,
    List.reverse_nil, List.nil_append]
  prog_steps_block
  have hbk_ne0 : bkCap ≠ 0 := by omega
  prog_branch_false by
    rw [Bool.eq_false_iff]; intro h0; exact hbk_ne0 ((ofNat64_eq_zero_iff (by omega)).mp h0)
  prog_steps_block
  apply wp_blk40_free_buf (pa := p6) (sa := s6) (bs := bkFile) (by omega) hbk_63 hbk_ne
  · sep_frame; exact Entails.rfl
  rw [show (0x8000000000000001#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 1 from rfl,
      show (14#64 : BitVec 64) = BitVec.ofNat 64 malformedFileBytes.length from rfl,
      show m.Block strPtr 14 = m.Block strPtr malformedFileBytes.length from rfl,
      show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 by bv_omega,
      show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 by bv_omega,
      show (ab 0 + 64#64) + 24#64 = ab 0 + 88#64 by bv_omega]
  refine Entails.trans (by
    sep_rw [pack_sret48_with_string m.Block sretPtr strPtr 1 malformedFileBytes hsret
      (by decide) (by decide) (by decide) hstr_ne hstr_bnd]
    exact Entails.rfl) ?_
  have hp6_eq : p6 = p3 - DIR_GET_PHYS - 3 * IO_STEP_PHYS := by dsimp [p6, p5, p4]; omega
  have hs6_eq : s6 = s3 - DIR_GET_SLOTS - 3 * IO_STEP_SLOTS := by dsimp [s6, s5, s4]; omega
  rw [hp6_eq, hs6_eq]
  exact Entails.trans (by sep_perm) (hFinish pkPtr usedBuf seenCap seenBuf pad16_1 hpad1)

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_mod37_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (tree : FsTree) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (seen : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt tree.entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt tree.entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some seen)
    (hmod : (seen.length % 37 != 0) = true) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  refine wp_mark_poll_lr_prefix hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr
    dqPath0 dqPath1 dqBk dqFs tree dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail hget0 ?_
  intro ab capD bufD bkCap bkBuf
  dsimp only
  intro hab144 hsret _ _ hp1 _ _ _ hvr1 hphys hslots hfut_ne hfut_al hfut_bnd hbk_ge hbk_63 hbk_ne hbk_bnd
  set p3 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS - DECIMAL_PHYS - IO_STEP_PHYS
  set s3 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS - DECIMAL_SLOTS - IO_STEP_SLOTS
  apply wp_blk17_lr_mod37_err (p3 := p3) (s3 := s3) (capD := capD) (bufD := bufD)
    hctx hab144 hsret hp1 hvr1 hget1 hmod hbk_ge hbk_63 hbk_ne hbk_bnd
    (by dsimp [p3, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega)
    (by dsimp [s3, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega)
  · sep_frame; exact Entails.rfl
  intro pkPtr usedBuf seenCap seenBuf pad16_1 hpad1
  dsimp only [markKpkPollPost, Bridges.matchGprList]
  refine reclaim_144 hab144 ?_
  have hm := m.Heap_mono (phys := p3 - DIR_GET_PHYS - 3 * IO_STEP_PHYS) (slots := s3 - DIR_GET_SLOTS - 3 * IO_STEP_SLOTS)
    (phys' := physAvail - (MARK_KYBER_AUX_PHYS + Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost (48 * rawVecGrowOneCap ch0.length)) (reallocPhysCost (48 * rawVecGrowOneCap ch1.length)))))
    (slots' := slotsAvail - (MARK_KYBER_AUX_SLOTS + Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost (48 * rawVecGrowOneCap ch0.length)) (reallocSlotsCost (48 * rawVecGrowOneCap ch1.length)))))
    (by dsimp [p3, MARK_KYBER_AUX_PHYS] at hphys ⊢; omega)
    (by dsimp [s3, MARK_KYBER_AUX_SLOTS] at hslots ⊢; omega)
  have hbox : (ptsToU64 pinBoxPtr .full selfPtr ∗ ptsToU64 (pinBoxPtr + 8#64) .full baseKeyPtr ∗
      ptsToU32 (pinBoxPtr + 16#64) .full id ∗ ptsToU32 (pinBoxPtr + 20#64) .full signedId ∗
      ptsToU8 (pinBoxPtr + 24#64) .full 1#8 ∗ ptsToUninit (pinBoxPtr + 25#64) 7 ∗ m.Block pinBoxPtr 32) ⊢
      BoxedFuture32MarkKyberOwn m.Block pinBoxPtr selfPtr baseKeyPtr id signedId 1#8 :=
    pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl
  refine Entails.trans (by sep_rw [hm, hbox]; exact Entails.rfl) ?_
  unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only; rw [hmod]; simp only [↓reduceIte]
  prog_reclaim
  sep_cancel

end LibsignalBinary.Proofs.Cli.StoresKyber3
