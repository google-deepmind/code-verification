/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresKyber1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresKyber3a -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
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
import LibsignalBinary.Proofs.Cli.StoresKyber3
import GeneratedLean.CliAtoms

/-!
# `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}` Poll Proof (`Cli.StoresKyber4`)

Assembles the `0-sorry` `AbiCallOk` contract for `KyberPreKeyFiles::mark_kyber_pre_key_used::{closure#0}`
(`279i`) across all 6 branches in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresKyber4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp SepPersistent Entails Reaches ReachesAt regsOwn emp fdCredit fsEntries ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsToUninit_zero ptsToUninit_add sepExists_intro pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (PublicKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_le_of_bounds rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word speTagBaseWord PublicKeyAt SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS mallocPhysCost_le_io_step mallocSlotsCost_le_io_step reallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_forget_vec_data ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS baseKeysSuffixBytes DirValidRead dirGetOpt dirUpsert hasChunk37 PollReadyUnitResultOwn BoxedFuture32MarkKyberOwn decimalSpec_frameX16 decimalSpec_frameX30 dirPutStringSpec_frameX16 dirPutStringSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart1 CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (mov_w_id dirGetOpt_length_le_file_cap pers_pair headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (empty_vec_hdr_to_own cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresKyber1 (markKyberPreKeyUsedPollAtom reusedBaseKeyBytes malformedFileBytes rodata_reused_base_key_words rodata_malformed_file_words stores_do_reserve_fresh_ok stores_do_reserve_grow_ok)
open LibsignalBinary.Proofs.Cli.StoresKyber3a (MARK_KYBER_AUX_PHYS MARK_KYBER_AUX_SLOTS markKyberUsedRes markKyberPreKeyUsedPollSpec SimdCsEq eq_restore_gpr_cs mallocPhysCost_le_two_io_step reallocPhysCost_le_two_io_step ptsTo_append_full ptsTo_leBytes64_pair ptsTo_add_assoc bv_add_ofNat ptsTo_split40_unaligned pack_sret48_ok pack_sret48_with_string fuse_split40_sret8 bv_repack_b0 bv_repack_v32 bv_repack_v16 bv_repack_b7 reaches_prep_overlap merge_reused_bytes merge_malformed_bytes msub_mod37 reaches_init_slots_240 reaches_mark_028_to_058 reaches_chunk37_loop)
open LibsignalBinary.Proofs.Cli.StoresKyber3 (reaches_mark_lr_0f0_to_174 reaches_mark_lr_184_to_1dc reaches_mark_lr_2e8_to_330)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 doReserveFreshSpec_frameX16 doReserveFreshSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 decimalSpec_frameX16 decimalSpec_frameX30 dirPutStringSpec_frameX16 dirPutStringSpec_frameX30

/-! ## 1. Shared Frame Split & `+0x330..+0x35c` `sret48` Store Block -/

private theorem orr32_repack_eq (v16 : BitVec 16) (b7 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v16 ||| BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b7 <<< 16)) =
      BitVec.truncate 32 (BitVec.zeroExtend 64 v16) ||| (BitVec.truncate 32 (BitVec.zeroExtend 64 b7) <<< 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    decide_eq_true hi, decide_eq_true (by omega : i < 64), decide_eq_true (by omega : i - 16 < 64),
    decide_eq_true (by omega : i - 16 < 32), Bool.true_and]

private theorem reaches_split_mark_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64) (hspF : spF.toNat + 240 ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit spF 144 ∗ R)
    (hk : ∀ (v8 v16 v24 v32 v56 : BitVec 64) (v40 : BitVec 128),
      Reaches onExit pc
        ((ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full v8 ∗ ptsToU64 (spF + 16#64) .full v16 ∗
          ptsToU64 (spF + 24#64) .full v24 ∗ ptsToU64 (spF + 32#64) .full v32 ∗
          ptsToU128 (spF + 40#64) .full v40 ∗ ptsToU64 (spF + 56#64) .full v56 ∗
          ptsToUninit (spF + 64#64) 48 ∗ ptsToUninit (spF + 112#64) 24 ∗
          ptsToUninit (spF + 136#64) 4 ∗ ptsToUninit (spF + 140#64) 4) ∗ R) post) :
    Reaches onExit pc P post := by
  have hsplit : ptsToUninit spF 144 ⊢
      ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 56 ∗ ptsToUninit (spF + 64#64) 48 ∗
      ptsToUninit (spF + 112#64) 24 ∗ ptsToUninit (spF + 136#64) 4 ∗ ptsToUninit (spF + 140#64) 4 := by
    rw [ptsToUninit_add (addr := spF) (m := 8) (n := 136) (by decide),
      ptsToUninit_add (addr := spF + BitVec.ofNat 64 8) (m := 56) (n := 80) (by decide),
      ptsToUninit_add (addr := (spF + BitVec.ofNat 64 8) + BitVec.ofNat 64 56) (m := 48) (n := 32) (by decide),
      ptsToUninit_add (addr := ((spF + BitVec.ofNat 64 8) + BitVec.ofNat 64 56) + BitVec.ofNat 64 48) (m := 24) (n := 8) (by decide),
      ptsToUninit_add (addr := (((spF + BitVec.ofNat 64 8) + BitVec.ofNat 64 56) + BitVec.ofNat 64 48) + BitVec.ofNat 64 24) (m := 4) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  refine reaches_init_slots_240 spF hspF (hperm.trans (by sep_rw [hsplit]; sep_frame; exact Entails.rfl)) fun v8 v16 v24 v32 v56 v40 => ?_
  exact Reaches.mono_pre (by sep_perm) (hk v8 v16 v24 v32 v56 v40)

private theorem reaches_mark_330_to_35c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr : BitVec 64) (stackCap : Nat)
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.sp = spF)
    (_hsp_al : spF.toNat % 16 = 0) (hsret : sretPtr.toNat + 48 ≤ 2 ^ 64) :
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x330#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗ ptsToUninit sretPtr 48 ∗ ptsToU8 (pinBoxPtr + 24#64) .full 0#8)
      (∃ₛ r : MachineRegs, ⌜CalleeSavedPreserved rb0 r⌝ ∗ regsOwn r ∗ StackBelow spF stackCap ∗
        ptsTo sretPtr .full (leBytes64 rb0.x21) ∗ ptsTo (sretPtr + 8#64) .full (leBytes64 rb0.x27) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 rb0.x25) ∗ ptsTo (sretPtr + 24#64) .full (leBytes64 rb0.x22) ∗
        ptsTo (sretPtr + 32#64) .full [rb0.x28.truncate 8] ∗
        ptsTo (sretPtr + 33#64) .full (leBytes32 (rb0.x23.truncate 32)) ∗
        ptsTo (sretPtr + 37#64) .full (leBytes16 ((rb0.x23 >>> 32).truncate 16)) ∗
        ptsTo (sretPtr + 39#64) .full [(rb0.x23 >>> 48).truncate 8] ∗
        ptsTo (sretPtr + 40#64) .full (leBytes64 rb0.x26) ∗
        ptsToU8 (pinBoxPtr + 24#64) .full 1#8) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hr0 : rb0 = { rb0 with x19 := pinBoxPtr, x20 := sretPtr, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3⟩; cases rb0; dsimp only at *; rw [h1, h2, h3]
  unfold ReachesAt; rw [hr0]
  have hs0 : sretPtr.toNat + 16 ≤ 2 ^ 64 := by omega
  have hs16 : (sretPtr + 16#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 16 < _; omega)]; change sretPtr.toNat + 16 + 16 ≤ _; omega
  have hs32 : (sretPtr + 32#64).toNat + 1 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 32 < _; omega)]; change sretPtr.toNat + 32 + 1 ≤ _; omega
  have hs33 : (sretPtr + 33#64).toNat + 4 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 33 < _; omega)]; change sretPtr.toNat + 33 + 4 ≤ _; omega
  have hs37 : (sretPtr + 37#64).toNat + 2 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 37 < _; omega)]; change sretPtr.toNat + 37 + 2 ≤ _; omega
  have hs39 : (sretPtr + 39#64).toNat + 1 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 39 < _; omega)]; change sretPtr.toNat + 39 + 1 ≤ _; omega
  have hs40 : (sretPtr + 40#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sretPtr.toNat + 40 < _; omega)]; change sretPtr.toNat + 40 + 8 ≤ _; omega
  rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := sretPtr + BitVec.ofNat 64 16) (m := 16) (n := 16) (by decide),
    ptsToUninit_add (addr := (sretPtr + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) (m := 1) (n := 15) (by decide),
    ptsToUninit_add (addr := ((sretPtr + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 1) (m := 4) (n := 11) (by decide),
    ptsToUninit_add (addr := (((sretPtr + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 1) + BitVec.ofNat 64 4) (m := 2) (n := 9) (by decide),
    ptsToUninit_add (addr := ((((sretPtr + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 1) + BitVec.ofNat 64 4) + BitVec.ofNat 64 2) (m := 1) (n := 8) (by decide)]
  simp only [BitVec.ofNat, OfNat.ofNat, BitVec.add_assoc]
  sym_steps to 0x35c
  simp only [ptsTo_leBytes64_pair, ptsTo_add_assoc]
  sym_pack_post []

private theorem eq_regs_058 {r : MachineRegs} {x19v x20v x23v x24v x26v x28v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x23 = x23v ∧ r.x24 = x24v ∧ r.x26 = x26v ∧ r.x28 = x28v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x23 := x23v, x24 := x24v, x26 := x26v, x28 := x28v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8]

private theorem eq_regs_174 {r : MachineRegs} {x19v x20v x24v x26v x28v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x24 = x24v ∧ r.x26 = x26v ∧ r.x28 = x28v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x24 := x24v, x26 := x26v, x28 := x28v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7]

private theorem eq_regs_1dc {r : MachineRegs} {x19v x20v x22v x24v x25v x26v x27v x28v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x22 = x22v ∧ r.x24 = x24v ∧ r.x25 = x25v ∧ r.x26 = x26v ∧ r.x27 = x27v ∧ r.x28 = x28v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x22 := x22v, x24 := x24v, x25 := x25v, x26 := x26v, x27 := x27v, x28 := x28v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem eq_regs_330 {r : MachineRegs} {x19v x20v x21v x22v x23v x25v x26v x27v x28v x29v spv : BitVec 64}
    (h : r.x19 = x19v ∧ r.x20 = x20v ∧ r.x21 = x21v ∧ r.x22 = x22v ∧ r.x23 = x23v ∧ r.x25 = x25v ∧ r.x26 = x26v ∧ r.x27 = x27v ∧ r.x28 = x28v ∧ r.x29 = x29v ∧ r.sp = spv) :
    r = { r with x19 := x19v, x20 := x20v, x21 := x21v, x22 := x22v, x23 := x23v, x25 := x25v, x26 := x26v, x27 := x27v, x28 := x28v, x29 := x29v, sp := spv } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩; cases r; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

set_option hygiene false in
local macro "mark_kyber_prologue" : tactic => `(tactic| (
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hv7c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x7c; have hv90 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x90
  have hv9c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x9c; have hvb8 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0xb8
  have hv230 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x230; have hv23c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x23c
  have hv2a4 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x2a4; have hv2b0 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x2b0
  have hv32c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x32c; have hv39c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x39c
  have hv3b8 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x3b8; have hv414 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x414
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [markKyberPreKeyUsedPollSpec]
  sym_open_inv as ⟨hx8, hx0, hsret, hself80, hp0, hp1, hgrow0, hgrow1, hvr0, hvr1, hphys, hslots⟩; subst hx8 hx0
  unfold BoxedFuture32MarkKyberOwn; sym_open_inv as ⟨hfut_ne, hfut_al, hfut_bnd⟩
  sym_stack_alloc 240; sym_steps to 0x028
  let spF := rb.sp - 240#64
  have hspF : spF.toNat + 240 ≤ 2 ^ 64 := by rw [BitVec.toNat_sub_of_le (by bv_omega)]; have := rb.sp.isLt; change _ - 240 + 240 ≤ _; omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h64_bnd : (spF + 64#64).toNat + 48 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 48 ≤ _; omega
  have h112_bnd : (spF + 112#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 112 < _; omega)]; change spF.toNat + 112 + 24 ≤ _; omega
  refine reaches_split_mark_frame spF hspF (by sep_frame; exact Entails.rfl) fun v8 v16 v24 v32 v56 v40 => ?_
  sym_bind_regs rb028
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_mark_028_to_058 hpl hctx hintra rb028 spF rb.x8 rb.x0 selfPtr pathPtr0 dqPath0 dqFs entries dirBytes0 ch0 id signedId physAvail slotsAvail
      ⟨rfl, rfl, rfl, rfl⟩ hspF_al hspF hp0 hvr0 (by dsimp [MARK_KYBER_AUX_PHYS] at hphys; omega) (by dsimp [MARK_KYBER_AUX_SLOTS] at hslots; omega)) ?_
  sym_open_inv as ⟨r058, capD, bufD, h19_058, h20_058, h23_058, h24_058, h26_058, h28_058, h29_058, hsp_058, hsimd058, hcapD_ne, hleD, h63D, hneD, hbufD⟩
  dsimp +zetaDelta only [rb028] at hsimd058; clear rb028; dsimp only [SimdCsEq] at hsimd058
  rw [eq_regs_058 ⟨h19_058, h20_058, h23_058, h24_058, h26_058, h28_058, h29_058, hsp_058⟩]
  clear h19_058 h20_058 h23_058 h24_058 h26_058 h28_058 h29_058 hsp_058
  let nm := decimalBytes id.toNat
  let p2 := physAvail - DECIMAL_PHYS - DIR_GET_PHYS; let s2 := slotsAvail - DECIMAL_SLOTS - DIR_GET_SLOTS
  let grow0 := 48 * rawVecGrowOneCap ch0.length; let grow1 := 48 * rawVecGrowOneCap ch1.length
  let putPhys := Nat.max (mallocPhysCost 192) (Nat.max (reallocPhysCost grow0) (reallocPhysCost grow1))
  let putSlots := Nat.max (mallocSlotsCost 192) (Nat.max (reallocSlotsCost grow0) (reallocSlotsCost grow1))
  let pEnd := physAvail - (MARK_KYBER_AUX_PHYS + putPhys); let sEnd := slotsAvail - (MARK_KYBER_AUX_SLOTS + putSlots)))

/-! ## 2. Per-Branch Poll Lemmas -/

set_option maxHeartbeats 400000 in
theorem mark_poll_ot_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = none) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = none from hget0]; dsimp only [ResultNeg2AnyErrOwn]
  refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 64#64) h64_bnd]; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
  rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, ptsTo_split40_unaligned (spF + 72#64) htail_len]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps; sym_branch hbr_cmn
  · sym_steps; sym_branch hbr_cD
    · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_cD))
    · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_bind_regs rb330
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
      sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
      sym_steps; sym_stack_free
      refine Reaches.mono_pre (by
        rw [orr32_repack_eq, bv_repack_b0, bv_repack_v32, bv_repack_v16, bv_repack_b7]; sep_rw [fuse_split40_sret8 rb.x8 htail_len]
        have hunit : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspe) ⊢ PollReadyUnitResultOwn m.Block rb.x8 false := by
          unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec_spe rb.x8 hsret
        have hm := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
          (by dsimp +zetaDelta only [p2, pEnd, MARK_KYBER_AUX_PHYS] at *; omega) (by dsimp +zetaDelta only [s2, sEnd, MARK_KYBER_AUX_SLOTS] at *; omega)
        sep_rw [hunit]; sep_rw [hm]; exact Entails.rfl) ?_
      unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only
      sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
  · exfalso; simp at hbr_cmn; exact cmn_neg2_ne hw0_ne hbr_cmn

set_option maxHeartbeats 400000 in
theorem mark_poll_ot_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (b0 : BitVec 8) (bs0 : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some (b0 :: bs0)) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some (b0 :: bs0) from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, hleB0, h63B0, hneB0, hbufB0⟩
  have hcapB0_ne : capB0 ≠ 0 := by simp at hleB0; omega
  simp only [hcapB0_ne, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show spF + (64#64 + BitVec.ofNat 64 (8 + 24)) = spF + 96#64 by bv_omega]
  sym_steps; sym_branch hbr_len0
  · exfalso; have : (b0 :: bs0).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB0 ⊢; omega)).mp (by simpa using hbr_len0); simp at this
  · sym_branch hbr_capB0
    · exfalso; exact hcapB0_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capB0))
    · refine reaches_forget_vec_data bufB0 capB0 (b0 :: bs0) hleB0 (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufB0 capB0 p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
      sym_steps; sym_branch hbr_capD
      · exfalso; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using hbr_capD))
      · refine reaches_forget_vec_data bufD capD nm hleD (by dsimp +zetaDelta only at *; omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bufD capD p2 s2 hdropPl hext.runtimeCtx hext.mallocCtx)
        refine reaches_forget_vecHdr24 (spF + 112#64) _ _ _ (by
          rw [show (spF + 112#64) + 8#64 = spF + 120#64 by bv_omega, show (spF + 112#64) + 16#64 = spF + 128#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_steps; rw [show spF + 144#64 - 32#64 = spF + 112#64 by bv_omega]
        have hid_w : (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id))).truncate 32 = id := by rw [mov_w_id]; simp
        have hdec2_p : DECIMAL_PHYS ≤ p2 := by dsimp +zetaDelta only [p2, MARK_KYBER_AUX_PHYS] at *; omega
        have hdec2_s : DECIMAL_SLOTS ≤ s2 := by dsimp +zetaDelta only [s2, MARK_KYBER_AUX_SLOTS] at *; omega
        sym_call (hintra.decimal_ok (spF + 112#64) id p2 s2)
        let p3 := p2 - DECIMAL_PHYS; let s3 := s2 - DECIMAL_SLOTS
        sym_steps; rw [show spF + 144#64 - 32#64 = spF + 112#64 by bv_omega]
        refine Reaches.mono_pre (by
          have hev := empty_vec_hdr_to_own m.Block (spF + 64#64) (by omega)
          rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega] at hev
          sep_rw [hev]; exact Entails.rfl) ?_
        have hput_p : Nat.max (mallocPhysCost 192) (reallocPhysCost grow0) ≤ p3 := by dsimp +zetaDelta only [Nat.max, p3, p2, putPhys, MARK_KYBER_AUX_PHYS] at *; omega
        have hput_s : Nat.max (mallocSlotsCost 192) (reallocSlotsCost grow0) ≤ s3 := by dsimp +zetaDelta only [Nat.max, p3, s3, s2, putSlots, MARK_KYBER_AUX_SLOTS] at *; omega
        sym_call (hintra.dir_put_string_ok trivial selfPtr pathPtr0 (spF + 112#64) (spF + 64#64) dirBytes0.length ch0 nm [] p3 s3)
        sym_steps to 0x330; sym_bind_regs rb330
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
        sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          sep_rw [pack_sret48_ok m.Block rb.x8 hsret]
          have hm := m.Heap_mono (phys := p3 - Nat.max (mallocPhysCost 192) (reallocPhysCost grow0))
            (slots := s3 - Nat.max (mallocSlotsCost 192) (reallocSlotsCost grow0)) (phys' := pEnd) (slots' := sEnd)
            (by dsimp +zetaDelta only [Nat.max, p3, p2, pEnd, putPhys, MARK_KYBER_AUX_PHYS] at *; omega)
            (by dsimp +zetaDelta only [Nat.max, s3, s2, sEnd, putSlots, MARK_KYBER_AUX_SLOTS] at *; omega)
          sep_rw [hm]; exact Entails.rfl) ?_
        unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩

set_option hygiene false in
local macro "mark_kyber_lr_prologue" cont:tactic : tactic => `(tactic| (
  mark_kyber_prologue
  rw [show dirGetOpt entries dirBytes0 ch0 nm = some [] from hget0]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_0, _, _, hpad0⟩
  rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega]
  unfold RustVecU8Own; sym_open_inv as ⟨capB0, bufB0, _, hleB0, h63B0, hneB0, hbufB0⟩
  simp only [List.length_nil, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show spF + (64#64 + BitVec.ofNat 64 (8 + 24)) = (spF + 64#64) + 32#64 by bv_omega]
  sym_steps; sym_bind_regs rb0f0
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (reaches_mark_lr_0f0_to_174 hpl hctx hext hintra rb0f0 spF rb.x0 rb.x8 selfPtr pathPtr1 bufD bufB0 v24 v32
      capD capB0 p2 s2 dqPath1 dqFs entries dirBytes1 ch1 id signedId pad16_0
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hspF hp1 hvr1 hpad0 h63B0 hneB0
      hcapD_ne hleD h63D hneD
      (by dsimp +zetaDelta only [p2, MARK_KYBER_AUX_PHYS] at *; omega)
      (by dsimp +zetaDelta only [s2, MARK_KYBER_AUX_SLOTS] at *; omega)) ?_
  sym_open_inv as ⟨r174, bkCap, bkBuf, h19_174, h20_174, h24_174, h26_174, h28_174, h29_174, hsp_174, hsimd174,
    hbk_ne0, hbk_le, hbk_63, hbk_ne, hbk_bnd⟩
  dsimp +zetaDelta only [rb0f0] at hsimd174; clear rb0f0; dsimp only [SimdCsEq] at hsimd174
  rw [eq_regs_174 ⟨h19_174, h20_174, h24_174, h26_174, h28_174, h29_174, hsp_174⟩]
  clear h19_174 h20_174 h24_174 h26_174 h28_174 h29_174 hsp_174
  let bkFile := nm ++ baseKeysSuffixBytes
  let p4 := p2 - DECIMAL_PHYS - IO_STEP_PHYS - DIR_GET_PHYS
  let s4 := s2 - DECIMAL_SLOTS - IO_STEP_SLOTS - DIR_GET_SLOTS
  $cont))

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = none) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_lr_prologue (
    rw [show dirGetOpt entries dirBytes1 ch1 bkFile = none from hget1]; dsimp only [ResultNeg2AnyErrOwn]
    refine Reaches.mono_pre (by sep_rw [headRelocatable_speAnyOwn m.Block (spF + 64#64) h64_bnd]; exact Entails.rfl) ?_
    sym_open_inv as ⟨w0, bsTail, Hspe, hw0_ne, htail_len, hrec_spe⟩
    rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, ptsTo_split40_unaligned (spF + 72#64) htail_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps; sym_branch hbr_cmn1
    · sym_steps; sym_branch hbr_bk
      · refine reaches_forget_vec_data bkBuf bkCap bkFile hbk_le (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_in_runtime_ctx m bkBuf bkCap p4 s4 hdropPl hext.runtimeCtx hext.mallocCtx)
        sym_bind_regs rb330
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
        sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          rw [orr32_repack_eq, bv_repack_b0, bv_repack_v32, bv_repack_v16, bv_repack_b7]; sep_rw [fuse_split40_sret8 rb.x8 htail_len]
          have hunit : (ptsTo rb.x8 .full (leBytes64 w0) ∗ ptsTo (rb.x8 + 8#64) .full bsTail ∗ Hspe) ⊢ PollReadyUnitResultOwn m.Block rb.x8 false := by
            unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrec_spe rb.x8 hsret
          have hm := m.Heap_mono (phys := p4) (slots := s4) (phys' := pEnd) (slots' := sEnd)
            (by dsimp +zetaDelta only [p4, p2, pEnd, MARK_KYBER_AUX_PHYS] at *; omega)
            (by dsimp +zetaDelta only [s4, s2, sEnd, MARK_KYBER_AUX_SLOTS] at *; omega)
          sep_rw [hunit]; sep_rw [hm]; exact Entails.rfl) ?_
        unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
      · exfalso; simp [bne] at hbr_bk; exact hbk_ne0 ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr hbr_bk))
    · exfalso; simp at hbr_cmn1; exact cmn_neg2_ne hw0_ne hbr_cmn1)

set_option hygiene false in
local macro "mark_kyber_lr_seen_prologue" cont:tactic : tactic => `(tactic| (
  mark_kyber_lr_prologue (
    rw [show dirGetOpt entries dirBytes1 ch1 bkFile = some seen from hget1]
    dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad16_1, _, _, hpad1⟩
    rw [show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega]
    unfold RustVecU8Own; sym_open_inv as ⟨seenCap, seenBuf, _, hseen_le, hseen_63, hseen_ne, hseen_bnd⟩
    have hseen_fc : seen.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvr1 hget1
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show spF + (64#64 + BitVec.ofNat 64 (8 + 24)) = (spF + 64#64) + 32#64 by bv_omega]
    sym_steps to 0x184; sym_bind_regs rb184
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (reaches_mark_lr_184_to_1dc hpl hctx hext rb184 spF rb.x0 rb.x8 selfPtr baseKeyPtr seenBuf v56 v40
        seenCap p4 s4 dqBk seen (BitVec.ofNat 64 bkFile.length) signedId baseKey pad16_1
        ⟨rfl, rfl, by dsimp +zetaDelta only [rb184, bkFile, nm]; simp [baseKeysSuffixBytes], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hspF hpad1
        (by dsimp +zetaDelta only [p4, p2, MARK_KYBER_AUX_PHYS] at *; omega)
        (by dsimp +zetaDelta only [s4, s2, MARK_KYBER_AUX_SLOTS] at *; omega)) ?_
    sym_open_inv as ⟨r1dc, usedBuf, h19_1dc, h20_1dc, h22_1dc, h24_1dc, h25_1dc, h26_1dc, h27_1dc, h28_1dc, h29_1dc, hsp_1dc,
      hsimd1dc, hused_ne, hused_bnd⟩
    dsimp +zetaDelta only [rb184] at hsimd1dc; clear rb184; dsimp only [SimdCsEq] at hsimd1dc
    rw [eq_regs_1dc ⟨h19_1dc, h20_1dc, h22_1dc, h24_1dc, h25_1dc, h26_1dc, h27_1dc, h28_1dc, h29_1dc, hsp_1dc⟩]
    clear h19_1dc h20_1dc h22_1dc h24_1dc h25_1dc h26_1dc h27_1dc h28_1dc h29_1dc hsp_1dc
    let used := leBytes32 signedId ++ baseKey.serialize
    have hused_len : used.length = 37 := by simp [used, PublicKey.serialize, leBytes32]
    let p5 := p4 - 2 * IO_STEP_PHYS; let s5 := s4 - 2 * IO_STEP_SLOTS
    $cont)))

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_mod37_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (seen : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some seen)
    (hmod : (seen.length % 37 != 0) = true) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_lr_seen_prologue (
    have hmod_ne : seen.length % 37 ≠ 0 := by simpa [bne_iff_ne] using hmod
    sym_steps; rw [msub_mod37 hseen_fc]; sym_branch hbr_mod
    · sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx); sym_steps
      have hal_max : (14 : Nat) ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; decide
      have hp14 := mallocPhysCost_le_io_step (req := 14) (by dsimp [FILE_CAP]; decide)
      have hs14 := mallocSlotsCost_le_io_step 14
      have hal_p : mallocPhysCost 14 ≤ p5 := by dsimp +zetaDelta only [p5, p4, p2, MARK_KYBER_AUX_PHYS] at *; omega
      have hal_s : mallocSlotsCost 14 ≤ s5 := by dsimp +zetaDelta only [s5, s4, s2, MARK_KYBER_AUX_SLOTS] at *; omega
      sym_call (rust_alloc_in_runtime_ctx m p5 s5 hpl.runtime hext.runtimeCtx hext.mallocCtx)
      sym_open_inv as ⟨hstr_ne, _, _, hstr_bnd⟩; obtain ⟨strPtr, hstr⟩ := ParseConcat2.name_alloc_ptr hstr_ne
      rw [hstr] at hstr_ne hstr_bnd ⊢
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 14#64)).toNat = 14 from rfl] at hstr_bnd ⊢
      sym_branch hbr_oom
      · exfalso; simp at hbr_oom; exact hstr_ne hbr_oom
      · have hro67 := pers_pair Entails.rfl (hctx.trans (rodata_malformed_file_words pl))
        refine Reaches.mono_pre (by
          sep_rw [hro67]; rw [ptsToUninit_add (addr := strPtr) (m := 8) (n := 6) (by decide), show BitVec.ofNat 64 8 = 8#64 from rfl]; exact Entails.rfl) ?_
        have hs0_bnd : strPtr.toNat + 8 ≤ 2 ^ 64 := by omega
        have hs6_bnd : (strPtr + 6#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change strPtr.toNat + 6 < _; omega)]; change strPtr.toNat + 6 + 8 ≤ _; omega
        sym_steps to 0x2e4
        refine reaches_prep_overlap strPtr 0x656d726f666c616d#64 6 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x2e8
        refine Reaches.mono_pre (by sep_rw [merge_malformed_bytes strPtr]; exact Entails.rfl) ?_
        sym_bind_regs rb2e8
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (reaches_mark_lr_2e8_to_330 hpl hctx hext rb2e8 spF rb.x0 rb.x8 strPtr seenBuf usedBuf bkBuf
            (speTagBaseWord + BitVec.ofNat 64 1) 14#64 rb2e8.x23 rb2e8.x28 seenCap bkCap (p5 - mallocPhysCost 14) (s5 - mallocSlotsCost 14) seen used bkFile
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hused_len hused_ne hseen_le hseen_63 hseen_ne hbk_ne0 hbk_le hbk_63 hbk_ne) ?_
        sym_open_inv as ⟨r330, h19_3, h20_3, h21_3, h22_3, h23_3, h25_3, h26_3, h27_3, h28_3, h29_3, hsp_3, hsimd330⟩
        dsimp +zetaDelta only [rb2e8] at h23_3 h28_3 hsimd330; clear rb2e8; dsimp only [SimdCsEq] at hsimd330
        rw [eq_regs_330 ⟨h19_3, h20_3, h21_3, h22_3, h23_3, h25_3, h26_3, h27_3, h28_3, h29_3, hsp_3⟩]
        clear h19_3 h20_3 h21_3 h22_3 h23_3 h25_3 h26_3 h27_3 h28_3 h29_3 hsp_3; sym_bind_regs rb330
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
        sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          rw [show (14#64 : BitVec 64) = BitVec.ofNat 64 malformedFileBytes.length from rfl,
            show m.Block strPtr 14 = m.Block strPtr malformedFileBytes.length from rfl]
          sep_rw [pack_sret48_with_string m.Block rb.x8 strPtr 1 malformedFileBytes hsret (by decide) (by decide) (by decide) hstr_ne hstr_bnd]
          have hm := m.Heap_mono (phys := p5 - mallocPhysCost 14) (slots := s5 - mallocSlotsCost 14) (phys' := pEnd) (slots' := sEnd)
            (by dsimp +zetaDelta only [p5, p4, p2, pEnd, MARK_KYBER_AUX_PHYS] at *; omega) (by dsimp +zetaDelta only [s5, s4, s2, sEnd, MARK_KYBER_AUX_SLOTS] at *; omega)
          sep_rw [hm]; exact Entails.rfl) ?_
        unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only [used] at hmod ⊢; rw [hmod]; simp only [↓reduceIte]
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩
    · exfalso; simp [bne] at hbr_mod; exact hmod_ne ((ofNat64_eq_zero_iff (by dsimp [FILE_CAP] at hseen_fc; omega)).mp (beq_iff_eq.mpr hbr_mod)))

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_reused_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (seen : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some seen)
    (hmod : (seen.length % 37 != 0) = false)
    (hchk : hasChunk37 seen (leBytes32 signedId ++ baseKey.serialize) = true) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_lr_seen_prologue (
    have hmod0 : seen.length % 37 = 0 := by simpa [bne_eq_false_iff_eq] using hmod
    have hseen_pos : 0 < seen.length := by cases seen with | nil => simp [hasChunk37] at hchk | cons _ _ => simp
    have hseen_cap_ne : seenCap ≠ 0 := by omega
    simp only [hseen_cap_ne, ↓reduceIte]; sym_steps; rw [msub_mod37 hseen_fc, hmod0]; sym_steps; sym_branch hbr_len0
    · exfalso; have := (ofNat64_eq_zero_iff (n := seen.length) (by dsimp [FILE_CAP] at hseen_fc; omega)).mp (by simpa using hbr_len0); omega
    · sym_steps to 0x20c; sym_bind_regs rbLoop
      let k := seen.length / 37 - 1; have hk_len : seen.length = 37 * (k + 1) := by dsimp [k]; omega
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (reaches_chunk37_loop hpl hctx hext k rbLoop spF rb.x0 rb.x8 (BitVec.ofNat 64 seen.length)
          seenBuf usedBuf selfPtr (BitVec.ofNat 64 seenCap) _ seen used ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hk_len hseen_fc hused_len (by omega) hused_bnd) ?_
      rw [show hasChunk37 seen used = true from hchk]; simp only [↓reduceIte]
      sym_open_inv as ⟨r230, h19_l, h20_l, h22_l, h24_l, h26_l, h27_l, h28_l, h29_l, hsp_l, hsimd_l⟩
      dsimp +zetaDelta only [rbLoop] at hsimd_l; clear rbLoop; dsimp only [SimdCsEq] at hsimd_l
      have hr230 : r230 = { r230 with x19 := rb.x0, x20 := rb.x8, x22 := BitVec.ofNat 64 seen.length, x24 := usedBuf, x26 := selfPtr, x27 := BitVec.ofNat 64 seenCap, x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
        cases r230; dsimp only at *; rw [h19_l, h20_l, h22_l, h24_l, h26_l, h27_l, h28_l, h29_l, hsp_l]
      rw [hr230]; clear hr230 h19_l h20_l h22_l h24_l h26_l h27_l h28_l h29_l hsp_l
      sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hext.runtimeCtx); sym_steps
      have hal_max : (15 : Nat) ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; decide
      have hp15 := mallocPhysCost_le_io_step (req := 15) (by dsimp [FILE_CAP]; decide)
      have hs15 := mallocSlotsCost_le_io_step 15
      have hal_p : mallocPhysCost 15 ≤ p5 := by dsimp +zetaDelta only [p5, p4, p2, MARK_KYBER_AUX_PHYS] at *; omega
      have hal_s : mallocSlotsCost 15 ≤ s5 := by dsimp +zetaDelta only [s5, s4, s2, MARK_KYBER_AUX_SLOTS] at *; omega
      sym_call (rust_alloc_in_runtime_ctx m p5 s5 hpl.runtime hext.runtimeCtx hext.mallocCtx)
      sym_open_inv as ⟨hstr_ne, _, _, hstr_bnd⟩; obtain ⟨strPtr, hstr⟩ := ParseConcat2.name_alloc_ptr hstr_ne
      rw [hstr] at hstr_ne hstr_bnd ⊢
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 15#64)).toNat = 15 from rfl] at hstr_bnd ⊢
      sym_branch hbr_oom
      · exfalso; simp at hbr_oom; exact hstr_ne hbr_oom
      · have hro32 := pers_pair Entails.rfl (hctx.trans (rodata_reused_base_key_words pl))
        refine Reaches.mono_pre (by
          sep_rw [hro32]; rw [ptsToUninit_add (addr := strPtr) (m := 8) (n := 7) (by decide), show BitVec.ofNat 64 8 = 8#64 from rfl]; exact Entails.rfl) ?_
        have hs0_bnd : strPtr.toNat + 8 ≤ 2 ^ 64 := by omega
        have hs7_bnd : (strPtr + 7#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change strPtr.toNat + 7 < _; omega)]; change strPtr.toNat + 7 + 8 ≤ _; omega
        sym_steps to 0x270
        refine reaches_prep_overlap strPtr 0x6220646573756572#64 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x2e8
        refine Reaches.mono_pre (by
          sep_rw [merge_reused_bytes strPtr]
          have hif : (ptsTo seenBuf .full seen ∗ ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap) ⊢
              (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗ (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) := by
            simp only [hseen_cap_ne, ↓reduceIte]; sep_cancel
          sep_rw [hif]; exact Entails.rfl) ?_
        sym_bind_regs rb2e8
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (reaches_mark_lr_2e8_to_330 hpl hctx hext rb2e8 spF rb.x0 rb.x8 strPtr seenBuf usedBuf bkBuf
            (speTagBaseWord + BitVec.ofNat 64 24) 15#64 rb2e8.x23 rb2e8.x28 seenCap bkCap (p5 - mallocPhysCost 15) (s5 - mallocSlotsCost 15) seen used bkFile
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hused_len hused_ne hseen_le hseen_63 hseen_ne hbk_ne0 hbk_le hbk_63 hbk_ne) ?_
        sym_open_inv as ⟨r330, h19_3, h20_3, h21_3, h22_3, h23_3, h25_3, h26_3, h27_3, h28_3, h29_3, hsp_3, hsimd330⟩
        dsimp +zetaDelta only [rb2e8] at h23_3 h28_3 hsimd330; clear rb2e8; dsimp only [SimdCsEq] at hsimd330
        rw [eq_regs_330 ⟨h19_3, h20_3, h21_3, h22_3, h23_3, h25_3, h26_3, h27_3, h28_3, h29_3, hsp_3⟩]
        clear h19_3 h20_3 h21_3 h22_3 h23_3 h25_3 h26_3 h27_3 h28_3 h29_3 hsp_3; sym_bind_regs rb330
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
        sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
        sym_steps; sym_stack_free
        refine Reaches.mono_pre (by
          rw [show (15#64 : BitVec 64) = BitVec.ofNat 64 reusedBaseKeyBytes.length from rfl,
            show m.Block strPtr 15 = m.Block strPtr reusedBaseKeyBytes.length from rfl]
          sep_rw [pack_sret48_with_string m.Block rb.x8 strPtr 24 reusedBaseKeyBytes hsret (by decide) (by decide) (by decide) hstr_ne hstr_bnd]
          have hm := m.Heap_mono (phys := p5 - mallocPhysCost 15) (slots := s5 - mallocSlotsCost 15) (phys' := pEnd) (slots' := sEnd)
            (by dsimp +zetaDelta only [p5, p4, p2, pEnd, MARK_KYBER_AUX_PHYS] at *; omega) (by dsimp +zetaDelta only [s5, s4, s2, sEnd, MARK_KYBER_AUX_SLOTS] at *; omega)
          sep_rw [hm]; exact Entails.rfl) ?_
        unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]; dsimp only [used] at hmod hchk ⊢; rw [hmod, hchk]; simp only [Bool.false_eq_true, ↓reduceIte]
        sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

set_option maxHeartbeats 400000 in
private theorem reaches_mark_lr_37c_to_0b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (rb0 : MachineRegs) (spF pinBoxPtr sretPtr selfPtr seenBuf usedBuf bkBuf : BitVec 64)
    (seenCap bkCap p5 s5 : Nat) (seen used bkFile : List (BitVec 8))
    (hrb : rb0.x19 = pinBoxPtr ∧ rb0.x20 = sretPtr ∧ rb0.x22 = BitVec.ofNat 64 seen.length ∧
      rb0.x24 = usedBuf ∧ rb0.x26 = selfPtr ∧ rb0.x27 = BitVec.ofNat 64 seenCap ∧
      rb0.x28 = 37#64 ∧ rb0.x29 = spF + 144#64 ∧ rb0.sp = spF)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 240 ≤ 2 ^ 64)
    (hseen_fc : seen.length ≤ FILE_CAP) (hseen_le : seen.length ≤ seenCap)
    (hseen_63 : seenCap < 2 ^ 63) (hseen_ne : seenBuf ≠ 0#64)
    (hseen_bnd : seenCap ≠ 0 → seenBuf.toNat + seenCap ≤ 2 ^ 64)
    (hused_len : used.length = 37) (hused_ne : usedBuf ≠ 0#64) (hused_bnd : usedBuf.toNat + 37 ≤ 2 ^ 64)
    (hbk_ne0 : bkCap ≠ 0) (hbk_le : bkFile.length ≤ bkCap) (hbk_63 : bkCap < 2 ^ 63)
    (hbk_ne : bkBuf ≠ 0#64) (hbk_bnd : bkBuf.toNat + bkCap ≤ 2 ^ 64)
    (hp5 : 2 * IO_STEP_PHYS ≤ p5) (hs5 : IO_STEP_SLOTS ≤ s5) :
    let stackCap := 8848 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) - 240
    ReachesAt onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x37c#64)
      (pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x0b8#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 bkFile.length) ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
        ptsToU64 (spF + 24#64) .full bkBuf ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
        ptsToU64 (spF + 40#64) .full (BitVec.ofNat 64 seenCap) ∗ ptsToU64 (spF + 48#64) .full seenBuf ∗
        ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 seen.length) ∗ ptsToUninit (spF + 64#64) 48 ∗
        ptsToU64 (spF + 112#64) .full 37#64 ∗ ptsToU64 (spF + 120#64) .full usedBuf ∗
        (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗
          (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗
        ptsTo usedBuf .full used ∗ m.Block usedBuf 37 ∗
        ptsTo bkBuf .full bkFile ∗ ptsToUninit (bkBuf + BitVec.ofNat 64 bkFile.length) (bkCap - bkFile.length) ∗ m.Block bkBuf bkCap ∗
        m.Heap p5 s5)
      (∃ₛ r : MachineRegs,
        ⌜(r.x0 = selfPtr + 40#64 ∧ r.x1 = spF + 64#64 ∧ r.x2 = spF + 40#64 ∧
          r.x19 = pinBoxPtr ∧ r.x20 = sretPtr ∧ r.x29 = spF + 144#64 ∧ r.sp = spF) ∧ SimdCsEq rb0 r⌝ ∗
        regsOwn r ∗ StackBelow spF stackCap ∗
        ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 bkFile.length) ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
        ptsToU64 (spF + 24#64) .full bkBuf ∗ ptsToU64 (spF + 32#64) .full (BitVec.ofNat 64 bkCap) ∗
        RustVecU8Own m.Block (spF + 40#64) .full (seen ++ used) ∗
        RustVecU8Own m.Block (spF + 64#64) .full bkFile ∗ ptsToUninit (spF + 88#64) 24 ∗
        ptsToU64 (spF + 112#64) .full 37#64 ∗ ptsToU64 (spF + 120#64) .full usedBuf ∗
        m.Heap (p5 - 2 * IO_STEP_PHYS) (s5 - IO_STEP_SLOTS)) := by
  have hcode : ctx ⊢ CodeAtomLoaded markKyberPreKeyUsedPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hv39c := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x39c; have hv3b8 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x3b8
  have hv414 := hpl.no_veneers markKyberPreKeyUsedPollAtom.id 0x414
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hr0 : rb0 = { rb0 with x19 := pinBoxPtr, x20 := sretPtr, x22 := BitVec.ofNat 64 seen.length, x24 := usedBuf, x26 := selfPtr, x27 := BitVec.ofNat 64 seenCap, x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
    rcases hrb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; cases rb0; dsimp only at *; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  dsimp only; unfold ReachesAt; rw [hr0]; clear hr0; have hfc_val : FILE_CAP = 2097152 := rfl; sym_steps
  rw [show BitVec.ofNat 64 seenCap - BitVec.ofNat 64 seen.length = BitVec.ofNat 64 (seenCap - seen.length) from ParseConcat2.ofNat64_sub hseen_le (by omega)]
  sym_bind_regs rbRes
  refine reaches_bind_framed (nextPc := pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x390#64)
    (A := ctx ∗ regsOwn rbRes ∗ StackBelow spF _ ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
      ptsToU64 (spF + 40#64) .full (BitVec.ofNat 64 seenCap) ∗ ptsToU64 (spF + 48#64) .full seenBuf ∗ ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 seen.length) ∗
      (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗ (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗ m.Heap p5 s5)
    (Q := ∃ₛ r1 : MachineRegs, ∃ₛ sCap : Nat, ∃ₛ sBuf : BitVec 64,
      ⌜(r1.x8 = sBuf ∧ r1.x19 = pinBoxPtr ∧ r1.x20 = sretPtr ∧ r1.x21 = 37#64 ∧ r1.x22 = BitVec.ofNat 64 seen.length ∧
        r1.x24 = usedBuf ∧ r1.x26 = selfPtr ∧ r1.x28 = 37#64 ∧ r1.x29 = spF + 144#64 ∧ r1.sp = spF) ∧ SimdCsEq rbRes r1 ∧
        seen.length + 37 ≤ sCap ∧ sCap < 2 ^ 63 ∧ sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      regsOwn r1 ∗ StackBelow spF _ ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
      ptsToU64 (spF + 40#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 48#64) .full sBuf ∗ ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 seen.length) ∗
      ptsTo sBuf .full seen ∗ ptsToUninit (sBuf + BitVec.ofNat 64 seen.length) (sCap - seen.length) ∗ m.Block sBuf sCap ∗ m.Heap (p5 - 2 * IO_STEP_PHYS) (s5 - IO_STEP_SLOTS))
    (by sep_frame; exact Entails.rfl)
    (by
      unfold ReachesAt; sym_branch hbr_hi
      · have hlt37 : seenCap - seen.length < 37 := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seenCap - seen.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi; exact hbr_hi
        sym_steps
        have hx1_nat : (BitVec.ofNat 64 seen.length).toNat = seen.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h40_16 : (spF + 40#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 40 < _; omega)]; change spF.toNat + 40 + 16 ≤ _; omega
        by_cases hc0 : seenCap = 0
        · subst hc0; have hseen_nil : seen = [] := by cases seen with | nil => rfl | cons _ _ => simp at hseen_le
          subst hseen_nil; simp only [List.length_nil, ↓reduceIte]
          have hfr_max : 1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 0).toNat + (37#64 : BitVec 64).toNat) ≤ MAX_MALLOC_REQ := by decide
          have hfr_p : mallocPhysCost (1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 0).toNat + (37#64 : BitVec 64).toNat)) ≤ p5 :=
            Nat.le_trans (mallocPhysCost_le_two_io_step (by dsimp [FILE_CAP, rawVecGrowCapGen]; decide)) hp5
          have hfr_s : mallocSlotsCost (1 * rawVecGrowCapGen 1 0 ((BitVec.ofNat 64 0).toNat + (37#64 : BitVec 64).toNat)) ≤ s5 :=
            Nat.le_trans (mallocSlotsCost_le_io_step _) hs5
          sym_call (stores_do_reserve_fresh_ok hpl hctx hext (spF + 40#64) seenBuf 1 1 p5 s5)
          sym_open_inv as ⟨newPtr, hnew_ne, _, _, hnew_bnd⟩
          have hcap37 : rawVecGrowCapGen 1 0 37 = 37 := rfl
          rw [Nat.one_mul, hcap37] at hnew_bnd ⊢; sym_steps to 0x390
          refine Reaches.mono_pre (by
            have hn : emp ⊢ ptsTo newPtr .full ([] : List (BitVec 8)) := Entails.of_eq (AtomSep.ptsTo_nil newPtr .full).symm
            have hm := m.Heap_mono (phys := p5 - mallocPhysCost 37) (slots := s5 - mallocSlotsCost 37) (phys' := p5 - 2 * IO_STEP_PHYS) (slots' := s5 - IO_STEP_SLOTS)
              (by have := mallocPhysCost_le_two_io_step (req := 37) (by dsimp [FILE_CAP]; decide); omega) (by have := mallocSlotsCost_le_io_step 37; omega)
            sep_rw [hn]; sep_rw [hm]; exact Entails.rfl) ?_
          sym_bind_regs rbEnd; sym_pack_post [rbEnd, 37, newPtr]
          unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›; dsimp +zetaDelta only [rbEnd, rbRes]
          constructor <;> dsimp only <;> first | rfl | simp only [*]
        · simp only [hc0, ↓reduceIte]
          let r12 := (BitVec.ofNat 64 seen.length).toNat + (37#64 : BitVec 64).toNat
          have hr12 : r12 = seen.length + 37 := by dsimp [r12]; rw [hx1_nat]
          let newCap := rawVecGrowCapGen 1 seenCap (seen.length + 37)
          have hnew_le : newCap ≤ 2 * (FILE_CAP + 36) := rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (by decide)
          have hnew_ge : seen.length + 37 ≤ newCap := rawVecGrowCapGen_ge_req 1 seenCap (seen.length + 37)
          have hdr_len : (BitVec.ofNat 64 seen.length).toNat ≤ 1 * seenCap := by rw [hx1_nat]; omega
          have hdr_max : 1 * rawVecGrowCapGen 1 seenCap r12 ≤ MAX_MALLOC_REQ := by rw [hr12]; dsimp [MAX_MALLOC_REQ]; omega
          have hdr_p : reallocPhysCost (1 * rawVecGrowCapGen 1 seenCap r12) ≤ p5 := by rw [hr12, Nat.one_mul]; exact Nat.le_trans (reallocPhysCost_le_two_io_step hnew_le) hp5
          have hdr_s : reallocSlotsCost (1 * rawVecGrowCapGen 1 seenCap r12) ≤ s5 := by rw [hr12, Nat.one_mul]; exact Nat.le_trans (reallocSlotsCost_le_io_step _) hs5
          rw [show m.Block seenBuf seenCap = m.Block seenBuf (1 * seenCap) by rw [Nat.one_mul]]
          sym_call (stores_do_reserve_grow_ok hpl hctx hext (spF + 40#64) seenBuf 1 1 seenCap seen p5 s5)
          sym_open_inv as ⟨newPtr, hnew_ne, _, _, hnew_bnd⟩
          simp only [hx1_nat, Nat.one_mul] at hnew_bnd ⊢
          sym_steps to 0x390
          refine Reaches.mono_pre (by
            have hm := m.Heap_mono (phys := p5 - reallocPhysCost newCap + VerifiedLibraries.Mallocng.Pure.freePhysRefund seenCap)
              (slots := s5 - reallocSlotsCost newCap) (phys' := p5 - 2 * IO_STEP_PHYS) (slots' := s5 - IO_STEP_SLOTS)
              (by have := reallocPhysCost_le_two_io_step hnew_le; omega) (by have := reallocSlotsCost_le_io_step newCap; omega)
            sep_rw [hm]; exact Entails.rfl) ?_
          have hnew_63 : newCap < 2 ^ 63 := by omega
          sym_bind_regs rbEnd; sym_pack_post [rbEnd, newCap, newPtr]
          unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›; dsimp +zetaDelta only [rbEnd, rbRes]
          constructor <;> dsimp only <;> first | rfl | simp only [*]
      · have hge37 : 37 ≤ seenCap - seen.length := by
          simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seenCap - seen.length < 2 ^ 64), decide_eq_false_iff_not] at hbr_hi; omega
        have hc_ne : seenCap ≠ 0 := by omega
        simp only [hc_ne, ↓reduceIte]; sym_steps to 0x390
        refine Reaches.mono_pre (by
          have hm := m.Heap_mono (phys := p5) (slots := s5) (phys' := p5 - 2 * IO_STEP_PHYS) (slots' := s5 - IO_STEP_SLOTS) (by omega) (by omega)
          sep_rw [hm]; exact Entails.rfl) ?_
        have hseen_ge37 : seen.length + 37 ≤ seenCap := by omega
        have hseen_bnd' : seenBuf.toNat + seenCap ≤ 2 ^ 64 := hseen_bnd hc_ne
        sym_bind_regs rbEnd; sym_pack_post [rbEnd, seenCap, seenBuf]
        unfold SimdCsEq; dsimp +zetaDelta only [rbEnd, rbRes]; rfl)
    ?_
  sym_open_inv as ⟨r390, sCap, sBuf, hx8_9, h19_9, h20_9, h21_9, h22_9, h24_9, h26_9, h28_9, h29_9, hsp_9, hsimd390, hsCap_ge, hsCap_63, hsBuf_ne, hsBuf_bnd⟩
  dsimp +zetaDelta only [rbRes] at hsimd390; clear rbRes; dsimp only [SimdCsEq] at hsimd390
  have hr390 : r390 = { r390 with x8 := sBuf, x19 := pinBoxPtr, x20 := sretPtr, x21 := 37#64, x22 := BitVec.ofNat 64 seen.length, x24 := usedBuf, x26 := selfPtr, x28 := 37#64, x29 := spF + 144#64, sp := spF } := by
    cases r390; dsimp only at *; rw [hx8_9, h19_9, h20_9, h21_9, h22_9, h24_9, h26_9, h28_9, h29_9, hsp_9]
  rw [hr390]; clear hr390 hx8_9 h19_9 h20_9 h21_9 h22_9 h24_9 h26_9 h28_9 h29_9 hsp_9
  rw [show sCap - seen.length = 37 + (sCap - (seen.length + 37)) by omega,
    ptsToUninit_add (addr := sBuf + BitVec.ofNat 64 seen.length) (m := 37) (n := sCap - (seen.length + 37)) (by omega),
    show (sBuf + BitVec.ofNat 64 seen.length) + BitVec.ofNat 64 37 = sBuf + BitVec.ofNat 64 (seen.length + 37) by rw [bv_add_ofNat]]; sym_steps
  have hmc_dst : (sBuf + BitVec.ofNat 64 seen.length).toNat + (37#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : seen.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : sBuf.toNat + seen.length < 2 ^ 64)]; change sBuf.toNat + seen.length + 37 ≤ _; omega
  have hmc_len : used.length = (37#64 : BitVec 64).toNat := hused_len
  have hmc_src : usedBuf.toNat + (37#64 : BitVec 64).toNat ≤ 2 ^ 64 := hused_bnd
  sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full used hpl.sym_memcpy))
  refine reaches_forget_ptsTo usedBuf 37 (by sep_frame; exact Entails.rfl) hused_len ?_; sym_steps
  sym_call (dealloc_no_refund_in_runtime_ctx m usedBuf 37 (p5 - 2 * IO_STEP_PHYS) (s5 - IO_STEP_SLOTS) hdropPl hext.runtimeCtx hext.mallocCtx)
  rw [ptsToUninit_add (addr := spF + 64#64) (m := 24) (n := 24) (by decide), ptsToUninit_add (addr := spF + 64#64) (m := 16) (n := 8) (by decide),
    show (spF + 64#64) + BitVec.ofNat 64 16 = spF + 80#64 by bv_omega, show (spF + 64#64) + BitVec.ofNat 64 24 = spF + 88#64 by bv_omega]
  have hs64_16 : (spF + 64#64).toNat + 16 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 16 ≤ _; omega
  have hs80_8 : (spF + 80#64).toNat + 8 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 80 < _; omega)]; change spF.toNat + 80 + 8 ≤ _; omega
  sym_steps to 0x0b8
  simp only [ptsTo_leBytes64_pair, show ∀ a v, ptsTo a .full (leBytes64 v) = ptsToU64 a .full v from fun _ _ => rfl]
  refine Reaches.mono_pre (by
    have h40_24 : (spF + 40#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 40 < _; omega)]; change spF.toNat + 40 + 24 ≤ _; omega
    have h64_24 : (spF + 64#64).toNat + 24 ≤ 2 ^ 64 := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change spF.toNat + 64 < _; omega)]; change spF.toNat + 64 + 24 ≤ _; omega
    have happ_len : (seen ++ used).length = seen.length + 37 := by rw [List.length_append, hused_len]
    have hadd37 : BitVec.ofNat 64 seen.length + 37#64 = BitVec.ofNat 64 (seen ++ used).length := by rw [happ_len]; exact ParseConcat2.ofNat64_add (by omega)
    sep_rw [Entails.of_eq (ptsTo_append_full sBuf seen used (by rw [hused_len]; omega)).symm]
    have hsCap_ne : sCap ≠ 0 := by omega
    have hv_su : (ptsToU64 (spF + 40#64) .full (BitVec.ofNat 64 sCap) ∗ ptsToU64 (spF + 48#64) .full sBuf ∗
        ptsToU64 (spF + 56#64) .full (BitVec.ofNat 64 seen.length + 37#64) ∗ ptsTo sBuf .full (seen ++ used) ∗
        ptsToUninit (sBuf + BitVec.ofNat 64 (seen.length + 37)) (sCap - (seen.length + 37)) ∗ m.Block sBuf sCap) ⊢ RustVecU8Own m.Block (spF + 40#64) .full (seen ++ used) := by
      rw [hadd37, ← happ_len]; unfold RustVecU8Own
      apply Entails.trans _ (sepExists_intro _ sCap); apply Entails.trans _ (sepExists_intro _ sBuf)
      simp only [hsCap_ne, ↓reduceIte, show (spF + 40#64) + 8#64 = spF + 48#64 by bv_omega, show (spF + 40#64) + 16#64 = spF + 56#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨h40_24, by omega, hsCap_63, hsBuf_ne, hsBuf_bnd⟩ (by sep_cancel)
    have hv_bk : (ptsToU64 (spF + 64#64) .full (BitVec.ofNat 64 bkCap) ∗ ptsToU64 (spF + 72#64) .full bkBuf ∗
        ptsToU64 (spF + 80#64) .full (BitVec.ofNat 64 bkFile.length) ∗ ptsTo bkBuf .full bkFile ∗
        ptsToUninit (bkBuf + BitVec.ofNat 64 bkFile.length) (bkCap - bkFile.length) ∗ m.Block bkBuf bkCap) ⊢ RustVecU8Own m.Block (spF + 64#64) .full bkFile := by
      unfold RustVecU8Own; apply Entails.trans _ (sepExists_intro _ bkCap); apply Entails.trans _ (sepExists_intro _ bkBuf)
      simp only [hbk_ne0, ↓reduceIte, show (spF + 64#64) + 8#64 = spF + 72#64 by bv_omega, show (spF + 64#64) + 16#64 = spF + 80#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨h64_24, hbk_le, hbk_63, hbk_ne, hbk_bnd⟩ (by sep_cancel)
    sep_rw [hv_su]; sep_rw [hv_bk]; exact Entails.rfl) ?_
  sym_bind_regs rbEnd; sym_pack_post [rbEnd]
  unfold SimdCsEq; repeat cases ‹CalleeSavedPreserved _ _›; dsimp +zetaDelta only [rbEnd] at *
  constructor <;> first | rfl | simp only [*]

set_option maxHeartbeats 400000 in
theorem mark_poll_lr_append_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots) (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr : BitVec 64) (dqPath0 dqPath1 dqBk dqFs : Dfrac)
    (entries : _) (dirBytes0 dirBytes1 : _) (ch0 ch1 : _) (id signedId : BitVec 32) (baseKey : PublicKey)
    (seen : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget0 : dirGetOpt entries dirBytes0 ch0 (decimalBytes id.toNat) = some [])
    (hget1 : dirGetOpt entries dirBytes1 ch1 (decimalBytes id.toNat ++ baseKeysSuffixBytes) = some seen)
    (hmod : (seen.length % 37 != 0) = false)
    (hchk : hasChunk37 seen (leBytes32 signedId ++ baseKey.serialize) = false) :
    AbiCallOk onExit (pl.atomAddr markKyberPreKeyUsedPollAtom.id) ctx
      (markKyberPreKeyUsedPollSpec m sretPtr pinBoxPtr selfPtr pathPtr0 pathPtr1 baseKeyPtr dqPath0 dqPath1 dqBk dqFs entries dirBytes0 dirBytes1 ch0 ch1 id signedId baseKey physAvail slotsAvail) := by
  mark_kyber_lr_seen_prologue (
    have hmod0 : seen.length % 37 = 0 := by simpa [bne_eq_false_iff_eq] using hmod
    sym_steps; rw [msub_mod37 hseen_fc, hmod0]; sym_steps
    simp only [ptsTo_leBytes64_pair, show ∀ a v, ptsTo a .full (leBytes64 v) = ptsToU64 a .full v from fun _ _ => rfl]
    sym_bind_regs rbPreLoop
    refine reaches_bind_framed (nextPc := pl.atomAddr markKyberPreKeyUsedPollAtom.id + 0x37c#64)
      (A := ctx ∗ regsOwn rbPreLoop ∗ StackBelow spF _ ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
        (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗ (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗ ptsTo usedBuf .full used)
      (Q := ∃ₛ rL : MachineRegs,
        ⌜(rL.x19 = rb.x0 ∧ rL.x20 = rb.x8 ∧ rL.x22 = BitVec.ofNat 64 seen.length ∧ rL.x24 = usedBuf ∧
          rL.x26 = selfPtr ∧ rL.x27 = BitVec.ofNat 64 seenCap ∧ rL.x28 = 37#64 ∧ rL.x29 = spF + 144#64 ∧ rL.sp = spF) ∧ SimdCsEq rbPreLoop rL⌝ ∗
        regsOwn rL ∗ StackBelow spF _ ∗ ptsToU64 (spF + 16#64) .full seenBuf ∗
        (if seenCap = 0 then emp else ptsTo seenBuf .full seen ∗ (ptsToUninit (seenBuf + BitVec.ofNat 64 seen.length) (seenCap - seen.length) ∗ m.Block seenBuf seenCap)) ∗ ptsTo usedBuf .full used)
      (by sep_frame; exact Entails.rfl)
      (by
        unfold ReachesAt; sym_branch hbr_len0
        · sym_bind_regs rEnd; sym_pack_post [rEnd]
          unfold SimdCsEq; dsimp +zetaDelta only [rEnd, rbPreLoop]; rfl
        · have hseen_pos : 0 < seen.length := Nat.pos_of_ne_zero fun hz => by simp [hz] at hbr_len0
          have hc_ne : seenCap ≠ 0 := by omega
          simp only [hc_ne, ↓reduceIte]; sym_steps to 0x20c; sym_bind_regs rbLoop
          let k := seen.length / 37 - 1; have hk_len : seen.length = 37 * (k + 1) := by dsimp [k]; omega
          refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
            (reaches_chunk37_loop hpl hctx hext k rbLoop spF rb.x0 rb.x8 (BitVec.ofNat 64 seen.length) seenBuf usedBuf selfPtr (BitVec.ofNat 64 seenCap) _ seen used
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hspF_al hk_len hseen_fc hused_len (by omega) hused_bnd) ?_
          rw [show hasChunk37 seen used = false from hchk]; simp only [Bool.false_eq_true, ↓reduceIte]
          sym_open_inv as ⟨rL, h19_l, h20_l, h22_l, h24_l, h26_l, h27_l, h28_l, h29_l, hsp_l, hsimd_l⟩
          dsimp +zetaDelta only [rbLoop, rbPreLoop] at hsimd_l; clear rbLoop; dsimp only [SimdCsEq] at hsimd_l
          sym_pack_post [rL])
      ?_
    sym_open_inv as ⟨r37c, h19_7, h20_7, h22_7, h24_7, h26_7, h27_7, h28_7, h29_7, hsp_7, hsimd37c⟩
    dsimp +zetaDelta only [rbPreLoop] at hsimd37c; clear rbPreLoop; dsimp only [SimdCsEq] at hsimd37c; sym_bind_regs rb37c
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (reaches_mark_lr_37c_to_0b8 hpl hctx hext rb37c spF rb.x0 rb.x8 selfPtr seenBuf usedBuf bkBuf seenCap bkCap p5 s5 seen used bkFile
        ⟨h19_7, h20_7, h22_7, h24_7, h26_7, h27_7, h28_7, h29_7, hsp_7⟩ hspF_al hspF hseen_fc hseen_le hseen_63 hseen_ne (fun _ => hseen_bnd) hused_len hused_ne hused_bnd
        hbk_ne0 hbk_le hbk_63 hbk_ne hbk_bnd (by dsimp +zetaDelta only [p5, p4, p2, MARK_KYBER_AUX_PHYS] at *; omega) (by dsimp +zetaDelta only [s5, s4, s2, MARK_KYBER_AUX_SLOTS] at *; omega)) ?_
    sym_open_inv as ⟨r0b8, hx0_b, hx1_b, hx2_b, h19_b, h20_b, h29_b, hsp_b, hsimd0b8⟩
    dsimp +zetaDelta only [rb37c] at hsimd0b8; clear rb37c; dsimp only [SimdCsEq] at hsimd0b8
    have hr0b8 : r0b8 = { r0b8 with x0 := selfPtr + 40#64, x1 := spF + 64#64, x2 := spF + 40#64, x19 := rb.x0, x20 := rb.x8, x29 := spF + 144#64, sp := spF } := by
      cases r0b8; dsimp only at *; rw [hx0_b, hx1_b, hx2_b, h19_b, h20_b, h29_b, hsp_b]
    rw [hr0b8]; clear hr0b8 hx0_b hx1_b hx2_b h19_b h20_b h29_b hsp_b
    let p6 := p5 - 2 * IO_STEP_PHYS; let s6 := s5 - IO_STEP_SLOTS
    have hput1_p : Nat.max (mallocPhysCost 192) (reallocPhysCost grow1) ≤ p6 := by dsimp +zetaDelta only [Nat.max, p6, p5, p4, p2, putPhys, MARK_KYBER_AUX_PHYS] at *; omega
    have hput1_s : Nat.max (mallocSlotsCost 192) (reallocSlotsCost grow1) ≤ s6 := by dsimp +zetaDelta only [Nat.max, s6, s5, s4, s2, putSlots, MARK_KYBER_AUX_SLOTS] at *; omega
    sym_call (hintra.dir_put_string_ok trivial (selfPtr + 40#64) pathPtr1 (spF + 64#64) (spF + 40#64) dirBytes1.length ch1 bkFile (seen ++ used) p6 s6)
    sym_steps to 0x330; sym_bind_regs rb330
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) (reaches_mark_330_to_35c hctx rb330 spF rb.x0 rb.x8 _ ⟨rfl, rfl, rfl⟩ hspF_al hsret) ?_
    sym_open_inv as ⟨r35c, hcs35c⟩; rw [eq_restore_gpr_cs hcs35c]; dsimp +zetaDelta only [rb330] at hcs35c ⊢; clear rb330
    sym_steps; sym_stack_free
    refine Reaches.mono_pre (by
      sep_rw [pack_sret48_ok m.Block rb.x8 hsret]
      have hm := m.Heap_mono (phys := p6 - Nat.max (mallocPhysCost 192) (reallocPhysCost grow1))
        (slots := s6 - Nat.max (mallocSlotsCost 192) (reallocSlotsCost grow1)) (phys' := pEnd) (slots' := sEnd)
        (by dsimp +zetaDelta only [Nat.max, p6, p5, p4, p2, pEnd, putPhys, MARK_KYBER_AUX_PHYS] at *; omega)
        (by dsimp +zetaDelta only [Nat.max, s6, s5, s4, s2, sEnd, putSlots, MARK_KYBER_AUX_SLOTS] at *; omega)
      sep_rw [hm]; exact Entails.rfl) ?_
    unfold markKyberUsedRes; dsimp only; rw [hget0]; dsimp only; rw [hget1]
    dsimp only [used, bkFile] at hmod hchk ⊢; rw [hmod, hchk]; simp only [Bool.false_eq_true, ↓reduceIte]
    sym_ret; exact ⟨hfut_ne, hfut_al, by omega⟩)

end LibsignalBinary.Proofs.Cli.StoresKyber4
