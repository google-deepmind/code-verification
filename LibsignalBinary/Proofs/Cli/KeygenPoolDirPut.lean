/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Runtime.MemcmpStrlen
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2
import LibsignalBinary.Proofs.Cli.StoresDir1
import LibsignalBinary.Proofs.Cli.StoresDir2

/-!
# Pooled `DeserHeap0` `RawVec::grow_one`, `str::to_owned`, & `Dir::put` Contracts (`Cli.KeygenPoolDirPut`)

Lifts `<RawVec<(String, Vec<u8>)>>::grow_one`, `<str as ToOwned>::to_owned`, `Dir::put::<String>`,
and `Dir::put::<&str>` onto full-range `.gib2` `DeserHeap0`, spending
`(poolAllocPhys, poolAllocSlots6400)` instead of unamortized `mallocPhysCost`.

Proves pooled `RawVecInner::finish_grow` on `cliFinishGrowAtom` over
`rust_alloc_deserHeap0_sym_ok` / `rust_realloc_deserHeap0_sym_ok` (mirroring `PoolAlloc5c2`),
derives `grow_one_dir_entry_{fresh,grow}_deser_atom_ok`, and ports `StoresDir2` / `StoresDir3`
onto `DeserHeap0` + `rust_dealloc_deserHeap0_sym_ok` + `bcmp_sym_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPoolDirPut

open Arm64 (BitfieldOp leBytes64)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk MachineRegs
  CalleeSavedPreserved StackBelow Reaches ReachesAt CodeAtomLoaded
  regsOwn emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsToUninit_zero ptsToUninit_add
  emp_sepConj sepConj_mono_right sepExists_intro sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left bupd_intro bupd_mono
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open LibsignalBinary.Proofs.Runtime.Defs (bcmpSpec bcmpSpec_frameX16 bcmpSpec_frameX30)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Runtime.MemcmpStrlen (bcmp_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rdlReallocDeserReqSpec_frameX16 rdlReallocDeserReqSpec_frameX30
  rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (
  reaches_contradict_false bv_max_if
  finishGrowPoolFreshSpec finishGrowPoolFreshSpec_frameX16 finishGrowPoolFreshSpec_frameX30
  finishGrowPoolReallocSpec finishGrowPoolReallocSpec_frameX16 finishGrowPoolReallocSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ParseDefs (CliParsePlacement CliParseLoadedCtx growOneDirEntrySym)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliFinishGrowAtom growOneDirEntryAtom strToOwnedAtom rawVecGrowOneCap
  ptsToU64_pair_eq reaches_pure_4th
)
open LibsignalBinary.Proofs.Cli.StoresDefs (dirLookup dirUpsert)
open LibsignalBinary.Proofs.Cli.StoresSpecs (
  CliStoresPlacement CliStoresCodeCtxPart1 CliStoresLoadedCtx
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement DirEntrySliceOwn DirOwn
  pure_eq_true reaches_bind_framed reaches_forget_vecHdr24 ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDir1 (
  dirUpsert_eq_append_of_lookup_none dirUpsert_length_of_lookup_some
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice reaches_forget_vec_tail
  ptsToUninit_48_split fold_dirOwn_nonempty dirEntrySliceOwn_cons dirEntrySliceOwn_append
  dirEntryHdrBytes dirEntryHdrBytes_len dirEntrySliceOwn_to_hdrs dirEntrySliceOwn_of_hdrs
  next_entry_bnd CsAboveX27 CsAboveX26
  ofNat64_inj sub48_ofNat64 madd48_eq add1_ofNat64
)
open LibsignalBinary.Proofs.Cli.StoresDir2 (
  readSlice_leBytes64_pair leBytes128_word128_pair leBytes128_append64 mul48_shift_simple
)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  cliDirPutStringAtom cliDirPutStrAtom
  dirPutStringPoolPhys dirPutStringPoolSlots6400 dirPutStrPoolPhys dirPutStrPoolSlots6400
  rustDeallocDeserSpec rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  rust_dealloc_deserHeap0_sym_ok
  growOneDirEntryFreshDeserSpec growOneDirEntryFreshDeserSpec_frameX16 growOneDirEntryFreshDeserSpec_frameX30
  growOneDirEntryGrowDeserSpec growOneDirEntryGrowDeserSpec_frameX16 growOneDirEntryGrowDeserSpec_frameX30
  strToOwnedDeserSpec dirPutStringDeserSpec dirPutStrDeserSpec
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rdlReallocDeserReqSpec_frameX16 rdlReallocDeserReqSpec_frameX30
  rustDeallocDeserSpec_frameX16 rustDeallocDeserSpec_frameX30
  finishGrowPoolFreshSpec_frameX16 finishGrowPoolFreshSpec_frameX30
  finishGrowPoolReallocSpec_frameX16 finishGrowPoolReallocSpec_frameX30
  growOneDirEntryFreshDeserSpec_frameX16 growOneDirEntryFreshDeserSpec_frameX30
  growOneDirEntryGrowDeserSpec_frameX16 growOneDirEntryGrowDeserSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  bcmpSpec_frameX16 bcmpSpec_frameX30
  readSlice_leBytes64_pair leBytes128_word128_pair

/-! ## 1. Shared Arithmetic, `DirOwn` Bridge, & Pooled `cliFinishGrowAtom` -/

private theorem umulh_eq_zero_of_le_1g {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]; omega

private theorem mul_toNat_of_le_1g {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

private theorem not_isize_max_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ 2 ^ 30) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]
  change ¬ (2 ^ 63 - align.toNat < sz.toNat); omega

private theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  rw [BitVec.toNat_add, hsub, show (8#64 : BitVec 64).toNat = 8 from rfl,
    Nat.mod_eq_of_lt (by omega)]; omega

private theorem grow_one_cap_reg_1g {oldCap : Nat}
    (hmax : 48 * rawVecGrowOneCap oldCap ≤ 2 ^ 30) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hdbl_lt : 2 * oldCap < 2 ^ 64 := by
    have : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _; omega
  have hdbl_eq : (BitVec.ofNat 64 oldCap) <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  dsimp only; simp only [decide_eq_true_eq, hdbl_eq]; exact bv_max_if hdbl_lt (by decide)

private theorem movw_8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
private theorem movw_48 : BitVec.zeroExtend 64 (BitVec.truncate 32 48#64) = 48#64 := rfl

private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
        else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

private theorem ext_dirEntrySliceOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn = DirEntrySliceOwn := by
  funext blk bp dq ch; induction ch generalizing bp with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirEntrySliceOwn, DirEntrySliceOwn]; rw [ih]

private theorem ext_dirOwn_eq :
    LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn = DirOwn := by
  funext blk p pp pl dq ch
  unfold LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn DirOwn
  rw [ext_dirEntrySliceOwn_eq]

private theorem bcmp_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "bcmp") ctx (bcmpSpec p1 p2 dq1 dq2 bs1 bs2) :=
  bcmp_sym_ok hplR
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    (Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel))
    p1 p2 dq1 dq2 bs1 bs2

private theorem reaches_finish_tail_dealloc_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P R : SepProp} [SepPersistent ctx] {γ : GName}
    (hdealloc : ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64)
    (req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 1680 ≤ stackCap)
    (hx30 : rb1.x30 = rb0.x30) (hcs01 : CalleeSavedPreserved rb0 rb1)
    (hpre : ptr ≠ 0#64 ∧ rb1.x0 = ptr)
    (hframe : P ⊢ ctx ∗ regsOwn rb1 ∗ StackBelow rb0.sp stackCap ∗
      ((ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ∗ R)) :
    Reaches onExit (pl.symAddr rustDeallocSym) P
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗
        (R ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)) := by
  have hsp1 : rb1.sp = rb0.sp := hcs01.sp_eq
  have hcall := ((hdealloc ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400).frame R)
    rb1 stackCap (hsp1 ▸ hsp0) hcap
  dsimp only [AbiSpec.frame, rustDeallocDeserSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

private theorem cli_finish_grow_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hctxP : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowPoolFreshSpec γ pl outPtr gid0 ma0 m0 paFloor saFloor newReq
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hplP.no_veneers cliFinishGrowAtom.id 0x68
  have hven_alloc := hplP.no_veneers cliFinishGrowAtom.id 0x74
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [finishGrowPoolFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1, hmul, hn1, hn1g, hal4, halNew, hpa, hsa⟩ => ?_
  subst hx0
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_1g (hmul ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_of_le_1g (hmul ▸ hn1g)).trans hmul
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp only [beq_iff_eq] at hbr_new0
          have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [hbr_new0]; rfl
          omega
        · sym_call hshim; sym_steps
          sym_call halloc
          sym_branch hbr_nz
          · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
            refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0

private theorem cli_finish_grow_pool_realloc_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hctxP : ctx ⊢ CliParseLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliFinishGrowAtom.id) ctx
      (finishGrowPoolReallocSpec γ pl outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
        remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliFinishGrowAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_realloc := hplP.no_veneers cliFinishGrowAtom.id 0x58
  have hrealloc := rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq
    remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [finishGrowPoolReallocSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1_ne, hx2, hold_nz, hmOld, hmNew,
    hbsOld, holdNew, hn1, hn1g, hal4, halNew, hpa, hsa⟩ => ?_
  subst hx0 hx2
  have humulh : (((rb.x5.zeroExtend 128 * rb.x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_1g (hmNew ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_of_le_1g (hmNew ▸ hn1g)).trans hmNew
  have hold_tn : (rb.x5 * rb.x1).toNat = oldReq :=
    (mul_toNat_of_le_1g (by omega : rb.x5.toNat * rb.x1.toNat ≤ 2 ^ 30)).trans hmOld
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_max_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps
        sym_call hrealloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)

/-! ## 2. Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` (`growOneDirEntryAtom`) -/

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` fresh (`cap = 0 → 4`) contract on `DeserHeap0`. -/
theorem grow_one_dir_entry_fresh_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hplP.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [growOneDirEntryFreshDeserSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hphys, hslots⟩ => ?_
  subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hsz4 : (48#64 : BitVec 64).toNat * (4#64 : BitVec 64).toNat = 192 := rfl
  have h1_fg : 1 ≤ 192 := by decide
  have h1g_fg : 192 ≤ 2 ^ 30 := by decide
  have h8_fg : (8#64 : BitVec 64) = 1#64 ∨ (8#64 : BitVec 64) = 8#64 := Or.inr rfl
  have h8_le : (8#64 : BitVec 64).toNat ≤ 192 := by decide
  have hfg := cli_finish_grow_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm ((rb.sp - 64#64) + 8#64) gid0 ma0 m0 paFloor saFloor 192
    remPhys remSlots6400
  sym_call hfg
  sym_open_inv as ⟨newPtr, hnewNe, hnewAl16, hnewVa, hnewBnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

/-- Pooled `<RawVec<(String, Vec<u8>)>>::grow_one` realloc contract on `DeserHeap0`. -/
theorem grow_one_dir_entry_grow_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
      (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneDirEntryAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hplP.no_veneers growOneDirEntryAtom.id 0x38
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [growOneDirEntryGrowDeserSpec]
  refine reaches_pure_4th fun ⟨hx0, _hself16, hold1, holdNe, hbsOld, hreq1g, hphys, hslots⟩ => ?_
  subst hx0
  have hc_ge4 : 4 ≤ rawVecGrowOneCap oldCap := Nat.le_max_right _ _
  have hc_ge2 : 2 * oldCap ≤ rawVecGrowOneCap oldCap := Nat.le_max_left _ _
  have ho : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat = rawVecGrowOneCap oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have holdBvNe : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [ho] at ht; change oldCap = 0 at ht; omega
  have hmo : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 48 * oldCap := by
    change 48 * _ = _; rw [ho]
  have hmn : (48#64 : BitVec 64).toNat * (BitVec.ofNat 64 (rawVecGrowOneCap oldCap)).toNat =
      48 * rawVecGrowOneCap oldCap := by
    change 48 * _ = _; rw [hc]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg_1g hreq1g, movw_8, movw_48]
  have hsretBnd := sp_out_no_wrap hsp_bound
  have hle_fg : 48 * oldCap ≤ 48 * rawVecGrowOneCap oldCap := Nat.mul_le_mul_left 48 (by omega)
  have h1_fg : 1 ≤ 48 * rawVecGrowOneCap oldCap := by omega
  have h8_fg : (8#64 : BitVec 64) = 1#64 ∨ (8#64 : BitVec 64) = 8#64 := Or.inr rfl
  have h8_le : (8#64 : BitVec 64).toNat ≤ 48 * rawVecGrowOneCap oldCap := by
    change 8 ≤ _; omega
  have hfg := cli_finish_grow_pool_realloc_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm ((rb.sp - 64#64) + 8#64) oldPtr bs
    gid0 ma0 m0 paFloor saFloor (48 * oldCap) (48 * rawVecGrowOneCap oldCap) remPhys remSlots6400
  sym_call hfg
  sym_open_inv as ⟨newPtr, hnewNe, hnewAl16, hnewVa, hnewBnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

/-! ## 3. Pooled `<str as ToOwned>::to_owned` (`strToOwnedAtom`) -/

/-- Pooled `<str as ToOwned>::to_owned` contract on `DeserHeap0`. -/
theorem str_to_owned_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr strPtr : BitVec 64) (dqStr : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
      (strToOwnedDeserSpec γ pl sretPtr strPtr dqStr bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded strToOwnedAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven1c := hplP.no_veneers strToOwnedAtom.id 0x1c
  have hven28 := hplP.no_veneers strToOwnedAtom.id 0x28
  have hven3c := hplP.no_veneers strToOwnedAtom.id 0x3c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor bs.length remPhys remSlots6400
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqStr bs) :=
    AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqStr bs hplP.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [strToOwnedDeserSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hsret24, hsrcBnd, hbs1, hbs1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hbs63 : bs.length < 2 ^ 63 := by omega
  have hbs_tn : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sym_stack_alloc 48
  sym_steps
  rw [hx2]
  sym_call hshim
  sym_steps
  have hpure_alloc :
      (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
        1 ≤ bs.length ∧ bs.length ≤ 2 ^ 30 ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ bs.length ∧
        poolAllocPhys bs.length ≤ remPhys ∧ poolAllocSlots6400 bs.length ≤ remSlots6400 :=
    ⟨hbs_tn, hbs1, hbs1g, by decide, hbs1, hphys, hslots⟩
  sym_call halloc
  sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩
  obtain ⟨bufPtr, hbuf⟩ : ∃ bufPtr, rb_ret.x0 = bufPtr := ⟨rb_ret.x0, rfl⟩
  rw [hbuf] at hnew_ne hnew_bnd ⊢
  sym_branch hbr_oom
  · exfalso; exact hnew_ne (beq_iff_eq.mp hbr_oom)
  · sym_steps
    have hmc0 : bs.length = (BitVec.ofNat 64 bs.length).toNat := hbs_tn.symm
    have hmc1 : bufPtr.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rwa [hbs_tn]
    have hmc2 : rb.x1.toNat + (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 64 := by rwa [hbs_tn]
    rw [show ptsToUninit bufPtr bs.length =
      ptsToUninit bufPtr (BitVec.ofNat 64 bs.length).toNat by rw [hbs_tn]]
    sym_call hmemcpy
    have huninit24 : ptsToUninit rb.x0 24 =
        (ptsToUninit rb.x0 16 ∗ ptsToUninit (rb.x0 + 16#64) 8) :=
      ptsToUninit_add (m := 16) (n := 8) (by decide)
    rw [huninit24]
    sym_steps; sym_stack_free; sym_ret
    have hnz : bs.length ≠ 0 := by omega
    have hp16 : ptsTo rb.x0 .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 bufPtr) =
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb.x0 + 8#64) .full bufPtr) :=
      (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 bs.length) bufPtr).symm
    refine Entails.trans ?_ (bupd_intro _)
    rw [hp16]
    have hvec : (ptsToU64 rb.x0 .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (rb.x0 + 8#64) .full bufPtr ∗
        ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        ptsTo bufPtr .full bs ∗ MallocngBlock γ bufPtr bs.length) ⊢
        RustVecU8Own (MallocngBlock γ) rb.x0 .full bs := by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ bs.length)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      simp only [hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
      exact pure_sepConj_intro_left ⟨hsret24, Nat.le_refl _, hbs63, hnew_ne, hnew_bnd⟩ (by sep_cancel)
    sep_rw [hvec]; sep_frame

/-! ## 4. Pooled `Dir::put::<String>` (`cliDirPutStringAtom`, `73i`) -/

private def PutStrLoopRegs (rb0 : MachineRegs) (spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64)
    (keyCap changedLen remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = keyBuf ∧ rb.x20 = BitVec.ofNat 64 keyCap ∧ rb.x21 = valVecPtr ∧ rb.x22 = dirPtr ∧
  rb.x23 = BitVec.ofNat 64 nameLen ∧ rb.x24 = BitVec.ofNat 64 changedLen ∧ rb.x25 = bufPtr ∧ rb.x26 = elemPtr + 32#64 ∧
  rb.x27 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX27 rb0 rb

private theorem putStrLoopRegs_subst {rb0 : MachineRegs} {spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64}
    {keyCap changedLen remCount nameLen : Nat} {rb : MachineRegs}
    (h : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameLen rb) :
    rb =
      { rb with
        sp := spFrame, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap, x21 := valVecPtr, x22 := dirPtr,
        x23 := BitVec.ofNat 64 nameLen, x24 := BitVec.ofNat 64 changedLen, x25 := bufPtr, x26 := elemPtr + 32#64,
        x27 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10; rfl

private theorem put_str_elem_mismatch_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 rb : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64)
    (keyCap changedLen remCount : Nat) (k nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hk_ne : k ≠ nameBytes)
    (hregs : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0x50#64) (pl.atomAddr cliDirPutStringAtom.id + 0x44#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗ ptsTo keyBuf .full nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) elemPtr .full k]
  sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hplS.no_veneers cliDirPutStringAtom.id 0x68; sym_steps; sym_branch hbne
  · sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]
    sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
  · have hlen_eq : k.length = nameBytes.length := by
      simp only [bne_eq_false_iff_eq] at hbne
      exact (ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr hbne)
    sym_steps
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hk_bnd⟩
    sym_call (bcmp_in_runtime_ctx hplS.runtime hrt kBuf keyBuf .full .full k nameBytes)
    refine reaches_pure_4th fun hiff => ?_; sym_branch hcbnz
    · sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]
      sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

private theorem put_str_scan_miss_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (spFrame : BitVec 64) (remStack : Nat) (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen : Nat)
    (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0x50#64) (pl.atomAddr cliDirPutStringAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ rb'.x21 = valVecPtr ∧ rb'.x22 = dirPtr ∧
            rb'.x23 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x24 = BitVec.ofNat 64 changedLen ∧ rb'.x25 = bufPtr ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_str_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
        keyCap changedLen 1 k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v []).symm]
    sym_steps to 0xc4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
      if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_str_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
        keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
    sym_steps; sym_branch hbeq
    · exfalso; simp only [List.length_cons] at hlen63 hbeq
      have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
    · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
          (by simp only [List.length_cons] at hlen63 ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            by dsimp +zetaDelta only [rbNext]; bv_omega,
            by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub,
            by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v ((k2, v2) :: rest2)).symm]
      sym_pack_post [rb']

set_option maxHeartbeats 400000 in
private theorem put_str_elem_hit_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hdealloc : ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
    (spFrame : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : 1680 ≤ remStack)
    (rb0 rb : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr elemPtr : BitVec 64)
    (keyCap changedLen remCount : Nat) (v nameBytes valBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hregs : PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0x50#64) (pl.atomAddr cliDirPutStringAtom.id + 0x98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        RustVecU8Own (MallocngBlock γ) elemPtr .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗
        ptsTo keyBuf .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ CsAboveX27 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗
        RustVecU8Own (MallocngBlock γ) elemPtr .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full valBytes ∗
        ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) elemPtr .full nameBytes]
  sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven68 := hplS.no_veneers cliDirPutStringAtom.id 0x68; have hven84 := hplS.no_veneers cliDirPutStringAtom.id 0x84
  sym_steps
  have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧ nameBytes.length = nameBytes.length ∧
      kBuf.toNat + nameBytes.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, hkSliceBnd, hk_bnd⟩
  sym_call (bcmp_in_runtime_ctx hplS.runtime hrt kBuf keyBuf .full .full nameBytes nameBytes)
  refine reaches_pure_4th fun hiff => ?_; sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]
  sym_branch hcbnz
  · exfalso; rw [hiff.mpr trivial] at hcbnz; simp at hcbnz
  · sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (elemPtr + 24#64) .full v]
    sym_open_inv as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe0, hvCapBnd, _⟩
    sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) valVecPtr .full valBytes]
    sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
    by_cases hvCap0 : vCap = 0
    · subst hvCap0; have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega); subst hv0
      rw [show VecU8Tail (MallocngBlock γ) 0 vBuf .full [] = emp from rfl,
          show ptsTo vBuf .full ([] : List (BitVec 8)) = emp from ptsTo_nil vBuf .full]
      sym_steps to 0x88
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) 0#64 vBuf)]; sym_steps to 0x98
      rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
    · have hv_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hvCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0x84
      refine reaches_forget_vec_tail hvCap0 hvLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_call (hdealloc vBuf vCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 vCap) vBuf)]; sym_steps to 0x98
      rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

private theorem put_str_scan_hit_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hdealloc : ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
    (spFrame : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : 1680 ≤ remStack)
    (rb0 : MachineRegs) (keyBuf valVecPtr dirPtr bufPtr : BitVec 64) (keyCap changedLen : Nat)
    (nameBytes valBytes oldVal : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = some oldVal → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutStrLoopRegs rb0 spFrame keyBuf valVecPtr dirPtr bufPtr elemPtr keyCap changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0x50#64) (pl.atomAddr cliDirPutStringAtom.id + 0x98#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          ptsTo keyBuf .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
          ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  intro (k, v) rest
  induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs
    unfold ReachesAt; dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          remStack hsp_al hfree rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen 1 v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes valBytes []).symm]
      sym_pack_post [rb']
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩
    intro elemPtr rb hlook hbnd hlen63 hregs
    unfold ReachesAt
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          remStack hsp_al hfree rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes valBytes ((k2, v2) :: rest2)).symm]
      sym_pack_post [rb']
    · rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes =
        if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) nameBytes valBytes =
        if k = nameBytes then (k, valBytes) :: (k2, v2) :: rest2
        else (k, v) :: dirUpsert ((k2, v2) :: rest2) nameBytes valBytes from rfl]
      simp only [hk, ↓reduceIte] at hlook ⊢
      rw [dirEntrySliceOwn_cons]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb keyBuf valVecPtr dirPtr bufPtr elemPtr
          keyCap changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk hregs) ?_
      sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2.2; rw [putStrLoopRegs_subst hregs1]
      sym_steps; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen63 hbeq
        have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
      · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd)
            (by simp only [List.length_cons] at hlen63 ⊢; omega)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by dsimp +zetaDelta only [rbNext]; bv_omega,
              by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub,
              by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hcs'⟩
        sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v (dirUpsert ((k2, v2) :: rest2) nameBytes valBytes)).symm]
        sym_pack_post [rb']

private theorem put_str_append_at_d0_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0)
    (rb0 rb : MachineRegs) (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64)
    (pathLen keyCap newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hkLe : nameBytes.length ≤ keyCap) (hk63 : keyCap < 2 ^ 63)
    (hkNe0 : keyBuf ≠ 0#64) (hkCapBnd : keyBuf.toNat + keyCap ≤ 2 ^ 64)
    (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none)
    (hsp : rb.sp = spFrame) (hx19 : rb.x19 = keyBuf) (hx20 : rb.x20 = BitVec.ofNat 64 keyCap)
    (hx21 : rb.x21 = valVecPtr) (hx22 : rb.x22 = dirPtr) (hx23 : rb.x23 = BitVec.ofNat 64 nameBytes.length)
    (hx24 : rb.x24 = BitVec.ofNat 64 changed.length) (hx25 : rb.x25 = newBuf) (_hcs : CsAboveX27 rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0xd0#64) (pl.atomAddr cliDirPutStringAtom.id + 0xf8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗
        ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (dirPtr + 8#64) .full newBuf ∗
        ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗ ptsToU64 (dirPtr + 24#64) .full pathPtr ∗
        ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗ DirEntrySliceOwn (MallocngBlock γ) newBuf .full changed ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
        MallocngBlock γ newBuf (48 * newCap) ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail (MallocngBlock γ) keyCap keyBuf .full nameBytes ∗
        RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX27 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame remStack ∗
        DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗ ptsToUninit valVecPtr 24) := by
  unfold ReachesAt
  obtain ⟨slotPtr, hslot_def⟩ : ∃ s, newBuf + BitVec.ofNat 64 (48 * changed.length) = s := ⟨_, rfl⟩
  have hslot_eq : slotPtr.toNat = newBuf.toNat + 48 * changed.length := by
    rw [← hslot_def, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hslot_next : slotPtr + 48#64 = newBuf + BitVec.ofNat 64 (48 * (changed.length + 1)) := by
    rw [← hslot_def, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (48 * changed.length % 2 ^ 64 + 48) % 2 ^ 64 = 48 * (changed.length + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * changed.length + 48 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 48 * (changed.length + 1) < 2 ^ 64)]; omega
  have hr : rb =
      { rb with
        sp := spFrame, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap, x21 := valVecPtr,
        x22 := dirPtr, x23 := BitVec.ofNat 64 nameBytes.length, x24 := BitVec.ofNat 64 changed.length, x25 := newBuf } := by
    cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25; rfl
  rw [hr, hslot_def, show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega,
      ptsToUninit_add (addr := slotPtr) (m := 48) (by omega), show slotPtr + BitVec.ofNat 64 48 = slotPtr + 48#64 from rfl,
      hslot_next, ptsToUninit_48_split slotPtr]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) valVecPtr .full valBytes]
  sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
  sym_steps to 0xe8; rw [madd48_eq newBuf (by omega), hslot_def, add1_ofNat64 (by omega)]; sym_steps to 0xf8
  rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq slotPtr (BitVec.ofNat 64 keyCap) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (slotPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [show slotPtr + 40#64 = (slotPtr + 24#64) + 16#64 by bv_omega]
  have hslot24_bnd : (slotPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hslot_eq, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) (by omega : slotPtr.toNat + 24 ≤ 2 ^ 64) hkLe hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hslot24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (show (RustVecU8Own (MallocngBlock γ) slotPtr .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) (slotPtr + 24#64) .full valBytes) =
    DirEntrySliceOwn (MallocngBlock γ) slotPtr .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  rw [← hslot_def]
  sep_rw [Entails.of_eq (dirEntrySliceOwn_append (MallocngBlock γ) newBuf .full changed [(nameBytes, valBytes)] (by omega))]
  rw [← dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook]
  have hup_len : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
    rw [dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook, List.length_append, List.length_singleton]
  have hup_le : (dirUpsert changed nameBytes valBytes).length ≤ newCap := by rw [hup_len]; omega
  have hup_pos : newCap ≠ 0 := by omega
  rw [← hup_len]
  sep_rw [fold_dirOwn_nonempty (MallocngBlock γ) hdir40 hup_le (by omega) h48_new63 hup_pos hnewNe hnewAl8 hnewBnd]
  sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

set_option maxHeartbeats 400000 in
/-- Pooled `Dir::put::<String>` contract on `DeserHeap0`. -/
theorem dir_put_string_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl) (hplD : CliStoresDropPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dirPtr pathPtr keyStringPtr valVecPtr : BitVec 64) (pathLen : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDirPutStringAtom.id) ctx
      (dirPutStringDeserSpec γ pl dirPtr pathPtr keyStringPtr valVecPtr pathLen
        changed nameBytes valBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplD
  have hcode : ctx ⊢ CodeAtomLoaded cliDirPutStringAtom pl :=
    Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_c0 := hplS.no_veneers cliDirPutStringAtom.id 0xc0
  have hven_118 := hplS.no_veneers cliDirPutStringAtom.id 0x118
  have hdealloc := rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplS.runtime hrt hm
  have hgrowF : ∀ selfPtr oldPtr rp rs,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor rp rs) := by
    intro selfPtr oldPtr rp rs; rw [hplS.sym_grow_one_dir_entry]
    exact grow_one_dir_entry_fresh_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm selfPtr oldPtr gid0 ma0 m0 paFloor saFloor rp rs
  have hgrowG : ∀ selfPtr oldPtr oldCap bs rp rs,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paFloor saFloor rp rs) := by
    intro selfPtr oldPtr oldCap bs rp rs; rw [hplS.sym_grow_one_dir_entry]
    exact grow_one_dir_entry_grow_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm selfPtr oldPtr oldCap bs gid0 ma0 m0 paFloor saFloor rp rs
  let costP := dirPutStringPoolPhys changed.length
  let costS := dirPutStringPoolSlots6400 changed.length
  let remStack : Nat := 144 + 4960
  have hf_le : 1680 ≤ remStack := by decide
  have hf_tot : 1680 ≤ 240 + 4960 := by decide
  have hst_eq : 96 + remStack = 240 + 4960 := rfl
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dirPutStringDeserSpec]
  rw [ext_dirOwn_eq]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hgrow1g, hphys, hslots⟩ => ?_; subst hx0 hx1 hx2
  rw [← hst_eq]
  sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn (MallocngBlock γ) rb0.x0 pathPtr pathLen .full changed = _)]
  simp only [↓reduceIte]; sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) rb0.x1 .full nameBytes]
  sym_open_inv as ⟨keyCap, keyBuf, _, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length))]
  sym_stack_alloc 96; let spFrame := rb0.sp - 96#64
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 96 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 96) % 16 = 0; omega
  sym_steps to 0x30
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb0.x1 (BitVec.ofNat 64 keyCap) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length)).symm]
  rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
  refine reaches_forget_vecHdr24 rb0.x1 _ _ _ (by sep_frame; exact Entails.rfl) ?_
  cases hlook : dirLookup changed nameBytes with
  | some oldVal =>
    rcases changed with _ | ⟨kv, rest⟩
    · simp [dirLookup] at hlook
    · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
      have hcapPos : cap ≠ 0 := by simp at hchLe; omega
      simp only [hcapPos, ↓reduceIte]
      have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
      sym_steps to 0x50
      rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
      sym_bind_regs rbLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_scan_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
          remStack hsp_al hf_le rb0 keyBuf rb0.x2 rb0.x0 bufPtr keyCap (kv :: rest).length nameBytes valBytes oldVal
          (by omega) hkSliceBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rbHit, hspHit, hx19Hit, hx20Hit, hcsHit⟩
      rw [← dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      sep_rw [fold_dirOwn_nonempty (MallocngBlock γ) hdir40
        (by rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]; exact hchLe)
        hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd]
      rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      have hrHit : rbHit = { rbHit with sp := rb0.sp - 96#64, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap } := by
        (try dsimp +zetaDelta only [spFrame] at hspHit); cases rbHit; subst hspHit hx19Hit hx20Hit; rfl
      (try dsimp +zetaDelta only [spFrame]); rw [hrHit]
      by_cases hkCap0 : keyCap = 0
      · subst hkCap0; have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hn0; simp only [VecU8Tail, ↓reduceIte, ptsTo_nil]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsHit; sym_ret
        sep_rw [deserHeap0_mono γ pl (Nat.sub_le remPhys costP) (Nat.sub_le remSlots6400 costS)]; sep_frame
      · have hk_ne0 : (BitVec.ofNat 64 keyCap == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; exact hkCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
        refine reaches_forget_vec_tail hkCap0 hkLe (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0xc0; sym_stack_free
        (try rw [hst_eq]); sym_step; sym_bind_regs rbTail
        refine Reaches.mono_post (fun _ => ?_)
          (reaches_finish_tail_dealloc_deser
            (R := DirOwn (MallocngBlock γ) rb0.x0 pathPtr pathLen .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
              ptsToUninit rb0.x1 24 ∗ ptsToUninit rb0.x2 24)
            hdealloc rb0 rbTail keyBuf keyCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
            (240 + 4960) hsp0 hf_tot rfl (by prove_dir_cs) ⟨hkNe0, rfl⟩ (by sep_cancel))
        refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
        sep_rw [deserHeap0_mono γ pl (Nat.sub_le remPhys costP) (Nat.sub_le remSlots6400 costS)]; sep_cancel
  | none =>
    let P_dir : SepProp := if cap = 0 then emp else DirEntrySliceOwn (MallocngBlock γ) bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
      MallocngBlock γ bufPtr (48 * cap)
    sym_bind_regs rbAt30
    have hstep_c4 : ReachesAt onExit (pl.atomAddr cliDirPutStringAtom.id + 0x30#64) (pl.atomAddr cliDirPutStringAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rbAt30 ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = keyBuf ∧ rb'.x20 = BitVec.ofNat 64 keyCap ∧
            rb'.x21 = rb0.x2 ∧ rb'.x22 = rb0.x0 ∧ rb'.x23 = BitVec.ofNat 64 nameBytes.length ∧
            rb'.x24 = BitVec.ofNat 64 changed.length ∧ rb'.x25 = bufPtr ∧ CsAboveX27 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes) := by
      unfold ReachesAt
      rcases changed with _ | ⟨kv, rest⟩
      · dsimp +zetaDelta only [rbAt30]; simp only [List.length_nil] at *; sym_steps to 0xc4; sym_bind_regs rbCur
        sym_pack_post [rbCur]; prove_dir_cs
      · have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
        have hcapPos : cap ≠ 0 := by simp at hchLe; omega
        dsimp +zetaDelta only [P_dir, rbAt30]; simp only [hcapPos, ↓reduceIte]
        have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch; omega)).mp hz; omega
        sym_steps to 0x50
        rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
        sym_bind_regs rbLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (put_str_scan_miss_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 keyBuf rb0.x2 rb0.x0 bufPtr keyCap
            (kv :: rest).length nameBytes (by omega) hkSliceBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hx25', hcs'⟩
        sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp +zetaDelta only [P_dir, spFrame]; sep_frame; exact Entails.rfl) hstep_c4 ?_
    dsimp +zetaDelta only [P_dir]
    sym_open_inv as ⟨rbC4, hspC4, hx19C4, hx20C4, hx21C4, hx22C4, hx23C4, hx24C4, hx25C4, _hcsC4⟩
    have hrC4 : rbC4 =
        { rbC4 with
          sp := rb0.sp - 96#64, x19 := keyBuf, x20 := BitVec.ofNat 64 keyCap,
          x21 := rb0.x2, x22 := rb0.x0, x23 := BitVec.ofNat 64 nameBytes.length,
          x24 := BitVec.ofNat 64 changed.length, x25 := bufPtr } := by
      cases rbC4; (try dsimp +zetaDelta only [spFrame] at hspC4)
      dsimp only at hspC4 hx19C4 hx20C4 hx21C4 hx22C4 hx23C4 hx24C4 hx25C4
      rw [hspC4, hx19C4, hx20C4, hx21C4, hx22C4, hx23C4, hx24C4, hx25C4]
    rw [hrC4]
    by_cases hfull : changed.length = cap
    · by_cases hcap0 : cap = 0
      · subst hcap0; have hnil : changed = [] := List.eq_nil_of_length_eq_zero hfull
        subst hnil; simp only [List.length_nil, ↓reduceIte]; sym_steps to 0x118
        have hp192 : poolAllocPhys 192 ≤ remPhys := Nat.le_trans (Nat.le_max_left _ _) hphys
        have hs192 : poolAllocSlots6400 192 ≤ remSlots6400 := Nat.le_trans (Nat.le_max_left _ _) hslots
        sym_call (hgrowF rb0.x0 bufPtr remPhys remSlots6400)
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0xd0; sym_bind_regs rbD0
        have hp_m : remPhys - costP ≤ remPhys - poolAllocPhys 192 := by
          have : poolAllocPhys 192 ≤ costP := Nat.le_max_left _ _; omega
        have hs_m : remSlots6400 - costS ≤ remSlots6400 - poolAllocSlots6400 192 := by
          have : poolAllocSlots6400 192 ≤ costS := Nat.le_max_left _ _; omega
        sep_rw [deserHeap0_mono γ pl hp_m hs_m]
        have happ := put_str_append_at_d0_deser (onExit := onExit) (γ := γ) hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf newBuf
          pathLen keyCap 4 [] nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by decide) (by decide) hnewNe (by omega) (by omega) hlook
          rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
          show DirEntrySliceOwn (MallocngBlock γ) newBuf .full [] = emp from rfl, emp_sepConj] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
        sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
        have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
          (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
        (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsF8
        dsimp +zetaDelta only [costP, costS, List.length]; sym_ret
      · simp only [hcap0, ↓reduceIte, hfull]
        sep_rw [dirEntrySliceOwn_to_hdrs (MallocngBlock γ) bufPtr changed (by omega)]; sym_open_inv as ⟨hs, hhs_len⟩
        have hhdr_len : (dirEntryHdrBytes hs).length = 48 * cap := by rw [dirEntryHdrBytes_len, hhs_len, hfull]
        rw [show 48 * (cap - cap) = 48 * cap - (dirEntryHdrBytes hs).length by rw [hhdr_len]; omega]
        sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * cap)) (48 * cap - (dirEntryHdrBytes hs).length) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 (dirEntryHdrBytes hs).length) (48 * cap - (dirEntryHdrBytes hs).length) by rw [hhdr_len])]
        sym_steps to 0x118
        have hgrow1g' : 48 * rawVecGrowOneCap cap ≤ 2 ^ 30 := by rwa [hfull] at hgrow1g
        have hpGrow : poolAllocPhys (48 * rawVecGrowOneCap cap) ≤ remPhys := by
          have := Nat.le_trans (Nat.le_max_right _ _) hphys; rwa [hfull] at this
        have hsGrow : poolAllocSlots6400 (48 * rawVecGrowOneCap cap) ≤ remSlots6400 := by
          have := Nat.le_trans (Nat.le_max_right _ _) hslots; rwa [hfull] at this
        sym_call (hgrowG rb0.x0 bufPtr cap (dirEntryHdrBytes hs) remPhys remSlots6400)
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0xd0; sym_bind_regs rbD0
        let newCap := rawVecGrowOneCap cap
        have hnewCap_ge : changed.length + 1 ≤ newCap := by
          dsimp +zetaDelta only [newCap, rawVecGrowOneCap]; rw [hfull]; change cap + 1 ≤ max (2 * cap) 4; omega
        have hnewBnd2 : newBuf.toNat + 48 * newCap ≤ 2 ^ 64 := hnewBnd
        rw [hhdr_len, show 48 * newCap - 48 * cap = 48 * (newCap - changed.length) by rw [hfull]; omega]
        sep_rw [dirEntrySliceOwn_of_hdrs (MallocngBlock γ) newBuf hs changed hhs_len (by omega)]
        have hp_m : remPhys - costP ≤ remPhys - poolAllocPhys (48 * rawVecGrowOneCap cap) := by
          have : poolAllocPhys (48 * rawVecGrowOneCap cap) ≤ costP := by
            dsimp +zetaDelta only [costP, dirPutStringPoolPhys]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        have hs_m : remSlots6400 - costS ≤ remSlots6400 - poolAllocSlots6400 (48 * rawVecGrowOneCap cap) := by
          have : poolAllocSlots6400 (48 * rawVecGrowOneCap cap) ≤ costS := by
            dsimp +zetaDelta only [costS, dirPutStringPoolSlots6400]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        sep_rw [deserHeap0_mono γ pl hp_m hs_m]
        have h48_new63 : 48 * newCap < 2 ^ 63 := by dsimp +zetaDelta only [newCap]; omega
        have happ := put_str_append_at_d0_deser (onExit := onExit) (γ := γ) hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf newBuf
          pathLen keyCap newCap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd hnewCap_ge
          h48_new63 hnewNe (by omega) hnewBnd2 hlook
          rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; rw [hfull]) rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)
        (try simp only [hfull] at happ); refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_
        sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
        have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
          (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
        (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsF8
        rw [hfull]; sym_ret
    · have hcapPos : cap ≠ 0 := by omega
      simp only [hcapPos, ↓reduceIte]
      have hne_cap : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
        rw [Bool.eq_false_iff]; intro heq; exact hfull ((ofNat64_inj (by omega) (by omega)).mp heq)
      sym_steps to 0xd0; sym_bind_regs rbD0
      sep_rw [deserHeap0_mono γ pl (Nat.sub_le remPhys costP) (Nat.sub_le remSlots6400 costS)]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_str_append_at_d0_deser (γ := γ) hcode spFrame remStack hsp_al rb0 rbD0 rb0.x0 pathPtr rb0.x2 keyBuf bufPtr
          pathLen keyCap cap changed nameBytes valBytes hdir40 hkLe hk63 hkNe0 hkCapBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd hlook
          rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbD0]; prove_dir_cs)) ?_
      sym_open_inv as ⟨rbF8, hspF8, hcsF8⟩
      have hrF8 : rbF8 = { rbF8 with sp := rb0.sp - 96#64 } := by
        (try dsimp +zetaDelta only [spFrame] at hspF8); cases rbF8; subst hspF8; rfl
      (try dsimp +zetaDelta only [spFrame]); rw [hrF8]; sym_steps to 0x110; sym_stack_free
      (try rw [hst_eq]); unpack_dir_cs hcsF8; sym_ret

/-! ## 5. Pooled `Dir::put::<&str>` (`cliDirPutStrAtom`, `87i`) -/

private def PutRefLoopRegs (rb0 : MachineRegs) (spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64)
    (changedLen remCount nameLen : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = spFrame ∧ rb.x19 = BitVec.ofNat 64 nameLen ∧ rb.x20 = valVecPtr ∧ rb.x21 = keyBuf ∧ rb.x22 = dirPtr ∧
  rb.x23 = BitVec.ofNat 64 changedLen ∧ rb.x24 = bufPtr ∧ rb.x25 = elemPtr + 32#64 ∧ rb.x26 = BitVec.ofNat 64 (48 * remCount) ∧ CsAboveX26 rb0 rb

private theorem putRefLoopRegs_subst {rb0 : MachineRegs} {spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64}
    {changedLen remCount nameLen : Nat} {rb : MachineRegs}
    (h : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameLen rb) :
    rb = { rb with
      sp := spFrame, x19 := BitVec.ofNat 64 nameLen, x20 := valVecPtr, x21 := keyBuf, x22 := dirPtr,
      x23 := BitVec.ofNat 64 changedLen, x24 := bufPtr, x25 := elemPtr + 32#64, x26 := BitVec.ofNat 64 (48 * remCount) } := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩; cases rb; subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

private theorem put_ref_elem_mismatch_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 rb : MachineRegs) (valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64)
    (changedLen remCount : Nat) (k nameBytes : List (BitVec 8)) (hname63 : nameBytes.length < 2 ^ 63)
    (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hk_ne : k ≠ nameBytes)
    (hregs : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x84#64) (pl.atomAddr cliDirPutStrAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗ ptsTo keyBuf .full nameBytes)
      (∃ₛ rb' : MachineRegs, ⌜PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full k ∗ ptsTo keyBuf .full nameBytes) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) elemPtr .full k]
  sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven9c := hplS.no_veneers cliDirPutStrAtom.id 0x9c; sym_steps; sym_branch hbne
  · sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_bind_regs rbCur; sym_pack_post [rbCur]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
  · have hlen_eq : k.length = nameBytes.length := by
      simp only [bne_eq_false_iff_eq] at hbne
      exact (ofNat64_inj (by omega) (by omega)).mp (beq_iff_eq.mpr hbne)
    sym_steps
    have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = k.length ∧ k.length = nameBytes.length ∧
        kBuf.toNat + k.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨hlen_eq.symm, hlen_eq, hkSliceBnd, hk_bnd⟩
    sym_call (bcmp_in_runtime_ctx hplS.runtime hrt kBuf keyBuf .full .full k nameBytes)
    refine reaches_pure_4th fun hiff => ?_; sym_branch hcbnz
    · sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_bind_regs rbCur; sym_pack_post [rbCur]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by prove_dir_cs⟩
    · exfalso; simp only [bne_eq_false_iff_eq] at hcbnz; exact hk_ne (hiff.mp hcbnz)

private theorem put_ref_scan_miss_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 : MachineRegs) (valVecPtr keyBuf dirPtr bufPtr : BitVec 64)
    (changedLen : Nat) (nameBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = none → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x84#64) (pl.atomAddr cliDirPutStrAtom.id + 0xf4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x20 = valVecPtr ∧ rb'.x21 = keyBuf ∧
            rb'.x22 = dirPtr ∧ rb'.x23 = BitVec.ofNat 64 changedLen ∧ rb'.x24 = bufPtr ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗ ptsTo keyBuf .full nameBytes) := by
  intro (k, v) rest; induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs; unfold ReachesAt; dsimp only [dirLookup] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v [])]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_ref_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen 1 k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v []).symm]; sym_steps to 0xf4; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩; intro elemPtr rb hlook hbnd hlen63 hregs; unfold ReachesAt
    rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes = if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
    sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v ((k2, v2) :: rest2))]
    have hk_ne : k ≠ nameBytes := fun h => by simp [h] at hlook
    simp only [hk_ne, ↓reduceIte] at hlook
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (put_ref_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk_ne hregs) ?_
    sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]; sym_steps; sym_branch hbeq
    · exfalso; simp only [List.length_cons] at hlen63 hbeq; have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
    · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbNext]; bv_omega, by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx20', hx21', hx22', hx23', hx24', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v ((k2, v2) :: rest2)).symm]; sym_pack_post [rb']

set_option maxHeartbeats 400000 in
private theorem put_ref_elem_hit_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hdealloc : ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
    (spFrame : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : 1680 ≤ remStack) (rb0 rb : MachineRegs)
    (valVecPtr keyBuf dirPtr bufPtr elemPtr : BitVec 64) (changedLen remCount : Nat)
    (v nameBytes valBytes : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64)
    (hregs : PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen remCount nameBytes.length rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x84#64) (pl.atomAddr cliDirPutStrAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full nameBytes ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full v ∗ ptsTo keyBuf .full nameBytes ∗
        RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x21 = keyBuf ∧ CsAboveX26 rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame remStack ∗ RustVecU8Own (MallocngBlock γ) elemPtr .full nameBytes ∗
        RustVecU8Own (MallocngBlock γ) (elemPtr + 24#64) .full valBytes ∗ ptsTo keyBuf .full nameBytes ∗
        ptsToUninit valVecPtr 24 ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  unfold ReachesAt; have _hcs0 := hregs.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) elemPtr .full nameBytes]
  sym_open_inv as ⟨kCap, kBuf, hk24, hkLe, hk63, hkNe0, hkCapBnd, hkSliceBnd⟩
  have hven9c := hplS.no_veneers cliDirPutStrAtom.id 0x9c; have hvenb8 := hplS.no_veneers cliDirPutStrAtom.id 0xb8; sym_steps
  have hbcmp_pre : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧ nameBytes.length = nameBytes.length ∧
      kBuf.toNat + nameBytes.length ≤ 2 ^ 64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, rfl, hkSliceBnd, hk_bnd⟩
  sym_call (bcmp_in_runtime_ctx hplS.runtime hrt kBuf keyBuf .full .full nameBytes nameBytes)
  refine reaches_pure_4th fun hiff => ?_; sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hk24 hkLe hk63 hkNe0 hkCapBnd]; sym_branch hcbnz
  · exfalso; rw [hiff.mpr trivial] at hcbnz; simp at hcbnz
  · sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) (elemPtr + 24#64) .full v]; sym_open_inv as ⟨vCap, vBuf, hv24, hvLe, hv63, hvNe0, hvCapBnd, _⟩
    sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) valVecPtr .full valBytes]; sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
    by_cases hvCap0 : vCap = 0
    · subst hvCap0; have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega); subst hv0
      rw [show VecU8Tail (MallocngBlock γ) 0 vBuf .full [] = emp from rfl,
          show ptsTo vBuf .full ([] : List (BitVec 8)) = emp from ptsTo_nil vBuf .full]
      sym_steps to 0xbc; sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) 0#64 vBuf)]; sym_steps to 0xcc; rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs
    · have hv_ne0 : (BitVec.ofNat 64 vCap == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; exact hvCap0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
      sym_steps to 0xb8; refine reaches_forget_vec_tail hvCap0 hvLe (by omega) (by sep_frame; exact Entails.rfl) ?_
      sym_call (hdealloc vBuf vCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 vCap) vBuf)]; sym_steps to 0xcc; rw [leBytes128_append64]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (elemPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
      sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hv24 hvalLe hval63 hvalNe0 hvalCapBnd]
      refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

private theorem put_ref_scan_hit_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hdealloc : ∀ ptr req gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (rustDeallocDeserSpec γ pl ptr req gid0 ma0 m0 paF saF rp rs))
    (spFrame : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (hfree : 1680 ≤ remStack) (rb0 : MachineRegs)
    (valVecPtr keyBuf dirPtr bufPtr : BitVec 64) (changedLen : Nat) (nameBytes valBytes oldVal : List (BitVec 8))
    (hname63 : nameBytes.length < 2 ^ 63) (hk_bnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) :
    ∀ (kv : List (BitVec 8) × List (BitVec 8)) (rest : List (List (BitVec 8) × List (BitVec 8))) (elemPtr : BitVec 64) (rb : MachineRegs),
      dirLookup (kv :: rest) nameBytes = some oldVal → elemPtr.toNat + 48 * (kv :: rest).length ≤ 2 ^ 64 → 48 * (kv :: rest).length < 2 ^ 63 →
      PutRefLoopRegs rb0 spFrame valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen (kv :: rest).length nameBytes.length rb →
      ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x84#64) (pl.atomAddr cliDirPutStrAtom.id + 0xcc#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (kv :: rest) ∗
          ptsTo keyBuf .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x21 = keyBuf ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ DirEntrySliceOwn (MallocngBlock γ) elemPtr .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
          ptsTo keyBuf .full nameBytes ∗ ptsToUninit valVecPtr 24 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  intro (k, v) rest; induction rest generalizing k v with
  | nil =>
    intro elemPtr rb hlook _hbnd _hlen63 hregs; unfold ReachesAt; dsimp only [dirLookup] at hlook
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes v [])]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack hsp_al hfree rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen 1 v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes valBytes []).symm]; sym_pack_post [rb']
    · simp [hk] at hlook
  | cons kv2 rest2 ih =>
    rcases kv2 with ⟨k2, v2⟩; intro elemPtr rb hlook hbnd hlen63 hregs; unfold ReachesAt
    by_cases hk : k = nameBytes
    · simp only [dirUpsert, hk, ↓reduceIte]; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes v ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack hsp_al hfree rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length v nameBytes valBytes hname63 hk_bnd hregs) ?_
      sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
      sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full nameBytes valBytes ((k2, v2) :: rest2)).symm]; sym_pack_post [rb']
    · rw [show dirLookup ((k, v) :: (k2, v2) :: rest2) nameBytes = if k = nameBytes then some v else dirLookup ((k2, v2) :: rest2) nameBytes from rfl] at hlook
      rw [show dirUpsert ((k, v) :: (k2, v2) :: rest2) nameBytes valBytes = if k = nameBytes then (k, valBytes) :: (k2, v2) :: rest2 else (k, v) :: dirUpsert ((k2, v2) :: rest2) nameBytes valBytes from rfl]
      simp only [hk, ↓reduceIte] at hlook ⊢; sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v ((k2, v2) :: rest2))]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_elem_mismatch_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb valVecPtr keyBuf dirPtr bufPtr elemPtr changedLen ((k, v) :: (k2, v2) :: rest2).length k nameBytes hname63 hk_bnd hk hregs) ?_
      sym_open_inv as ⟨rb1, hregs1⟩; have _hcs1 := hregs1.2.2.2.2.2.2.2.2.2; rw [putRefLoopRegs_subst hregs1]; sym_steps; sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen63 hbeq
        have := (ofNat64_inj (a := 48 * (rest2.length + 1 + 1)) (b := 48) (by omega) (by decide)).mp hbeq; omega
      · have hsub := sub48_ofNat64 (n := ((k, v) :: (k2, v2) :: rest2).length) (by simp) (by omega); sym_bind_regs rbNext
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (ih k2 v2 (elemPtr + 48#64) rbNext hlook (next_entry_bnd hbnd) (by simp only [List.length_cons] at hlen63 ⊢; omega)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbNext]; bv_omega, by dsimp +zetaDelta only [rbNext]; simpa [List.length_cons] using hsub, by prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', hsp', hx19', hx21', hcs'⟩
        sep_rw [Entails.of_eq (dirEntrySliceOwn_cons (MallocngBlock γ) elemPtr .full k v (dirUpsert ((k2, v2) :: rest2) nameBytes valBytes)).symm]; sym_pack_post [rb']

private theorem put_ref_append_at_100_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName}
    (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl) (spFrame : BitVec 64) (remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (rb0 rb : MachineRegs) (dirPtr pathPtr valVecPtr keyBuf newBuf : BitVec 64) (pathLen newCap : Nat)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes valBytes : List (BitVec 8))
    (hdir40 : dirPtr.toNat + 40 ≤ 2 ^ 64) (hk63 : nameBytes.length < 2 ^ 63) (hkNe0 : keyBuf ≠ 0#64)
    (hkCapBnd : keyBuf.toNat + nameBytes.length ≤ 2 ^ 64) (hcap_ge : changed.length + 1 ≤ newCap) (h48_new63 : 48 * newCap < 2 ^ 63)
    (hnewNe : newBuf ≠ 0#64) (hnewAl8 : newBuf.toNat % 8 = 0) (hnewBnd : newBuf.toNat + 48 * newCap ≤ 2 ^ 64)
    (hlook : dirLookup changed nameBytes = none) (hsp : rb.sp = spFrame) (hx19 : rb.x19 = BitVec.ofNat 64 nameBytes.length)
    (hx20 : rb.x20 = valVecPtr) (hx21 : rb.x21 = keyBuf) (hx22 : rb.x22 = dirPtr) (hx23 : rb.x23 = BitVec.ofNat 64 changed.length)
    (hx24 : rb.x24 = newBuf) (_hcs : CsAboveX26 rb0 rb) :
    ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x100#64) (pl.atomAddr cliDirPutStrAtom.id + 0x128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame remStack ∗ ptsToU64 dirPtr .full (BitVec.ofNat 64 newCap) ∗
        ptsToU64 (dirPtr + 8#64) .full newBuf ∗ ptsToU64 (dirPtr + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsToU64 (dirPtr + 24#64) .full pathPtr ∗ ptsToU64 (dirPtr + 32#64) .full (BitVec.ofNat 64 pathLen) ∗
        DirEntrySliceOwn (MallocngBlock γ) newBuf .full changed ∗ ptsToUninit (newBuf + BitVec.ofNat 64 (48 * changed.length)) (48 * (newCap - changed.length)) ∗
        MallocngBlock γ newBuf (48 * newCap) ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail (MallocngBlock γ) nameBytes.length keyBuf .full nameBytes ∗
        RustVecU8Own (MallocngBlock γ) valVecPtr .full valBytes)
      (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ CsAboveX26 rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow spFrame remStack ∗
        DirOwn (MallocngBlock γ) dirPtr pathPtr pathLen .full (dirUpsert changed nameBytes valBytes) ∗ ptsToUninit valVecPtr 24) := by
  unfold ReachesAt; obtain ⟨slotPtr, hslot_def⟩ : ∃ s, newBuf + BitVec.ofNat 64 (48 * changed.length) = s := ⟨_, rfl⟩
  have hslot_eq : slotPtr.toNat = newBuf.toNat + 48 * changed.length := by
    rw [← hslot_def, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have hslot_next : slotPtr + 48#64 = newBuf + BitVec.ofNat 64 (48 * (changed.length + 1)) := by
    rw [← hslot_def, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (48 * changed.length % 2 ^ 64 + 48) % 2 ^ 64 = 48 * (changed.length + 1) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : 48 * changed.length < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * changed.length + 48 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 48 * (changed.length + 1) < 2 ^ 64)]; omega
  have hr : rb = { rb with
      sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := valVecPtr, x21 := keyBuf,
      x22 := dirPtr, x23 := BitVec.ofNat 64 changed.length, x24 := newBuf } := by cases rb; subst hsp hx19 hx20 hx21 hx22 hx23 hx24; rfl
  rw [hr, hslot_def, show 48 * (newCap - changed.length) = 48 + 48 * (newCap - (changed.length + 1)) by omega,
      ptsToUninit_add (addr := slotPtr) (m := 48) (by omega), show slotPtr + BitVec.ofNat 64 48 = slotPtr + 48#64 from rfl, hslot_next, ptsToUninit_48_split slotPtr]
  sep_rw [rustVecU8Own_open_slice (MallocngBlock γ) valVecPtr .full valBytes]; sym_open_inv as ⟨valCap, valBuf, _, hvalLe, hval63, hvalNe0, hvalCapBnd, _⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf)]
  sym_steps to 0x118; rw [madd48_eq newBuf (by omega), hslot_def, add1_ofNat64 (by omega)]; sym_steps to 0x128; rw [leBytes128_append64]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq valVecPtr (BitVec.ofNat 64 valCap) valBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq slotPtr (BitVec.ofNat 64 nameBytes.length) keyBuf).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (slotPtr + 24#64) (BitVec.ofNat 64 valCap) valBuf).symm]
  rw [show slotPtr + 40#64 = (slotPtr + 24#64) + 16#64 by bv_omega]
  have hslot24_bnd : (slotPtr + 24#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, hslot_eq, show (24#64 : BitVec 64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) (by omega : slotPtr.toNat + 24 ≤ 2 ^ 64) (Nat.le_refl _) hk63 hkNe0 hkCapBnd]
  sep_rw [rustVecU8Own_close_slice (MallocngBlock γ) hslot24_bnd hvalLe hval63 hvalNe0 hvalCapBnd]
  refine reaches_forget_vecHdr24 valVecPtr _ _ _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (show (RustVecU8Own (MallocngBlock γ) slotPtr .full nameBytes ∗ RustVecU8Own (MallocngBlock γ) (slotPtr + 24#64) .full valBytes) =
    DirEntrySliceOwn (MallocngBlock γ) slotPtr .full [(nameBytes, valBytes)] by simp [DirEntrySliceOwn])]
  rw [← hslot_def]; sep_rw [Entails.of_eq (dirEntrySliceOwn_append (MallocngBlock γ) newBuf .full changed [(nameBytes, valBytes)] (by omega))]
  rw [← dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook]
  have hup_len : (dirUpsert changed nameBytes valBytes).length = changed.length + 1 := by
    rw [dirUpsert_eq_append_of_lookup_none changed nameBytes valBytes hlook, List.length_append, List.length_singleton]
  have hup_le : (dirUpsert changed nameBytes valBytes).length ≤ newCap := by rw [hup_len]; omega
  have hup_pos : newCap ≠ 0 := by omega
  rw [← hup_len]; sep_rw [fold_dirOwn_nonempty (MallocngBlock γ) hdir40 hup_le (by omega) h48_new63 hup_pos hnewNe hnewAl8 hnewBnd]
  sym_bind_regs rbCur; sym_pack_post [rbCur]; prove_dir_cs

set_option maxHeartbeats 400000 in
private theorem put_ref_alloc_key_deser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplS : CliStoresPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl)
    (hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb0 rbAt24 : MachineRegs) (spFrame bufPtr : BitVec 64) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack : Nat)
    (hsp_al : spFrame.toNat % 16 = 0) (_hm0_le : 4880 ≤ remStack)
    (hkeyBnd : rb0.x1.toNat + nameBytes.length ≤ 2 ^ 64) (hname1g : nameBytes.length ≤ 2 ^ 30)
    (h48ch_all : 48 * changed.length < 2 ^ 63) (hk_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length)
    (hphys : poolAllocPhys nameBytes.length ≤ remPhys) (hslots : poolAllocSlots6400 nameBytes.length ≤ remSlots6400)
    (hsp24 : rbAt24.sp = spFrame) (hx1_24 : rbAt24.x1 = rb0.x1) (hx2_24 : rbAt24.x2 = BitVec.ofNat 64 nameBytes.length)
    (hx19_24 : rbAt24.x19 = BitVec.ofNat 64 nameBytes.length) (hx20_24 : rbAt24.x20 = rb0.x3)
    (hx22_24 : rbAt24.x22 = rb0.x0) (_hcs24 : CsAboveX26 rb0 rbAt24) :
    ReachesAt onExit (pl.atomAddr cliDirPutStrAtom.id + 0x24#64)
      (if changed.isEmpty then pl.atomAddr cliDirPutStrAtom.id + 0xf4#64 else pl.atomAddr cliDirPutStrAtom.id + 0x68#64)
      (ctx ∗ regsOwn rbAt24 ∗ StackBelow spFrame remStack ∗ ptsTo (rb0.x0 + 8#64) .full (leBytes64 bufPtr ++ leBytes64 (BitVec.ofNat 64 changed.length)) ∗
        ptsTo rb0.x1 dqKey nameBytes ∗ DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (∃ₛ rbK : MachineRegs, ∃ₛ keyBuf : BitVec 64,
        ⌜rbK.sp = spFrame ∧ rbK.x19 = BitVec.ofNat 64 nameBytes.length ∧ rbK.x20 = rb0.x3 ∧ rbK.x21 = keyBuf ∧ rbK.x22 = rb0.x0 ∧
          rbK.x23 = BitVec.ofNat 64 changed.length ∧ rbK.x24 = bufPtr ∧ CsAboveX26 rb0 rbK ∧ keyBuf ≠ 0#64 ∧ keyBuf.toNat + nameBytes.length ≤ 2 ^ 64⌝ ∗
        regsOwn rbK ∗ StackBelow spFrame remStack ∗ ptsToU64 (rb0.x0 + 8#64) .full bufPtr ∗ ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 changed.length) ∗
        ptsTo rb0.x1 dqKey nameBytes ∗ ptsTo keyBuf .full nameBytes ∗ VecU8Tail (MallocngBlock γ) nameBytes.length keyBuf .full nameBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor (remPhys - poolAllocPhys nameBytes.length) (remSlots6400 - poolAllocSlots6400 nameBytes.length)) := by
  have hven_2c := hplS.no_veneers cliDirPutStrAtom.id 0x2c
  have hven_38 := hplS.no_veneers cliDirPutStrAtom.id 0x38
  have hven_4c := hplS.no_veneers cliDirPutStrAtom.id 0x4c
  have hr24 : rbAt24 = { rbAt24 with
      sp := spFrame, x1 := rb0.x1, x2 := BitVec.ofNat 64 nameBytes.length,
      x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x22 := rb0.x0 } := by
    cases rbAt24; subst hsp24 hx1_24 hx2_24 hx19_24 hx20_24 hx22_24; rfl
  unfold ReachesAt; rw [hr24]; by_cases hk0 : nameBytes.length = 0
  · have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0; subst hn0
    have hp0 : poolAllocPhys 0 = 0 := rfl
    have hs0 : poolAllocSlots6400 0 = 0 := rfl
    simp only [List.length_nil, hp0, hs0, Nat.sub_zero]
    rcases changed with _ | ⟨kv, rest⟩
    · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]; sym_steps to 0xf4
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64).symm]
      rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
      simp only [show ∀ b, VecU8Tail (MallocngBlock γ) 0 b .full [] = emp from fun _ => rfl, ptsTo_nil]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 1#64]; prove_dir_cs
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hch_ne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch_all; omega)).mp hz; omega
      sym_steps to 0x68; sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 (kv :: rest).length)).symm]
      rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]
      simp only [show ∀ b, VecU8Tail (MallocngBlock γ) 0 b .full [] = emp from fun _ => rfl, ptsTo_nil]
      sym_bind_regs rbCur; sym_pack_post [rbCur, 1#64]; prove_dir_cs
  · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro hz; exact hk0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
    sym_steps to 0x2c
    sym_call (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplS.runtime hrt)
    have _hcs_s : CsAboveX26 rb0 rb_ret := by prove_dir_cs
    sym_steps to 0x38
    have hp_al : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧
        1 ≤ nameBytes.length ∧ nameBytes.length ≤ 2 ^ 30 ∧
        (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ nameBytes.length ∧
        poolAllocPhys nameBytes.length ≤ remPhys ∧ poolAllocSlots6400 nameBytes.length ≤ remSlots6400 :=
      ⟨hk_tn, by omega, hname1g, by decide, by change 1 ≤ nameBytes.length; omega, hphys, hslots⟩
    sym_call (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplS.runtime hrt hm gid0 ma0 m0 paFloor saFloor nameBytes.length remPhys remSlots6400)
    have _hcs_a : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcs24 _hcs_s hc; prove_dir_cs
    sym_open_inv as ⟨hnew_ne, _, _, hnew_bnd⟩; obtain ⟨keyBuf, hkb⟩ : ∃ kb, rb_ret.x0 = kb := ⟨_, rfl⟩
    rw [hkb] at hnew_ne hnew_bnd ⊢; sym_branch hoom
    · exfalso; simp at hoom; exact hnew_ne hoom
    · sym_steps to 0x4c
      have hmc0 : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat := hk_tn.symm
      have hmc1 : keyBuf.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hk_tn]
      have hmc2 : rb0.x1.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by rwa [hk_tn]
      rw [show ptsToUninit keyBuf nameBytes.length = ptsToUninit keyBuf (BitVec.ofNat 64 nameBytes.length).toNat by rw [hk_tn]]
      sym_call (AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqKey nameBytes hplS.sym_memcpy))
      have _hcs_m : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcs24 _hcs_a hc; prove_dir_cs
      sep_rw [Entails.of_eq (by unfold VecU8Tail; simp [hk0, ptsToUninit_zero] :
        MallocngBlock γ keyBuf nameBytes.length = VecU8Tail (MallocngBlock γ) nameBytes.length keyBuf .full nameBytes)]
      rcases changed with _ | ⟨kv, rest⟩
      · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil]; sym_steps to 0xf4
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr 0#64).symm]
        rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]; sym_bind_regs rbCur; sym_pack_post [rbCur, keyBuf]; clear *- _hcs24 _hcs_m; prove_dir_cs
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hch_ne : (BitVec.ofNat 64 (rest.length + 1) != 0#64) = true := by
          rw [bne_iff_ne]; intro hz; have := (ofNat64_eq_zero_iff (by simp at h48ch_all; omega)).mp (beq_iff_eq.mpr hz); omega
        sym_steps to 0x54; sym_branch hcbnz
        sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 (kv :: rest).length)).symm]
        rw [show (rb0.x0 + 8#64) + 8#64 = rb0.x0 + 16#64 by bv_omega]; sym_bind_regs rbCur; sym_pack_post [rbCur, keyBuf]; clear *- _hcs24 _hcs_m; prove_dir_cs

set_option maxHeartbeats 400000 in
/-- Pooled `Dir::put::<&str>` contract on `DeserHeap0`. -/
theorem dir_put_str_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl) (hplD : CliStoresDropPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dirPtr pathPtr keyPtr valVecPtr : BitVec 64) (pathLen : Nat) (dqKey : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes valBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDirPutStrAtom.id) ctx
      (dirPutStrDeserSpec γ pl dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
        changed nameBytes valBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplD
  have hcode : ctx ⊢ CodeAtomLoaded cliDirPutStrAtom pl :=
    Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxS (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hven_f0 := hplS.no_veneers cliDirPutStrAtom.id 0xf0
  have hven_144 := hplS.no_veneers cliDirPutStrAtom.id 0x144
  have hdealloc := rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplS.runtime hrt hm
  have hgrowF : ∀ selfPtr oldPtr rp rs,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor rp rs) := by
    intro selfPtr oldPtr rp rs; rw [hplS.sym_grow_one_dir_entry]
    exact grow_one_dir_entry_fresh_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm selfPtr oldPtr gid0 ma0 m0 paFloor saFloor rp rs
  have hgrowG : ∀ selfPtr oldPtr oldCap bs rp rs,
      AbiCallOk onExit (pl.symAddr growOneDirEntrySym) ctx
        (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paFloor saFloor rp rs) := by
    intro selfPtr oldPtr oldCap bs rp rs; rw [hplS.sym_grow_one_dir_entry]
    exact grow_one_dir_entry_grow_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm selfPtr oldPtr oldCap bs gid0 ma0 m0 paFloor saFloor rp rs
  let keyCost := poolAllocPhys nameBytes.length
  let keySlots := poolAllocSlots6400 nameBytes.length
  let costP := dirPutStringPoolPhys changed.length
  let costS := dirPutStringPoolSlots6400 changed.length
  let pa1 := remPhys - keyCost
  let sa1 := remSlots6400 - keySlots
  let remStack : Nat := 144 + 4960
  have hm0_le : 4880 ≤ remStack := by decide
  have hf_le : 1680 ≤ remStack := by decide
  have hf_tot : 1680 ≤ 224 + 4960 := by decide
  have hst_eq : 80 + remStack = 224 + 4960 := rfl
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [dirPutStrDeserSpec]
  rw [ext_dirOwn_eq]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hkeyBnd, _hnamePos, hname1g, hgrow1g, hphys, hslots⟩ => ?_; subst hx0 hx1 hx3
  have hk63 : nameBytes.length < 2 ^ 63 := by omega
  have hk_tn : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hphys1 : costP ≤ pa1 := by dsimp +zetaDelta only [pa1, keyCost, costP, dirPutStrPoolPhys] at *; omega
  have hslots1 : costS ≤ sa1 := by dsimp +zetaDelta only [sa1, keySlots, costS, dirPutStrPoolSlots6400] at *; omega
  have hsubP : pa1 - costP = remPhys - dirPutStrPoolPhys nameBytes.length changed.length := by
    dsimp +zetaDelta only [pa1, keyCost, costP, dirPutStrPoolPhys]; exact Nat.sub_sub _ _ _
  have hsubS : sa1 - costS = remSlots6400 - dirPutStrPoolSlots6400 nameBytes.length changed.length := by
    dsimp +zetaDelta only [sa1, keySlots, costS, dirPutStrPoolSlots6400]; exact Nat.sub_sub _ _ _
  rw [← hst_eq]
  sep_rw [Entails.of_eq (by unfold DirOwn; rfl : DirOwn (MallocngBlock γ) rb0.x0 pathPtr pathLen .full changed = _)]
  simp only [↓reduceIte]; sym_open_inv as ⟨cap, bufPtr, hdir40, hchLe, hcap63, h48cap63, hbufNe, hbufAl8, hbufBnd⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (rb0.x0 + 8#64) bufPtr (BitVec.ofNat 64 changed.length))]
  sym_stack_alloc 80; let spFrame := rb0.sp - 80#64
  have hsp_al : spFrame.toNat % 16 = 0 := by
    dsimp +zetaDelta only [spFrame]; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ rb0.sp.toNat; omega)]
    change (rb0.sp.toNat - 80) % 16 = 0; omega
  sym_steps to 0x24; rw [hx2]; sym_bind_regs rbAt24
  let targetPc := if changed.isEmpty then pl.atomAddr cliDirPutStrAtom.id + 0xf4#64 else pl.atomAddr cliDirPutStrAtom.id + 0x68#64
  refine reaches_bind_framed (by dsimp +zetaDelta only [spFrame]; sep_frame; exact Entails.rfl)
    (put_ref_alloc_key_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplS hcode hmc_ctx hrt hm
      rb0 rbAt24 spFrame bufPtr dqKey changed nameBytes gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 remStack
      hsp_al hm0_le hkeyBnd hname1g (by omega) hk_tn
      (by dsimp +zetaDelta only [dirPutStrPoolPhys] at hphys; omega)
      (by dsimp +zetaDelta only [dirPutStrPoolSlots6400] at hslots; omega)
      rfl rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rbAt24]; prove_dir_cs)) ?_
  sym_open_inv as ⟨rbK, keyBuf, hspK, hx19K, hx20K, hx21K, hx22K, hx23K, hx24K, hcsK, hkNe0, hkBnd⟩
  cases hlook : dirLookup changed nameBytes with
  | some oldVal =>
    rcases changed with _ | ⟨kv, rest⟩
    · simp [dirLookup] at hlook
    · dsimp +zetaDelta only [targetPc]; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
      have hcapPos : cap ≠ 0 := by simp at hchLe; omega
      simp only [hcapPos, ↓reduceIte]
      have hrK : rbK = { rbK with
          sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x21 := keyBuf,
          x22 := rb0.x0, x23 := BitVec.ofNat 64 (kv :: rest).length, x24 := bufPtr } := by
        cases rbK; subst hspK hx19K hx20K hx21K hx22K hx23K hx24K; rfl
      rw [hrK]; sym_steps to 0x84; rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]
      sym_bind_regs rbLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_scan_hit_deser hplS hcode hrt hdealloc spFrame gid0 ma0 m0 paFloor saFloor pa1 sa1 remStack
          hsp_al hf_le rb0 rb0.x3 keyBuf rb0.x0 bufPtr (kv :: rest).length nameBytes valBytes oldVal
          hk63 hkBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by prove_dir_cs⟩) ?_
      sym_open_inv as ⟨rbHit, hspHit, hx19Hit, hx21Hit, hcsHit⟩
      rw [← dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      sep_rw [fold_dirOwn_nonempty (MallocngBlock γ) hdir40
        (by rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]; exact hchLe)
        hcap63 h48cap63 hcapPos hbufNe hbufAl8 hbufBnd]
      rw [dirUpsert_length_of_lookup_some (kv :: rest) valBytes hlook]
      have hrHit : rbHit = { rbHit with sp := rb0.sp - 80#64, x19 := BitVec.ofNat 64 nameBytes.length, x21 := keyBuf } := by
        dsimp +zetaDelta only [spFrame] at hspHit; cases rbHit; subst hspHit hx19Hit hx21Hit; rfl
      dsimp +zetaDelta only [spFrame]; rw [hrHit]
      by_cases hk0 : nameBytes.length = 0
      · have hn0 : nameBytes = [] := List.eq_nil_of_length_eq_zero hk0; subst hn0
        simp only [List.length_nil, VecU8Tail, ↓reduceIte, ptsTo_nil]; sym_steps to 0x13c; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsHit
        sep_rw [deserHeap0_mono γ pl (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]; rw [hsubP, hsubS]
        dsimp +zetaDelta only [keyCost, keySlots, costP, costS, List.length]; sym_ret
      · have hk_ne0 : (BitVec.ofNat 64 nameBytes.length == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro hz; exact hk0 ((ofNat64_eq_zero_iff (by omega)).mp hz)
        refine reaches_forget_vec_tail hk0 (Nat.le_refl _) (by omega) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0xf0; sym_stack_free
        (try rw [hst_eq]); sym_step; sym_bind_regs rbTail
        refine Reaches.mono_post (fun _ => ?_)
          (reaches_finish_tail_dealloc_deser
            (R := DirOwn (MallocngBlock γ) rb0.x0 pathPtr pathLen .full (dirUpsert (kv :: rest) nameBytes valBytes) ∗
              ptsTo rb0.x1 dqKey nameBytes ∗ ptsToUninit rb0.x3 24)
            hdealloc rb0 rbTail keyBuf nameBytes.length gid0 ma0 m0 paFloor saFloor pa1 sa1
            (224 + 4960) hsp0 hf_tot rfl (by prove_dir_cs) ⟨hkNe0, rfl⟩ (by sep_cancel))
        refine sepConj_mono_right _ (sepExists_mono fun _ => ?_)
        sep_rw [deserHeap0_mono γ pl (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]; rw [hsubP, hsubS]; sep_cancel
  | none =>
    let P_dir : SepProp := if cap = 0 then emp else DirEntrySliceOwn (MallocngBlock γ) bufPtr .full changed ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * changed.length)) (48 * (cap - changed.length)) ∗
      MallocngBlock γ bufPtr (48 * cap)
    have hstep_f4 : ReachesAt onExit targetPc (pl.atomAddr cliDirPutStrAtom.id + 0xf4#64)
        (ctx ∗ regsOwn rbK ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes)
        (∃ₛ rb' : MachineRegs, ⌜rb'.sp = spFrame ∧ rb'.x19 = BitVec.ofNat 64 nameBytes.length ∧ rb'.x20 = rb0.x3 ∧ rb'.x21 = keyBuf ∧
            rb'.x22 = rb0.x0 ∧ rb'.x23 = BitVec.ofNat 64 changed.length ∧ rb'.x24 = bufPtr ∧ CsAboveX26 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame remStack ∗ P_dir ∗ ptsTo keyBuf .full nameBytes) := by
      unfold ReachesAt; dsimp +zetaDelta only [targetPc, P_dir]; rcases changed with _ | ⟨kv, rest⟩
      · simp only [List.isEmpty_nil, ↓reduceIte, List.length_nil] at hx23K ⊢; sym_pack_post [rbK]
      · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have h48ch : 48 * (kv :: rest).length < 2 ^ 63 := by omega
        have hcapPos : cap ≠ 0 := by simp at hchLe; omega
        simp only [hcapPos, ↓reduceIte]
        have hrK : rbK = { rbK with
            sp := spFrame, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3, x21 := keyBuf,
            x22 := rb0.x0, x23 := BitVec.ofNat 64 (kv :: rest).length, x24 := bufPtr } := by
          cases rbK; subst hspK hx19K hx20K hx21K hx22K hx23K hx24K; rfl
        rw [hrK]; sym_steps to 0x84; rw [mul48_shift_simple (by simp only [List.length_cons] at h48ch; omega)]; sym_bind_regs rbLoop
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
          (put_ref_scan_miss_deser (γ := γ) hplS hcode hrt spFrame remStack hsp_al rb0 rb0.x3 keyBuf rb0.x0 bufPtr
            (kv :: rest).length nameBytes hk63 hkBnd kv rest bufPtr rbLoop hlook (by omega) h48ch
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by dsimp +zetaDelta only [rbLoop]; rfl, by clear *- hcsK; prove_dir_cs⟩) ?_
        sym_open_inv as ⟨rb', h1, h2, h3, h4, h5, h6, h7, hcs'⟩; sym_pack_post [rb']
    refine reaches_bind_framed (by dsimp +zetaDelta only [P_dir, spFrame]; sep_frame; exact Entails.rfl) hstep_f4 ?_; dsimp +zetaDelta only [P_dir]
    sym_open_inv as ⟨rbF4, hspF4, hx19F4, hx20F4, hx21F4, hx22F4, hx23F4, hx24F4, _hcsF4⟩
    have hrF4 : rbF4 = { rbF4 with
        sp := rb0.sp - 80#64, x19 := BitVec.ofNat 64 nameBytes.length, x20 := rb0.x3,
        x21 := keyBuf, x22 := rb0.x0, x23 := BitVec.ofNat 64 changed.length, x24 := bufPtr } := by
      cases rbF4; subst hspF4 hx19F4 hx20F4 hx21F4 hx22F4 hx23F4 hx24F4; rfl
    rw [hrF4]
    by_cases hfull : changed.length = cap
    · by_cases hcap0 : cap = 0
      · subst hcap0; have hnil : changed = [] := List.eq_nil_of_length_eq_zero hfull; subst hnil
        simp only [List.length_nil, ↓reduceIte, emp_sepConj]
        sym_steps to 0x144
        have hp192 : poolAllocPhys 192 ≤ pa1 := Nat.le_trans (Nat.le_max_left _ _) hphys1
        have hs192 : poolAllocSlots6400 192 ≤ sa1 := Nat.le_trans (Nat.le_max_left _ _) hslots1
        sym_call (hgrowF rb0.x0 bufPtr pa1 sa1)
        have _hcs_g : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcsF4 hc; prove_dir_cs
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0x100; sym_bind_regs rb100
        have hp_m : pa1 - costP ≤ pa1 - poolAllocPhys 192 := by
          have : poolAllocPhys 192 ≤ costP := Nat.le_max_left _ _; omega
        have hs_m : sa1 - costS ≤ sa1 - poolAllocSlots6400 192 := by
          have : poolAllocSlots6400 192 ≤ costS := Nat.le_max_left _ _; omega
        sep_rw [deserHeap0_mono γ pl hp_m hs_m]
        have happ := put_ref_append_at_100_deser (onExit := onExit) (γ := γ) hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf newBuf
          pathLen 4 [] nameBytes valBytes hdir40 hk63 hkNe0 hkBnd (by decide) (by decide) hnewNe (by omega) (by omega) hlook
          rfl rfl rfl rfl rfl rfl rfl (by clear *- _hcsF4 _hcs_g; dsimp +zetaDelta only [rb100]; prove_dir_cs)
        simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero,
          show DirEntrySliceOwn (MallocngBlock γ) newBuf .full [] = emp from rfl, emp_sepConj] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_; sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
        have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
        dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsEnd; rw [hsubP, hsubS]
        simp only [List.length_nil]; sym_ret
      · simp only [hcap0, ↓reduceIte, hfull]; sep_rw [dirEntrySliceOwn_to_hdrs (MallocngBlock γ) bufPtr changed (by omega)]; sym_open_inv as ⟨hs, hhs_len⟩
        have hhdr_len : (dirEntryHdrBytes hs).length = 48 * cap := by rw [dirEntryHdrBytes_len, hhs_len, hfull]
        rw [show 48 * (cap - cap) = 48 * cap - (dirEntryHdrBytes hs).length by rw [hhdr_len]; omega]
        sep_rw [Entails.of_eq (show ptsToUninit (bufPtr + BitVec.ofNat 64 (48 * cap)) (48 * cap - (dirEntryHdrBytes hs).length) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 (dirEntryHdrBytes hs).length) (48 * cap - (dirEntryHdrBytes hs).length) by rw [hhdr_len])]
        sym_steps to 0x144; have hgrow1g' : 48 * rawVecGrowOneCap cap ≤ 2 ^ 30 := by rwa [hfull] at hgrow1g
        have hpGrow : poolAllocPhys (48 * rawVecGrowOneCap cap) ≤ pa1 := by
          have := Nat.le_trans (Nat.le_max_right _ _) hphys1; dsimp +zetaDelta only [costP, dirPutStringPoolPhys] at this; rwa [hfull] at this
        have hsGrow : poolAllocSlots6400 (48 * rawVecGrowOneCap cap) ≤ sa1 := by
          have := Nat.le_trans (Nat.le_max_right _ _) hslots1; dsimp +zetaDelta only [costS, dirPutStringPoolSlots6400] at this; rwa [hfull] at this
        sym_call (hgrowG rb0.x0 bufPtr cap (dirEntryHdrBytes hs) pa1 sa1)
        have _hcs_g : CsAboveX26 rb0 rb_ret := by have hc : CalleeSavedPreserved _ rb_ret := ‹_›; clear *- _hcsF4 hc; prove_dir_cs
        sym_open_inv as ⟨newBuf, hnewNe, hnewAl16, _, hnewBnd⟩; sym_steps to 0x100; sym_bind_regs rb100; let newCap := rawVecGrowOneCap cap
        have hnewCap_ge : changed.length + 1 ≤ newCap := by dsimp +zetaDelta only [newCap, rawVecGrowOneCap]; rw [hfull]; change cap + 1 ≤ max (2 * cap) 4; omega
        rw [hhdr_len, show 48 * newCap - 48 * cap = 48 * (newCap - changed.length) by rw [hfull]; omega]
        sep_rw [dirEntrySliceOwn_of_hdrs (MallocngBlock γ) newBuf hs changed hhs_len (by omega)]
        have hp_m : pa1 - costP ≤ pa1 - poolAllocPhys (48 * rawVecGrowOneCap cap) := by
          have : poolAllocPhys (48 * rawVecGrowOneCap cap) ≤ costP := by
            dsimp +zetaDelta only [costP, dirPutStringPoolPhys]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        have hs_m : sa1 - costS ≤ sa1 - poolAllocSlots6400 (48 * rawVecGrowOneCap cap) := by
          have : poolAllocSlots6400 (48 * rawVecGrowOneCap cap) ≤ costS := by
            dsimp +zetaDelta only [costS, dirPutStringPoolSlots6400]; rw [hfull]; exact Nat.le_max_right _ _
          omega
        sep_rw [deserHeap0_mono γ pl hp_m hs_m]; have h48_new63 : 48 * newCap < 2 ^ 63 := by dsimp +zetaDelta only [newCap]; omega
        have happ := put_ref_append_at_100_deser (onExit := onExit) (γ := γ) hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf newBuf
          pathLen newCap changed nameBytes valBytes hdir40 hk63 hkNe0 hkBnd hnewCap_ge h48_new63 hnewNe (by omega) hnewBnd hlook
          rfl rfl rfl rfl rfl (by dsimp +zetaDelta only [rb100]; rw [hfull]) rfl (by clear *- _hcsF4 _hcs_g; dsimp +zetaDelta only [rb100]; prove_dir_cs)
        try simp only [hfull] at happ
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) happ ?_; sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
        have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
        dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
        (try rw [hst_eq]); unpack_dir_cs hcsEnd; rw [hsubP, hsubS]; rw [hfull]; sym_ret
    · have hcapPos : cap ≠ 0 := by omega
      simp only [hcapPos, ↓reduceIte]
      have hne_cap : (BitVec.ofNat 64 changed.length == BitVec.ofNat 64 cap) = false := by
        rw [Bool.eq_false_iff]; intro heq; exact hfull ((ofNat64_inj (by omega) (by omega)).mp heq)
      sym_steps to 0x100; sym_bind_regs rb100
      sep_rw [deserHeap0_mono γ pl (Nat.sub_le pa1 costP) (Nat.sub_le sa1 costS)]
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (put_ref_append_at_100_deser (γ := γ) hcode spFrame remStack hsp_al rb0 rb100 rb0.x0 pathPtr rb0.x3 keyBuf bufPtr
          pathLen cap changed nameBytes valBytes hdir40 hk63 hkNe0 hkBnd (by omega) h48cap63 hbufNe hbufAl8 hbufBnd hlook
          rfl rfl rfl rfl rfl rfl rfl (by clear *- _hcsF4; dsimp +zetaDelta only [rb100]; prove_dir_cs)) ?_
      sym_open_inv as ⟨rbEnd, hspEnd, hcsEnd⟩
      have hrEnd : rbEnd = { rbEnd with sp := rb0.sp - 80#64 } := by dsimp +zetaDelta only [spFrame] at hspEnd; cases rbEnd; subst hspEnd; rfl
      dsimp +zetaDelta only [spFrame]; rw [hrEnd]; sym_steps to 0x13c; sym_stack_free
      (try rw [hst_eq]); unpack_dir_cs hcsEnd; rw [hsubP, hsubS]; sym_ret

end LibsignalBinary.Proofs.Cli.KeygenPoolDirPut
