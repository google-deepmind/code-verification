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
public import LibsignalBinary.Proofs.Cli.KeygenPoolDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2
import LibsignalBinary.Proofs.Cli.ParseFmt1
import LibsignalBinary.Proofs.Cli.ParseFmt2
import LibsignalBinary.Proofs.Cli.ParseFmtPath
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.StoresDrop1

/-!
# Pooled `DeserHeap0` Formatting, Concat, `do_reserve`, & KEM Key Leaf Contracts (`Cli.KeygenPoolIo`)

Lifts `stores::{decimal,path,address_text}`, 2-slice `slice::concat`,
`RawVecInner::do_reserve_and_handle` (`cliDoReserveAtom`), and `kem::Key<Public>::{deserialize,serialize}`
onto full-range `.gib2` `DeserHeap0` (`C02`), and provides the `0-sorry` assembly helper
`keygen_pool_contracts_of_parts`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenPoolIo

open Arm64 (BitfieldOp USER_VA_LIMIT leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac Entails GName AbiSpec AbiCallOk Reaches MachineRegs
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_zero ptsToUninit_add
  bupd_intro bupd_mono sepExists_intro sepExists_elim sepExists_mono sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (SignalProtocolError)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyAtom memcpyUninitSpec
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (
  rustDeallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rawVecGrowCapGen
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord isSpeCopyTag SpeMatchesModel
  SignalProtocolErrorValOwn SignalProtocolErrorOwn ResultNeg2Own RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rdlReallocDeserReqSpec_frameX16 rdlReallocDeserReqSpec_frameX30
  rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (
  reaches_pure_4th reaches_contradict_false sp64_sret_props ptsToU64_pair_eq bv_max_if
  finishGrowPoolFreshSpec finishGrowPoolFreshSpec_frameX16 finishGrowPoolFreshSpec_frameX30
  finishGrowPoolReallocSpec finishGrowPoolReallocSpec_frameX16 finishGrowPoolReallocSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  kemPublicKeyDecode pathBytes addressTextBytes CliAddressRef
)
open LibsignalBinary.Proofs.Cli.IoBase (writeFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (writeFileOkSpec reaches_inspect_regs)
open LibsignalBinary.Proofs.Cli.ParseDefs (
  CliParsePlacement CliParseLoadedCtx
  kemPublicKeyLengthSym kemPublicKeyLengthSpec
  kemPublicKeyLengthSpec_frameX16 kemPublicKeyLengthSpec_frameX30
  decimalBytes decimalBytes_le_nine decimalBytes_gt_nine
  decimalBytes_length_pos decimalBytes_u8_length_le_three decimalBytes_length_le_of_lt_pow10
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (
  cliFinishGrowAtom cliDoReserveAtom growOneDirEntryAtom strToOwnedAtom
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliExactByteVecOwn_to_vec
  ofNat64_ne_zero ofNat64_add ofNat64_sub
  readSlice_leBytes64_pair ldp_pair_fst ldp_pair_snd
  reaches_pull_pure_4 name_alloc_ptr pack_exact_sret ptsTo_opt_merge
)
open LibsignalBinary.Proofs.Cli.ParseFmt1 (exists_eq_of_ne)
open LibsignalBinary.Proofs.Cli.ParseFmt2 (
  bit63_false_of_lt_pow63 readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64 reaches_forget_sret24 reaches_mat_uninit
)
open LibsignalBinary.Proofs.Cli.ParseFmtPath (
  SavedHigh Saved25 savedHigh_of_cs saved25_of_cs sp112_bounds
)
open LibsignalBinary.Proofs.Cli.StoresDefs (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  pure_eq_true reaches_forget_vecHdr24 reaches_forget_vec_data
)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresLoadedCtx)
open LibsignalBinary.Proofs.Cli.KeygenPoolDefs (
  cliDirPutStringAtom cliDirPutStrAtom cliDecimalAtom cliPathAtom cliAddressTextAtom
  cliKemPubDeserializeAtom cliKemPubSerializeAtom
  DECIMAL_POOL_PHYS DECIMAL_POOL_SLOTS6400
  pathPoolPhys pathPoolSlots6400 addressTextPoolPhys addressTextPoolSlots6400
  rustDeallocDeserSpec rust_dealloc_deserHeap0_sym_ok
  growOneDirEntryFreshDeserSpec growOneDirEntryGrowDeserSpec strToOwnedDeserSpec
  dirPutStringDeserSpec dirPutStrDeserSpec
  decimalDeserSpec decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  pathDeserSpec addressTextDeserSpec sliceConcat2DeserSpec
  cliDoReserveFreshU8DeserSpec cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  cliDoReserveGrowU8DeserSpec cliDoReserveGrowU8DeserSpec_frameX16 cliDoReserveGrowU8DeserSpec_frameX30
  kemPublicKeyDeserializeDeserSpec kemPublicKeySerializeDeserSpec
  KeygenPoolContracts
)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  rdlReallocDeserReqSpec_frameX16 rdlReallocDeserReqSpec_frameX30
  finishGrowPoolFreshSpec_frameX16 finishGrowPoolFreshSpec_frameX30
  finishGrowPoolReallocSpec_frameX16 finishGrowPoolReallocSpec_frameX30
  cliDoReserveFreshU8DeserSpec_frameX16 cliDoReserveFreshU8DeserSpec_frameX30
  cliDoReserveGrowU8DeserSpec_frameX16 cliDoReserveGrowU8DeserSpec_frameX30
  decimalDeserSpec_frameX16 decimalDeserSpec_frameX30
  kemPublicKeyLengthSpec_frameX16 kemPublicKeyLengthSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_leBytes64_pair readSlice_8_leBytes64_pair word64_leBytes64
  le128_w128_pair le128_append64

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

private theorem grow_cap_u8_fresh_reg {x1 x2 : BitVec 64}
    (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
       else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Nat.max 8 (x1.toNat + x2.toNat)) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  have hz0 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  dsimp only; rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hadd, hm8]
  rw [hz0, bv_max_if (by omega) (by decide), bv_max_if (Nat.max_lt.mpr ⟨by omega, by decide⟩) (by decide)]
  congr 1
  simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]
  omega

private theorem grow_cap_u8_grow_reg {oldCap : Nat} {x1 x2 : BitVec 64}
    (hcap : 2 * oldCap ≤ 2 ^ 30) (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
         BitVec.ofNat 64 oldCap <<< 1
       else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (Nat.max 8 (Nat.max (2 * oldCap) (x1.toNat + x2.toNat))) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
  have hdbl : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  dsimp only; rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hadd, hdbl, hm8]
  rw [bv_max_if (by omega) (by omega), bv_max_if (Nat.max_lt.mpr ⟨by omega, by omega⟩) (by decide)]
  congr 1
  simp only [show ∀ a b : Nat, Nat.max a b = max a b from fun _ _ => rfl]
  omega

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
  apply AbiCallOk.of_exact_stack; intro rb hsp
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
  apply AbiCallOk.of_exact_stack; intro rb hsp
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

private theorem cli_do_reserve_fresh_u8_deser_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveFreshU8DeserSpec γ pl selfPtr oldPtr
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hplP.no_veneers cliDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [cliDoReserveFreshU8DeserSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hself16, hsum1, hcap1g, hpa, hsa⟩ => ?_
  subst hx0
  let newCap := Nat.max 8 (len + add)
  have hge8 : 8 ≤ newCap := Nat.le_max_left _ _
  have hsum_le_cap : len + add ≤ newCap := Nat.le_max_right _ _
  have hlen_lt : len ≤ 2 ^ 30 := by omega
  have hadd_lt : add ≤ 2 ^ 30 := by omega
  have hx1_tn : rb.x1.toNat = len := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx2_tn : rb.x2.toNat = add := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum_tn : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 := by rw [hx1_tn, hx2_tn]; omega
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx4, grow_cap_u8_fresh_reg hsum_tn, hx1_tn, hx2_tn, hx3]
    obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hm1 : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
      change 1 * _ = _; rw [hcap_tn, Nat.one_mul]
    have ha1 : (1#64 : BitVec 64) = 1#64 ∨ (1#64 : BitVec 64) = 8#64 := Or.inl rfl
    have ha1_le : (1#64 : BitVec 64).toNat ≤ newCap := by change 1 ≤ newCap; omega
    have hfg := cli_finish_grow_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm ((rb.sp - 64#64) + 8#64) gid0 ma0 m0 paFloor saFloor
      newCap remPhys remSlots6400
    sym_call hfg
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

private theorem cli_do_reserve_grow_u8_deser_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDoReserveAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_fg := hplP.no_veneers cliDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [cliDoReserveGrowU8DeserSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hx4, hself16, hold1, hold_nz, hbs_le,
    hold_lt, hcap1g, hpa, hsa⟩ => ?_
  subst hx0
  let newCap := Nat.max 8 (Nat.max (2 * oldCap) (len + add))
  have hge8 : 8 ≤ newCap := Nat.le_max_left _ _
  have hmax_le : Nat.max (2 * oldCap) (len + add) ≤ newCap := Nat.le_max_right _ _
  have h2old_le : 2 * oldCap ≤ newCap := Nat.le_trans (Nat.le_max_left _ _) hmax_le
  have hsum_le_cap : len + add ≤ newCap := Nat.le_trans (Nat.le_max_right _ _) hmax_le
  have hold_le_new : oldCap ≤ newCap := by omega
  have hold2_1g : 2 * oldCap ≤ 2 ^ 30 := by omega
  have hx1_tn : rb.x1.toNat = len := by
    rw [hx1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx2_tn : rb.x2.toNat = add := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum_tn : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 := by rw [hx1_tn, hx2_tn]; omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    rw [hx4, grow_cap_u8_grow_reg hold2_1g hsum_tn, hx1_tn, hx2_tn, hx3]
    obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hm_old : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = oldCap := by
      change 1 * _ = _; rw [hold_tn, Nat.one_mul]
    have hm_new : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
      change 1 * _ = _; rw [hcap_tn, Nat.one_mul]
    have ha1 : (1#64 : BitVec 64) = 1#64 ∨ (1#64 : BitVec 64) = 8#64 := Or.inl rfl
    have ha1_le : (1#64 : BitVec 64).toNat ≤ newCap := by change 1 ≤ newCap; omega
    have hfg := cli_finish_grow_pool_realloc_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm ((rb.sp - 64#64) + 8#64) oldPtr bs gid0 ma0 m0 paFloor
      saFloor oldCap newCap remPhys remSlots6400
    sym_call hfg
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame

private def decCap (n : Nat) : Nat := if n < 10 ^ 8 then 8 else 16
private def decPoolPhys (n : Nat) : Nat :=
  if n < 10 ^ 8 then poolAllocPhys 8 else poolAllocPhys 8 + poolAllocPhys 16
private def decPoolSlots6400 (n : Nat) : Nat :=
  if n < 10 ^ 8 then poolAllocSlots6400 8 else poolAllocSlots6400 8 + poolAllocSlots6400 16

private theorem decimalBytes_length_eq :
    ∀ (k n : Nat), 10 ^ k ≤ n → n < 10 ^ (k + 1) → (decimalBytes n).length = k + 1
  | 0, n, _, hlt => by rw [decimalBytes_le_nine (by omega)]; rfl
  | k + 1, n, hge, hlt => by
    have hgt9 : 9 < n := by have : 10 ≤ 10 ^ (k + 1) := Nat.le_self_pow (by omega) 10; omega
    rw [decimalBytes_gt_nine hgt9, List.length_append, List.length_singleton,
      decimalBytes_length_eq k (n / 10)
        (by rw [Nat.pow_succ] at hge; omega) (by rw [Nat.pow_succ] at hlt; omega)]

@[local simp] private theorem mov_w32_eq (id : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 id)) = BitVec.zeroExtend 64 id := by ext i hi; simp
@[local simp] private theorem zext_trunc_zext32 (id : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 id)) = BitVec.zeroExtend 64 id := by
  ext i hi; simp
@[local simp] private theorem movk_magic10 :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64)) =
    0xcccccccd#64 := rfl
@[local simp] private theorem ubfm_eq_true : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
@[local simp] private theorem umull_div10_bv (id : BitVec 32) :
    (BitVec.zeroExtend 64 id * 0xcccccccd#64) >>> 35 = BitVec.ofNat 64 (id.toNat / 10) := by
  have hn : id.toNat < 4294967296 := id.isLt
  have hz : (BitVec.zeroExtend 64 id).toNat = id.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega : id.toNat < 18446744073709551616)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, hz, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  change ((id.toNat * 3435973837) % 18446744073709551616) / 34359738368 =
    (id.toNat / 10) % 18446744073709551616
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem trunc8_zext64_32 (u : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 u) = BitVec.truncate 8 u := by ext i hi; simp
private theorem trunc8_trunc32 (u : BitVec 64) :
    BitVec.truncate 8 (BitVec.truncate 32 u) = BitVec.truncate 8 u := by ext i hi; simp
private theorem trunc8_orr64 (a b : BitVec 64) :
    BitVec.truncate 8 (a ||| b) = BitVec.truncate 8 a ||| BitVec.truncate 8 b := by ext i hi; simp
private theorem trunc8_sub32 (a b : BitVec 32) :
    BitVec.truncate 8 (a - b) = BitVec.truncate 8 a - BitVec.truncate 8 b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
private theorem trunc8_mul32 (a b : BitVec 32) :
    BitVec.truncate 8 (a * b) = BitVec.truncate 8 a * BitVec.truncate 8 b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32),
    BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, ← Nat.mul_mod]
private theorem trunc8_ofNat64 (n : Nat) :
    BitVec.truncate 8 (BitVec.ofNat 64 n) = BitVec.ofNat 8 n := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64)]
private theorem trunc8_id32 (id : BitVec 32) :
    BitVec.truncate 8 id = BitVec.ofNat 8 id.toNat := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
private theorem rem10_byte (n : Nat) :
    (BitVec.ofNat 8 n - BitVec.ofNat 8 (n / 10) * 10#8) ||| 0x30#8 = 0x30#8 ||| BitVec.ofNat 8 (n % 10) := by
  rw [BitVec.or_comm]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (256 - ((n / 10) % 256 * (10#8).toNat) % 256 + n % 256) % 256 = (n % 10) % 256
  have : (10#8 : BitVec 8).toNat = 10 := rfl; rw [this]; omega

private theorem decimal_strb_byte (id : BitVec 32) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (id - BitVec.truncate 32
        (if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true then
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35
        else if (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.SBFM) = true then
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))).sshiftRight 35
        else
          (BitVec.zeroExtend 64 id * BitVec.zeroExtend 64 (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 52429#64) &&& 18446744069414649855#64 ||| 3435921408#64))) >>> 35 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 29 - 1)) * BitVec.truncate 32 10#64) ||| 206158430256#64))) =
      0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10) := by
  simp only [ubfm_eq_true, ↓reduceIte, movk_magic10, umull_div10_bv, trunc8_zext64_32, trunc8_trunc32,
    trunc8_orr64, trunc8_sub32, trunc8_mul32, trunc8_ofNat64]
  rw [trunc8_id32 id, show (206158430256#8 : BitVec 8) = 0x30#8 from rfl, rem10_byte]

private def decimalDeserExactSpec (γ : GName) (pl : LinkPlacement) (k : Nat)
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 80 * (k + 1) + 128 + 4960
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1.truncate 32 = id ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      id.toNat < 10 ^ (k + 1) ∧ decPoolPhys id.toNat ≤ remPhys ∧
      decPoolSlots6400 id.toNat ≤ remSlots6400⌝ ∗
    ptsToUninit sretPtr 24 ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let n := id.toNat; let bs := decimalBytes n; let cap := decCap n
    ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
      MallocngBlock γ bufPtr cap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - decPoolPhys n) (remSlots6400 - decPoolSlots6400 n)

private theorem sp80_sret_bnd {sp : BitVec 64} (h80 : 80 ≤ sp.toNat) :
    ((sp - 80#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ ((sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 80#64).toNat = sp.toNat - 80 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 80 ≤ sp.toNat; exact h80)]; rfl
  have hadd : ((sp - 80#64) + 8#64).toNat = sp.toNat - 80 + 8 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 80 + 8) % 2 ^ 64 = sp.toNat - 80 + 8
    exact Nat.mod_eq_of_lt (by omega)
  omega

set_option maxHeartbeats 400000 in
private theorem decimal_deser_base_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
      (decimalDeserExactSpec γ pl 0 sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliDecimalAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have v_dr := hplP.no_veneers cliDecimalAtom.id 0xb8
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [decimalDeserExactSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hid10, hphys, hslots⟩ => ?_
  subst hx0
  have hn_lt10 : id.toNat < 10 := by simpa using hid10
  have hn_lt8 : id.toNat < 10 ^ 8 := by omega
  dsimp only [decCap, decPoolPhys, decPoolSlots6400] at hphys hslots ⊢
  simp only [hn_lt8, ↓reduceIte, decimalBytes_le_nine (by omega : id.toNat ≤ 9),
    List.length_singleton] at hphys hslots ⊢
  sym_stack_alloc 80
  have ⟨hs_bnd24, hs_bnd16⟩ := sp80_sret_bnd hsp_bound
  have hdr_call := cli_do_reserve_fresh_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm ((rb.sp - 80#64) + 8#64) 1#64
    gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400
  stack_frame split (rb.sp - 80#64) [8, 24, 16, 8, 8, 16]
  rw [ptsToUninit_add (addr := (rb.sp - 80#64) + 8#64) (m := 16) (n := 8) (by decide)]
  sym_steps; rw [hx1]; simp only [mov_w32_eq]; sym_branch hbls
  · sym_steps
    have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
    simp only [h1_64]
    rw [← ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 0#64 1#64]
    simp only [BitVec.add_assoc]
    have hcap8 : Nat.max 8 (0 + 1) = 8 := by decide
    have hpure_dr :
        (rb.sp - 80#64) + 8#64 = (rb.sp - 80#64) + 8#64 ∧
        (0#64 : BitVec 64) = BitVec.ofNat 64 0 ∧ (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧
        (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
        ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 0 + 1 ∧ Nat.max 8 (0 + 1) ≤ 2 ^ 30 ∧
        poolAllocPhys (Nat.max 8 (0 + 1)) ≤ remPhys ∧
        poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ remSlots6400 := by
      rw [hcap8]; exact ⟨rfl, rfl, rfl, rfl, rfl, hs_bnd16, by decide, by decide, hphys, hslots⟩
    sym_call hdr_call
    sym_open_inv as ⟨newPtr, hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
    simp only [hcap8] at hnp_va hnp_bnd ⊢
    have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 8#64 newPtr
    simp only [BitVec.add_assoc] at hp_pair
    sep_rw [Entails.of_eq hp_pair]
    rw [ptsToUninit_add (addr := newPtr) (m := 1) (n := 7) (by decide)]
    rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
    sym_steps; rw [decimal_strb_byte id, Nat.mod_eq_of_lt hn_lt10]
    refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) 8#64 newPtr 0#64
      (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 80#64); sym_stack_free
    simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 8#64 newPtr]
    sym_ret
    refine Entails.trans ?_ (bupd_intro _); sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ (by sep_cancel)
  · exfalso; simp only [BitVec.le_def] at hbls
    change decide (id.toNat ≤ 9) = false at hbls; rw [decide_eq_false_iff_not] at hbls; omega

set_option maxHeartbeats 400000 in
private theorem decimal_deser_step_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (k : Nat) (hk_le : k + 1 ≤ 9)
    (ih0 : ∀ sretPtr id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
        (decimalDeserExactSpec γ pl 0 sretPtr id gid0 ma0 m0 paF saF rp rs))
    (ih : ∀ sretPtr id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
        (decimalDeserExactSpec γ pl k sretPtr id gid0 ma0 m0 paF saF rp rs))
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
      (decimalDeserExactSpec γ pl (k + 1) sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  by_cases hid9 : id.toNat ≤ 9
  · refine AbiCallOk.conseq
      (spec := decimalDeserExactSpec γ pl 0 sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (by dsimp [decimalDeserExactSpec]; omega)
      (fun rb => by
        dsimp only [decimalDeserExactSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, _, h5, h6⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by omega, h5, h6⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) (ih0 sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
  · have hcode : ctx ⊢ CodeAtomLoaded cliDecimalAtom pl :=
      Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
    have v_dr := hplP.no_veneers cliDecimalAtom.id 0xb8
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [decimalDeserExactSpec]
    refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hid_pow, hphys, hslots⟩ => ?_
    subst hx0
    have hn_gt9 : 9 < id.toNat := by omega
    have hn_u32 : id.toNat < 2 ^ 32 := id.isLt
    have hq_lt : id.toNat / 10 < 10 ^ (k + 1) := by rw [Nat.pow_succ] at hid_pow; omega
    let qId : BitVec 32 := BitVec.ofNat 32 (id.toNat / 10)
    have hq_nat : qId.toNat = id.toNat / 10 := by
      dsimp [qId]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hphys_q : decPoolPhys qId.toNat ≤ remPhys := by
      rw [hq_nat]; dsimp [decPoolPhys] at hphys ⊢; split <;> split at hphys <;> omega
    have hslots_q : decPoolSlots6400 qId.toNat ≤ remSlots6400 := by
      rw [hq_nat]; dsimp [decPoolSlots6400] at hslots ⊢; split <;> split at hslots <;> omega
    sym_stack_alloc 80
    have ⟨hs_bnd24, hs_bnd16⟩ := sp80_sret_bnd hsp_bound
    stack_frame split (rb.sp - 80#64) [8, 24, 16, 8, 8, 16]
    sym_steps; rw [hx1]; simp only [mov_w32_eq]; sym_branch hbls
    · exfalso; simp only [BitVec.le_def, decide_eq_true_eq] at hbls; change id.toNat ≤ 9 at hbls; omega
    · sym_step; sym_step; sym_step; sym_step; sym_step
      conv in (if (Arm64.BitfieldOp.UBFM == _) = true then _ else _) => simp
      sym_step; simp only [BitVec.add_zero]
      refine reaches_inspect_regs fun rbCall hrbCall => ?_
      have hsp_call : rbCall.sp = rb.sp - 80#64 := by rw [hrbCall]
      have hsp_al_call : rbCall.sp.toNat % 16 = 0 := by
        rw [hsp_call, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
        change (rb.sp.toNat - 80) % 16 = 0; omega
      let remStack := 80 * (k + 1) + 128 + 4960
      let R_frame : SepProp :=
        ctx ∗ ptsToUninit (rb.sp - 80#64) 8 ∗
        ptsTo ((rb.sp - 80#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 80#64) + 48#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 80#64) + 56#64) 8 ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit rb.x0 24
      have hih := ((ih ((rb.sp - 80#64) + 8#64) qId gid0 ma0 m0 paFloor saFloor remPhys
        remSlots6400).frame R_frame) rbCall remStack hsp_al_call (Nat.le_refl _)
      dsimp only [AbiSpec.frame, decimalDeserExactSpec] at hih
      have hx0_c : rbCall.x0 = (rb.sp - 80#64) + 8#64 := by rw [hrbCall]
      have hx1_c : rbCall.x1.truncate 32 = qId := by
        rw [hrbCall]; dsimp only [qId]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
      have hpre_true :
          (⌜rbCall.x0 = (rb.sp - 80#64) + 8#64 ∧ rbCall.x1.truncate 32 = qId ∧
            ((rb.sp - 80#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ qId.toNat < 10 ^ (k + 1) ∧
            decPoolPhys qId.toNat ≤ remPhys ∧ decPoolSlots6400 qId.toNat ≤ remSlots6400⌝ : SepProp) = ⌜True⌝ :=
        congrArg Carbon.pure (propext ⟨fun _ => trivial, fun _ =>
          ⟨hx0_c, hx1_c, hs_bnd24, by rw [hq_nat]; exact hq_lt, hphys_q, hslots_q⟩⟩)
      rw [hpre_true, hsp_call] at hih
      refine Reaches.mono_pre (by
        rw [show 80 * (k + 1 + 1) + 128 + 4960 - 80 = remStack by dsimp [remStack]; omega]
        dsimp only [R_frame]; sep_frame) (Reaches.bind_at hih ?_)
      have hx30_c : rbCall.x30 = pl.atomAddr cliDecimalAtom.id + 60#64 := by rw [hrbCall]
      rw [hx30_c]
      sym_open_inv as ⟨rb1, bufPtr, hcs1, hbp_ne, hbp_bnd⟩
      rw [hq_nat] at hbp_bnd ⊢
      have hr1 : rb1 = { rb1 with
          sp := rb.sp - 80#64, x19 := rb.x0, x20 := BitVec.zeroExtend 64 id,
          x22 := rb.x22, x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
          x26 := rb.x26, x27 := rb.x27, x28 := rb.x28, x29 := (rb.sp - 80#64) + 32#64 } := by
        obtain ⟨h19, h20, h22, h23, h24, h25, h26, h27, h28, h29⟩ :
            rbCall.x19 = rb.x0 ∧ rbCall.x20 = BitVec.zeroExtend 64 id ∧ rbCall.x22 = rb.x22 ∧
            rbCall.x23 = rb.x23 ∧ rbCall.x24 = rb.x24 ∧ rbCall.x25 = rb.x25 ∧ rbCall.x26 = rb.x26 ∧
            rbCall.x27 = rb.x27 ∧ rbCall.x28 = rb.x28 ∧ rbCall.x29 = (rb.sp - 80#64) + 32#64 := by
          rw [hrbCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        cases rb1; cases hcs1; dsimp only at *; subst_vars; rfl
      rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
      dsimp only [R_frame]
      let bs0 := decimalBytes (id.toNat / 10)
      have hbs0_le10 : bs0.length ≤ 10 := decimalBytes_length_le_of_lt_pow10 9 _ (by omega)
      have hdig_eq : decimalBytes id.toNat = bs0 ++ [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)] :=
        decimalBytes_gt_nine hn_gt9
      by_cases hgrow : 10 ^ 8 ≤ id.toNat ∧ id.toNat < 10 ^ 9
      · have hq_lt8 : id.toNat / 10 < 10 ^ 8 := by omega
        have hq_ge7 : 10 ^ 7 ≤ id.toNat / 10 := by omega
        have hbs0_len8 : (decimalBytes (id.toNat / 10)).length = 8 :=
          decimalBytes_length_eq 7 _ hq_ge7 hq_lt8
        have hn_nlt8 : ¬(id.toNat < 10 ^ 8) := by omega
        dsimp only [bs0, decCap, decPoolPhys, decPoolSlots6400] at hbp_bnd hphys hslots hdig_eq ⊢
        simp only [hq_lt8, hn_nlt8, hbs0_len8, ↓reduceIte] at hbp_bnd hphys hslots ⊢
        sym_steps
        have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        simp only [h1_64, BitVec.add_assoc]
        have hdr_grow := cli_do_reserve_grow_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr
          rand16 secureByte γ hplP hctxP hrt hm ((rb.sp - 80#64) + 8#64) bufPtr 8 bs0
          gid0 ma0 m0 paFloor saFloor 8 1 (remPhys - poolAllocPhys 8) (remSlots6400 - poolAllocSlots6400 8)
        have hcap16 : Nat.max 8 (Nat.max (2 * 8) (8 + 1)) = 16 := by decide
        have hpure_dr :
            (rb.sp - 80#64) + 8#64 = (rb.sp - 80#64) + 8#64 ∧
            (8#64 : BitVec 64) = BitVec.ofNat 64 8 ∧ (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧
            (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
            ((rb.sp - 80#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 8 ∧ bufPtr ≠ 0#64 ∧
            bs0.length ≤ 8 ∧ 8 < 8 + 1 ∧ Nat.max 8 (Nat.max (2 * 8) (8 + 1)) ≤ 2 ^ 30 ∧
            poolAllocPhys (Nat.max 8 (Nat.max (2 * 8) (8 + 1))) ≤ remPhys - poolAllocPhys 8 ∧
            poolAllocSlots6400 (Nat.max 8 (Nat.max (2 * 8) (8 + 1))) ≤
              remSlots6400 - poolAllocSlots6400 8 := by
          dsimp only [bs0]; rw [hcap16, hbs0_len8]
          exact ⟨rfl, rfl, rfl, rfl, rfl, hs_bnd16, by decide, hbp_ne, by decide, by decide,
            by decide, by omega, by omega⟩
        rw [show ptsToUninit (bufPtr + 8#64) (8 - 8) =
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs0.length) (8 - bs0.length) by dsimp [bs0]; rw [hbs0_len8]]
        dsimp only [bs0, remStack] at hdr_grow ⊢; sym_call hdr_grow
        sym_open_inv as ⟨newPtr, hnp_ne, hnp_al, hnp_va, hnp_bnd⟩
        simp only [hcap16, hbs0_len8] at hnp_va hnp_bnd ⊢
        have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) 16#64 newPtr
        simp only [BitVec.add_assoc] at hp_pair; sep_rw [Entails.of_eq hp_pair]
        rw [ptsToUninit_add (addr := newPtr + 8#64) (m := 1) (n := 7) (by decide)]
        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
        sym_steps; rw [decimal_strb_byte id]
        refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) 16#64 newPtr 8#64
          (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
        stack_frame join (rb.sp - 80#64); sym_stack_free
        simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 16#64 newPtr]
        have hjoin_bs :
            (ptsTo newPtr .full (decimalBytes (id.toNat / 10)) ∗
              ptsTo (newPtr + 8#64) .full [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
              ptsTo newPtr .full (decimalBytes id.toNat) := by
          rw [hdig_eq, ptsTo_append (by simp [hbs0_len8]), hbs0_len8]
        sep_rw [Entails.of_eq hjoin_bs]
        have hlen9 : (decimalBytes id.toNat).length = 9 := by simp [hdig_eq, hbs0_len8]
        rw [hlen9]
        rw [show remPhys - poolAllocPhys 8 - poolAllocPhys 16 =
              remPhys - (poolAllocPhys 8 + poolAllocPhys 16) by omega,
            show remSlots6400 - poolAllocSlots6400 8 - poolAllocSlots6400 16 =
              remSlots6400 - (poolAllocSlots6400 8 + poolAllocSlots6400 16) by omega]
        have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hcs1
        rw [hrbCall] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8', hd9', hd10', hd11', hd12', hd13', hd14', hd15'⟩ :=
          (‹Carbon.CalleeSavedPreserved _ _› : Carbon.CalleeSavedPreserved _ _)
        have _ := hd8'.trans hd8; have _ := hd9'.trans hd9; have _ := hd10'.trans hd10; have _ := hd11'.trans hd11
        have _ := hd12'.trans hd12; have _ := hd13'.trans hd13; have _ := hd14'.trans hd14; have _ := hd15'.trans hd15
        sym_ret
        refine Entails.trans ?_ (bupd_intro _); sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        exact pure_sepConj_intro_left ⟨hnp_ne, by omega⟩ (by sep_cancel)
      · have hcap_eq : decCap (id.toNat / 10) = decCap id.toNat ∧
            decPoolPhys (id.toNat / 10) = decPoolPhys id.toNat ∧
            decPoolSlots6400 (id.toNat / 10) = decPoolSlots6400 id.toNat ∧
            bs0.length + 1 ≤ decCap (id.toNat / 10) := by
          by_cases hlt8 : id.toNat < 10 ^ 8
          · have hq8 : id.toNat / 10 < 10 ^ 8 := by omega
            have hle7 : bs0.length ≤ 7 := decimalBytes_length_le_of_lt_pow10 6 _ (by omega)
            dsimp only [decCap, decPoolPhys, decPoolSlots6400]; simp only [hlt8, hq8, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, by omega⟩
          · have hnq8 : ¬(id.toNat / 10 < 10 ^ 8) := by omega
            have hle9 : bs0.length ≤ 9 := decimalBytes_length_le_of_lt_pow10 8 _ (by omega)
            dsimp only [decCap, decPoolPhys, decPoolSlots6400]; simp only [hlt8, hnq8, ↓reduceIte]
            exact ⟨trivial, trivial, trivial, by omega⟩
        rcases hcap_eq with ⟨hc_eq, hp_eq, hs_eq, hbs0_lt_cap⟩
        rw [hc_eq] at hbp_bnd hbs0_lt_cap ⊢; rw [hp_eq, hs_eq]
        have hcap_8_16 : decCap id.toNat = 8 ∨ decCap id.toNat = 16 := by
          dsimp [decCap]; split <;> omega
        dsimp only [bs0] at hbs0_le10 hbs0_lt_cap hdig_eq ⊢
        generalize hce : decCap id.toNat = capN at hcap_8_16 hbp_bnd hbs0_lt_cap ⊢
        sym_steps; sym_branch hbeq
        · exfalso; simp only [beq_iff_eq] at hbeq
          have ht := congrArg BitVec.toNat hbeq; simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by omega : capN < 18446744073709551616),
            Nat.mod_eq_of_lt (by omega : _ < 18446744073709551616)] at ht; omega
        · have hp_pair := ptsToU64_pair_eq ((rb.sp - 80#64) + 8#64) (BitVec.ofNat 64 capN) bufPtr
          simp only [BitVec.add_assoc] at hp_pair ⊢; sep_rw [Entails.of_eq hp_pair]
          rw [show capN - (decimalBytes (id.toNat / 10)).length =
              1 + (capN - ((decimalBytes (id.toNat / 10)).length + 1)) by omega,
            ptsToUninit_add (addr := bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
              (m := 1) (by omega)]
          rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
          sym_steps; rw [decimal_strb_byte id]
          refine reaches_forget_sret24 ((rb.sp - 80#64) + 8#64) (BitVec.ofNat 64 capN) bufPtr
            (BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length)
            (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
          dsimp only [remStack]; stack_frame join (rb.sp - 80#64); sym_stack_free
          simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 capN) bufPtr]
          have hjoin_bs :
              (ptsTo bufPtr .full (decimalBytes (id.toNat / 10)) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length) .full
                  [0x30#8 ||| BitVec.ofNat 8 (id.toNat % 10)]) =
                ptsTo bufPtr .full (decimalBytes id.toNat) := by
            rw [hdig_eq, ptsTo_append (by simp; omega)]
          sep_rw [Entails.of_eq hjoin_bs]
          have hlen_succ : (decimalBytes id.toNat).length = (decimalBytes (id.toNat / 10)).length + 1 := by
            simp [hdig_eq]
          have hbv_succ : BitVec.ofNat 64 (decimalBytes (id.toNat / 10)).length + 1#64 =
              BitVec.ofNat 64 (decimalBytes id.toNat).length := by
            rw [hlen_succ]; bv_omega
          rw [hbv_succ, hlen_succ]
          have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := hcs1
          rw [hrbCall] at hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
          sym_ret; refine Entails.trans ?_ (bupd_intro _); sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ bufPtr)
          exact pure_sepConj_intro_left ⟨hbp_ne, by omega⟩ (by sep_cancel)

private theorem decimal_deser_bounded_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (k : Nat) (hk_le : k ≤ 9) :
    ∀ sretPtr id gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
        (decimalDeserExactSpec γ pl k sretPtr id gid0 ma0 m0 paF saF rp rs) := by
  induction k with
  | zero =>
    intro s i g ma m pf sf rp rs
    exact decimal_deser_base_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm s i g ma m pf sf rp rs
  | succ j ih =>
    intro s i g ma m pf sf rp rs
    exact decimal_deser_step_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm j hk_le
      (fun s i g ma m pf sf rp rs =>
        decimal_deser_base_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          hplP hctxP hrt hm s i g ma m pf sf rp rs)
      (ih (by omega)) s i g ma m pf sf rp rs

private theorem decimalBytes_eq_extDeps (n : Nat) :
    decimalBytes n = LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes, LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes]
    split
    · rfl
    · rw [ih (m / 10) (by omega)]

/-- Pooled `stores::decimal` contract on `DeserHeap0`. -/
theorem decimal_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr : BitVec 64) (id : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDecimalAtom.id) ctx
      (decimalDeserSpec γ pl sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplS; have _ := hctxS
  by_cases hsret24 : sretPtr.toNat + 24 ≤ 2 ^ 64
  · have hp_le : decPoolPhys id.toNat ≤ DECIMAL_POOL_PHYS := by
      dsimp [decPoolPhys, DECIMAL_POOL_PHYS, poolAllocPhys]; split <;> decide
    have hs_le : decPoolSlots6400 id.toNat ≤ DECIMAL_POOL_SLOTS6400 := by
      dsimp [decPoolSlots6400, DECIMAL_POOL_SLOTS6400, poolAllocSlots6400]; split <;> decide
    refine AbiCallOk.conseq
      (spec := decimalDeserExactSpec γ pl 9 sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (by dsimp [decimalDeserExactSpec, decimalDeserSpec]; omega)
      (fun rb => by
        dsimp only [decimalDeserSpec, decimalDeserExactSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3, hp, hs⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h3, by have := id.isLt; omega, by omega, by omega⟩ Entails.rfl)
      (fun _ _ => ?_)
      (decimal_deser_bounded_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        hplP hctxP hrt hm 9 (by decide) sretPtr id gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    dsimp only [decimalDeserExactSpec, decimalDeserSpec, RustVecU8Own]
    rw [← decimalBytes_eq_extDeps id.toNat]
    refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hbp_ne, hbp_bnd⟩ => ?_
    have hlen_le : (decimalBytes id.toNat).length ≤ decCap id.toNat := by
      by_cases h8 : id.toNat < 10 ^ 8
      · have := decimalBytes_length_le_of_lt_pow10 7 id.toNat h8
        dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
      · have := decimalBytes_length_le_of_lt_pow10 9 id.toNat (by have := id.isLt; omega)
        dsimp only [decCap]; simp only [h8, ↓reduceIte]; omega
    have hc_pos : decCap id.toNat ≠ 0 := by dsimp [decCap]; split <;> decide
    have hc_63 : decCap id.toNat < 2 ^ 63 := by dsimp [decCap]; split <;> decide
    have hhm : DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - decPoolPhys id.toNat) (remSlots6400 - decPoolSlots6400 id.toNat) ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - DECIMAL_POOL_PHYS) (remSlots6400 - DECIMAL_POOL_SLOTS6400) :=
      deserHeap0_mono γ pl (by omega) (by omega)
    sep_rw [hhm]; sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ (decCap id.toNat))
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [hc_pos, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hsret24, hlen_le, hc_63, hbp_ne, hbp_bnd⟩ (by sep_cancel)
  · apply AbiCallOk.of_exact_stack; intro rb _hsp
    dsimp only [decimalDeserSpec]; exact reaches_pull_pure_4 fun ⟨_, _, hs, _, _⟩ => (hsret24 hs).elim

private abbrev PathDeserStackProp (rb : MachineRegs) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8)) : SepProp :=
  StackBelow (rb.sp - 112#64) (240 + 4960 - 112) ∗ ptsToUninit (rb.sp - 112#64) 8 ∗
  ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo ((rb.sp - 112#64) + 48#64) .full (leBytes64 rb.x25) ∗ ptsToUninit ((rb.sp - 112#64) + 56#64) 8 ∗
  ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
  ptsToUninit rb.x0 24 ∗ ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes

private abbrev PathDeserPostProp (γ : GName) (pl : LinkPlacement) (rb : MachineRegs)
    (dqDir dqName : Dfrac) (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb.sp (240 + 4960) ∗
      (RustVecU8Own (MallocngBlock γ) rb.x0 .full (pathBytes dirBytes nameBytes) ∗
        ptsTo rb.x1 dqDir dirBytes ∗ ptsTo rb.x3 dqName nameBytes ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - pathPoolPhys dirBytes.length nameBytes.length)
          (remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length))

set_option maxHeartbeats 400000 in
private theorem path_deser_join98_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb : MachineRegs) (dqDir dqName : Dfrac) (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hname_bnd : rb.x3.toNat + nameBytes.length ≤ 2 ^ 64)
    (htot8192 : dirBytes.length + 1 + nameBytes.length ≤ 8192)
    (hphys : pathPoolPhys dirBytes.length nameBytes.length ≤ remPhys)
    (hslots : pathPoolSlots6400 dirBytes.length nameBytes.length ≤ remSlots6400)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (rb1 : MachineRegs) (ptr1 : BitVec 64)
    (hsp1 : rb1.sp = rb.sp - 112#64) (hx19_1 : rb1.x19 = rb.x0)
    (hx20_1 : rb1.x20 = BitVec.ofNat 64 nameBytes.length) (hx21_1 : rb1.x21 = rb.x3)
    (hx29_1 : rb1.x29 = (rb.sp - 112#64) + 32#64) (hsav1 : SavedHigh rb rb1)
    (hp1_ne : ptr1 ≠ 0#64) (hp1_bnd : ptr1.toNat + Nat.max 8 (2 * dirBytes.length) ≤ 2 ^ 64) :
    let cap1 := Nat.max 8 (2 * dirBytes.length)
    Reaches onExit (pl.atomAddr cliPathAtom.id + 0x98#64)
      (ctx ∗ regsOwn rb1 ∗ PathDeserStackProp rb dqDir dqName dirBytes nameBytes ∗
        ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr1 ∗
        ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 dirBytes.length) ∗
        ptsTo ptr1 .full dirBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 dirBytes.length) (cap1 - dirBytes.length) ∗
        MallocngBlock γ ptr1 cap1 ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys dirBytes.length - poolAllocPhys cap1)
          (remSlots6400 - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 cap1))
      (PathDeserPostProp γ pl rb dqDir dqName dirBytes nameBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  intro cap1
  have hcode : ctx ⊢ CodeAtomLoaded cliPathAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have vd0 := hplP.no_veneers cliPathAtom.id 0xd0
  have v118 := hplP.no_veneers cliPathAtom.id 0x118
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hcap1_ge : dirBytes.length + 1 ≤ cap1 := by dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  have hcap1_8 : 8 ≤ cap1 := by dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  have hcap1_le : cap1 ≤ 16384 := by dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  have hplen : (pathBytes dirBytes nameBytes).length = dirBytes.length + 1 + nameBytes.length := by
    dsimp [pathBytes]; simp; omega
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  let PathStack := PathDeserStackProp rb dqDir dqName dirBytes nameBytes
  let PathPost := PathDeserPostProp γ pl rb dqDir dqName dirBytes nameBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  change Reaches onExit _ (ctx ∗ regsOwn rb1 ∗ PathStack ∗ _) PathPost
  have hr1 : rb1 = { rb1 with
      sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
      x21 := rb.x3, x29 := (rb.sp - 112#64) + 32#64 } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx21_1 hx29_1; rfl
  rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]; dsimp only [PathStack, PathDeserStackProp]
  have hp_pair16 := ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 dirBytes.length)
  simp only [BitVec.add_assoc] at hp_pair16; sep_rw [Entails.of_eq hp_pair16]
  rw [show cap1 - dirBytes.length = 1 + (cap1 - (dirBytes.length + 1)) by omega,
      ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 dirBytes.length) (m := 1) (by omega)]
  sym_steps; rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 47#64)) = 0x2f#8 from rfl]
  sep_rw [Entails.of_eq (show (ptsTo ptr1 .full dirBytes ∗ ptsTo (ptr1 + BitVec.ofNat 64 dirBytes.length) .full [0x2f#8]) =
    ptsTo ptr1 .full (dirBytes ++ [0x2f#8]) by rw [ptsTo_append (by simp; omega)])]
  have hlen1_bv : BitVec.ofNat 64 dirBytes.length + 1#64 = BitVec.ofNat 64 (dirBytes.length + 1) := by
    bv_omega
  have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (dirBytes.length + 1) =
    BitVec.ofNat 64 (cap1 - (dirBytes.length + 1)) := by bv_omega
  rw [show (ptr1 + BitVec.ofNat 64 dirBytes.length) + 1#64 = ptr1 + BitVec.ofNat 64 (dirBytes.length + 1) by
    rw [BitVec.add_assoc, hlen1_bv]]
  try rw [hlen1_bv]
  rw [hrem_bv]
  have htot_bv : BitVec.ofNat 64 (dirBytes.length + 1) + BitVec.ofNat 64 nameBytes.length =
      BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length := by
    rw [hplen]; bv_omega
  have h_store_d4 : ∀ (rb3 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
      rb3.sp = rb.sp - 112#64 → rb3.x19 = rb.x0 → rb3.x20 = BitVec.ofNat 64 nameBytes.length →
      rb3.x22 = BitVec.ofNat 64 (dirBytes.length + 1) → rb3.x29 = (rb.sp - 112#64) + 32#64 →
      SavedHigh rb rb3 → dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
      ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr cliPathAtom.id + 0xd4#64)
        (ctx ∗ regsOwn rb3 ∗ PathStack ∗
          ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
          ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
          ptsTo ptr2 .full (pathBytes dirBytes nameBytes) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length)
            (cap2 - (pathBytes dirBytes nameBytes).length) ∗
          MallocngBlock γ ptr2 cap2 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pathPoolPhys dirBytes.length nameBytes.length)
            (remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length)) PathPost := by
    intro rb3 cap2 ptr2 hsp3 hx19_3 hx20_3 hx22_3 hx29_3 hsav3 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    have hr3 : rb3 = { rb3 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
        x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
      cases rb3; subst hsp3 hx19_3 hx20_3 hx22_3 hx29_3; rfl
    rw [show regsOwn rb3 = regsOwn _ from congrArg regsOwn hr3]
    dsimp only [PathStack, PathDeserStackProp, PathPost, PathDeserPostProp]
    have hp_q := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2
    simp only [BitVec.add_assoc] at hp_q; sep_rw [Entails.of_eq hp_q]
    rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]; sym_steps
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 cap2) ptr2]
    refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 8#64) _ _ _ (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
    stack_frame join (rb.sp - 112#64); sym_stack_free
    simp only [le128_append64]; rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap2) ptr2, htot_bv]
    rcases hsav3 with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
    sym_ret; refine Entails.trans ?_ (bupd_intro _); sep_cancel
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ cap2); refine Entails.trans ?_ (sepExists_intro _ ptr2)
    simp only [show cap2 ≠ 0 by omega, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp2_ne, hp2_bnd⟩ (by sep_cancel)
  have h_copy_c0 : ∀ (rb2 : MachineRegs) (cap2 : Nat) (ptr2 : BitVec 64),
      nameBytes.length ≠ 0 → rb2.sp = rb.sp - 112#64 → rb2.x19 = rb.x0 →
      rb2.x20 = BitVec.ofNat 64 nameBytes.length → rb2.x21 = rb.x3 →
      rb2.x22 = BitVec.ofNat 64 (dirBytes.length + 1) → rb2.x29 = (rb.sp - 112#64) + 32#64 →
      SavedHigh rb rb2 → dirBytes.length + 1 + nameBytes.length ≤ cap2 → 8 ≤ cap2 → cap2 ≤ 32768 →
      ptr2 ≠ 0#64 → ptr2.toNat + cap2 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr cliPathAtom.id + 0xc0#64)
        (ctx ∗ regsOwn rb2 ∗ PathStack ∗
          ptsToU64 ((rb.sp - 112#64) + 8#64) .full (BitVec.ofNat 64 cap2) ∗
          ptsToU64 ((rb.sp - 112#64) + 16#64) .full ptr2 ∗
          ptsToU64 ((rb.sp - 112#64) + 24#64) .full (BitVec.ofNat 64 (dirBytes.length + 1)) ∗
          ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
          ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (cap2 - (dirBytes.length + 1)) ∗
          MallocngBlock γ ptr2 cap2 ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - pathPoolPhys dirBytes.length nameBytes.length)
            (remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length)) PathPost := by
    intro rb2 cap2 ptr2 _hnm0 hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2 hsav2 hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd
    have hr2 : rb2 = { rb2 with
        sp := rb.sp - 112#64, x19 := rb.x0, x20 := BitVec.ofNat 64 nameBytes.length,
        x21 := rb.x3, x22 := BitVec.ofNat 64 (dirBytes.length + 1), x29 := (rb.sp - 112#64) + 32#64 } := by
      cases rb2; subst hsp2 hx19_2 hx20_2 hx21_2 hx22_2 hx29_2; rfl
    rw [show regsOwn rb2 = regsOwn _ from congrArg regsOwn hr2]; dsimp only [PathStack, PathDeserStackProp]
    have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show cap2 - (dirBytes.length + 1) = nameBytes.length + (cap2 - (pathBytes dirBytes nameBytes).length) by omega,
        ptsToUninit_add (addr := ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (m := nameBytes.length) (by omega)]
    sym_steps
    have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqName nameBytes) :=
      AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqName nameBytes hplP.sym_memcpy)
    have hmc_pure : nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat ∧
        (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)).toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 ∧
        rb.x3.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
      rw [hnm_nat]; exact ⟨rfl, by bv_omega, hname_bnd⟩
    rw [show ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) nameBytes.length =
        ptsToUninit (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) (BitVec.ofNat 64 nameBytes.length).toNat by rw [hnm_nat]]
    sym_call hmc
    have hsav3 := savedHigh_of_cs hsav2 ‹CalleeSavedPreserved _ _›
    have hjoin_pb : (ptsTo ptr2 .full (dirBytes ++ [0x2f#8]) ∗
        ptsTo (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) .full nameBytes) =
        ptsTo ptr2 .full (pathBytes dirBytes nameBytes) := by
      dsimp only [pathBytes]; conv_rhs => rw [ptsTo_append (by simp; omega), List.length_append, List.length_singleton]
    rw [show (ptr2 + BitVec.ofNat 64 (dirBytes.length + 1)) + BitVec.ofNat 64 nameBytes.length =
        ptr2 + BitVec.ofNat 64 (pathBytes dirBytes nameBytes).length by rw [BitVec.add_assoc, htot_bv]]
    refine reaches_inspect_regs fun rb3 hrb3 => ?_
    refine Reaches.mono_pre ?_
      (h_store_d4 rb3 cap2 ptr2 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
        (by rw [hrb3]; exact hsav3.step) hc2_ge hc2_8 hc2_le hp2_ne hp2_bnd)
    dsimp only [PathStack, PathDeserStackProp]; sep_rw [Entails.of_eq hjoin_pb]; sep_perm
  sym_branch hbhi
  · sym_steps
    have hgt : cap1 - (dirBytes.length + 1) < nameBytes.length := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nameBytes.length < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : cap1 - (dirBytes.length + 1) < 18446744073709551616),
        decide_eq_true_eq] at hbhi; omega
    have hnot_le : ¬ (dirBytes.length + 1 + nameBytes.length ≤ cap1) := by omega
    let cap2 := Nat.max 8 (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length))
    have hcap2_eq : cap2 = Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length) := by
      dsimp [cap2]; simp only [Nat.max_def]; repeat (first | split | omega)
    have hcap2_8 : 8 ≤ cap2 := by dsimp [cap2]; simp only [Nat.max_def]; repeat (first | split | omega)
    have hcap2_req : dirBytes.length + 1 + nameBytes.length ≤ cap2 := by
      dsimp [cap2]; simp only [Nat.max_def]; repeat (first | split | omega)
    have hcap2_le32 : cap2 ≤ 32768 := by dsimp [cap2]; simp only [Nat.max_def]; repeat (first | split | omega)
    have hpp_eq : pathPoolPhys dirBytes.length nameBytes.length =
        poolAllocPhys dirBytes.length + poolAllocPhys cap1 + poolAllocPhys cap2 := by
      dsimp only [pathPoolPhys]
      change poolAllocPhys dirBytes.length + poolAllocPhys cap1 +
          (if dirBytes.length + 1 + nameBytes.length ≤ cap1 then 0
           else poolAllocPhys (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length))) = _
      simp only [hnot_le, ↓reduceIte, ← hcap2_eq]
    have hps_eq : pathPoolSlots6400 dirBytes.length nameBytes.length =
        poolAllocSlots6400 dirBytes.length + poolAllocSlots6400 cap1 + poolAllocSlots6400 cap2 := by
      dsimp only [pathPoolSlots6400]
      change poolAllocSlots6400 dirBytes.length + poolAllocSlots6400 cap1 +
          (if dirBytes.length + 1 + nameBytes.length ≤ cap1 then 0
           else poolAllocSlots6400 (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length))) = _
      simp only [hnot_le, ↓reduceIte, ← hcap2_eq]
    have hdr_g := cli_do_reserve_grow_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplP hctxP hrt hm ((rb.sp - 112#64) + 8#64) ptr1 cap1 (dirBytes ++ [0x2f#8])
      gid0 ma0 m0 paFloor saFloor (dirBytes.length + 1) nameBytes.length
      (remPhys - poolAllocPhys dirBytes.length - poolAllocPhys cap1)
      (remSlots6400 - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 cap1)
    have hpure_dr :
        (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧
        BitVec.ofNat 64 (dirBytes.length + 1) = BitVec.ofNat 64 (dirBytes.length + 1) ∧
        BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
        (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
        ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ cap1 ∧ ptr1 ≠ 0#64 ∧
        (dirBytes ++ [0x2f#8]).length ≤ cap1 ∧ cap1 < dirBytes.length + 1 + nameBytes.length ∧
        Nat.max 8 (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length)) ≤ 2 ^ 30 ∧
        poolAllocPhys (Nat.max 8 (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length))) ≤
          remPhys - poolAllocPhys dirBytes.length - poolAllocPhys cap1 ∧
        poolAllocSlots6400 (Nat.max 8 (Nat.max (2 * cap1) (dirBytes.length + 1 + nameBytes.length))) ≤
          remSlots6400 - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 cap1 :=
      ⟨rfl, rfl, rfl, rfl, rfl, hs8_16, by omega, hp1_ne, by simp; omega, by omega,
        by change cap2 ≤ 2 ^ 30; omega,
        by change poolAllocPhys cap2 ≤ _; omega,
        by change poolAllocSlots6400 cap2 ≤ _; omega⟩
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1))]
    simp only [BitVec.add_assoc]
    sym_call hdr_g
    have hsav_g := savedHigh_of_cs hsav1 ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨ptr2, hp2_ne, _, _, hp2_bnd⟩
    have hrem_p : remPhys - poolAllocPhys dirBytes.length - poolAllocPhys cap1 - poolAllocPhys cap2 =
        remPhys - pathPoolPhys dirBytes.length nameBytes.length := by rw [hpp_eq]; omega
    have hrem_s : remSlots6400 - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 cap1 - poolAllocSlots6400 cap2 =
        remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length := by rw [hps_eq]; omega
    rw [hrem_p, hrem_s]
    sym_step; sym_step
    refine reaches_inspect_regs fun rb2 hrb2 => ?_
    refine Reaches.mono_pre ?_
      (h_copy_c0 rb2 cap2 ptr2 (by omega) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
        (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav_g.step) hcap2_req hcap2_8 hcap2_le32 hp2_ne hp2_bnd)
    dsimp only [PathStack, PathDeserStackProp, ptsToU64]
    rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
    sep_perm
  · have hle_nm : nameBytes.length ≤ cap1 - (dirBytes.length + 1) := by
      simp only [BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nameBytes.length < 18446744073709551616),
        Nat.mod_eq_of_lt (by omega : cap1 - (dirBytes.length + 1) < 18446744073709551616),
        decide_eq_false_iff_not] at hbhi; omega
    have hle_c1 : dirBytes.length + 1 + nameBytes.length ≤ cap1 := by omega
    have hrem_p : remPhys - poolAllocPhys dirBytes.length - poolAllocPhys cap1 =
        remPhys - pathPoolPhys dirBytes.length nameBytes.length := by
      have hpp_eq : pathPoolPhys dirBytes.length nameBytes.length =
          poolAllocPhys dirBytes.length + poolAllocPhys cap1 := by
        dsimp only [pathPoolPhys]
        change poolAllocPhys dirBytes.length + poolAllocPhys cap1 +
            (if dirBytes.length + 1 + nameBytes.length ≤ cap1 then 0 else _) = _
        simp only [hle_c1, ↓reduceIte, Nat.add_zero]
      rw [hpp_eq]; omega
    have hrem_s : remSlots6400 - poolAllocSlots6400 dirBytes.length - poolAllocSlots6400 cap1 =
        remSlots6400 - pathPoolSlots6400 dirBytes.length nameBytes.length := by
      have hps_eq : pathPoolSlots6400 dirBytes.length nameBytes.length =
          poolAllocSlots6400 dirBytes.length + poolAllocSlots6400 cap1 := by
        dsimp only [pathPoolSlots6400]
        change poolAllocSlots6400 dirBytes.length + poolAllocSlots6400 cap1 +
            (if dirBytes.length + 1 + nameBytes.length ≤ cap1 then 0 else _) = _
        simp only [hle_c1, ↓reduceIte, Nat.add_zero]
      rw [hps_eq]; omega
    rw [hrem_p, hrem_s]
    rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 16#64) ptr1 (BitVec.ofNat 64 (dirBytes.length + 1))]
    simp only [BitVec.add_assoc]
    by_cases hnm0 : nameBytes.length = 0
    · have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0
      sym_branch hcbz
      · have hp_eq : pathBytes dirBytes nameBytes = dirBytes ++ [0x2f#8] := by
          subst hnm_nil; dsimp [pathBytes]; rw [List.append_nil]
        refine reaches_inspect_regs fun rb3 hrb3 => ?_
        refine Reaches.mono_pre ?_
          (h_store_d4 rb3 cap1 ptr1 (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
            (by rw [hrb3]; exact hsav1.step) hle_c1 hcap1_8 (by omega) hp1_ne hp1_bnd)
        dsimp only [PathStack, PathDeserStackProp, ptsToU64]; rw [hp_eq]
        rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
        simp only [List.length_append, List.length_singleton]
        sep_perm
      · exfalso; rw [hnm0] at hcbz; simp at hcbz
    · have hnm_ne : BitVec.ofNat 64 nameBytes.length ≠ 0#64 := ofNat64_ne_zero hnm0 (by omega)
      sym_branch hcbz
      · exfalso; simp [hnm_ne] at hcbz
      · refine reaches_inspect_regs fun rb2 hrb2 => ?_
        refine Reaches.mono_pre ?_
          (h_copy_c0 rb2 cap1 ptr1 hnm0 (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2])
            (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; exact hsav1.step) hle_c1 hcap1_8 (by omega) hp1_ne hp1_bnd)
        dsimp only [PathStack, PathDeserStackProp, ptsToU64]
        rw [show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
        sep_perm

set_option maxHeartbeats 400000 in
private theorem path_deser_atom_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPathAtom.id) ctx
      (pathDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliPathAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have v50 := hplP.no_veneers cliPathAtom.id 0x50
  have v60 := hplP.no_veneers cliPathAtom.id 0x60
  have v74 := hplP.no_veneers cliPathAtom.id 0x74
  have v94 := hplP.no_veneers cliPathAtom.id 0x94
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor dirBytes.length remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [pathDeserSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hx2, hx3, hx4, hsret24, hdir_bnd, hname_bnd, htot8192, hphys, hslots⟩ => ?_
  subst hx0 hx1 hx3
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hpp_ge : poolAllocPhys dirBytes.length + poolAllocPhys (Nat.max 8 (2 * dirBytes.length)) ≤ remPhys := by
    dsimp [pathPoolPhys] at hphys; omega
  have hps_ge : poolAllocSlots6400 dirBytes.length + poolAllocSlots6400 (Nat.max 8 (2 * dirBytes.length)) ≤ remSlots6400 := by
    dsimp [pathPoolSlots6400] at hslots; omega
  sym_stack_alloc 112
  obtain ⟨_, _, _, hs8_16, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [8, 24, 16, 8, 8, 16, 16, 16]
  let PathStack := PathDeserStackProp rb dqDir dqName dirBytes nameBytes
  have h_join98 := path_deser_join98_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm rb dqDir dqName dirBytes nameBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    hsret24 hname_bnd htot8192 hphys hslots hsp hsp_bound
  rw [ptsToUninit_add (addr := (rb.sp - 112#64) + 8#64) (m := 16) (n := 8) (by decide)]
  sym_steps; rw [hx2]; sym_branch htbz
  · sym_steps; rw [hx4]; sym_branch hcbnz
    · have hdir_nz : dirBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hdir_nat : (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps; sym_call hshim
      have hsav_sh := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hpure_a :
          (BitVec.ofNat 64 dirBytes.length).toNat = dirBytes.length ∧
          1 ≤ dirBytes.length ∧ dirBytes.length ≤ 2 ^ 30 ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ dirBytes.length ∧
          poolAllocPhys dirBytes.length ≤ remPhys ∧ poolAllocSlots6400 dirBytes.length ≤ remSlots6400 :=
        ⟨hdir_nat, by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      sym_call halloc
      have hsav0 := savedHigh_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp0_ne, _, _, hp0_bnd⟩
      obtain ⟨ptr0, hp0_eq⟩ := exists_eq_of_ne hp0_ne
      rw [hp0_eq] at hp0_ne hp0_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hp0_ne] at hoom
      · sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqDir dirBytes) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqDir dirBytes hplP.sym_memcpy)
        have hmc_pure : dirBytes.length = (BitVec.ofNat 64 dirBytes.length).toNat ∧
            ptr0.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 ∧
            rb.x1.toNat + (BitVec.ofNat 64 dirBytes.length).toNat ≤ 2 ^ 64 := by
          rw [hdir_nat]; exact ⟨rfl, hp0_bnd, hdir_bnd⟩
        rw [show ptsToUninit ptr0 dirBytes.length = ptsToUninit ptr0 (BitVec.ofNat 64 dirBytes.length).toNat by rw [hdir_nat]]
        sym_call hmc
        have hsav0' := savedHigh_of_cs hsav0 ‹CalleeSavedPreserved _ _›
        sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
        rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) (BitVec.ofNat 64 dirBytes.length) ptr0]; simp only [BitVec.add_assoc]
        have hcap1_eq : Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1)) =
            Nat.max 8 (2 * dirBytes.length) := by
          simp only [Nat.max_def]; repeat (first | split | omega)
        have hcap1_le1g : Nat.max 8 (2 * dirBytes.length) ≤ 2 ^ 30 := by
          simp only [Nat.max_def]; split <;> omega
        have hdr_g := cli_do_reserve_grow_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ hplP hctxP hrt hm ((rb.sp - 112#64) + 8#64) ptr0 dirBytes.length dirBytes
          gid0 ma0 m0 paFloor saFloor dirBytes.length 1
          (remPhys - poolAllocPhys dirBytes.length) (remSlots6400 - poolAllocSlots6400 dirBytes.length)
        have hpure_dr :
            (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧
            BitVec.ofNat 64 dirBytes.length = BitVec.ofNat 64 dirBytes.length ∧
            (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧ (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
            ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ dirBytes.length ∧ ptr0 ≠ 0#64 ∧
            dirBytes.length ≤ dirBytes.length ∧ dirBytes.length < dirBytes.length + 1 ∧
            Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1)) ≤ 2 ^ 30 ∧
            poolAllocPhys (Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1))) ≤
              remPhys - poolAllocPhys dirBytes.length ∧
            poolAllocSlots6400 (Nat.max 8 (Nat.max (2 * dirBytes.length) (dirBytes.length + 1))) ≤
              remSlots6400 - poolAllocSlots6400 dirBytes.length :=
          ⟨rfl, rfl, rfl, rfl, rfl, hs8_16, by omega, hp0_ne, Nat.le_refl _, by omega,
            by rw [hcap1_eq]; exact hcap1_le1g,
            by rw [hcap1_eq]; omega, by rw [hcap1_eq]; omega⟩
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full dirBytes =
          (ptsTo ptr0 .full dirBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 dirBytes.length) (dirBytes.length - dirBytes.length)) by
          rw [Nat.sub_self, ptsToUninit_zero, Carbon.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := savedHigh_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        rw [hcap1_eq] at hp1_bnd ⊢
        refine reaches_inspect_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?_
          (h_join98 rb1 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]; exact hsav1.step) hp1_ne hp1_bnd)
        dsimp only [PathStack, PathDeserStackProp, ptsToU64]
        rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
        sep_perm
    · have hdir0 : dirBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hdir_nil : dirBytes = [] := List.eq_nil_of_length_eq_zero hdir0; subst hdir_nil
      simp only [List.length_nil] at h_join98 hpp_ge hps_ge ⊢
      sym_steps; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl, BitVec.add_assoc]
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) 0#64 1#64]; simp only [BitVec.add_assoc]
      have hdr_f := cli_do_reserve_fresh_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hplP hctxP hrt hm ((rb.sp - 112#64) + 8#64) 1#64
        gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400
      have hpp0 : poolAllocPhys 0 = 0 := rfl
      have hps0 : poolAllocSlots6400 0 = 0 := rfl
      have hpp8_le : poolAllocPhys 8 ≤ remPhys := by
        change poolAllocPhys 0 + poolAllocPhys 8 ≤ remPhys at hpp_ge; rw [hpp0] at hpp_ge; omega
      have hps8_le : poolAllocSlots6400 8 ≤ remSlots6400 := by
        change poolAllocSlots6400 0 + poolAllocSlots6400 8 ≤ remSlots6400 at hps_ge; rw [hps0] at hps_ge; omega
      have hpure_dr :
          (rb.sp - 112#64) + 8#64 = (rb.sp - 112#64) + 8#64 ∧
          (0#64 : BitVec 64) = BitVec.ofNat 64 0 ∧ (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
          ((rb.sp - 112#64) + 8#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 0 + 1 ∧ Nat.max 8 (0 + 1) ≤ 2 ^ 30 ∧
          poolAllocPhys (Nat.max 8 (0 + 1)) ≤ remPhys ∧ poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ remSlots6400 :=
        ⟨rfl, rfl, rfl, rfl, rfl, hs8_16, by decide, by decide, hpp8_le, hps8_le⟩
      sym_call hdr_f
      have hsav1 := savedHigh_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (h_join98 rb1 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) hp1_ne hp1_bnd)
      dsimp only [PathStack, PathDeserStackProp, ptsToU64]
      rw [show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl]
      simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, hpp0, hps0]
      sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz

/-- Pooled `stores::path` contract on `DeserHeap0`. -/
theorem path_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr dirPtr namePtr : BitVec 64) (dqDir dqName : Dfrac)
    (dirBytes nameBytes : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliPathAtom.id) ctx
      (pathDeserSpec γ pl sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have _ := hplS; have _ := hctxS
  exact path_deser_atom_impl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hctxP hrt hm sretPtr dirPtr namePtr dqDir dqName dirBytes nameBytes
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

private theorem reaches_finish_tail_dealloc_deser {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb0 rb1 : MachineRegs) (ptr : BitVec 64) (req : Nat)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 stackCap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 4960 ≤ stackCap)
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
  have hdealloc := rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm ptr req gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  have hcall := (hdealloc.frame R) rb1 stackCap (hsp1 ▸ hsp0) (by change 1680 ≤ stackCap; omega)
  dsimp only [AbiSpec.frame, rustDeallocDeserSpec] at hcall
  rw [hsp1, hx30, pure_eq_true ⟨hpre.2, hpre.1⟩] at hcall
  refine Reaches.mono_pre (Entails.trans hframe (by sep_frame)) (Reaches.mono_post ?_ hcall)
  intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb2 => ?_)
  exact pure_sepConj_elim_left fun hcs12 =>
    pure_sepConj_intro_left (CalleeSavedPreserved.trans hcs01 hcs12) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem address_text_deser_join90_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rb : MachineRegs) (dqAddr : Dfrac) (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hsret24 : rb.x0.toNat + 24 ≤ 2 ^ 64) (hnm8180 : nameBytes.length ≤ 8180)
    (hphys : addressTextPoolPhys nameBytes.length ≤ remPhys)
    (hslots : addressTextPoolSlots6400 nameBytes.length ≤ remSlots6400)
    (haddr32 : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (rb1 : MachineRegs) (ptr1 : BitVec 64)
    (hsp1 : rb1.sp = rb.sp - 112#64) (hx19_1 : rb1.x19 = rb.x0) (hx20_1 : rb1.x20 = rb.x1)
    (hx29_1 : rb1.x29 = (rb.sp - 112#64) + 48#64) (hsav1 : Saved25 rb rb1)
    (hp1_ne : ptr1 ≠ 0#64) (hp1_bnd : ptr1.toNat + Nat.max 8 (2 * nameBytes.length) ≤ 2 ^ 64) :
    let cap1 := Nat.max 8 (2 * nameBytes.length)
    Reaches onExit (pl.atomAddr cliAddressTextAtom.id + 0x90#64)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 112#64) (1088 + 4960 - 112) ∗
        ptsToU64 (rb.sp - 112#64) .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 ((rb.sp - 112#64) + 8#64) .full ptr1 ∗
        ptsToU64 ((rb.sp - 112#64) + 16#64) .full (BitVec.ofNat 64 nameBytes.length) ∗
        ptsToUninit ((rb.sp - 112#64) + 24#64) 24 ∗
        ptsTo ((rb.sp - 112#64) + 48#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
        ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsTo ptr1 .full nameBytes ∗
        ptsToUninit (ptr1 + BitVec.ofNat 64 nameBytes.length) (cap1 - nameBytes.length) ∗
        MallocngBlock γ ptr1 cap1 ∗
        ptsToUninit rb.x0 24 ∗ CliAddressRef (MallocngBlock γ) rb.x1 dqAddr nameBytes devId ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys nameBytes.length - poolAllocPhys cap1)
          (remSlots6400 - poolAllocSlots6400 nameBytes.length - poolAllocSlots6400 cap1))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (1088 + 4960) ∗
        (RustVecU8Own (MallocngBlock γ) rb.x0 .full (addressTextBytes nameBytes devId) ∗
          CliAddressRef (MallocngBlock γ) rb.x1 dqAddr nameBytes devId ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - addressTextPoolPhys nameBytes.length)
            (remSlots6400 - addressTextPoolSlots6400 nameBytes.length))) := by
  intro cap1
  have hcode : ctx ⊢ CodeAtomLoaded cliAddressTextAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have vac := hplP.no_veneers cliAddressTextAtom.id 0xac
  have vdc := hplP.no_veneers cliAddressTextAtom.id 0xdc
  have v118 := hplP.no_veneers cliAddressTextAtom.id 0x118
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hcap1_8 : 8 ≤ cap1 := by dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  have hcap1_le : cap1 ≤ 16384 := by dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  have hcap1_ge4 : nameBytes.length + 4 ≤ cap1 := by
    dsimp [cap1]; simp only [Nat.max_def]; split <;> omega
  let decBs := LibsignalBinary.Proofs.Cli.ExtDepsTypes.decimalBytes devId.toNat
  have hdec_eq : decBs = decimalBytes devId.toNat := (decimalBytes_eq_extDeps devId.toNat).symm
  have hdec_pos : 1 ≤ decBs.length := by rw [hdec_eq]; exact decimalBytes_length_pos devId.toNat
  have hdec_le3 : decBs.length ≤ 3 := by rw [hdec_eq]; exact decimalBytes_u8_length_le_three devId.isLt
  have halen : (addressTextBytes nameBytes devId).length = nameBytes.length + 1 + decBs.length := by
    dsimp [addressTextBytes, decBs]; simp [Nat.add_assoc]; omega
  obtain ⟨_, _, _, _, hs24_24⟩ := sp112_bounds hsp_bound
  have hr1 : rb1 = { rb1 with
      sp := rb.sp - 112#64, x19 := rb.x0, x20 := rb.x1,
      x29 := (rb.sp - 112#64) + 48#64 } := by
    cases rb1; subst hsp1 hx19_1 hx20_1 hx29_1; rfl
  rw [show regsOwn rb1 = regsOwn _ from congrArg regsOwn hr1]
  sym_open_inv [CliAddressRef] as ⟨_⟩
  have hp_pair8 := ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 nameBytes.length)
  simp only [BitVec.add_assoc] at hp_pair8; sep_rw [Entails.of_eq hp_pair8]
  rw [show cap1 - nameBytes.length = 1 + (cap1 - (nameBytes.length + 1)) by omega,
      ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 nameBytes.length) (m := 1) (by omega)]
  sym_steps
  have h46b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 46#64)) = 0x2e#8 := rfl
  rw [h46b]
  have hdot_join :
      (ptsTo ptr1 .full nameBytes ∗ ptsTo (ptr1 + BitVec.ofNat 64 nameBytes.length) .full [0x2e#8]) =
        ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) := by rw [ptsTo_append (by simp; omega)]
  sep_rw [Entails.of_eq hdot_join]
  have hlen1_bv : BitVec.ofNat 64 nameBytes.length + 1#64 = BitVec.ofNat 64 (nameBytes.length + 1) := by
    bv_omega
  have hp1_add_one : (ptr1 + BitVec.ofNat 64 nameBytes.length) + 1#64 =
      ptr1 + BitVec.ofNat 64 (nameBytes.length + 1) := by rw [BitVec.add_assoc, hlen1_bv]
  rw [hp1_add_one, hlen1_bv]
  have href_pack :
      (RustVecU8Own (MallocngBlock γ) rb.x1 dqAddr nameBytes ∗ ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
        CliAddressRef (MallocngBlock γ) rb.x1 dqAddr nameBytes devId :=
    pure_sepConj_intro_left haddr32 Entails.rfl
  sep_rw [href_pack]
  have hdec_call := decimal_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hplS hctxP hctxS hrt hm ((rb.sp - 112#64) + 24#64) (BitVec.zeroExtend 32 devId)
    gid0 ma0 m0 paFloor saFloor
    (remPhys - poolAllocPhys nameBytes.length - poolAllocPhys cap1)
    (remSlots6400 - poolAllocSlots6400 nameBytes.length - poolAllocSlots6400 cap1)
  have hdev_trunc : BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId := by
    clear decBs hdec_eq hdec_pos hdec_le3 halen href_pack hdec_call; revert devId; decide
  have hdev_nat : (BitVec.zeroExtend 32 devId).toNat = devId.toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := devId.isLt; omega)]
  have hdp_le : DECIMAL_POOL_PHYS ≤ remPhys - poolAllocPhys nameBytes.length - poolAllocPhys cap1 := by
    dsimp [addressTextPoolPhys] at hphys; change DECIMAL_POOL_PHYS + poolAllocPhys nameBytes.length + poolAllocPhys cap1 ≤ remPhys at hphys; omega
  have hds_le : DECIMAL_POOL_SLOTS6400 ≤ remSlots6400 - poolAllocSlots6400 nameBytes.length - poolAllocSlots6400 cap1 := by
    dsimp [addressTextPoolSlots6400] at hslots; change DECIMAL_POOL_SLOTS6400 + poolAllocSlots6400 nameBytes.length + poolAllocSlots6400 cap1 ≤ remSlots6400 at hslots; omega
  have hpure_dec :
      (rb.sp - 112#64) + 24#64 = (rb.sp - 112#64) + 24#64 ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 devId) = BitVec.zeroExtend 32 devId ∧
      ((rb.sp - 112#64) + 24#64).toNat + 24 ≤ 2 ^ 64 ∧
      DECIMAL_POOL_PHYS ≤ remPhys - poolAllocPhys nameBytes.length - poolAllocPhys cap1 ∧
      DECIMAL_POOL_SLOTS6400 ≤ remSlots6400 - poolAllocSlots6400 nameBytes.length - poolAllocSlots6400 cap1 :=
    ⟨rfl, hdev_trunc, hs24_24, hdp_le, hds_le⟩
  sym_call hdec_call
  have hsav2 := saved25_of_cs hsav1 ‹CalleeSavedPreserved _ _›
  have hrem_p : remPhys - poolAllocPhys nameBytes.length - poolAllocPhys cap1 - DECIMAL_POOL_PHYS =
      remPhys - addressTextPoolPhys nameBytes.length := by
    dsimp only [addressTextPoolPhys]; change _ = remPhys - (DECIMAL_POOL_PHYS + poolAllocPhys nameBytes.length + poolAllocPhys cap1); omega
  have hrem_s : remSlots6400 - poolAllocSlots6400 nameBytes.length - poolAllocSlots6400 cap1 - DECIMAL_POOL_SLOTS6400 =
      remSlots6400 - addressTextPoolSlots6400 nameBytes.length := by
    dsimp only [addressTextPoolSlots6400]; change _ = remSlots6400 - (DECIMAL_POOL_SLOTS6400 + poolAllocSlots6400 nameBytes.length + poolAllocSlots6400 cap1); omega
  rw [hrem_p, hrem_s, hdev_nat]
  change Reaches onExit _ _ _
  sym_open_inv [RustVecU8Own] as ⟨decCap, decPtr, _, hdec_le_dcap, hdcap63, hdp_ne, hdp_bnd⟩
  change decBs.length ≤ decCap at hdec_le_dcap
  have hdcap_ne : decCap ≠ 0 := by omega
  simp only [hdcap_ne, ↓reduceIte]
  have hp_dec32 := ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)
  simp only [BitVec.add_assoc] at hp_dec32 ⊢; sep_rw [Entails.of_eq hp_dec32]
  sym_steps
  have hrem_bv : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (nameBytes.length + 1) =
      BitVec.ofNat 64 (cap1 - (nameBytes.length + 1)) := by bv_omega
  rw [hrem_bv]
  have htot_bv : BitVec.ofNat 64 (nameBytes.length + 1) + BitVec.ofNat 64 decBs.length =
      BitVec.ofNat 64 (addressTextBytes nameBytes devId).length := by
    rw [halen]; bv_omega
  sym_branch hbhi
  · exfalso
    simp only [BitVec.lt_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : decBs.length < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : cap1 - (nameBytes.length + 1) < 18446744073709551616),
      decide_eq_true_eq] at hbhi; omega
  · have hdec_ne : BitVec.ofNat 64 decBs.length ≠ 0#64 := ofNat64_ne_zero (by omega) (by omega)
    sym_branch hcbz_dec
    · exfalso; simp [hdec_ne] at hcbz_dec
    · have hdec_nat : (BitVec.ofNat 64 decBs.length).toNat = decBs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 8#64) ptr1 (BitVec.ofNat 64 (nameBytes.length + 1))]
      simp only [BitVec.add_assoc]
      rw [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
      rw [show cap1 - (nameBytes.length + 1) = decBs.length + (cap1 - (addressTextBytes nameBytes devId).length) by omega,
          ptsToUninit_add (addr := ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (m := decBs.length) (by omega)]
      sym_steps
      have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full decBs) :=
        AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok .full decBs hplP.sym_memcpy)
      have hmc_pure :
          decBs.length = (BitVec.ofNat 64 decBs.length).toNat ∧
          (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)).toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 ∧
          decPtr.toNat + (BitVec.ofNat 64 decBs.length).toNat ≤ 2 ^ 64 := by
        rw [hdec_nat]; exact ⟨rfl, by bv_omega, by omega⟩
      rw [show ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) decBs.length =
          ptsToUninit (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) (BitVec.ofNat 64 decBs.length).toNat by rw [hdec_nat]]
      sym_call hmc
      have hsav4 := saved25_of_cs hsav2 ‹CalleeSavedPreserved _ _›
      have hp_q0 := ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap1) ptr1
      sep_rw [Entails.of_eq hp_q0]
      rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 8) (by decide)]
      sym_steps
      have hdcap_bv_ne : BitVec.ofNat 64 decCap ≠ 0#64 := ofNat64_ne_zero hdcap_ne (by omega)
      sym_branch hcbz_dcap
      · exfalso; simp [hdcap_bv_ne] at hcbz_dcap
      · sym_steps
        rw [← ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 cap1) ptr1]
        rw [← ptsToU64_pair_eq ((rb.sp - 112#64) + 32#64) decPtr (BitVec.ofNat 64 decBs.length)]
        simp only [BitVec.add_assoc]
        refine reaches_forget_vecHdr24 (rb.sp - 112#64) _ _ _ (by sep_cancel; exact Entails.rfl) ?_
        refine reaches_forget_vecHdr24 ((rb.sp - 112#64) + 24#64) _ _ _ (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl) ?_
        stack_frame join (rb.sp - 112#64); sym_stack_free
        refine reaches_forget_vec_data decPtr decCap decBs hdec_le_dcap (by omega) (by sep_cancel; exact Entails.rfl) ?_
        simp only [le128_append64]
        rw [← ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 cap1) ptr1, htot_bv]
        have hjoin_at :
            (ptsTo ptr1 .full (nameBytes ++ [0x2e#8]) ∗
              ptsTo (ptr1 + BitVec.ofNat 64 (nameBytes.length + 1)) .full decBs) =
              ptsTo ptr1 .full (addressTextBytes nameBytes devId) := by
          dsimp only [addressTextBytes, decBs]
          conv_rhs => rw [ptsTo_append (by change (nameBytes ++ [0x2e#8]).length + decBs.length ≤ 2 ^ 64; simp; omega), List.length_append, List.length_singleton]
        sep_rw [Entails.of_eq hjoin_at]
        have hvec_out :
            (ptsToU64 rb.x0 .full (BitVec.ofNat 64 cap1) ∗ ptsToU64 (rb.x0 + 8#64) .full ptr1 ∗
              ptsTo (rb.x0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)) ∗
              ptsTo ptr1 .full (addressTextBytes nameBytes devId) ∗
              ptsToUninit (ptr1 + BitVec.ofNat 64 (addressTextBytes nameBytes devId).length)
                (cap1 - (addressTextBytes nameBytes devId).length) ∗
              MallocngBlock γ ptr1 cap1) ⊢
            RustVecU8Own (MallocngBlock γ) rb.x0 .full (addressTextBytes nameBytes devId) := by
          dsimp only [RustVecU8Own]
          refine Entails.trans ?_ (sepExists_intro _ cap1)
          refine Entails.trans ?_ (sepExists_intro _ ptr1)
          simp only [show cap1 ≠ 0 by omega, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨hsret24, by omega, by omega, hp1_ne, hp1_bnd⟩ (by sep_cancel)
        sep_rw [hvec_out]
        sym_step
        refine reaches_inspect_regs fun rbTail hrbTail => ?_
        have hsav_tail : Saved25 rb rbTail := by rw [hrbTail]; exact hsav4.step
        have hcs_tail : CalleeSavedPreserved rb rbTail := by
          rcases hsav_tail with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
          have hsp_t : rbTail.sp = rb.sp := by rw [hrbTail]
          have hx19_t : rbTail.x19 = rb.x19 := by rw [hrbTail]
          have hx20_t : rbTail.x20 = rb.x20 := by rw [hrbTail]
          have hx21_t : rbTail.x21 = rb.x21 := by rw [hrbTail]
          have hx22_t : rbTail.x22 = rb.x22 := by rw [hrbTail]
          have hx23_t : rbTail.x23 = rb.x23 := by rw [hrbTail]
          have hx24_t : rbTail.x24 = rb.x24 := by rw [hrbTail]
          have hx29_t : rbTail.x29 = rb.x29 := by rw [hrbTail]
          refine {
            sp_eq := hsp_t, x19_eq := hx19_t, x20_eq := hx20_t, x21_eq := hx21_t,
            x22_eq := hx22_t, x23_eq := hx23_t, x24_eq := hx24_t, x29_eq := hx29_t,
            x25_eq := ?_, x26_eq := ?_, x27_eq := ?_, x28_eq := ?_,
            d8_eq := ?_, d9_eq := ?_, d10_eq := ?_, d11_eq := ?_,
            d12_eq := ?_, d13_eq := ?_, d14_eq := ?_, d15_eq := ?_ } <;> assumption
        refine Reaches.mono_post ?_
          (reaches_finish_tail_dealloc_deser
            (R := RustVecU8Own (MallocngBlock γ) rb.x0 .full (addressTextBytes nameBytes devId) ∗
              CliAddressRef (MallocngBlock γ) rb.x1 dqAddr nameBytes devId)
            hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
            hplP.runtime hrt hm rb rbTail decPtr decCap
            gid0 ma0 m0 paFloor saFloor
            (remPhys - addressTextPoolPhys nameBytes.length)
            (remSlots6400 - addressTextPoolSlots6400 nameBytes.length)
            (1088 + 4960) hsp (by decide)
            (by rw [hrbTail]) hcs_tail ⟨hdp_ne, by rw [hrbTail]⟩ (by sep_perm))
        intro _
        refine sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
        exact Carbon.pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem address_text_deser_atom_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliAddressTextAtom.id) ctx
      (addressTextDeserSpec γ pl sretPtr addrPtr dqAddr nameBytes devId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliAddressTextAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have v48 := hplP.no_veneers cliAddressTextAtom.id 0x48
  have v58 := hplP.no_veneers cliAddressTextAtom.id 0x58
  have v6c := hplP.no_veneers cliAddressTextAtom.id 0x6c
  have v8c := hplP.no_veneers cliAddressTextAtom.id 0x8c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor nameBytes.length remPhys remSlots6400
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [addressTextDeserSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hsret24, hnm8180, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have h2_64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have h2_63 : (2 ^ 63 : Nat) = 9223372036854775808 := rfl
  have hpp_ge : poolAllocPhys nameBytes.length + poolAllocPhys (Nat.max 8 (2 * nameBytes.length)) ≤ remPhys := by
    dsimp [addressTextPoolPhys] at hphys; omega
  have hps_ge : poolAllocSlots6400 nameBytes.length + poolAllocSlots6400 (Nat.max 8 (2 * nameBytes.length)) ≤ remSlots6400 := by
    dsimp [addressTextPoolSlots6400] at hslots; omega
  sym_open_inv [CliAddressRef] as ⟨haddr32⟩
  sym_open_inv [RustVecU8Own] as ⟨addrCap, addrBufPtr, haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩
  sym_stack_alloc 112
  obtain ⟨_, hs0_16, _, _, _⟩ := sp112_bounds hsp_bound
  stack_frame split (rb.sp - 112#64) [24, 24, 16, 16, 16, 16]
  have h_join90 := address_text_deser_join90_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hplS hctxP hctxS hrt hm rb dqAddr nameBytes devId
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    hsret24 hnm8180 hphys hslots haddr32 hsp hsp_bound
  rw [ptsToUninit_add (addr := rb.sp - 112#64) (m := 16) (n := 8) (by decide)]
  sym_steps; sym_branch htbz
  · sym_steps; sym_branch hcbnz
    · have hnm_nz : nameBytes.length ≠ 0 := by intro hz; rw [hz] at hcbnz; simp at hcbnz
      have hacap_ne : addrCap ≠ 0 := by omega
      simp only [hacap_ne, ↓reduceIte]
      have hnm_nat : (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_steps; sym_call hshim
      have hsav_sh := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_steps
      have hpure_a :
          (BitVec.ofNat 64 nameBytes.length).toNat = nameBytes.length ∧
          1 ≤ nameBytes.length ∧ nameBytes.length ≤ 2 ^ 30 ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ nameBytes.length ∧
          poolAllocPhys nameBytes.length ≤ remPhys ∧ poolAllocSlots6400 nameBytes.length ≤ remSlots6400 :=
        ⟨hnm_nat, by omega, by omega, by decide, by change 1 ≤ _; omega, by omega, by omega⟩
      sym_call halloc
      have hsav0 := saved25_of_cs hsav_sh ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨hp0_ne, _, _, hp0_bnd⟩
      obtain ⟨ptr0, hp0_eq⟩ := exists_eq_of_ne hp0_ne
      rw [hp0_eq] at hp0_ne hp0_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hp0_ne] at hoom
      · sym_steps
        have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqAddr nameBytes) :=
          AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqAddr nameBytes hplP.sym_memcpy)
        have hmc_pure :
            nameBytes.length = (BitVec.ofNat 64 nameBytes.length).toNat ∧
            ptr0.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 ∧
            addrBufPtr.toNat + (BitVec.ofNat 64 nameBytes.length).toNat ≤ 2 ^ 64 := by
          rw [hnm_nat]; exact ⟨rfl, hp0_bnd, by omega⟩
        rw [show ptsToUninit ptr0 nameBytes.length = ptsToUninit ptr0 (BitVec.ofNat 64 nameBytes.length).toNat by rw [hnm_nat]]
        sym_call hmc
        have hsav0' := saved25_of_cs hsav0 ‹CalleeSavedPreserved _ _›
        sym_steps
        have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        simp only [h1_64]
        rw [← ptsToU64_pair_eq (rb.sp - 112#64) (BitVec.ofNat 64 nameBytes.length) ptr0]
        have hcap1_eq : Nat.max 8 (Nat.max (2 * nameBytes.length) (nameBytes.length + 1)) =
            Nat.max 8 (2 * nameBytes.length) := by
          simp only [Nat.max_def]; repeat (first | split | omega)
        have hcap1_le1g : Nat.max 8 (2 * nameBytes.length) ≤ 2 ^ 30 := by
          simp only [Nat.max_def]; split <;> omega
        have hdr_g := cli_do_reserve_grow_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
          secureByte γ hplP hctxP hrt hm (rb.sp - 112#64) ptr0 nameBytes.length nameBytes
          gid0 ma0 m0 paFloor saFloor nameBytes.length 1
          (remPhys - poolAllocPhys nameBytes.length) (remSlots6400 - poolAllocSlots6400 nameBytes.length)
        have hpure_dr :
            rb.sp - 112#64 = rb.sp - 112#64 ∧
            BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
            (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧ (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
            (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ nameBytes.length ∧ ptr0 ≠ 0#64 ∧
            nameBytes.length ≤ nameBytes.length ∧ nameBytes.length < nameBytes.length + 1 ∧
            Nat.max 8 (Nat.max (2 * nameBytes.length) (nameBytes.length + 1)) ≤ 2 ^ 30 ∧
            poolAllocPhys (Nat.max 8 (Nat.max (2 * nameBytes.length) (nameBytes.length + 1))) ≤
              remPhys - poolAllocPhys nameBytes.length ∧
            poolAllocSlots6400 (Nat.max 8 (Nat.max (2 * nameBytes.length) (nameBytes.length + 1))) ≤
              remSlots6400 - poolAllocSlots6400 nameBytes.length :=
          ⟨rfl, rfl, rfl, rfl, rfl, hs0_16, by omega, hp0_ne, Nat.le_refl _, by omega,
            by rw [hcap1_eq]; exact hcap1_le1g,
            by rw [hcap1_eq]; omega, by rw [hcap1_eq]; omega⟩
        sep_rw [Entails.of_eq (show ptsTo ptr0 .full nameBytes =
          (ptsTo ptr0 .full nameBytes ∗ ptsToUninit (ptr0 + BitVec.ofNat 64 nameBytes.length) (nameBytes.length - nameBytes.length)) by
          rw [Nat.sub_self, ptsToUninit_zero, Carbon.sepConj_emp])]
        sym_call hdr_g
        have hsav1 := saved25_of_cs hsav0' ‹CalleeSavedPreserved _ _›
        sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
        rw [hcap1_eq] at hp1_bnd ⊢
        have href_repack :
            (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
              ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
              ptsToU64 (rb.x1 + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo addrBufPtr dqAddr nameBytes ∗
              (if dqAddr = .full then
                 ptsToUninit (addrBufPtr + BitVec.ofNat 64 nameBytes.length) (addrCap - nameBytes.length) ∗
                 MallocngBlock γ addrBufPtr addrCap
               else emp) ∗
              ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
            CliAddressRef (MallocngBlock γ) rb.x1 dqAddr nameBytes devId := by
          dsimp only [CliAddressRef, RustVecU8Own]
          refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
          refine Entails.trans ?_ (sepExists_intro _ addrCap)
          refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
          simp only [hacap_ne, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
        refine reaches_inspect_regs fun rb1 hrb1 => ?_
        refine Reaches.mono_pre ?_
          (h_join90 rb1 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]; exact hsav1.step) hp1_ne hp1_bnd)
        sep_rw [href_repack]; dsimp only [ptsToU64]; sep_perm
    · have hnm0 : nameBytes.length = 0 := by
        by_contra hne; exact absurd (ofNat64_ne_zero hne (by omega)) (by simpa using hcbnz)
      have hnm_nil : nameBytes = [] := List.eq_nil_of_length_eq_zero hnm0; subst hnm_nil
      simp only [List.length_nil] at h_join90 hpp_ge hps_ge ⊢
      sym_steps
      have h1_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
      simp only [h1_64]
      rw [← ptsToU64_pair_eq (rb.sp - 112#64) 0#64 1#64]
      have hdr_f := cli_do_reserve_fresh_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16
        secureByte γ hplP hctxP hrt hm (rb.sp - 112#64) 1#64
        gid0 ma0 m0 paFloor saFloor 0 1 remPhys remSlots6400
      have hpp0 : poolAllocPhys 0 = 0 := rfl
      have hps0 : poolAllocSlots6400 0 = 0 := rfl
      have hpp8_le : poolAllocPhys 8 ≤ remPhys := by
        change poolAllocPhys 0 + poolAllocPhys 8 ≤ remPhys at hpp_ge; rw [hpp0] at hpp_ge; omega
      have hps8_le : poolAllocSlots6400 8 ≤ remSlots6400 := by
        change poolAllocSlots6400 0 + poolAllocSlots6400 8 ≤ remSlots6400 at hps_ge; rw [hps0] at hps_ge; omega
      have hpure_dr :
          rb.sp - 112#64 = rb.sp - 112#64 ∧
          (0#64 : BitVec 64) = BitVec.ofNat 64 0 ∧ (1#64 : BitVec 64) = BitVec.ofNat 64 1 ∧
          (1#64 : BitVec 64) = 1#64 ∧ (1#64 : BitVec 64) = 1#64 ∧
          (rb.sp - 112#64).toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ 0 + 1 ∧ Nat.max 8 (0 + 1) ≤ 2 ^ 30 ∧
          poolAllocPhys (Nat.max 8 (0 + 1)) ≤ remPhys ∧ poolAllocSlots6400 (Nat.max 8 (0 + 1)) ≤ remSlots6400 :=
        ⟨rfl, rfl, rfl, rfl, rfl, hs0_16, by decide, by decide, hpp8_le, hps8_le⟩
      sym_call hdr_f
      have hsav1 := saved25_of_cs (a := rb) (b := rb) {} ‹CalleeSavedPreserved _ _›
      sym_open_inv as ⟨ptr1, hp1_ne, _, _, hp1_bnd⟩
      have href_repack0 :
          (ptsToU64 rb.x1 dqAddr (BitVec.ofNat 64 addrCap) ∗
            ptsToU64 (rb.x1 + 8#64) dqAddr addrBufPtr ∗
            ptsToU64 (rb.x1 + 16#64) dqAddr 0#64 ∗
            (if addrCap = 0 then emp
             else ptsTo addrBufPtr dqAddr [] ∗
               (if dqAddr = .full then ptsToUninit (addrBufPtr + 0#64) (addrCap - 0) ∗ MallocngBlock γ addrBufPtr addrCap else emp)) ∗
            ptsToU8 (rb.x1 + 24#64) dqAddr devId) ⊢
          CliAddressRef (MallocngBlock γ) rb.x1 dqAddr [] devId := by
        dsimp only [CliAddressRef, RustVecU8Own]
        refine pure_sepConj_intro_left haddr32 ?_; sep_cancel
        refine Entails.trans ?_ (sepExists_intro _ addrCap)
        refine Entails.trans ?_ (sepExists_intro _ addrBufPtr)
        exact pure_sepConj_intro_left ⟨haddr24, hnm_le_acap, hacap63, habp_ne, habp_bnd⟩ (by sep_cancel)
      refine reaches_inspect_regs fun rb1 hrb1 => ?_
      refine Reaches.mono_pre ?_
        (h_join90 rb1 ptr1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]; exact hsav1.step) hp1_ne hp1_bnd)
      sep_rw [href_repack0]; dsimp only [ptsToU64]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      simp only [ptsTo_nil, BitVec.add_zero, Nat.sub_zero, hpp0, hps0]
      sep_perm
  · exfalso; rw [bit63_false_of_lt_pow63 (by omega)] at htbz; simp at htbz

/-- Pooled `stores::address_text` contract on `DeserHeap0`. -/
theorem address_text_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr addrPtr : BitVec 64) (dqAddr : Dfrac)
    (nameBytes : List (BitVec 8)) (devId : BitVec 8)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliAddressTextAtom.id) ctx
      (addressTextDeserSpec γ pl sretPtr addrPtr dqAddr nameBytes devId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  address_text_deser_atom_impl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hplS hctxP hctxS hrt hm sretPtr addrPtr dqAddr nameBytes devId
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

set_option maxHeartbeats 400000 in
private theorem slice_concat2_deser_nil_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 [] b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hplP.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hplP.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc1 := hplP.no_veneers cliSliceConcatAtom.id 0xe0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor b1.length remPhys remSlots6400
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplP.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [sliceConcat2DeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, _hp0_bnd, hp1_bnd, htot_1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at htot_1g hphys hslots ⊢
  have htot63 : b1.length < 2 ^ 63 := by omega
  have htot64 : b1.length < 2 ^ 64 := by omega
  have hmov1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  sym_stack_alloc 96
  by_cases hz1 : b1.length = 0
  · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1; subst hb1
    sym_steps; rw [hx2]; sym_steps; sym_stack_free
    simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret; rw [hmov1]
    have hpack := Entails.trans
      (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0) (bufPtr := 1#64) (bs := [])
        hsret24 (by decide) (by decide) (by decide))
      cliExactByteVecOwn_to_vec
    simp only [List.length_nil, ↓reduceIte] at hpack
    refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
  · sym_steps; sym_branch hbr_ovf
    · exfalso
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64, decide_eq_true_eq] at hbr_ovf; omega
    · sym_steps; rw [hx2]; sym_steps
      sym_branch hbr_tbz
      · sym_steps; have hne1 : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 htot64
        sym_branch hbr_z
        · exfalso; simp at hbr_z; exact hne1 hbr_z
        · sym_call hshim; sym_steps
          have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
          have hpure_alloc :
              (BitVec.ofNat 64 b1.length).toNat = b1.length ∧
              1 ≤ b1.length ∧ b1.length ≤ 2 ^ 30 ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ b1.length ∧
              poolAllocPhys b1.length ≤ remPhys ∧ poolAllocSlots6400 b1.length ≤ remSlots6400 :=
            ⟨hb1_nat, by omega, htot_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
          sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
          obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
          rw [hbuf] at hnew_ne hnew_bnd ⊢
          sym_steps; sym_branch hbr_oom
          · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
          · sym_steps; sym_branch hbr_hi0
            · exfalso
              simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
                Nat.zero_mod, decide_eq_true_eq] at hbr_hi0; omega
            · sym_steps; sym_branch hbr_z1
              · exfalso; simp at hbr_z1
              · sym_steps
                have hmc1_pure : b1.length = (BitVec.ofNat 64 b1.length).toNat ∧
                    buf.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 ∧
                    p1.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 :=
                  ⟨hb1_nat.symm, by rw [hb1_nat]; exact hnew_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
                rw [show ptsToUninit buf b1.length =
                  ptsToUninit buf (BitVec.ofNat 64 b1.length).toNat by rw [hb1_nat]]
                have hmc1 := hmemcpy dq1 b1
                sym_call hmc1; sym_steps; sym_stack_free
                simp only [ldp_pair_fst, ldp_pair_snd]
                sym_ret
                have hpack := Entails.trans
                  (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                    (bufPtr := buf) (bs := b1) hsret24 htot63 hnew_ne hnew_bnd)
                  cliExactByteVecOwn_to_vec
                simp only [hz1, ↓reduceIte] at hpack
                refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
      · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem slice_concat2_deser_ne_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) (hz0 : b0.length ≠ 0) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliSliceConcatAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hven_shim := hplP.no_veneers cliSliceConcatAtom.id 0x5c
  have hven_alloc := hplP.no_veneers cliSliceConcatAtom.id 0x68
  have hven_mc0 := hplP.no_veneers cliSliceConcatAtom.id 0xa8
  have hven_mc1 := hplP.no_veneers cliSliceConcatAtom.id 0xe0
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor (b0.length + b1.length)
    remPhys remSlots6400
  have hmemcpy : ∀ (dq : Dfrac) (src : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq src) :=
    fun dq src => AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq src hplP.sym_memcpy)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [sliceConcat2DeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hsret24, _hsl32, hp0_bnd, hp1_bnd, htot_1g, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have htot0 : b0.length + b1.length ≠ 0 := by omega
  have htot63 : b0.length + b1.length < 2 ^ 63 := by omega
  have htot64 : b0.length + b1.length < 2 ^ 64 := by omega
  sym_stack_alloc 96; sym_steps; sym_branch hbr_ovf
  · exfalso
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b0.length < 2 ^ 64), decide_eq_true_eq] at hbr_ovf; omega
  · sym_steps; rw [hx2]; sym_steps
    have hadd01 : BitVec.ofNat 64 b1.length + BitVec.ofNat 64 b0.length =
        BitVec.ofNat 64 (b0.length + b1.length) := by rw [ofNat64_add (by omega), Nat.add_comm]
    rw [hadd01]; sym_branch hbr_tbz
    · sym_steps; have htot_ne : BitVec.ofNat 64 (b0.length + b1.length) ≠ 0#64 :=
        ofNat64_ne_zero htot0 htot64
      sym_branch hbr_z
      · exfalso; simp at hbr_z; exact htot_ne hbr_z
      · sym_call hshim; sym_steps
        have htot_toNat : (BitVec.ofNat 64 (b0.length + b1.length)).toNat = b0.length + b1.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64]
        have hpure_alloc :
            (BitVec.ofNat 64 (b0.length + b1.length)).toNat = b0.length + b1.length ∧
            1 ≤ b0.length + b1.length ∧ b0.length + b1.length ≤ 2 ^ 30 ∧
            (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ b0.length + b1.length ∧
            poolAllocPhys (b0.length + b1.length) ≤ remPhys ∧
            poolAllocSlots6400 (b0.length + b1.length) ≤ remSlots6400 :=
          ⟨htot_toNat, by omega, htot_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
        sym_call halloc; refine reaches_pull_pure_4 fun ⟨hnew_ne, _, _, hnew_bnd⟩ => ?_
        obtain ⟨buf, hbuf⟩ := name_alloc_ptr hnew_ne
        rw [hbuf] at hnew_ne hnew_bnd ⊢
        sym_steps; sym_branch hbr_oom
        · exfalso; simp at hbr_oom; exact hnew_ne hbr_oom
        · sym_steps; sym_branch hbr_hi0
          · exfalso
            simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htot64,
              Nat.mod_eq_of_lt (by omega : b0.length < 2 ^ 64), decide_eq_true_eq] at hbr_hi0; omega
          · sym_steps
            rw [ptsToUninit_add (addr := buf) (m := b0.length) (n := b1.length) (by omega)]
            have hne0 : BitVec.ofNat 64 b0.length ≠ 0#64 := ofNat64_ne_zero hz0 (by omega)
            sym_branch hbr_z0
            · exfalso; simp at hbr_z0; exact hne0 hbr_z0
            · sym_steps
              have hb0_nat : (BitVec.ofNat 64 b0.length).toNat = b0.length := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have hmc0_pure : b0.length = (BitVec.ofNat 64 b0.length).toNat ∧
                  buf.toNat + (BitVec.ofNat 64 b0.length).toNat ≤ 2 ^ 64 ∧
                  p0.toNat + (BitVec.ofNat 64 b0.length).toNat ≤ 2 ^ 64 :=
                ⟨hb0_nat.symm, by rw [hb0_nat]; omega, by rw [hb0_nat]; exact hp0_bnd⟩
              rw [show ptsToUninit buf b0.length =
                ptsToUninit buf (BitVec.ofNat 64 b0.length).toNat by rw [hb0_nat]]
              have hmc0 := hmemcpy dq0 b0
              sym_call hmc0; sym_steps
              have hsub1 : BitVec.ofNat 64 (b0.length + b1.length) - BitVec.ofNat 64 b0.length =
                  BitVec.ofNat 64 b1.length := by
                rw [ofNat64_sub (by omega) htot64, Nat.add_sub_cancel_left]
              rw [hsub1]; sym_branch hbr_hi1
              · exfalso; simp only [BitVec.lt_def, decide_eq_true_eq] at hbr_hi1; omega
              · by_cases hz1 : b1.length = 0
                · have hb1 : b1 = [] := List.eq_nil_of_length_eq_zero hz1; subst hb1
                  simp only [List.length_nil, Nat.add_zero, ptsToUninit_zero,
                    List.append_nil] at htot63 hnew_bnd ⊢
                  sym_steps; sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]
                  sym_ret
                  have hpack := Entails.trans
                    (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                      (bufPtr := buf) (bs := b0) hsret24 htot63 hnew_ne hnew_bnd)
                    cliExactByteVecOwn_to_vec
                  simp only [hz0, ↓reduceIte] at hpack
                  refine Entails.trans ?_ (bupd_intro _); sep_rw [hpack]; sep_cancel
                · have hne1 : BitVec.ofNat 64 b1.length ≠ 0#64 := ofNat64_ne_zero hz1 (by omega)
                  sym_branch hbr_z1
                  · exfalso; simp at hbr_z1; exact hne1 hbr_z1
                  · sym_steps
                    have hb1_nat : (BitVec.ofNat 64 b1.length).toNat = b1.length := by
                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hdst1_bnd : (buf + BitVec.ofNat 64 b0.length).toNat + b1.length ≤ 2 ^ 64 := by
                      rw [BitVec.toNat_add, hb0_nat, Nat.mod_eq_of_lt (by omega)]; omega
                    have hmc1_pure : b1.length = (BitVec.ofNat 64 b1.length).toNat ∧
                        (buf + BitVec.ofNat 64 b0.length).toNat +
                          (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 ∧
                        p1.toNat + (BitVec.ofNat 64 b1.length).toNat ≤ 2 ^ 64 :=
                      ⟨hb1_nat.symm, by rw [hb1_nat]; exact hdst1_bnd, by rw [hb1_nat]; exact hp1_bnd⟩
                    rw [show ptsToUninit (buf + BitVec.ofNat 64 b0.length) b1.length =
                      ptsToUninit (buf + BitVec.ofNat 64 b0.length) (BitVec.ofNat 64 b1.length).toNat
                      by rw [hb1_nat]]
                    have hmc1 := hmemcpy dq1 b1
                    sym_call hmc1; sym_steps; rw [ofNat64_add htot64]
                    sym_stack_free; simp only [ldp_pair_fst, ldp_pair_snd]; sym_ret
                    have hmerge := ptsTo_opt_merge (a := b0) (b := b1) (buf := buf) (by omega)
                    have hlen_app : (b0 ++ b1).length = b0.length + b1.length := List.length_append
                    have hpack := Entails.trans
                      (pack_exact_sret (block := MallocngBlock γ) (sret := rb.x0)
                        (bufPtr := buf) (bs := b0 ++ b1) hsret24
                        (by rw [hlen_app]; exact htot63) hnew_ne (by rw [hlen_app]; exact hnew_bnd))
                      cliExactByteVecOwn_to_vec
                    simp only [hlen_app, htot0, ↓reduceIte] at hpack
                    refine Entails.trans ?_ (bupd_intro _)
                    sep_rw [hmerge]; sep_rw [hpack]; sep_cancel
    · exfalso; rw [bit63_false_of_lt_pow63 htot63] at hbr_tbz; simp at hbr_tbz

/-- Pooled 2-slice `slice::concat` contract on `DeserHeap0`. -/
theorem slice_concat2_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr slicesPtr p0 p1 : BitVec 64) (dqS dq0 dq1 : Dfrac) (b0 b1 : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliSliceConcatAtom.id) ctx
      (sliceConcat2DeserSpec γ pl sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  by_cases hz0 : b0.length = 0
  · rw [List.eq_nil_of_length_eq_zero hz0]
    exact slice_concat2_deser_nil_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm sretPtr slicesPtr p0 p1 dqS dq0 dq1 b1
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  · exact slice_concat2_deser_ne_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplP hctxP hrt hm sretPtr slicesPtr p0 p1 dqS dq0 dq1 b0 b1
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hz0

/-- Pooled `cliDoReserveAtom` fresh (`cap = 0`, `u8`) contract on `DeserHeap0`. -/
theorem cli_do_reserve_fresh_u8_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveFreshU8DeserSpec γ pl selfPtr oldPtr
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) :=
  cli_do_reserve_fresh_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hctxP hrt hm selfPtr oldPtr gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400

/-- Pooled `cliDoReserveAtom` grow (`oldCap ≥ 1`, `u8`) contract on `DeserHeap0`. -/
theorem cli_do_reserve_grow_u8_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliDoReserveAtom.id) ctx
      (cliDoReserveGrowU8DeserSpec γ pl selfPtr oldPtr oldCap bs
        gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400) :=
  cli_do_reserve_grow_u8_deser_impl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hctxP hrt hm selfPtr oldPtr oldCap bs gid0 ma0 m0 paFloor saFloor len add remPhys remSlots6400

private theorem pack_spe_copy_err (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (tag : Nat) (err : SignalProtocolError) (payload40 : List (BitVec 8))
    (hp48 : p.toNat + 48 ≤ 2 ^ 64) (hcopy : isSpeCopyTag tag = true)
    (hmatch : SpeMatchesModel (.copy tag payload40) err) (hlen : payload40.length = 40) :
    (ptsToU64 p .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗ ptsTo (p + 8#64) .full payload40) ⊢
    SignalProtocolErrorOwn block p .full err := by
  dsimp only [SignalProtocolErrorOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag payload40))
  dsimp only [SignalProtocolErrorValOwn]
  exact pure_sepConj_intro_left hmatch (pure_sepConj_intro_left ⟨hp48, hcopy, hlen⟩ Entails.rfl)

private theorem spe_match_noKeyType (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 7 pl40) .noKeyTypeIdentifier := fun _ h => by cases h

private theorem spe_match_badKeyLen (n : Nat) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 33 pl40) (.badKeyLength n) := fun _ h => by cases h

private theorem spe_match_badKeyType (b : BitVec 8) (pl40 : List (BitVec 8)) :
    SpeMatchesModel (.copy 31 pl40) (.badKeyType b) := fun _ h => by cases h

private theorem zext64_trunc8 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by revert b; decide

private theorem byte_eq_of_zext32_eq8 {b : BitVec 8}
    (h : BitVec.zeroExtend 32 b = BitVec.truncate 32 8#64) : b = 8#8 := by
  revert b h; decide

section KemPubDeser

attribute [local irreducible] ResultNeg2Own SignalProtocolErrorOwn RustBoxSliceOwn

set_option maxHeartbeats 400000 in
private theorem kem_pub_deserialize_deser_atom_impl
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeDeserSpec γ pl sretPtr slicePtr dqSlice bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliKemPubDeserializeAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have v2c := hplP.no_veneers cliKemPubDeserializeAtom.id 0x2c
  have v4c := hplP.no_veneers cliKemPubDeserializeAtom.id 0x4c
  have v58 := hplP.no_veneers cliKemPubDeserializeAtom.id 0x58
  have v6c := hplP.no_veneers cliKemPubDeserializeAtom.id 0x6c
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor 1568 remPhys remSlots6400
  have hheap_drop :
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 ⊢
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys 1568) (remSlots6400 - poolAllocSlots6400 1568) :=
    deserHeap0_mono γ pl (Nat.sub_le _ _) (Nat.sub_le _ _)
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [kemPublicKeyDeserializeDeserSpec]
  refine reaches_pull_pure_4
    fun ⟨hx0, hx1, hx2, hlen63, hsret48, hslice_bnd, hphys, hslots⟩ => ?_
  subst hx0 hx1; sym_stack_alloc 48
  cases bs with
  | nil =>
    dsimp only [kemPublicKeyDecode, List.length_nil] at hx2 ⊢
    rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide)]
    refine reaches_mat_uninit (rb.x0 + 8#64) 40 (by sep_cancel; exact Entails.rfl)
      fun tail40 htail40 => ?_
    sym_steps; sym_branch hcbz
    · sym_steps; sym_stack_free; sep_rw [hheap_drop]; sym_ret
      have htag7 : (0x8000000000000007#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
      have hspe := pack_spe_copy_err (MallocngBlock γ) rb.x0 7 .noKeyTypeIdentifier tail40 hsret48
        (by decide) (spe_match_noKeyType tail40) htail40
      refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
      dsimp only [ptsToU64] at hspe; rw [← htag7] at hspe
      sep_rw [hspe]; dsimp only; sep_cancel
    · exfalso; simp [hx2] at hcbz
  | cons b0 rest =>
    have hlen64 : (b0 :: rest).length < 2 ^ 64 := by omega
    have hx2_ne0 : BitVec.ofNat 64 (b0 :: rest).length ≠ 0#64 := ofNat64_ne_zero (by simp) hlen64
    have hcons : ptsTo rb.x1 dqSlice (b0 :: rest) =
        (ptsTo rb.x1 dqSlice [b0] ∗ ptsTo (rb.x1 + 1#64) dqSlice rest) := by
      change ptsTo rb.x1 dqSlice ([b0] ++ rest) = _
      rw [ptsTo_append (by simp at hslice_bnd ⊢; omega)]; rfl
    rw [hcons]
    by_cases hb0 : b0 = 8#8
    · subst hb0
      by_cases h1569 : (8#8 :: rest).length = 1569
      · have hrest_len : rest.length = 1568 := by simp at h1569; omega
        have hdec : kemPublicKeyDecode (8#8 :: rest) = .ok rest := by
          simp [kemPublicKeyDecode, hrest_len]
        rw [hdec]
        rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
            ptsToUninit_add (addr := rb.x0 + 8#64) (m := 16) (n := 24) (by decide)]
        simp only [BitVec.add_assoc]
        refine reaches_mat_uninit (rb.x0 + 24#64) 24 (by sep_cancel; exact Entails.rfl)
          fun pad24 hpad24 => ?_
        sym_steps; sym_branch hcbz
        · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
        · sym_steps; sym_call hklen
          sym_open_inv as ⟨hkret⟩
          rw [hkret, hx2, h1569]; sym_steps; sym_call hshim; sym_steps
          have hpure_a :
              (1568#64 : BitVec 64).toNat = 1568 ∧
              1 ≤ 1568 ∧ 1568 ≤ 2 ^ 30 ∧
              (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1568 ∧
              poolAllocPhys 1568 ≤ remPhys ∧ poolAllocSlots6400 1568 ≤ remSlots6400 :=
            ⟨rfl, by decide, by decide, by decide, by decide, hphys, hslots⟩
          sym_call halloc
          sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
          obtain ⟨outPtr, hout_eq⟩ := exists_eq_of_ne hout_ne
          rw [hout_eq] at hout_ne hout_bnd ⊢
          have h1568n : (1568#64 : BitVec 64).toNat = 1568 := rfl
          sym_branch hoom
          · exfalso; simp [hout_ne] at hoom
          · sym_steps
            have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx
                (memcpyUninitSpec dqSlice rest) :=
              AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dqSlice rest hplP.sym_memcpy)
            have hmc_pure :
                rest.length = (1568#64 : BitVec 64).toNat ∧
                outPtr.toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
                (rb.x1 + 1#64).toNat + (1568#64 : BitVec 64).toNat ≤ 2 ^ 64 := by
              rw [h1568n]; refine ⟨hrest_len, by omega, ?_⟩
              simp [hrest_len] at hslice_bnd; bv_omega
            rw [show ptsToUninit outPtr 1568 = ptsToUninit outPtr (1568#64 : BitVec 64).toNat from rfl]
            sym_call hmc; sym_steps; sym_stack_free
            have hstp8 :
                ptsTo (rb.x0 + 8#64) .full (leBytes64 outPtr ++ leBytes64 1568#64) =
                  (ptsToU64 (rb.x0 + 8#64) .full outPtr ∗
                    ptsToU64 (rb.x0 + 16#64) .full 1568#64) := by
              rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; simp only [BitVec.add_assoc]; rfl
            sep_rw [Entails.of_eq hstp8]; sep_rw [Entails.of_eq hcons.symm]; sym_ret
            refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own; sep_cancel
            refine Entails.trans ?_ (sepExists_intro _ pad24)
            unfold RustBoxSliceOwn; dsimp only [ptsToU64]
            simp only [hrest_len, show ¬(1568 = 0) by decide, ↓reduceIte, BitVec.add_assoc]
            refine pure_sepConj_intro_left ⟨hsret48, by decide, hpad24⟩ ?_
            sep_cancel; refine Entails.trans ?_ (sepExists_intro _ outPtr)
            refine pure_sepConj_intro_left ⟨by bv_omega, by decide, hout_ne, by omega⟩ ?_
            sep_cancel
      · have hrest_ne : rest.length ≠ 1568 := by simp at h1569; omega
        have hdec : kemPublicKeyDecode (8#8 :: rest) =
            .error (.badKeyLength (8#8 :: rest).length) := by
          simp [kemPublicKeyDecode, hrest_ne]
        rw [hdec]
        rw [ptsToUninit_add (addr := rb.x0) (m := 16) (n := 32) (by decide)]
        refine reaches_mat_uninit (rb.x0 + 16#64) 32 (by sep_cancel; exact Entails.rfl)
          fun tail32 htail32 => ?_
        sym_steps; sym_branch hcbz
        · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
        · sym_steps; sym_call hklen
          sym_open_inv as ⟨hkret⟩
          rw [hkret]; sym_steps; sym_branch hne_len
          · sym_steps; sym_stack_free
            have hstp0 :
                ptsTo rb.x0 .full (leBytes64 0x8000000000000021#64 ++ leBytes64 rb.x2) =
                  (ptsToU64 rb.x0 .full (speTagBaseWord + 33#64) ∗
                    ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2)) := by
              rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
            sep_rw [Entails.of_eq hstp0]
            have hjoin40 :
                (ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2) ∗
                  ptsTo (rb.x0 + 16#64) .full tail32) =
                  ptsTo (rb.x0 + 8#64) .full (leBytes64 rb.x2 ++ tail32) := by
              rw [ptsTo_append (by simp [leBytes64, htail32])]
              simp only [show (leBytes64 rb.x2).length = 8 from rfl, BitVec.add_assoc]; rfl
            sep_rw [Entails.of_eq hjoin40]; sep_rw [Entails.of_eq hcons.symm]; sep_rw [hheap_drop]; sym_ret
            have hspe := pack_spe_copy_err (MallocngBlock γ) rb.x0 33
              (.badKeyLength (8#8 :: rest).length) (leBytes64 rb.x2 ++ tail32) hsret48
              (by decide) (spe_match_badKeyLen (8#8 :: rest).length _)
              (by simp [leBytes64, htail32])
            refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
            sep_rw [hspe]; dsimp only; sep_cancel
          · exfalso
            rw [hx2] at hne_len; simp only [bne_eq_false_iff_eq] at hne_len
            have ht := congrArg BitVec.toNat hne_len
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht; exact h1569 ht
    · have hdec : kemPublicKeyDecode (b0 :: rest) = .error (.badKeyType b0) := by
        simp [kemPublicKeyDecode, hb0]
      rw [hdec]
      rw [ptsToUninit_add (addr := rb.x0) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := rb.x0 + 8#64) (m := 1) (n := 39) (by decide)]
      simp only [BitVec.add_assoc]
      refine reaches_mat_uninit (rb.x0 + 9#64) 39 (by sep_cancel; exact Entails.rfl)
        fun tail39 htail39 => ?_
      sym_steps; sym_branch hcbz
      · exfalso; simp [hx2] at hcbz; exact hx2_ne0 hcbz
      · sym_steps; sym_branch hneb8
        · sym_steps; sym_stack_free
          rw [zext64_trunc8 b0]
          have hjoin40 :
              (ptsTo (rb.x0 + 8#64) .full [b0] ∗ ptsTo (rb.x0 + 9#64) .full tail39) =
                ptsTo (rb.x0 + 8#64) .full (b0 :: tail39) := by
            change _ = ptsTo (rb.x0 + 8#64) .full ([b0] ++ tail39)
            rw [ptsTo_append (by simp [htail39])]
            simp only [List.length_singleton, BitVec.add_assoc]; rfl
          sep_rw [Entails.of_eq hjoin40]; sep_rw [Entails.of_eq hcons.symm]; sep_rw [hheap_drop]; sym_ret
          have htag31 : (0x800000000000001f#64 : BitVec 64) = speTagBaseWord + 31#64 := by decide
          have hspe := pack_spe_copy_err (MallocngBlock γ) rb.x0 31 (.badKeyType b0) (b0 :: tail39)
            hsret48 (by decide) (spe_match_badKeyType b0 _) (by simp [htail39])
          refine Entails.trans ?_ (bupd_intro _); unfold ResultNeg2Own
          dsimp only [ptsToU64] at hspe; rw [← htag31] at hspe
          sep_rw [hspe]; dsimp only; sep_cancel
        · exfalso
          simp only [bne_eq_false_iff_eq] at hneb8
          exact hb0 (byte_eq_of_zext32_eq8 hneb8)

end KemPubDeser

/-- Pooled `<kem::Key<Public>>::deserialize` contract on `DeserHeap0`. -/
theorem kem_pub_deserialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKemPubDeserializeAtom.id) ctx
      (kemPublicKeyDeserializeDeserSpec γ pl sretPtr slicePtr dqSlice bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  kem_pub_deserialize_deser_atom_impl hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hctxP hrt hm hklen sretPtr slicePtr dqSlice bs
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Pooled `<kem::Key<Public>>::serialize` contract on `DeserHeap0`. -/
theorem kem_pub_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplP : CliParsePlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (rawPtr : BitVec 64) (dq : Dfrac) (rawBs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr cliKemPubSerializeAtom.id) ctx
      (kemPublicKeySerializeDeserSpec γ pl rawPtr dq rawBs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  have hcode : ctx ⊢ CodeAtomLoaded cliKemPubSerializeAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hmc_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    Entails.trans hctxP (by unfold CliParseLoadedCtx; sep_cancel)
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplP.runtime hrt
  have halloc := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP.runtime hrt hm gid0 ma0 m0 paFloor saFloor (1 + rawBs.length)
    remPhys remSlots6400
  have v34 := hplP.no_veneers cliKemPubSerializeAtom.id 0x34
  have v44 := hplP.no_veneers cliKemPubSerializeAtom.id 0x44
  have v68 := hplP.no_veneers cliKemPubSerializeAtom.id 0x68
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [kemPublicKeySerializeDeserSpec]
  refine reaches_pull_pure_4 fun ⟨hx0, hx1, hraw_bnd, hout_1g, hphys, hslots⟩ => ?_
  subst hx0
  have hout63 : 1 + rawBs.length < 2 ^ 63 := by omega
  have hraw64 : rawBs.length < 2 ^ 64 := by omega
  have hout64 : 1 + rawBs.length < 2 ^ 64 := by omega
  have hx19_eq : rb.x1 + 1#64 = BitVec.ofNat 64 (1 + rawBs.length) := by
    rw [hx1]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]
    change (rawBs.length + 1) % 2 ^ 64 = (1 + rawBs.length) % 2 ^ 64; rw [Nat.add_comm]
  have hout_nat : (BitVec.ofNat 64 (1 + rawBs.length)).toNat = 1 + rawBs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hout64]
  sym_stack_alloc 48; sym_steps; sym_branch hovf
  · exfalso
    rw [hx1] at hovf
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64, decide_eq_true_eq] at hovf
    have : (2 ^ 64 : Nat) = 18446744073709551616 := rfl; omega
  · rw [hx19_eq]; sym_branch htbz
    · sym_steps; sym_call hshim; sym_steps
      have hpure_a :
          (BitVec.ofNat 64 (1 + rawBs.length)).toNat = 1 + rawBs.length ∧
          1 ≤ 1 + rawBs.length ∧ 1 + rawBs.length ≤ 2 ^ 30 ∧
          (1#64 : BitVec 64).toNat ≤ 16 ∧ (1#64 : BitVec 64).toNat ≤ 1 + rawBs.length ∧
          poolAllocPhys (1 + rawBs.length) ≤ remPhys ∧
          poolAllocSlots6400 (1 + rawBs.length) ≤ remSlots6400 :=
        ⟨hout_nat, by omega, hout_1g, by decide, by change 1 ≤ _; omega, hphys, hslots⟩
      sym_call halloc
      sym_open_inv as ⟨hout_ne, _, _, hout_bnd⟩
      obtain ⟨outPtr, hout_eq⟩ := exists_eq_of_ne hout_ne
      rw [hout_eq] at hout_ne hout_bnd ⊢
      sym_branch hoom
      · exfalso; simp [hout_ne] at hoom
      · rw [ptsToUninit_add (addr := outPtr) (m := 1) (n := rawBs.length) (by omega)]
        sym_steps
        have h8b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#8 := rfl
        rw [h8b]
        by_cases hz : rawBs.length = 0
        · have hnil : rawBs = [] := List.eq_nil_of_length_eq_zero hz; subst hnil
          simp only [List.length_nil, ptsToUninit_zero, Nat.add_zero] at hx1 hout_bnd ⊢
          sym_branch hcbz
          · sym_steps; sym_stack_free; sym_ret
            refine Entails.trans ?_ (bupd_intro _); sep_cancel
            dsimp only [BoxSliceRegsOwn]
            simp only [List.length_singleton, show ¬(1 = 0) by decide, ↓reduceIte]
            exact pure_sepConj_intro_left ⟨by decide, hout_ne, hout_bnd, trivial⟩ (by sep_cancel)
          · exfalso; simp [hx1] at hcbz
        · have hne0 : BitVec.ofNat 64 rawBs.length ≠ 0#64 := ofNat64_ne_zero hz hraw64
          have hraw_nat : (BitVec.ofNat 64 rawBs.length).toNat = rawBs.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hraw64]
          sym_branch hcbz
          · exfalso; rw [hx1] at hcbz; simp [hne0] at hcbz
          · sym_steps; rw [hx1]
            have hmc : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq rawBs) :=
              AbiCallOk.mono_ctx hmc_ctx (memcpy_uninit_sym_ok dq rawBs hplP.sym_memcpy)
            have hmc_pure :
                rawBs.length = (BitVec.ofNat 64 rawBs.length).toNat ∧
                (outPtr + 1#64).toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 ∧
                rb.x0.toNat + (BitVec.ofNat 64 rawBs.length).toNat ≤ 2 ^ 64 := by
              rw [hraw_nat]; refine ⟨rfl, by bv_omega, hraw_bnd⟩
            rw [show ptsToUninit (outPtr + 1#64) rawBs.length =
              ptsToUninit (outPtr + 1#64) (BitVec.ofNat 64 rawBs.length).toNat by rw [hraw_nat]]
            sym_call hmc; sym_steps; sym_stack_free
            have hjoin :
                (ptsTo outPtr .full [8#8] ∗ ptsTo (outPtr + 1#64) .full rawBs) =
                  ptsTo outPtr .full (8#8 :: rawBs) := by
              change _ = ptsTo outPtr .full ([8#8] ++ rawBs)
              rw [ptsTo_append (by simp; omega)]; rfl
            sep_rw [Entails.of_eq hjoin]; sym_ret
            refine Entails.trans ?_ (bupd_intro _); sep_cancel
            dsimp only [BoxSliceRegsOwn]
            have hlen_eq : (8#8 :: rawBs).length = 1 + rawBs.length := by simp [Nat.add_comm]
            rw [hlen_eq]
            split
            · omega
            · exact pure_sepConj_intro_left ⟨hout63, hout_ne, hout_bnd, rfl⟩ (by sep_cancel)
    · exfalso; rw [bit63_false_of_lt_pow63 hout63] at htbz; simp at htbz

/-- `0-sorry` assembly of `KeygenPoolContracts` from `PoolAlloc5c1a`, `C01`, `C02`, and `write_file`. -/
theorem keygen_pool_contracts_of_parts
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : CliParsePlacement pl) (hplS : CliStoresPlacement pl)
    (hctxP : ctx ⊢ CliParseLoadedCtx pl) (hctxS : ctx ⊢ CliStoresLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hgrowF : ∀ selfPtr oldPtr gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryFreshDeserSpec γ pl selfPtr oldPtr gid0 ma0 m0 paF saF rp rs))
    (hgrowG : ∀ selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr growOneDirEntryAtom.id) ctx
        (growOneDirEntryGrowDeserSpec γ pl selfPtr oldPtr oldCap bs gid0 ma0 m0 paF saF rp rs))
    (htoOwn : ∀ sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr strToOwnedAtom.id) ctx
        (strToOwnedDeserSpec γ pl sretPtr strPtr dqStr bs gid0 ma0 m0 paF saF rp rs))
    (hputS : ∀ dirPtr pathPtr keyStringPtr valVecPtr pathLen changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStringAtom.id) ctx
        (dirPutStringDeserSpec γ pl dirPtr pathPtr keyStringPtr valVecPtr pathLen
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs))
    (hputStr : ∀ dirPtr pathPtr keyPtr valVecPtr pathLen dqKey changed nameBytes valBytes
      gid0 ma0 m0 paF saF rp rs,
      AbiCallOk onExit (pl.atomAddr cliDirPutStrAtom.id) ctx
        (dirPutStrDeserSpec γ pl dirPtr pathPtr keyPtr valVecPtr pathLen dqKey
          changed nameBytes valBytes gid0 ma0 m0 paF saF rp rs))
    (hklen : AbiCallOk onExit (pl.symAddr kemPublicKeyLengthSym) ctx kemPublicKeyLengthSpec)
    (hwrite : ∀ pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes,
      AbiCallOk onExit (pl.symAddr writeFileSym) ctx
        (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes entries pathBytes bytes)) :
    KeygenPoolContracts onExit pl ctx γ where
  rust_alloc_ok := rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  rust_realloc_ok := rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  rust_dealloc_ok := rust_dealloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hrt hm
  grow_one_dir_entry_fresh_ok := hgrowF
  grow_one_dir_entry_grow_ok := hgrowG
  str_to_owned_ok := htoOwn
  dir_put_string_ok := hputS
  dir_put_str_ok := hputStr
  decimal_ok := decimal_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hplS hctxP hctxS hrt hm
  path_ok := path_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    hplP hplS hctxP hctxS hrt hm
  address_text_ok := address_text_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hplS hctxP hctxS hrt hm
  slice_concat2_ok := slice_concat2_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplP hctxP hrt hm
  do_reserve_fresh_u8_ok := cli_do_reserve_fresh_u8_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  do_reserve_grow_u8_ok := cli_do_reserve_grow_u8_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  kem_pub_key_len_ok := hklen
  kem_pub_deserialize_ok := kem_pub_deserialize_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm hklen
  kem_pub_serialize_ok := kem_pub_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs
    randPtr rand16 secureByte γ hplP hctxP hrt hm
  write_file_ok := hwrite

end LibsignalBinary.Proofs.Cli.KeygenPoolIo
