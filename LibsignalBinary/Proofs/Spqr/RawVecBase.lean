/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.SpqrV5FinishGrowDecomp
import GeneratedLean.VDec.SpqrV5DoReserveDecomp

/-!
# SPQR v1.6.0 `RawVecInner::{finish_grow, do_reserve_and_handle}` (`LibsignalBinary.Proofs.Spqr.RawVecBase`)

Proves `0-sorry` `AbiCallOk` contracts via ProofLib V5 (`MidProg` + `Arm64ProgLinked`) for the
`spqr` crate's shared `RawVecInner` allocation helpers in `LibsignalBinary`:
1. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) — fresh and realloc growth;
2. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) — fresh and realloc growth.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.RawVecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit Reaches
  sepExists_intro bupd_mono sepConj_assoc ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  finishGrowFreshSpec finishGrowReallocSpec
  doReserveFreshSpec doReserveGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_ge_double
  rawVecGrowCapGen_pos
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec unifiedRdlReallocSpec
)
open LibsignalBinary.Generated.Spqr (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom
)
open ProofLib.V4 (V4Fn CallConv CallConvTable evalBinOp)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64AtomHints Arm64EnvCtx
  aapcs64CallConv arm64CallConvTableOf checkArm64Atom fnUsesTlsBase
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn)
open ProofLib.Arm64.V5 (
  Arm64ExtSound arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr aapcs64GprVals
)
open GeneratedLean.VDec.SpqrV5FinishGrowDecomp (
  spqrFinishGrow_ccEntries spqrFinishGrow_hints spqrFinishGrow_l1
)
open GeneratedLean.VDec.SpqrV5DoReserveDecomp (
  spqrDoReserve_ccTable spqrDoReserve_hints spqrDoReserve_l1
)

abbrev spqrFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCs9vWyNfiRYgx_4spqrAtom
abbrev spqrDoReserveAtom :=
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECs9vWyNfiRYgx_4spqrAtom

/-! ## 1. Shared Arithmetic & Separation-Logic Helpers -/

theorem max_malloc_req_lt_pow64 : MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [MAX_MALLOC_REQ]; omega

theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by sep_perm
  rw [h]; exact Reaches.pure_left hk

theorem sp_out_no_wrap {sp : BitVec 64} (h64 : 64 ≤ sp.toNat) :
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h64)]; rfl
  have hadd : ((sp - 64#64) + 8#64).toNat = (sp.toNat - 64) + 8 := by
    rw [BitVec.toNat_add, hsub, h8]
    exact Nat.mod_eq_of_lt (by omega)
  omega

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ.symm

theorem out_pair_eq (sp newPtr reqBv : BitVec 64) (R : SepProp) :
    (ptsToU64 (sp - 64#64 + 16#64) .full newPtr ∗
      (ptsToU64 (sp - 64#64 + 24#64) .full reqBv ∗ R)) =
      (ptsTo (sp - 64#64 + 16#64) .full (leBytes64 newPtr ++ leBytes64 reqBv) ∗ R) := by
  rw [← sepConj_assoc]
  have ha : sp - 64#64 + 24#64 = (sp - 64#64 + 16#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha, ptsToU64_pair_eq]

theorem bupd_post_ptr {ctx : SepProp} {selfPtr newPtr capBv : BitVec 64}
    {newReq : Nat} {tail : BitVec 64 → SepProp}
    (h : (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
      |==> (⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr)) :
    (ctx ∗ ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗ tail newPtr) ⊢
    |==> (∃ₛ p : BitVec 64,
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) :=
  Entails.trans h (bupd_mono (sepExists_intro
    (fun p =>
      ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + newReq ≤ USER_VA_LIMIT ∧ p.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full capBv ∗ ptsToU64 (selfPtr + 8#64) .full p ∗ tail p) newPtr))

theorem bv_max_if {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if BitVec.ofNat 64 y < BitVec.ofNat 64 x then BitVec.ofNat 64 x else BitVec.ofNat 64 y) =
      BitVec.ofNat 64 (Nat.max x y) := by
  have hlt_iff : (BitVec.ofNat 64 y < BitVec.ofNat 64 x) ↔ y < x := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases hlt : y < x
  · simp [hlt_iff.mpr hlt, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · simp [show ¬ (BitVec.ofNat 64 y < BitVec.ofNat 64 x) from fun h => hlt (hlt_iff.mp h),
      Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private def regsOfGpr (xs : List (BitVec 64)) : MachineRegs :=
  { ({} : MachineRegs) with
    x0 := xs.getD 0 0#64, x1 := xs.getD 1 0#64, x2 := xs.getD 2 0#64,
    x3 := xs.getD 3 0#64, x4 := xs.getD 4 0#64, x5 := xs.getD 5 0#64 }

private theorem umulh_eq_zero_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) : evalBinOp .mulhU .w64 a b = 0#64 := by
  apply BitVec.eq_of_toNat_eq; dsimp [evalBinOp, ProofLib.V4.W.bits]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64)]

private theorem mul_eq_ofNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) : a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64)]

private theorem mul_toNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ MAX_MALLOC_REQ) : (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64)]

private theorem isize_hi_cond_false {sz align : BitVec 64}
    (hsz : sz.toNat ≤ MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    ((0x8000000000000000#64 - align).ule sz &&
      !(sz - (0x8000000000000000#64 - align) == 0#64)) = false := by
  have hsub : (0x8000000000000000#64 - align).toNat = 2 ^ 63 - align.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]; rfl
  have hule : (0x8000000000000000#64 - align).ule sz = false := by
    rw [BitVec.ule, decide_eq_false_iff_not]; dsimp [MAX_MALLOC_REQ] at hsz; omega
  rw [hule]; rfl

private theorem ptsToUninit_24_split (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := AtomSep.ptsToUninit_split p 8 16 (by decide)
  have h2 := AtomSep.ptsToUninit_split (p + 8#64) 8 8 (by decide)
  rw [show (p + 8#64) + 8#64 = p + 16#64 from by rw [BitVec.add_assoc]; rfl] at h2
  exact h1.trans (congrArg (ptsToUninit p 8 ∗ ·) h2)

private theorem entails_pure_left {φ : Prop} {R Q : SepProp} (h : φ → R ⊢ Q) : (⌜φ⌝ ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_right h)

private theorem entails_pure_intro_left {φ : Prop} {P R : SepProp} (hφ : φ) (h : P ⊢ R) : P ⊢ (⌜φ⌝ ∗ R) :=
  Entails.trans (AtomSep.pure_sepConj_intro_right hφ h) (by sep_perm)

private theorem entails_ctx_pure {ctx : SepProp} {φ : Prop} {R Q : SepProp}
    (h : φ → (ctx ∗ R) ⊢ Q) : (ctx ∗ ⌜φ⌝ ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_right h)

private theorem entails_exists_left {α : Type} {F : α → SepProp} {R Q : SepProp}
    (h : ∀ a, (F a ∗ R) ⊢ Q) : ((∃ₛ a, F a) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact AtomSep.sepExists_elim h

/-! ## 2. Private V5 Cert Views (`liveVeneers` + `x0` Return Tracking) -/

private def mapIdxList {α β : Type} (f : Nat → α → β) : Nat → List α → List β
  | _, [] => []
  | i, x :: xs => f i x :: mapIdxList f (i + 1) xs

private def markDeadHints (deadIds : List Nat) (h : Arm64AtomHints) : Arm64AtomHints :=
  { h with blocks := mapIdxList (fun i b =>
      if deadIds.contains i then { b with insnsLen := 0, entryLocs := [], dead := true } else b) 0 h.blocks }

private def fgCcTableWithRet : CallConvTable Arm64Loc :=
  arm64CallConvTableOf ((0, aapcs64CallConv 6 1 0 0 false) :: spqrFinishGrow_ccEntries.tail)

/-- Thread `x0` through blocks 1, 10, 11 of `spqrFinishGrow` so `finish_grow` returns `x0` (`newPtr`). -/
private def fgHints (deadIds : List Nat) : Arm64AtomHints :=
  markDeadHints deadIds
    { spqrFinishGrow_hints with
      blocks := mapIdxList (fun i b =>
        match i with
        | 1 => { b with entryLocs := b.entryLocs ++ [(.x 0, 9)] }
        | 10 => { b with entryLocs := b.entryLocs ++ [(.x 0, 3)] }
        | 11 => { b with entryLocs := b.entryLocs ++ [(.x 0, 4)] }
        | _ => b) 0 spqrFinishGrow_hints.blocks }

private def fgL1 (isFresh : Bool) : V4Fn :=
  { spqrFinishGrow_l1 with
    blocks := mapIdxList (fun i b =>
      match i with
      | 0 => { b with term := .condBr 0 11 [24, 1, 12, 10, 15] 1 [24, 23, 22, 21, 20, 19, 1, 12, 10, 15] }
      | 1 => { b with params := .int .w64 :: b.params
                      term := .condBr 0 11 [24, 18, 17, 16, 15] 2 [23, 22, 19, 15, 12, 9] }
      | 2 => { b with term := if isFresh then .condBr 0 5 [4, 3, 2] 3 []
                              else .condBr 0 5 [] 3 [7, 6, 5, 4, 3, 2] }
      | 3 => if isFresh then { params := [], ops := [], term := .unreachable }
             else { b with term := .condBr 0 9 [2, 14, 13] 4 [] }
      | 4 | 7 | 8 => { params := [], ops := [], term := .unreachable }
      | 5 => if isFresh then { b with term := .condBr 0 8 [] 6 [4, 3, 2] }
             else { params := [], ops := [], term := .unreachable }
      | 6 => if isFresh then { b with term := .condBr 0 9 [2, 9, 8] 7 [] }
             else { params := [], ops := [], term := .unreachable }
      | 9 => { b with term := .br 10 [7, 2, 6, 5] }
      | 10 => { b with params := .int .w64 :: b.params, term := .br 11 [7, 6, 0, 2, 5] }
      | 11 => { b with params := .int .w64 :: b.params, term := .ret [5] }
      | _ => b) 0 spqrFinishGrow_l1.blocks }

private def drLiveHints : Arm64AtomHints := markDeadHints [3] spqrDoReserve_hints

private def drLiveL1 : V4Fn :=
  { spqrDoReserve_l1 with
    blocks := mapIdxList (fun i b =>
      match i with
      | 0 => { b with term := match b.term with | .condBr c t _ f fa => .condBr c t [] f fa | t => t }
      | 3 => { params := [], ops := [], term := .unreachable }
      | _ => b) 0 spqrDoReserve_l1.blocks }

private theorem fgFresh_atom_ok :
    checkArm64Atom spqrFinishGrowAtom fgCcTableWithRet (fgHints [3, 4, 7, 8]) (fgL1 true) = true := by
  decide +kernel
private theorem fgFresh_no_tls : fnUsesTlsBase (fgL1 true) = false := by decide +kernel
private theorem fgRealloc_atom_ok :
    checkArm64Atom spqrFinishGrowAtom fgCcTableWithRet (fgHints [4, 5, 6, 7, 8]) (fgL1 false) = true := by
  decide +kernel
private theorem fgRealloc_no_tls : fnUsesTlsBase (fgL1 false) = false := by decide +kernel
private theorem drLive_atom_ok :
    checkArm64Atom spqrDoReserveAtom spqrDoReserve_ccTable drLiveHints drLiveL1 = true := by
  decide +kernel
private theorem drLive_no_tls : fnUsesTlsBase drLiveL1 = false := by decide +kernel

private theorem fgCc_lookup0 : fgCcTableWithRet.lookup 0 = some (aapcs64CallConv 6 1 0 0 false) := by decide
private theorem fgCc_lookup1 : fgCcTableWithRet.lookup 1 = some (aapcs64CallConv 4 1 0 0 false) := by decide
private theorem fgCc_lookup2 : fgCcTableWithRet.lookup 2 = some (aapcs64CallConv 0 0 0 0 false) := by decide
private theorem fgCc_lookup3 : fgCcTableWithRet.lookup 3 = some (aapcs64CallConv 2 1 0 0 false) := by decide
private theorem drCc_lookup0 : spqrDoReserve_ccTable.lookup 0 = some (aapcs64CallConv 5 0 0 0 false) := by decide
private theorem drCc_lookup1 : spqrDoReserve_ccTable.lookup 1 = some (aapcs64CallConv 6 0 0 0 false) := by decide

private theorem atomLiveVeneersLoaded_of_allowed (atom : AtomSep.ObjLink.CodeAtom)
    (hints : Arm64AtomHints) (pl : LinkPlacement) (allowed : List Nat)
    (hchk : atom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
            decide (r.offset < b.off + b.insnsLen * 4)) then
          allowed.contains r.offset
        else true
      else true) = true)
    (hnone : ∀ off ∈ allowed, pl.veneerAt atom.id off = none) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hr' := List.all_eq_true.mp hchk r hr
  have hk : (r.kind == .call26 || r.kind == .jump26) = true := by rcases hkind with h | h <;> simp [h]
  have hany : hints.blocks.any (fun b => !b.dead && decide (b.off ≤ r.offset) &&
      decide (r.offset < b.off + b.insnsLen * 4)) = true := by
    rw [List.any_eq_true]; rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩; exact ⟨b, hb, by simp [hnd, hlo, hhi]⟩
  rw [hk, hany] at hr'
  simp only [ite_true, List.contains_eq_mem, decide_eq_true_eq] at hr'
  exact hnone r.offset hr'

private def fgSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.symAddr rustReallocSym
  | 1 => pl.symAddr rustNoAllocShimSym
  | 2 => pl.symAddr rustAllocSym
  | _ => pl.atomAddr spqrFinishGrowAtom.id

private theorem fgLive_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {isFresh : Bool} {deadIds : List Nat} {ext : Arm64EnvCtx}
    {stackOf : ProofLib.V4.SymId → Nat} {maxCalleeStack : Nat}
    (hSym : ext.symAddr = fgSymAddr pl) (hCc : ext.callConvs = fgCcTableWithRet)
    (hStack10 : stackOf 10 = 48 + maxCalleeStack)
    (hExt : Arm64ExtSound onExit ctx ext stackOf .sysv)
    (hNoTls : fnUsesTlsBase (fgL1 isFresh) = false)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven : emp ⊢ AtomLiveVeneersLoaded spqrFinishGrowAtom (fgHints deadIds) pl)
    (hAtomOk : checkArm64Atom spqrFinishGrowAtom fgCcTableWithRet (fgHints deadIds) (fgL1 isFresh) = true)
    (hStackLe : stackOf 0 ≤ maxCalleeStack ∧ stackOf 1 ≤ maxCalleeStack ∧ stackOf 2 ≤ maxCalleeStack) :
    Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 10
        { fn := fgL1 isFresh, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout (fgHints deadIds).frameSize (fgHints deadIds).chunks })
      ext stackOf .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (by rw [hCc]; exact fgCc_lookup0) ?_
  intro envCtx _hEnvSym _hInd _hEnvCc hCalls
  have hCtxEmp : ctx ⊢ emp := by sep_cancel
  rw [hSym, hStack10]; rw [hCc] at hCalls
  exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit spqrFinishGrowAtom pl ctx fgCcTableWithRet (aapcs64CallConv 6 1 0 0 false)
    (fgHints deadIds) (fgL1 isFresh) envCtx maxCalleeStack (fun d => stackOf d.sym)
    fgCc_lookup0 (fun _ hl => hl) hNoTls hcode (Entails.trans hCtxEmp hven) hAtomOk
    (by
      intro d hd; change d ∈ spqrFinishGrow_hints.callees at hd
      simp only [spqrFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact hStackLe.1
      · exact hStackLe.2.1
      · exact hStackLe.2.2)
    (by
      intro d calleeCc sig sp hd hCcD hSigD hCallD
      change d ∈ spqrFinishGrow_hints.callees at hd
      simp only [spqrFinishGrow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, fgSymAddr] using
          hCalls 0 1 calleeCc sig sp hCcD hSigD hCallD
      · refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, fgSymAddr] using
          hCalls 1 2 calleeCc sig sp hCcD hSigD hCallD
      · refine ⟨rfl, ?_⟩
        simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hSym, fgSymAddr] using
          hCalls 2 3 calleeCc sig sp hCcD hSigD hCallD)
    (by intro _ h; cases h) (indCalleeStack := fun _ => 0)

/-! ## 3. `RawVecInner::finish_grow` (`spqrFinishGrowAtom`) -/

/-- Parametric fresh-allocation contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def finishGrowFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

#derive_abi_frames finishGrowFreshUnifiedSpec

/-- Parametric growth contract for `RawVecInner::finish_grow` (`rfl`-equal to
`finishGrowReallocSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def finishGrowReallocUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ maxReq ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - reallocPhys newReq + freeRefund oldReq)
      (slotsAvail - reallocSlots newReq)

#derive_abi_frames finishGrowReallocUnifiedSpec

theorem spqr_finish_grow_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
        outPtr physAvail slotsAvail allocStackNeed) := by
  let allocSpec := unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed
  let fgSpec := finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots outPtr physAvail slotsAvail allocStackNeed
  let stackOf : ProofLib.V4.SymId → Nat | 2 => allocStackNeed | 10 => 48 + allocStackNeed | _ => 0
  let ext0 := Arm64EnvCtx.empty (fgSymAddr pl) fgCcTableWithRet
  let ext1 := ext0.withCall 1 2 (mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp))
  let ext := ext1.withCall 2 3 (mkV4GprSpec 3 2 1
    (fun xs => allocSpec.pre (regsOfGpr xs)) (fun xs rs => allocSpec.post (regsOfGpr xs) (regsOfGpr rs)))
  have hExt1 : Arm64ExtSound onExit ctx ext1 stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 0) (nRets := 0)
      (arm64ExtSound_empty (fgSymAddr pl) fgCcTableWithRet stackOf) fgCc_lookup2 (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hshim
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv :=
    arm64ExtSound_withCall_abiCallOk_gpr (nArgs := 2) (nRets := 1) hExt1 fgCc_lookup3 (Nat.le_refl _)
      (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) halloc
  have hVen : emp ⊢ AtomLiveVeneersLoaded spqrFinishGrowAtom (fgHints [3, 4, 7, 8]) pl :=
    atomLiveVeneersLoaded_of_allowed spqrFinishGrowAtom (fgHints [3, 4, 7, 8]) pl [0x68, 0x74]
      (by decide +kernel) (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
                              rcases hoff with rfl | rfl <;> assumption)
  have hLinked := fgLive_linked (isFresh := true) (deadIds := [3, 4, 7, 8]) (ext := ext)
    (stackOf := stackOf) (maxCalleeStack := allocStackNeed)
    rfl rfl rfl hExt fgFresh_no_tls hcode hVen fgFresh_atom_ok ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_refl _⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 6) (nRets := 1)
    hLinked fgCc_lookup0 (Nat.le_refl _)
    (fun xs => fgSpec.pre (regsOfGpr xs)) (fun xs rs => fgSpec.post (regsOfGpr xs) (regsOfGpr rs))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [fgSpec, finishGrowFreshUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine entails_ctx_pure fun ⟨hx0, hout24, hx1, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0 hx1
  have hnewMaxM := Nat.le_trans hnewMax hmaxReq_le
  have humulh := umulh_eq_zero_of_le_max hnewMaxM
  have hmul_toNat := mul_toNat_of_le_max hnewMaxM
  have hmul_eq := mul_eq_ofNat_of_le_max hnewMaxM
  have hnot_hi := isize_hi_cond_false (by rw [hmul_toNat]; exact hnewMaxM) halign16
  have hmul_ne0 : x5 * x3 ≠ 0#64 := fun h0 => by
    rw [h0] at hmul_toNat; change 0 = x5.toNat * x3.toNat at hmul_toNat; omega
  dsimp only [List.map]; prog_inline; intro ab _; prog_steps
  simp only [humulh, BitVec.sub_zero, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  prog_steps; simp only [hnot_hi, Bool.false_eq_true, ↓reduceIte]
  prog_steps; simp only [beq_iff_eq, hmul_ne0, ↓reduceIte]
  prog_steps; prog_ext_call! => _; prog_steps
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1 (xs := [x5 * x3, x4])
    (F := emp ∗ ctx ∗ ptsToUninit x0 24)
    rfl (ProofLib.Arm64.V5.Arm64EnvCtx.withCall_self _ _ _ _) rfl rfl ?_ fun newPtr => ?_
  · dsimp only [allocSpec, unifiedRdlAllocSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [sepConj_assoc]; refine entails_pure_intro_left ?_ (by sep_frame)
    rw [hmul_toNat]; exact ⟨hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩
  · dsimp only [allocSpec, unifiedRdlAllocSpec, regsOfGpr, List.getD, List.getElem?_cons_zero, Option.getD_some]
    rw [sepConj_assoc]
    refine entails_pure_left fun ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ => ?_
    prog_steps; simp only [bne_iff_ne, ne_eq, hptr_ne0, not_false_eq_true, ↓reduceIte]
    rw [ptsToUninit_24_split x0]; prog_steps
    rw [hmul_toNat] at hptr_va hptr_wrap; rw [hmul_toNat, hmul_eq]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, List.getElem?_cons_zero, Option.getD_some]
    exact entails_pure_intro_left ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ (by sep_frame)

theorem spqr_finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) :=
  spqr_finish_grow_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost outPtr physAvail slotsAvail allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

theorem spqr_finish_grow_realloc_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  let rSpec : Nat → AbiSpec := fun oldReq =>
    unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
      oldPtr bs oldReq physAvail slotsAvail reallocStackNeed
  let fgSpec := finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
    outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
  let stackOf : ProofLib.V4.SymId → Nat | 0 => reallocStackNeed | 10 => 48 + reallocStackNeed | _ => 0
  let ext : Arm64EnvCtx :=
    { symAddr := fgSymAddr pl, callConvs := fgCcTableWithRet
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = 1 ∧ ∃ oldReq : Nat,
          sp = mkV4GprSpec 1 4 1 (fun xs => (rSpec oldReq).pre (regsOfGpr xs))
            (fun xs rs => (rSpec oldReq).post (regsOfGpr xs) (regsOfGpr rs))
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId cc sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, oldReq, rfl⟩
    rw [fgCc_lookup1] at hCc; cases hCc
    simp [stackOf] at hSig; subst hSig
    exact ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 4) (nRets := 1)
      (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) (hrealloc oldReq)
  have hVen : emp ⊢ AtomLiveVeneersLoaded spqrFinishGrowAtom (fgHints [4, 5, 6, 7, 8]) pl :=
    atomLiveVeneersLoaded_of_allowed spqrFinishGrowAtom (fgHints [4, 5, 6, 7, 8]) pl [0x58]
      (by decide +kernel) (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
                              subst hoff; exact hven_realloc)
  have hLinked := fgLive_linked (isFresh := false) (deadIds := [4, 5, 6, 7, 8]) (ext := ext)
    (stackOf := stackOf) (maxCalleeStack := reallocStackNeed)
    rfl rfl rfl hExt fgRealloc_no_tls hcode hVen fgRealloc_atom_ok ⟨Nat.le_refl _, Nat.zero_le _, Nat.zero_le _⟩
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 6) (nRets := 1)
    hLinked fgCc_lookup0 (Nat.le_refl _)
    (fun xs => fgSpec.pre (regsOfGpr xs)) (fun xs rs => fgSpec.post (regsOfGpr xs) (regsOfGpr rs))
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [fgSpec, finishGrowReallocUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine entails_ctx_pure
    fun ⟨hx0, hout24, hx1_ne, hx2, hold_ne, hbsOld, holdNew, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  subst hx0 hx2
  have hnewMaxM := Nat.le_trans hnewMax hmaxReq_le
  have humulh := umulh_eq_zero_of_le_max hnewMaxM
  have hmul_toNat := mul_toNat_of_le_max hnewMaxM
  have hmul_eq := mul_eq_ofNat_of_le_max hnewMaxM
  have hnot_hi := isize_hi_cond_false (by rw [hmul_toNat]; exact hnewMaxM) halign16
  dsimp only [List.map]; prog_inline; intro ab _; prog_steps
  simp only [humulh, BitVec.sub_zero, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  prog_steps; simp only [hnot_hi, Bool.false_eq_true, ↓reduceIte]
  prog_steps; simp only [beq_iff_eq, hx1_ne, ↓reduceIte]; prog_steps
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1
    (xs := [x2, x5 * x1, x4, x5 * x3]) (F := ctx ∗ ptsToUninit x0 24)
    rfl ⟨rfl, rfl, x5.toNat * x1.toNat, rfl⟩ rfl rfl ?_ fun newPtr => ?_
  · dsimp only [rSpec, unifiedRdlReallocSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [sepConj_assoc]; refine entails_pure_intro_left ?_ (by sep_frame)
    rw [hmul_toNat]
    exact ⟨rfl, hold_ne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
  · dsimp only [rSpec, unifiedRdlReallocSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    rw [sepConj_assoc]
    refine entails_pure_left fun ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ => ?_
    prog_steps; simp only [bne_iff_ne, ne_eq, hptr_ne0, not_false_eq_true, ↓reduceIte]
    rw [ptsToUninit_24_split x0]; prog_steps
    rw [hmul_toNat] at hptr_va hptr_wrap; rw [hmul_toNat, hmul_eq]
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, List.getElem?_cons_zero, Option.getD_some]
    exact entails_pure_intro_left ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ (by sep_frame)

theorem spqr_finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) :=
  spqr_finish_grow_realloc_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund outPtr oldPtr bs
    physAvail slotsAvail reallocStackNeed hcode hven_realloc hrealloc

/-! ## 4. `RawVecInner::do_reserve_and_handle` (`spqrDoReserveAtom`) -/

/-- Parametric fresh-allocation contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveFreshSpec` at `(MAX_MALLOC_REQ, mallocPhysCost, mallocSlotsCost)`). -/
@[expose] def doReserveFreshUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize : Nat)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + allocStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧
      allocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    let newCap := rawVecGrowCapGen elemSize 0 (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq)

#derive_abi_frames doReserveFreshUnifiedSpec

/-- Parametric growth contract for `RawVecInner::do_reserve_and_handle` (`rfl`-equal to
`doReserveGrowSpec` at `(MAX_MALLOC_REQ, reallocPhysCost, reallocSlotsCost, freePhysRefund)`). -/
@[expose] def doReserveGrowUnifiedSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 112 + reallocStackNeed
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
      newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧
      reallocSlots newReq ≤ slotsAvail⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heap physAvail slotsAvail
  post := fun rb _rb' =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund oldReq)
        (slotsAvail - reallocSlots newReq)

#derive_abi_frames doReserveGrowUnifiedSpec

private theorem elemSize_le_newReq {elemSize oldCap req : Nat} :
    elemSize ≤ elemSize * rawVecGrowCapGen elemSize oldCap req := by
  simpa using Nat.mul_le_mul_left elemSize (rawVecGrowCapGen_pos elemSize oldCap req)

private theorem grow_bounds {elemSize oldCap a b : Nat} (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (a + b) ≤ MAX_MALLOC_REQ) :
    rawVecGrowCapGen elemSize oldCap (a + b) < 2 ^ 64 ∧ elemSize < 2 ^ 64 ∧
      a + b < 2 ^ 64 ∧ 2 * oldCap < 2 ^ 64 := by
  have hcap_le := Nat.le_trans (by simpa using Nat.mul_le_mul_right (rawVecGrowCapGen elemSize oldCap (a + b)) hsz) hmax
  have hsz_le := Nat.le_trans elemSize_le_newReq hmax
  have hreq := rawVecGrowCapGen_ge_req elemSize oldCap (a + b)
  have hdbl := rawVecGrowCapGen_ge_double elemSize oldCap (a + b)
  dsimp [MAX_MALLOC_REQ] at hcap_le hsz_le; omega

private theorem bv_hi_max {a b : BitVec 64} :
    (if (b.ule a && !(a - b == 0#64)) = true then a else b) = if b < a then a else b := by
  have hiff : (b.ule a && !(a - b == 0#64)) = true ↔ b < a := by
    simp only [Bool.and_eq_true, BitVec.ule, Bool.not_eq_true', beq_eq_false_iff_ne,
      decide_eq_true_eq, BitVec.lt_def]
    constructor
    · rintro ⟨hle, hne⟩
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt => exact hlt
      | inr heq => exfalso; exact hne (by have hba := BitVec.eq_of_toNat_eq heq.symm; subst hba; simp)
    · intro hlt
      refine ⟨Nat.le_of_lt hlt, fun hsub => ?_⟩
      have := congrArg BitVec.toNat hsub
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_of_lt hlt)] at this
      change a.toNat - b.toNat = 0 at this; omega
  by_cases h : b < a
  · simp [h, hiff.mpr h]
  · simp [h, show (b.ule a && !(a - b == 0#64)) ≠ true from fun ht => h (hiff.mp ht)]

private theorem grow_cap_eval_v5 {elemSize oldCap : Nat} {x1 x2 : BitVec 64}
    (hsz : 1 ≤ elemSize)
    (hmax : elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ) :
    let dbl := BitVec.ofNat 64 oldCap <<< 1
    let sum := x2 + x1
    let m1 := if (dbl.ule sum && !(sum - dbl == 0#64)) = true then sum else dbl
    let minCap := if (BitVec.ofNat 64 elemSize - 1#64 == 0#64) = true then 8#64 else 4#64
    (if (minCap.ule m1 && !(m1 - minCap == 0#64)) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)) := by
  obtain ⟨_, hsz_lt, hsum_lt, hdbl_lt⟩ := grow_bounds hsz hmax
  have hsum_eq : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm x2.toNat x1.toNat, Nat.mod_eq_of_lt hsum_lt]
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show oldCap < 2 ^ 64 by omega), Nat.shiftLeft_eq,
      show oldCap * 2 ^ 1 = 2 * oldCap by omega, Nat.mod_eq_of_lt hdbl_lt]
  have hmin_eq : (if (BitVec.ofNat 64 elemSize - 1#64 == 0#64) = true then 8#64 else 4#64) =
      BitVec.ofNat 64 (rawVecMinNonZeroCap elemSize) := by
    by_cases h1 : elemSize = 1
    · subst h1; rfl
    · have hne : BitVec.ofNat 64 elemSize - 1#64 ≠ 0#64 := fun heq => by
        have h := congrArg (· + 1#64) heq; simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h
        have ht := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt] at ht
        exact h1 ht
      simp [rawVecMinNonZeroCap, h1, beq_eq_false_iff_ne.mpr hne]
  dsimp only
  rw [bv_hi_max, bv_hi_max, hmin_eq, hsum_eq, hdbl_eq, bv_max_if hsum_lt hdbl_lt]
  have hm1_lt : Nat.max (x1.toNat + x2.toNat) (2 * oldCap) < 2 ^ 64 := by unfold Nat.max; omega
  have hmin_lt : rawVecMinNonZeroCap elemSize < 2 ^ 64 := by unfold rawVecMinNonZeroCap; split <;> decide
  rw [bv_max_if hm1_lt hmin_lt]; rfl

private theorem dr_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {selfPtr oldPtr : BitVec 64} {elemAlign elemSize oldCap fgStackNeed : Nat}
    {drSpec : AbiSpec} {fgAbiSpec : BitVec 64 → AbiSpec}
    {extraPre : SepProp} {extraPost : BitVec 64 → Nat → SepProp}
    {extraPure : BitVec 64 → BitVec 64 → Prop}
    (hStackDr : 64 + fgStackNeed ≤ drSpec.stackNeed)
    (hStackFg : ∀ outPtr, (fgAbiSpec outPtr).stackNeed ≤ fgStackNeed)
    (hDrPre : ∀ rb : MachineRegs, drSpec.pre rb ⊢
      let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
      ⌜rb.x0 = selfPtr ∧ rb.x3 = BitVec.ofNat 64 elemAlign ∧ rb.x4 = BitVec.ofNat 64 elemSize ∧
        1 ≤ elemSize ∧ elemSize * newCap ≤ MAX_MALLOC_REQ ∧ extraPure rb.x1 rb.x2⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre)
    (hDrPost : ∀ rb rb' : MachineRegs,
      (let newCap := rawVecGrowCapGen elemSize oldCap (rb.x1.toNat + rb.x2.toNat)
       let newReq := elemSize * newCap
       ∃ₛ newPtr : BitVec 64,
         ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
           newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
         ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
         ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraPost newPtr newReq) ⊢
      drSpec.post rb rb')
    (hFgPre : ∀ outPtr rb, (fgAbiSpec outPtr).pre (regsOfGpr (aapcs64GprVals 6 rb)) ⊢ (fgAbiSpec outPtr).pre rb)
    (hFgPost : ∀ outPtr rb rb', (fgAbiSpec outPtr).post rb rb' ⊢
      (fgAbiSpec outPtr).post (regsOfGpr (aapcs64GprVals 6 rb)) { ({} : MachineRegs) with x0 := rb'.x0 })
    (hCallPre : ∀ outPtr x1 x2,
      outPtr.toNat + 24 ≤ 2 ^ 64 → 1 ≤ elemSize →
      elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) ≤ MAX_MALLOC_REQ →
      extraPure x1 x2 →
      (ptsToUninit outPtr 24 ∗ extraPre) ⊢
        (fgAbiSpec outPtr).pre (regsOfGpr
          [outPtr, BitVec.ofNat 64 oldCap, oldPtr,
           BitVec.ofNat 64 (rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)),
           BitVec.ofNat 64 elemAlign, BitVec.ofNat 64 elemSize]))
    (hCallPost : ∀ outPtr x1 x2 r0 : BitVec 64,
      let newCap := rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
      let newReq := elemSize * newCap
      1 ≤ elemSize → newReq ≤ MAX_MALLOC_REQ →
      (fgAbiSpec outPtr).post (regsOfGpr
        [outPtr, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap,
         BitVec.ofNat 64 elemAlign, BitVec.ofNat 64 elemSize])
        { ({} : MachineRegs) with x0 := r0 } ⊢
      ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧
        r0.toNat + newReq ≤ USER_VA_LIMIT ∧ r0.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full r0 ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗ extraPost r0 newReq)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr spqrFinishGrowAtom.id) ctx (fgAbiSpec outPtr)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx drSpec := by
  let symAddr : ProofLib.V4.SymId → BitVec 64
    | 0 => pl.atomAddr spqrFinishGrowAtom.id
    | 1 => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
    | _ => pl.atomAddr spqrDoReserveAtom.id
  let stackOf : ProofLib.V4.SymId → Nat | 0 => fgStackNeed | 10 => 64 + fgStackNeed | _ => 0
  let ext : Arm64EnvCtx :=
    { symAddr := symAddr, callConvs := spqrDoReserve_ccTable
      calls := fun sym cc sp =>
        sym = 0 ∧ cc = 1 ∧ ∃ outPtr,
          sp = mkV4GprSpec 1 6 0
            (fun xs => (fgAbiSpec outPtr).pre (regsOfGpr xs))
            (fun xs _ => ∃ₛ r0 : BitVec 64,
              (fgAbiSpec outPtr).post (regsOfGpr xs) { ({} : MachineRegs) with x0 := r0 })
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro sym ccId cc sig sp hCall hCc hSig
    rcases hCall with ⟨rfl, rfl, outPtr, rfl⟩
    rw [drCc_lookup1] at hCc; cases hCc
    simp [stackOf] at hSig; subst hSig
    refine ProofLib.Arm64.V5.fnSpecAt_of_abiCallOk_gpr (ccId := 1) (nArgs := 6) (nRets := 0)
      (hStackFg outPtr) (hFgPre outPtr) ?_ (hfg outPtr)
    intro rb rb'
    exact Entails.trans (hFgPost outPtr rb rb')
      (sepExists_intro (fun r0 => (fgAbiSpec outPtr).post (regsOfGpr (aapcs64GprVals 6 rb))
        { ({} : MachineRegs) with x0 := r0 }) rb'.x0)
  have hVen : emp ⊢ AtomLiveVeneersLoaded spqrDoReserveAtom drLiveHints pl :=
    atomLiveVeneersLoaded_of_allowed spqrDoReserveAtom drLiveHints pl [0x54] (by decide +kernel)
      (by intro off hoff; simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; subst hoff; exact hven_fg)
  have hLinked : Arm64ProgLinked onExit ctx
      (MidProg.add MidProg.empty 10
        { fn := drLiveL1, cc := 0,
          abPred := ProofLib.Arm64.V4.FrameChunksAbLayout drLiveHints.frameSize drLiveHints.chunks })
      ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) drCc_lookup0 ?_
    intro envCtx _hSym _hInd _hCc hCalls
    have hCtxEmp : ctx ⊢ emp := by sep_cancel
    exact arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
      onExit spqrDoReserveAtom pl ctx spqrDoReserve_ccTable (aapcs64CallConv 5 0 0 0 false)
      drLiveHints drLiveL1 envCtx fgStackNeed (fun d => stackOf d.sym)
      drCc_lookup0 (fun _ hl => hl) drLive_no_tls hcode (Entails.trans hCtxEmp hVen) drLive_atom_ok
      (by intro d hd; change d ∈ spqrDoReserve_hints.callees at hd
          simp only [spqrDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl <;> simp [stackOf])
      (by
        intro d calleeCc sig sp hd hCcD hSigD hCallD
        change d ∈ spqrDoReserve_hints.callees at hd
        simp only [spqrDoReserve_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · refine ⟨rfl, ?_⟩
          dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          rw [show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl]; simp only [BitVec.add_zero]
          exact hCalls 0 1 calleeCc sig sp hCcD hSigD hCallD
        · refine ⟨rfl, ?_⟩
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, ext, symAddr] using
            hCalls 1 2 calleeCc sig sp hCcD hSigD hCallD)
      (by intro _ h; cases h) (indCalleeStack := fun _ => 0)
  let drPre : List (BitVec 64) → SepProp := fun xs =>
    let x0 := xs.getD 0 0#64; let x1 := xs.getD 1 0#64; let x2 := xs.getD 2 0#64
    let x3 := xs.getD 3 0#64; let x4 := xs.getD 4 0#64
    let newCap := rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
    ⌜x0 = selfPtr ∧ x3 = BitVec.ofNat 64 elemAlign ∧ x4 = BitVec.ofNat 64 elemSize ∧
      1 ≤ elemSize ∧ elemSize * newCap ≤ MAX_MALLOC_REQ ∧ extraPure x1 x2⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre
  let drPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun xs _ =>
    let x1 := xs.getD 1 0#64; let x2 := xs.getD 2 0#64
    let newCap := rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ extraPost newPtr newReq
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 10) (ccId := 0) (nArgs := 5) (nRets := 0)
    hLinked drCc_lookup0 hStackDr drPre drPost hDrPre hDrPost ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
  dsimp only [drPre, drPost, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine entails_ctx_pure fun ⟨hx0, hx3, hx4, hsz1, hreqMaxM, hextra⟩ => ?_
  subst hx0 hx3 hx4
  let newCap := rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
  obtain ⟨_, _, hsum_lt, _⟩ := grow_bounds hsz1 hreqMaxM
  have hovf : ProofLib.V4.evalOvfPred .addU .w64 x2 x1 = false := by
    dsimp [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits]; rw [decide_eq_false_iff_not]; omega
  have hcap_eval := grow_cap_eval_v5 (oldCap := oldCap) (x1 := x1) (x2 := x2) hsz1 hreqMaxM
  dsimp only [List.map]; prog_inline; intro ab _
  prog_alloca_split (ab 0) into [8, 24]
  prog_steps; simp only [hovf, Bool.false_eq_true, ↓reduceIte]; prog_steps
  refine Entails.trans (by sep_perm) (entails_pure_left fun (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) => ?_)
  have hab8 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_add, h8, Nat.mod_eq_of_lt (by omega)]; omega
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0
    (xs := [ab 0 + 8#64, BitVec.ofNat 64 oldCap, oldPtr, BitVec.ofNat 64 newCap,
      BitVec.ofNat 64 elemAlign, BitVec.ofNat 64 elemSize])
    (F := ctx ∗ ptsToU64 x0 .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (x0 + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 8 ∗ ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝)
    rfl ⟨rfl, rfl, ab 0 + 8#64, rfl⟩
    (by dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map]; rw [hcap_eval])
    rfl ?_ ?_
  · refine Entails.trans (AtomSep.pure_sepConj_intro_right hab32 (Entails.refl _)) ?_
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit (ab 0 + 8#64) 24 ∗ extraPre) ∗ _)
      (AtomSep.sepConj_mono (hCallPre (ab 0 + 8#64) x1 x2 hab8 hsz1 hreqMaxM hextra) (Entails.refl _))
  · refine entails_exists_left fun newPtr => ?_
    refine Entails.trans (AtomSep.sepConj_mono (hCallPost (ab 0 + 8#64) x1 x2 newPtr hsz1 hreqMaxM) (Entails.refl _)) ?_
    rw [sepConj_assoc]
    refine entails_pure_left fun ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ => ?_
    rw [show (ab 0 + 8#64) + 8#64 = ab 0 + 16#64 from by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 8#64) + 16#64 = ab 0 + 24#64 from by rw [BitVec.add_assoc]; rfl]
    prog_steps
    simp only [show (0#64 - 1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    prog_steps; prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]; rw [hcap_eval]
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    exact entails_pure_intro_left ⟨hptr_ne0, hptr_al, hptr_va, hptr_wrap⟩ (by sep_frame)

theorem spqr_do_reserve_fresh_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (allocPhys allocSlots : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshUnifiedSpec heap block maxReq allocPhys allocSlots selfPtr oldPtr
        elemAlign elemSize physAvail slotsAvail allocStackNeed) := by
  refine dr_unified_ok (oldCap := 0) (fgStackNeed := 48 + allocStackNeed)
    (fgAbiSpec := fun outPtr => finishGrowFreshUnifiedSpec heap block maxReq allocPhys allocSlots
      outPtr physAvail slotsAvail allocStackNeed)
    (extraPre := heap physAvail slotsAvail)
    (extraPost := fun newPtr newReq =>
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗
      heap (physAvail - allocPhys newReq) (slotsAvail - allocSlots newReq))
    (extraPure := fun x1 x2 =>
      let newReq := elemSize * rawVecGrowCapGen elemSize 0 (x1.toNat + x2.toNat)
      elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧ newReq ≤ maxReq ∧
      allocPhys newReq ≤ physAvail ∧ allocSlots newReq ≤ slotsAvail)
    (by show 64 + (48 + allocStackNeed) ≤ 112 + allocStackNeed; omega) (fun _ => Nat.le_refl _)
    (fun rb => by
      dsimp only [doReserveFreshUnifiedSpec]
      refine entails_pure_left fun ⟨h0, _, h3, h4, hsz, hal16, halsz, hrm, hp, hs⟩ =>
        entails_pure_intro_left ⟨h0, h3, h4, hsz, Nat.le_trans hrm hmaxReq_le, hal16, halsz, hrm, hp, hs⟩
          (Entails.refl _))
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun outPtr x1 x2 hout24 hsz hmaxM ⟨hal16, halsz, hrm, hp, hs⟩ => by
      obtain ⟨hcap_lt, hsz_lt, _, _⟩ := grow_bounds hsz hmaxM
      dsimp only [finishGrowFreshUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      refine entails_pure_intro_left ?_ (Entails.refl _)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsz_lt, Nat.mod_eq_of_lt hcap_lt, Nat.mod_eq_of_lt (by omega : elemAlign < 2 ^ 64)]
      exact ⟨rfl, hout24, rfl, Nat.le_trans hsz elemSize_le_newReq, hrm, hal16,
        Nat.le_trans halsz elemSize_le_newReq, hp, hs⟩)
    (fun outPtr x1 x2 r0 hsz hmaxM => by
      obtain ⟨hcap_lt, hsz_lt, _, _⟩ := grow_bounds hsz hmaxM
      dsimp only [finishGrowFreshUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz_lt, Nat.mod_eq_of_lt hcap_lt]
      exact Entails.refl _)
    hcode hven_fg (fun outPtr => spqr_finish_grow_fresh_unified_atom_ok heap block maxReq hmaxReq_le
      allocPhys allocSlots outPtr physAvail slotsAvail allocStackNeed
      hcode_fg hven_shim hven_alloc hshim halloc)

theorem spqr_do_reserve_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_shim : pl.veneerAt spqrFinishGrowAtom.id 0x68 = none)
    (hven_alloc : pl.veneerAt spqrFinishGrowAtom.id 0x74 = none)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize
        physAvail slotsAvail allocStackNeed) :=
  spqr_do_reserve_fresh_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    mallocPhysCost mallocSlotsCost selfPtr oldPtr elemAlign elemSize
    physAvail slotsAvail allocStackNeed hcode hcode_fg hven_fg hven_shim hven_alloc hshim halloc

theorem spqr_do_reserve_grow_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (hmaxReq_le : maxReq ≤ MAX_MALLOC_REQ)
    (reallocPhys reallocSlots freeRefund : Nat → Nat)
    (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (unifiedRdlReallocSpec heap block maxReq reallocPhys reallocSlots freeRefund
        oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowUnifiedSpec heap block maxReq reallocPhys reallocSlots freeRefund
        selfPtr oldPtr elemAlign elemSize oldCap bs physAvail slotsAvail reallocStackNeed) := by
  refine dr_unified_ok (oldCap := oldCap) (fgStackNeed := 48 + reallocStackNeed)
    (fgAbiSpec := fun outPtr => finishGrowReallocUnifiedSpec heap block maxReq reallocPhys reallocSlots
      freeRefund outPtr oldPtr bs physAvail slotsAvail reallocStackNeed)
    (extraPre := ptsTo oldPtr .full bs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (elemSize * oldCap - bs.length) ∗
      block oldPtr (elemSize * oldCap) ∗ heap physAvail slotsAvail)
    (extraPost := fun newPtr newReq =>
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗
      heap (physAvail - reallocPhys newReq + freeRefund (elemSize * oldCap))
        (slotsAvail - reallocSlots newReq))
    (extraPure := fun x1 x2 =>
      let newReq := elemSize * rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat)
      elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ elemSize * oldCap ∧ newReq ≤ maxReq ∧
      reallocPhys newReq ≤ physAvail ∧ reallocSlots newReq ≤ slotsAvail)
    (by show 64 + (48 + reallocStackNeed) ≤ 112 + reallocStackNeed; omega) (fun _ => Nat.le_refl _)
    (fun rb => by
      dsimp only [doReserveGrowUnifiedSpec]
      refine entails_pure_left fun ⟨h0, _, h3, h4, hsz, hal16, halsz, hold1, holdne, hbs, hrm, hp, hs⟩ =>
        entails_pure_intro_left
          ⟨h0, h3, h4, hsz, Nat.le_trans hrm hmaxReq_le, hal16, halsz, hold1, holdne, hbs, hrm, hp, hs⟩
          (Entails.refl _))
    (fun _ _ => Entails.refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
    (fun outPtr x1 x2 hout24 hsz hmaxM ⟨hal16, halsz, hold1, holdne, hbs, hrm, hp, hs⟩ => by
      obtain ⟨hcap_lt, hsz_lt, _, hdbl_lt⟩ := grow_bounds hsz hmaxM
      have hold_lt : oldCap < 2 ^ 64 := by omega
      have hold_ne_bv : BitVec.ofNat 64 oldCap ≠ 0#64 := fun heq => by
        have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt] at ht
        change oldCap = 0 at ht; omega
      have hold_le_new : oldCap ≤ rawVecGrowCapGen elemSize oldCap (x1.toNat + x2.toNat) := by
        have := rawVecGrowCapGen_ge_double elemSize oldCap (x1.toNat + x2.toNat); omega
      dsimp only [finishGrowReallocUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsz_lt, Nat.mod_eq_of_lt hold_lt, Nat.mod_eq_of_lt hcap_lt,
        Nat.mod_eq_of_lt (by omega : elemAlign < 2 ^ 64)]
      exact entails_pure_intro_left ⟨rfl, hout24, hold_ne_bv, rfl, holdne, hbs,
        Nat.mul_le_mul_left elemSize hold_le_new, Nat.le_trans hsz elemSize_le_newReq, hrm,
        hal16, Nat.le_trans halsz elemSize_le_newReq, hp, hs⟩ (Entails.refl _))
    (fun outPtr x1 x2 r0 hsz hmaxM => by
      obtain ⟨hcap_lt, hsz_lt, _, hdbl_lt⟩ := grow_bounds hsz hmaxM
      dsimp only [finishGrowReallocUnifiedSpec, regsOfGpr, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hsz_lt, Nat.mod_eq_of_lt (show oldCap < 2 ^ 64 by omega), Nat.mod_eq_of_lt hcap_lt]
      exact Entails.refl _)
    hcode hven_fg (fun outPtr => spqr_finish_grow_realloc_unified_atom_ok heap block maxReq hmaxReq_le
      reallocPhys reallocSlots freeRefund outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
      hcode_fg hven_realloc hrealloc)

theorem spqr_do_reserve_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded spqrDoReserveAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded spqrFinishGrowAtom pl)
    (hven_fg : pl.veneerAt spqrDoReserveAtom.id 0x54 = none)
    (hven_realloc : pl.veneerAt spqrFinishGrowAtom.id 0x58 = none)
    (hrealloc : ∀ oldReq : Nat, AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr elemAlign elemSize oldCap bs
        physAvail slotsAvail reallocStackNeed) :=
  spqr_do_reserve_grow_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ (Nat.le_refl _)
    reallocPhysCost reallocSlotsCost freePhysRefund selfPtr oldPtr elemAlign elemSize oldCap bs
    physAvail slotsAvail reallocStackNeed hcode hcode_fg hven_fg hven_realloc hrealloc

end LibsignalBinary.Proofs.Spqr.RawVecBase
