/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` `from_utf8` + `do_reserve` Push Loop (`Cli.MainExecParse2`)

Verifies `main_push_loop` (`mainAtom + 0x120 .. +0x2dc`) collecting `pairs[1..n)` into `Vec<&str>`
with geometric `RawVecInner::do_reserve_and_handle` growth in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse2

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append sepConj_mono_left sepConj_elim_left pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  rawVecGrowCapGen rawVecMinNonZeroCap
)
open LibsignalBinary.Proofs.Runtime.Defs (
  utf8Validate FromUtf8ResultOwn fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS file_cap_le_max_malloc_req
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step
  reaches_inspect_regs reaches_bupd_focus
  bv_add_nat64 ptsTo_leBytes64_pair out24_to_uninit
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cli_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps MainSimdPreserved mainSimdPreserved_refl mainSimdPreserved_trans
  mainSimdPreserved_of_cs
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  remArgvGrowSteps remArgvGrowSteps_step
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes sliceDescsBytes_append sliceDescsBytes_length sliceDescsBytes_take_succ
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Descriptor Splitting & Capacity-Doubling Helpers -/

theorem sliceDescsBytes_split_at (pairs : List (BitVec 64 × List (BitVec 8)))
    {k : Nat} (hk : k < pairs.length) :
    sliceDescsBytes pairs =
      sliceDescsBytes (pairs.take k) ++
        (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) ++
        sliceDescsBytes (pairs.drop (k + 1)) := by
  have hsplit : pairs = pairs.take k ++ [pairs[k]] ++ pairs.drop (k + 1) := by
    rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rcases pairs[k] with ⟨p, s⟩
  simp [sliceDescsBytes]

theorem rawVecGrowCapGen_argv {cap : Nat} (h4 : 4 ≤ cap) :
    rawVecGrowCapGen 16 cap (cap + 1) = 2 * cap := by
  unfold rawVecGrowCapGen rawVecMinNonZeroCap
  have hne : (16 : Nat) ≠ 1 := by decide
  simp only [hne, ↓reduceIte, Nat.max_def]
  repeat (split <;> try omega)

@[expose] def csRetRegs {c d : MachineRegs} (_ : Carbon.CalleeSavedPreserved c d) : MachineRegs := d

theorem mainSimdPreserved_step {a b c d : MachineRegs}
    (hab : MainSimdPreserved a b) (hcd : Carbon.CalleeSavedPreserved c d)
    (hbc : b.simd = c.simd := by rfl) : MainSimdPreserved a d := by
  unfold MainSimdPreserved at hab ⊢
  rw [hbc] at hab
  exact mainSimdPreserved_trans hab (mainSimdPreserved_of_cs hcd)

/-! ## 2. `from_utf8` + `do_reserve` Push Loop (`+0x120 .. +0x2dc`) -/

private theorem main_push_after_append {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl)
    {cstrBufPtr strBufPtr spF : BitVec 64} {pairs : List (BitVec 64 × List (BitVec 8))}
    {pushed cap : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hpushed_pos : 1 ≤ pushed) (hpushed_lt : pushed < pairs.length) (hn_le : pairs.length ≤ 2048)
    (hcap_gt : pushed < cap) (hcap_le : cap ≤ 4096)
    (hcstr_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hstr_bnd : strBufPtr.toNat + 16 * cap ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (rb : MachineRegs) (hsp : rb.sp = spF) (h19 : rb.x19 = cstrBufPtr) (h20 : rb.x20 = strBufPtr)
    (h21 : rb.x21 = BitVec.ofNat 64 pushed)
    (h22 : rb.x22 = cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length))
    (h23 : rb.x23 = BitVec.ofNat 64 (16 * (pushed - 1)))
    (h24 : rb.x24 = BitVec.ofNat 64 pairs.length)
    (h25 : rb.x25 = cstrBufPtr + 16#64)
    (h26 : rb.x26 = cstrBufPtr + BitVec.ofNat 64 (16 * pushed))
    (h27 : rb.x27 = pairs[pushed].1) (h28 : rb.x28 = BitVec.ofNat 64 pairs[pushed].2.length)
    (hk_loop : ∀ rbNext : MachineRegs, pushed + 1 < pairs.length →
      rbNext.sp = spF → rbNext.x19 = cstrBufPtr → rbNext.x20 = strBufPtr →
      rbNext.x21 = BitVec.ofNat 64 (pushed + 1) →
      rbNext.x22 = cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) →
      rbNext.x23 = BitVec.ofNat 64 (16 * pushed) →
      rbNext.x24 = BitVec.ofNat 64 pairs.length → rbNext.x25 = cstrBufPtr + 16#64 →
      rbNext.x29 = rb.x29 → MainSimdPreserved rb rbNext →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x120#64)
        (ctx ∗ regsOwn rbNext ∗ ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
          ptsTo strBufPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (cap - (pushed + 1))) ∗
          rest) post)
    (hk_done : ∀ rbDone : MachineRegs, pushed + 1 = pairs.length →
      rbDone.sp = spF → rbDone.x19 = cstrBufPtr →
      rbDone.x21 = BitVec.ofNat 64 pairs.length → rbDone.x24 = BitVec.ofNat 64 pairs.length →
      rbDone.x29 = rb.x29 → MainSimdPreserved rb rbDone →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x2dc#64)
        (ctx ∗ regsOwn rbDone ∗ ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pairs.length) ∗
          ptsTo strBufPtr .full (sliceDescsBytes pairs) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (cap - pairs.length)) ∗
          rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x148#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
        ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
        rest) post := by
  have _ := hspF_al; have _ := hsp_bnd; have _ := hcap_le
  have hrb_eq : rb = { rb with
      sp := spF, x19 := cstrBufPtr, x20 := strBufPtr, x21 := BitVec.ofNat 64 pushed,
      x22 := cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length),
      x23 := BitVec.ofNat 64 (16 * (pushed - 1)), x24 := BitVec.ofNat 64 pairs.length,
      x25 := cstrBufPtr + 16#64, x26 := cstrBufPtr + BitVec.ofNat 64 (16 * pushed),
      x27 := pairs[pushed].1, x28 := BitVec.ofNat 64 pairs[pushed].2.length } := by
    cases rb; dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
    subst hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28; rfl
  rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
  have huninit_split :
      ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) =
        (ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) 16 ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)))
            (16 * (cap - (pushed + 1)))) := by
    have heq : 16 * (cap - pushed) = 16 + 16 * (cap - (pushed + 1)) := by omega
    have haddr : (strBufPtr + BitVec.ofNat 64 (16 * pushed)) + 16#64 =
        strBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [heq, Carbon.ptsToUninit_add (m := 16) (n := 16 * (cap - (pushed + 1))) (by omega), haddr]
  have hx8_plus16 : strBufPtr + BitVec.ofNat 64 (16 * (pushed - 1) + 16) =
      strBufPtr + BitVec.ofNat 64 (16 * pushed) :=
    congrArg (strBufPtr + BitVec.ofNat 64 ·) (by omega)
  have hp1_eq : BitVec.ofNat 64 pushed + 1#64 = BitVec.ofNat 64 (pushed + 1) :=
    bv_add_nat64 (by omega)
  have htake_len : (pairs.take pushed).length = pushed :=
    List.length_take_of_le (Nat.le_of_lt hpushed_lt)
  have hmerge_take :
      (ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsTo (strBufPtr + BitVec.ofNat 64 (16 * pushed)) .full
          (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) =
      ptsTo strBufPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) := by
    have hl2 : (leBytes64 pairs[pushed].1 ++
        leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)).length = 16 := rfl
    rw [sliceDescsBytes_take_succ pairs hpushed_lt,
        ptsTo_append (bs1 := sliceDescsBytes (pairs.take pushed))
          (by rw [sliceDescsBytes_length, htake_len, hl2]; omega),
        sliceDescsBytes_length, htake_len]
  rw [huninit_split]
  sym_steps 5
  rw [← hx8_plus16]
  sym_steps 2
  rw [hx8_plus16]
  sym_branch hbr_ne
  · have hlt_next : pushed + 1 < pairs.length := by
      have hne : pushed + 1 ≠ pairs.length := by
        intro heq
        have h9 : cstrBufPtr + BitVec.ofNat 64 (16 * pushed + 16) =
            cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) :=
          congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
        rw [h9, heq, bne_self_eq_false] at hbr_ne; cases hbr_ne
      omega
    refine reaches_inspect_regs fun rbNext hrbNext => ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbNext ∗ ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
        (ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsTo (strBufPtr + BitVec.ofNat 64 (16 * pushed)) .full
            (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) (16 * (cap - (pushed + 1))) ∗
        rest)
      (by rw [hp1_eq]; sep_perm) ?_
    rw [hmerge_take]
    exact hk_loop rbNext hlt_next
      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
      (by rw [hrbNext]; exact hp1_eq) (by rw [hrbNext])
      (by
        rw [hrbNext]; dsimp only
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega)
      (by rw [hrbNext]) (by rw [hrbNext]) (by rw [hrbNext])
      (by rw [hrbNext]; exact mainSimdPreserved_refl _)
  · have heq_done : pushed + 1 = pairs.length := by
      have h9 : cstrBufPtr + BitVec.ofNat 64 (16 * pushed + 16) =
          cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)) :=
        congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
      rw [h9] at hbr_ne
      have hb_eq := bne_eq_false_iff_eq.mp hbr_ne
      have hbv_eq : BitVec.ofNat 64 (16 * pairs.length) = BitVec.ofNat 64 (16 * (pushed + 1)) := by
        bv_omega
      have htn := congrArg BitVec.toNat hbv_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      omega
    sym_steps 1
    refine reaches_inspect_regs fun rbDone hrbDone => ?_
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbDone ∗ ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pairs.length) ∗
        (ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsTo (strBufPtr + BitVec.ofNat 64 (16 * pushed)) .full
            (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (cap - pairs.length)) ∗
        rest)
      (by rw [hp1_eq, heq_done]; sep_perm) ?_
    have htake_all : pairs.take (pushed + 1) = pairs := by rw [heq_done, List.take_length]
    rw [hmerge_take, htake_all]
    exact hk_done rbDone heq_done
      (by rw [hrbDone]) (by rw [hrbDone])
      (by rw [hrbDone]; dsimp only; rw [hp1_eq, heq_done])
      (by rw [hrbDone]) (by rw [hrbDone]) (by rw [hrbDone]; exact mainSimdPreserved_refl _)

set_option maxHeartbeats 400000 in
theorem main_push_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {argvPtr cstrBufPtr spF : BitVec 64} {pairs : List (BitVec 64 × List (BitVec 8))}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hspF_al : spF.toNat % 16 = 0) (hspF_nz : spF ≠ 0#64) (hspF_bnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hn_le : pairs.length ≤ 2048)
    (hargv_bnd : argvPtr.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hcstr_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hutf8 : ∀ k (hk : k < pairs.length), utf8Validate pairs[k].2 = none)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn argvPtr pairs) :
    ∀ (fuel pushed cap physAvail slotsAvail : Nat) (strBufPtr : BitVec 64) (rb : MachineRegs),
      pairs.length - pushed ≤ fuel → 1 ≤ pushed → pushed < pairs.length →
      4 ≤ cap → pushed ≤ cap → cap ≤ 4096 →
      strBufPtr ≠ 0#64 → strBufPtr.toNat % 16 = 0 → strBufPtr.toNat + 16 * cap ≤ 2 ^ 64 →
      remArgvGrowSteps pairs.length cap * IO_STEP_PHYS ≤ physAvail →
      remArgvGrowSteps pairs.length cap * IO_STEP_SLOTS ≤ slotsAvail →
      rb.sp = spF → rb.x19 = cstrBufPtr → rb.x20 = strBufPtr →
      rb.x21 = BitVec.ofNat 64 pushed →
      rb.x22 = cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) →
      rb.x23 = BitVec.ofNat 64 (16 * (pushed - 1)) →
      rb.x24 = BitVec.ofNat 64 pairs.length → rb.x25 = cstrBufPtr + 16#64 →
      (∀ (finalCap pa' sa' : Nat) (finalPtr : BitVec 64) (rbDone : MachineRegs),
        4 ≤ finalCap → pairs.length ≤ finalCap → finalCap ≤ 4096 →
        finalPtr ≠ 0#64 → finalPtr.toNat % 16 = 0 → finalPtr.toNat + 16 * finalCap ≤ 2 ^ 64 →
        physAvail - remArgvGrowSteps pairs.length cap * IO_STEP_PHYS ≤ pa' →
        slotsAvail - remArgvGrowSteps pairs.length cap * IO_STEP_SLOTS ≤ sa' →
        rbDone.sp = spF → rbDone.x19 = cstrBufPtr →
        rbDone.x21 = BitVec.ofNat 64 pairs.length → rbDone.x24 = BitVec.ofNat 64 pairs.length →
        rbDone.x29 = rb.x29 → MainSimdPreserved rb rbDone →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x2dc#64)
          (ctx ∗ regsOwn rbDone ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
            ptsToUninit (spF + 0x1b8#64) 24 ∗
            ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 finalCap) ∗
            ptsToU64 (spF + 0x318#64) .full finalPtr ∗
            ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pairs.length) ∗
            ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
            ptsTo finalPtr .full (sliceDescsBytes pairs) ∗
            ptsToUninit (finalPtr + BitVec.ofNat 64 (16 * pairs.length))
              (16 * (finalCap - pairs.length)) ∗
            m.Block finalPtr (16 * finalCap) ∗ m.Heap pa' sa' ∗ rest) post) →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x120#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
          ptsToUninit (spF + 0x1b8#64) 24 ∗
          ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
          ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
          m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_12c := deps.placement.hrm.no_veneers mainAtom.id 0x12c
  have hven_180 := deps.placement.hrm.no_veneers mainAtom.id 0x180
  have hsret_props :
      (spF + 0x1b8#64) ≠ 0#64 ∧ (spF + 0x1b8#64).toNat % 8 = 0 ∧
      (spF + 0x1b8#64).toNat + 24 ≤ 2 ^ 64 ∧ (spF + 0x310#64).toNat + 16 ≤ 2 ^ 64 := by
    have hnz : spF.toNat ≠ 0 := fun h0 => hspF_nz (BitVec.eq_of_toNat_eq h0)
    have hadd1 : (spF + 0x1b8#64).toNat = spF.toNat + 440 := by
      rw [BitVec.toNat_add, show (0x1b8#64 : BitVec 64).toNat = 440 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    have hadd2 : (spF + 0x310#64).toNat = spF.toNat + 784 := by
      rw [BitVec.toNat_add, show (0x310#64 : BitVec 64).toNat = 784 from rfl,
          Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun heq => ?_, by omega, by omega, by omega⟩
    have hz : (spF + 0x1b8#64).toNat = 0 := by rw [heq]; rfl
    omega
  rcases hsret_props with ⟨_hsret_nz, _hsret_al, _hsret_bnd, hself_bnd⟩
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hfuel _ hpushed_lt; omega
  | succ fuel ih =>
    intro pushed cap physAvail slotsAvail strBufPtr rb hfuel hpushed_pos hpushed_lt hcap4
      hpushed_le hcap4096 hstr_nz hstr_al hstr_bnd hphys hslots hsp h19 h20 h21 h22 h23 h24 h25 hk
    have hslice_ctx := Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo hpushed_lt hargv_bnd)
    refine Reaches.mono_pre
      (P' := ⌜pairs[pushed].1 ≠ 0#64 ∧ 0#8 ∉ pairs[pushed].2 ∧
          pairs[pushed].1.toNat + pairs[pushed].2.length < 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
          ptsToUninit (spF + 0x1b8#64) 24 ∗
          ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
          ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
          m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗
          ptsTo pairs[pushed].1 .discarded pairs[pushed].2 ∗ rest))
      (by
        conv_lhs => rw [pers_dup ctx, Carbon.sepConj_assoc]
        exact Entails.trans (sepConj_mono_left _ hslice_ctx) (by sep_perm)) ?_
    refine Reaches.pure_left fun ⟨hpk_nz, _, hpk_bnd⟩ => ?_
    have htk_len : (pairs.take pushed).length = pushed :=
      List.length_take_of_le (Nat.le_of_lt hpushed_lt)
    have hcstr_split :
        ptsTo cstrBufPtr .full (sliceDescsBytes pairs) =
          (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
            ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full
              (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) ∗
            ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full
              (sliceDescsBytes (pairs.drop (pushed + 1)))) := by
      conv_lhs => rw [sliceDescsBytes_split_at pairs hpushed_lt]
      have hlen1 : (sliceDescsBytes (pairs.take pushed)).length = 16 * pushed := by
        rw [sliceDescsBytes_length, htk_len]
      have hlen2 : (leBytes64 pairs[pushed].1 ++
          leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)).length = 16 := rfl
      have hlen3 : (sliceDescsBytes (pairs.drop (pushed + 1))).length =
          16 * (pairs.length - (pushed + 1)) := by simp [List.length_drop]
      rw [ptsTo_append (bs1 := sliceDescsBytes (pairs.take pushed) ++ _)
            (by rw [List.length_append, hlen1, hlen2, hlen3]; omega),
          ptsTo_append (bs1 := sliceDescsBytes (pairs.take pushed))
            (by rw [hlen1, hlen2]; omega),
          List.length_append, hlen1, hlen2, Carbon.sepConj_assoc,
          congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (show 16 * pushed + 16 = 16 * (pushed + 1) by omega)]
    have hrb_eq : rb = { rb with
        sp := spF, x19 := cstrBufPtr, x20 := strBufPtr, x21 := BitVec.ofNat 64 pushed,
        x22 := cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length),
        x23 := BitVec.ofNat 64 (16 * (pushed - 1)), x24 := BitVec.ofNat 64 pairs.length,
        x25 := cstrBufPtr + 16#64 } := by
      cases rb; dsimp only at hsp h19 h20 h21 h22 h23 h24 h25
      subst hsp h19 h20 h21 h22 h23 h24 h25; rfl
    rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
    rw [hcstr_split]
    let ctxArg : SepProp := ctx ∗ ptsTo pairs[pushed].1 .discarded pairs[pushed].2
    have hctxArg_to_ctx : ctxArg ⊢ ctx := sepConj_elim_left _ _
    have hcodeArg : ctxArg ⊢ CodeAtomLoaded mainAtom pl := Entails.trans hctxArg_to_ctx hcode
    sym_steps 1
    have hx26_eq' : cstrBufPtr + BitVec.ofNat 64 (16 + 16 * (pushed - 1)) =
        cstrBufPtr + BitVec.ofNat 64 (16 * pushed) :=
      congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
    rw [hx26_eq']
    sym_steps 2
    sym_call (AbiCallOk.mono_ctx hctxArg_to_ctx
      (deps.runtime.from_utf8_ok pairs[pushed].1 (spF + 0x1b8#64) .discarded
        pairs[pushed].2 deps.runtimeCtx))
    have hcs1 : MainSimdPreserved rb _ :=
      mainSimdPreserved_step (mainSimdPreserved_refl rb) ‹Carbon.CalleeSavedPreserved _ _›
    clear hcs
    rw [hutf8 pushed hpushed_lt]
    dsimp only [FromUtf8ResultOwn]
    have hsret_pair :
        (ptsToU64 (spF + 0x1b8#64 + 8#64) .full pairs[pushed].1 ∗
          ptsToU64 (spF + 0x1b8#64 + 16#64) .full (BitVec.ofNat 64 pairs[pushed].2.length)) =
        ptsTo (spF + 0x1c0#64) .full
          (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) := by
      have ha1 : (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 := by rw [BitVec.add_assoc]; rfl
      have ha2 : (spF + 0x1b8#64) + 16#64 = (spF + 0x1c0#64) + 8#64 := by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
      rw [ha1, ha2, ← ptsTo_leBytes64_pair]
    rw [Carbon.sepConj_assoc, hsret_pair]
    unfold ptsToU64 at *
    sym_steps 1
    sym_branch hbr_utf8
    sym_steps 3
    have hsret_uninit :
        (ptsTo (spF + 0x1b8#64) .full (leBytes64 0#64) ∗
          ptsTo (spF + 0x1c0#64) .full
            (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length))) ⊢
        |==> ptsToUninit (spF + 0x1b8#64) 24 := by
      have h24 := out24_to_uninit (spF + 0x1b8#64) 0#64 pairs[pushed].1
        (BitVec.ofNat 64 pairs[pushed].2.length)
      dsimp only [ptsToU64] at h24
      rw [← hsret_pair]
      exact h24
    refine reaches_inspect_regs fun rbCmp hrbCmp => ?_
    refine reaches_bupd_focus hsret_uninit (by sep_frame; exact Entails.rfl)
      (postTarget := ctx ∗ regsOwn rbCmp ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
        ptsToUninit (spF + 0x1b8#64) 24 ∗
        ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
        ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
        ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
        m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest)
      (by
        dsimp only [ptsToU64]
        refine Entails.trans
          (Q := (ctx ∗ regsOwn rbCmp ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
            ptsToUninit (spF + 0x1b8#64) 24 ∗
            ptsTo (spF + 0x310#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
            ptsTo (spF + 0x318#64) .full (leBytes64 strBufPtr) ∗
            ptsTo (spF + 0x320#64) .full (leBytes64 (BitVec.ofNat 64 pushed)) ∗
            (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
              ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * pushed)) .full
                (leBytes64 pairs[pushed].1 ++ leBytes64 (BitVec.ofNat 64 pairs[pushed].2.length)) ∗
              ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * (pushed + 1))) .full
                (sliceDescsBytes (pairs.drop (pushed + 1)))) ∗
            ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
            ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
            m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest) ∗
            ptsTo pairs[pushed].1 .discarded pairs[pushed].2)
          (by sep_perm) ?_
        rw [← hcstr_split]; exact sepConj_elim_left _ _) ?_
    rw [hrbCmp]
    sym_branch hbr_grow
    · have heq_cap : pushed = cap := by
        simp only [beq_iff_eq] at hbr_grow
        have htn := congrArg BitVec.toNat hbr_grow
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
        exact htn
      subst heq_cap
      have hstep_dec : remArgvGrowSteps pairs.length (2 * pushed) + 1 ≤
          remArgvGrowSteps pairs.length pushed :=
        remArgvGrowSteps_step hn_le hcap4 hpushed_lt (Nat.le_refl _)
      have hnewCap_eq : rawVecGrowCapGen 16 pushed
          ((BitVec.ofNat 64 pushed).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) =
          2 * pushed := by
        have hp_tn : (BitVec.ofNat 64 pushed).toNat = pushed := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hp_tn]; exact rawVecGrowCapGen_argv hcap4
      have hreq_le_fc : 16 * (2 * pushed) ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
      have hreq_le_max : 16 * (2 * pushed) ≤ MAX_MALLOC_REQ :=
        Nat.le_trans hreq_le_fc file_cap_le_max_malloc_req
      have hrp_le : reallocPhysCost (16 * (2 * pushed)) ≤ IO_STEP_PHYS :=
        reallocPhysCost_le_io_step hreq_le_fc
      have hrs_le : reallocSlotsCost (16 * (2 * pushed)) ≤ IO_STEP_SLOTS :=
        reallocSlotsCost_le_io_step (16 * (2 * pushed))
      have hphys1 : IO_STEP_PHYS ≤ physAvail := by
        have := Nat.mul_le_mul_right IO_STEP_PHYS (show 1 ≤ remArgvGrowSteps pairs.length pushed by omega)
        omega
      have hslots1 : IO_STEP_SLOTS ≤ slotsAvail := by
        have := Nat.mul_le_mul_right IO_STEP_SLOTS (show 1 ≤ remArgvGrowSteps pairs.length pushed by omega)
        omega
      sym_steps 5
      have hdr_len : (sliceDescsBytes (pairs.take pushed)).length ≤ 16 * pushed := by
        rw [sliceDescsBytes_length, htk_len]
      have hdr_max :
          16 * rawVecGrowCapGen 16 pushed
            ((BitVec.ofNat 64 pushed).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ≤
          MAX_MALLOC_REQ := by rw [hnewCap_eq]; exact hreq_le_max
      have hdr_phys :
          reallocPhysCost (16 * rawVecGrowCapGen 16 pushed
            ((BitVec.ofNat 64 pushed).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤
          physAvail := by rw [hnewCap_eq]; omega
      have hdr_slots :
          reallocSlotsCost (16 * rawVecGrowCapGen 16 pushed
            ((BitVec.ofNat 64 pushed).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat)) ≤
          slotsAvail := by rw [hnewCap_eq]; omega
      have huninit_dr :
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (pushed - pushed)) =
            ptsToUninit (strBufPtr + BitVec.ofNat 64 (sliceDescsBytes (pairs.take pushed)).length)
              (16 * pushed - (sliceDescsBytes (pairs.take pushed)).length) := by
        rw [sliceDescsBytes_length, htk_len, Nat.sub_self, Nat.mul_zero, Nat.sub_self]
      rw [huninit_dr]
      sym_call (cli_do_reserve_grow_atom_ok m (spF + 0x310#64) strBufPtr 8 16 pushed
        (sliceDescsBytes (pairs.take pushed)) physAvail slotsAvail
        deps.placement.parse (cliAllLoadedCtx_to_parse deps.loadedCtx)
        deps.runtimeCtx deps.mallocCtx)
      have hcs2 := mainSimdPreserved_step hcs1 ‹Carbon.CalleeSavedPreserved _ _›
      sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, _, hnew_bnd⟩
      rw [hnewCap_eq] at hnew_bnd ⊢
      rw [sliceDescsBytes_length, htk_len]
      have hsub_dr : 16 * (2 * pushed) - 16 * pushed = 16 * (2 * pushed - pushed) := by omega
      rw [hsub_dr]
      sym_steps 2
      refine reaches_inspect_regs fun rbAfter hrbAfter => ?_
      let paNext := physAvail - reallocPhysCost (16 * (2 * pushed)) + freePhysRefund (16 * pushed)
      let saNext := slotsAvail - reallocSlotsCost (16 * (2 * pushed))
      have hpa_rem : remArgvGrowSteps pairs.length (2 * pushed) * IO_STEP_PHYS ≤ paNext := by
        have := Nat.mul_le_mul_right IO_STEP_PHYS hstep_dec
        rw [Nat.add_mul, Nat.one_mul] at this; dsimp [paNext]; omega
      have hsa_rem : remArgvGrowSteps pairs.length (2 * pushed) * IO_STEP_SLOTS ≤ saNext := by
        have := Nat.mul_le_mul_right IO_STEP_SLOTS hstep_dec
        rw [Nat.add_mul, Nat.one_mul] at this; dsimp [saNext]; omega
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbAfter ∗
          ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 (2 * pushed)) ∗
          ptsToU64 (spF + 0x318#64) .full newPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsTo newPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (2 * pushed - pushed)) ∗
          (StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
            ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
            m.Block newPtr (16 * (2 * pushed)) ∗ m.Heap paNext saNext ∗ rest))
        (by dsimp only [paNext, saNext]; sep_perm) ?_
      exact main_push_after_append hcode hpushed_pos hpushed_lt hn_le
        (by omega) (by omega) hcstr_bnd hnew_bnd hspF_al hspF_bnd rbAfter
        (by rw [hrbAfter]) (by rw [hrbAfter]) (by rw [hrbAfter]) (by rw [hrbAfter])
        (by rw [hrbAfter]) (by rw [hrbAfter]) (by rw [hrbAfter]) (by rw [hrbAfter])
        (by rw [hrbAfter]) (by rw [hrbAfter]) (by rw [hrbAfter])
        (fun rbNext hltN hspN h19N h20N h21N h22N h23N h24N h25N h29N hsimdN => by
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbNext ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
              ptsToUninit (spF + 0x1b8#64) 24 ∗
              ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 (2 * pushed)) ∗
              ptsToU64 (spF + 0x318#64) .full newPtr ∗
              ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
              ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
              ptsTo newPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (16 * (pushed + 1)))
                (16 * (2 * pushed - (pushed + 1))) ∗
              m.Block newPtr (16 * (2 * pushed)) ∗ m.Heap paNext saNext ∗ rest)
            (by sep_perm) ?_
          exact ih (pushed + 1) (2 * pushed) paNext saNext newPtr rbNext
            (by omega) (by omega) hltN (by omega) (by omega) (by omega) hnew_nz hnew_al hnew_bnd
            hpa_rem hsa_rem hspN h19N h20N h21N h22N h23N h24N h25N
            (fun fCap pa' sa' fPtr rbDone hc1 hc2 hc3 hc4 hc5 hc6 hpa' hsa' hd1 hd2 hd3 hd4 hd29 hdsimd =>
              hk fCap pa' sa' fPtr rbDone hc1 hc2 hc3 hc4 hc5 hc6
                (by
                  have := Nat.mul_le_mul_right IO_STEP_PHYS hstep_dec
                  rw [Nat.add_mul, Nat.one_mul] at this; dsimp [paNext] at hpa'; omega)
                (by
                  have := Nat.mul_le_mul_right IO_STEP_SLOTS hstep_dec
                  rw [Nat.add_mul, Nat.one_mul] at this; dsimp [saNext] at hsa'; omega)
                hd1 hd2 hd3 hd4 (hd29.trans (h29N.trans (by rw [hrbAfter])))
                (mainSimdPreserved_trans (by rw [hrbAfter]; exact hcs2)
                  (mainSimdPreserved_trans hsimdN hdsimd))))
        (fun rbDone _ hd1 hd2 hd3 hd4 hd29 hdsimd => by
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbDone ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
              ptsToUninit (spF + 0x1b8#64) 24 ∗
              ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 (2 * pushed)) ∗
              ptsToU64 (spF + 0x318#64) .full newPtr ∗
              ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pairs.length) ∗
              ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
              ptsTo newPtr .full (sliceDescsBytes pairs) ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 (16 * pairs.length))
                (16 * (2 * pushed - pairs.length)) ∗
              m.Block newPtr (16 * (2 * pushed)) ∗ m.Heap paNext saNext ∗ rest)
            (by sep_perm) ?_
          exact hk (2 * pushed) paNext saNext newPtr rbDone
            (by omega) (by omega) (by omega) hnew_nz hnew_al hnew_bnd
            (by
              have := Nat.mul_le_mul_right IO_STEP_PHYS hstep_dec
              rw [Nat.add_mul, Nat.one_mul] at this; dsimp [paNext]; omega)
            (by
              have := Nat.mul_le_mul_right IO_STEP_SLOTS hstep_dec
              rw [Nat.add_mul, Nat.one_mul] at this; dsimp [saNext]; omega)
            hd1 hd2 hd3 hd4 (hd29.trans (by rw [hrbAfter]))
            (mainSimdPreserved_trans (by rw [hrbAfter]; exact hcs2) hdsimd))
    · have hlt_cap : pushed < cap := by
        have hne : pushed ≠ cap := fun heq => by rw [heq, beq_self_eq_true] at hbr_grow; cases hbr_grow
        omega
      refine reaches_inspect_regs fun rbFast hrbFast => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbFast ∗
          ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
          ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pushed) ∗
          ptsTo strBufPtr .full (sliceDescsBytes (pairs.take pushed)) ∗
          ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pushed)) (16 * (cap - pushed)) ∗
          (StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
            ptsToUninit (spF + 0x1b8#64) 24 ∗ ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
            m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest))
        (by sep_perm) ?_
      exact main_push_after_append hcode hpushed_pos hpushed_lt hn_le
        hlt_cap hcap4096 hcstr_bnd hstr_bnd hspF_al hspF_bnd rbFast
        (by rw [hrbFast]) (by rw [hrbFast]) (by rw [hrbFast]) (by rw [hrbFast])
        (by rw [hrbFast]) (by rw [hrbFast]) (by rw [hrbFast]) (by rw [hrbFast])
        (by rw [hrbFast]) (by rw [hrbFast]) (by rw [hrbFast])
        (fun rbNext hltN hspN h19N h20N h21N h22N h23N h24N h25N h29N hsimdN => by
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbNext ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
              ptsToUninit (spF + 0x1b8#64) 24 ∗
              ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
              ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 (pushed + 1)) ∗
              ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
              ptsTo strBufPtr .full (sliceDescsBytes (pairs.take (pushed + 1))) ∗
              ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * (pushed + 1)))
                (16 * (cap - (pushed + 1))) ∗
              m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest)
            (by sep_perm) ?_
          exact ih (pushed + 1) cap physAvail slotsAvail strBufPtr rbNext
            (by omega) (by omega) hltN hcap4 (by omega) hcap4096 hstr_nz hstr_al hstr_bnd
            hphys hslots hspN h19N h20N h21N h22N h23N h24N h25N
            (fun fCap pa' sa' fPtr rbDone hc1 hc2 hc3 hc4 hc5 hc6 hpa' hsa' hd1 hd2 hd3 hd4 hd29 hdsimd =>
              hk fCap pa' sa' fPtr rbDone hc1 hc2 hc3 hc4 hc5 hc6 hpa' hsa' hd1 hd2 hd3 hd4
                (hd29.trans (h29N.trans (by rw [hrbFast])))
                (mainSimdPreserved_trans (by rw [hrbFast]; exact hcs1)
                  (mainSimdPreserved_trans hsimdN hdsimd))))
        (fun rbDone _ hd1 hd2 hd3 hd4 hd29 hdsimd => by
          refine Reaches.mono_pre
            (P' := ctx ∗ regsOwn rbDone ∗ StackBelow spF (112 + Nat.max 64 m.reallocStackNeed) ∗
              ptsToUninit (spF + 0x1b8#64) 24 ∗
              ptsToU64 (spF + 0x310#64) .full (BitVec.ofNat 64 cap) ∗
              ptsToU64 (spF + 0x318#64) .full strBufPtr ∗
              ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pairs.length) ∗
              ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
              ptsTo strBufPtr .full (sliceDescsBytes pairs) ∗
              ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pairs.length))
                (16 * (cap - pairs.length)) ∗
              m.Block strBufPtr (16 * cap) ∗ m.Heap physAvail slotsAvail ∗ rest)
            (by sep_perm) ?_
          exact hk cap physAvail slotsAvail strBufPtr rbDone
            hcap4 (by omega) hcap4096 hstr_nz hstr_al hstr_bnd
            (Nat.sub_le _ _) (Nat.sub_le _ _) hd1 hd2 hd3 hd4
            (hd29.trans (by rw [hrbFast]))
            (mainSimdPreserved_trans (by rw [hrbFast]; exact hcs1) hdsimd))

end LibsignalBinary.Proofs.Cli.MainExecParse2
