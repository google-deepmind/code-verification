/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.GetMeta
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.V5Helpers
import VerifiedLibraries.MallocngX86.Generated.X86.UsableSizeCert

/-!
# ProofLib V5 Proof of `malloc_usable_size` (`VerifiedLibraries.MallocngX86.Proofs.UsableSize`)

Verifies `malloc_usable_sizeAtom` (`malloc_usable_size(void *p)`, 150 instructions) over arbitrary
`pl : LinkPlacement` from `malloc_usable_sizeCert` (`ProofLib.X86.Program` Tier 0 `MidProg`):
- `malloc_usable_size_null_fnSpecAt`: `malloc_usable_size(NULL) = 0#64` with zero heap assumptions.
- `malloc_usable_size_open_fnSpecAt`: for any live `.userAlloc aid req offUnits` block in
  `MallocngHeapInv`, validates `get_meta(p)`, computes `get_stride(g)` and `get_nominal_size(p, end)`
  without modifying memory, and returns `BitVec.ofNat 64 req`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.UsableSizeCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Open Contract & `UsableSizeCert` Metadata Facts -/

/-- Open-state System V AMD64 contract for `malloc_usable_size(p)` on a live `.userAlloc`
    block at `(gPos, idx)` in `MallocngHeapInv`: read-only, returning `BitVec.ofNat 64 req`. -/
@[expose] public def usableSizeOpenFnSpec (vm : X86VmResources) (vg : VaGranularity)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (gPos idx aid req offUnits : Nat) (hgPos : gPos < st.groups.length)
    (stackNeed : Nat := 0) : FnSpec where
  cc := sysv6Cc
  stackNeed := stackNeed
  spec :=
    { cc := ccSysv6
      pre := fun args =>
        let g := st.groups[gPos]'hgPos
        let ptr := g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits)
        match args with
        | .int .w64 p :: _ =>
          ⌜p = ptr ∧ ∃ hidx : idx < g.slots.length,
            g.slots[idx]'hidx = .userAlloc aid req offUnits⌝ ∗
          MallocngHeapInv vm vg pl physAvail slotsAvail st
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 req)]⌝ ∗
        MallocngHeapInv vm vg pl physAvail slotsAvail st }

private theorem usableSizeCert_callees : malloc_usable_sizeCert.callees = [] := by decide

private theorem usableSizeCert_dataRefs_targets :
    (malloc_usable_sizeCert.dataRefs.all fun d =>
      (d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
      (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0)) = true := by
  decide

private theorem usableSizeCert_dataRefs_unique :
    (malloc_usable_sizeCert.dataRefs.all fun d =>
      match malloc_usable_sizeCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by
  decide

private theorem usableSizeCert_base :
    ((malloc_usable_sizeCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) &&
     (malloc_usable_sizeCert.dataRefs.all fun d => !d.isGot) &&
     !malloc_usable_sizeCert.hasCallInd && malloc_usable_sizeCert.switchSites.isEmpty) = true := by
  decide

private theorem sc_addr_add (a : BitVec 64) (sc : Nat) (h : sc < 48) :
    a + BitVec.ofInt 64 0 + BitVec.zeroExtend 64 (BitVec.ofNat 32 sc) <<< 1 =
      a + BitVec.ofNat 64 (2 * sc) := by
  bv_omega

private theorem sc_addr_add0 (a : BitVec 64) (sc : Nat) (h : sc < 48) :
    a + BitVec.zeroExtend 64 (BitVec.ofNat 32 sc) <<< 1 =
      a + BitVec.ofNat 64 (2 * sc) := by
  bv_omega

private theorem us_trunc8_zext64_ib (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = b := by
  bv_omega

private theorem us_zext64_trunc8_ofNat32 (idx : Nat) (h : idx < 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx))) =
      BitVec.ofNat 64 idx := by
  bv_omega

private theorem us_slotEnd_reassoc (gAddr s is : BitVec 64) :
    s + gAddr + is + 12#64 = gAddr + 16#64 + is + s - 4#64 := by
  bv_omega

private theorem us_zext64_ofNat8 (n : Nat) (h : n ≤ 4) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  bv_omega

private theorem us_eq_add_of_sub {a b c : BitVec 64} (h : a - b = c) : a = b + c := by
  bv_omega

private theorem us_sub5_add1 (a : BitVec 64) :
    a - 5#64 + BitVec.ofNat 64 1 = a + 0xfffffffffffffffc#64 := by
  bv_omega

/-! ## 2. Isolated Body Proof (`usableSize_body_wp`) -/

/-- Shared `get_nominal_size` epilogue block 39 of `malloc_usable_size`:
    given `[BitVec.ofNat 64 remSlack, slotEnd, p]`, checks `remSlack ≤ slotEnd - p`,
    reads `*(slotEnd - remSlack) = *(p + req) = 0#8` and `*(slotEnd) = 0#8`,
    and returns `BitVec.ofNat 64 req`. -/
private theorem usableSize_blk39_wp
    {runCfg : X86.RunCfg}
    {p slotEnd : BitVec 64}
    {req remSlack : Nat}
    {R : X86.SepProp} {post : List Val → X86.SepProp}
    {ab : AllocaId → BitVec 64}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hPost : (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
        (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗ R) ⊢
      post [.int .w64 (BitVec.ofNat 64 req)]) :
    (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
     (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗ R) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased (MidProg.empty.add 0 malloc_usable_sizeCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg malloc_usable_sizeCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 39
      [Val.int W.w64 (BitVec.ofNat 64 remSlack), Val.int W.w64 slotEnd, Val.int W.w64 p] := by
  prog_enter
  repeat prog_pure
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, L2.cmpPredInvert, evalCmpPred]
  have hUle : (BitVec.ofNat 64 remSlack).ule (slotEnd - p) = true := by
    rw [hEndSubP]
    unfold Pure.PURE_USER_VA_LIMIT at hReqSlackBound
    simp only [BitVec.ule, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + remSlack < 2 ^ 64)]
    exact decide_eq_true (by omega)
  simp only [hUle, ↓reduceIte]
  prog_enter
  repeat prog_pure
  have hSubAddr : slotEnd - BitVec.ofNat 64 remSlack = p + BitVec.ofNat 64 req := by
    have h : slotEnd - p = BitVec.ofNat 64 req + BitVec.ofNat 64 remSlack := by
      rw [← BitVec.ofNat_add]; exact hEndSubP
    bv_omega
  dsimp only [X86.ptsToU8] at hPost ⊢
  refine wpOps_load_u8_w8 ?_ ?_
  · simp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.as64, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
      List.length_nil, ↓reduceDIte, W.bits]
    exact hSubAddr
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits, hSubAddr]
  by_cases h0 : remSlack = 0
  · subst h0
    have hEndP : slotEnd = p + BitVec.ofNat 64 req := by
      have h : slotEnd - p = BitVec.ofNat 64 req := by simpa using hEndSubP
      bv_omega
    refine wpOps_load_u8_w8 ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      exact hEndP
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hRet : p + BitVec.ofNat 64 req - p = BitVec.ofNat 64 req := by bv_omega
    rw [hRet]
    exact hPost
  · simp only [h0, ↓reduceIte] at hPost ⊢
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo slotEnd .full [0#8] ∗
        (X86.ptsTo (p + BitVec.ofNat 64 req) .full [0#8] ∗ R))) ?_
    refine wpOps_load_u8_w8 rfl ?_
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hRet : p + BitVec.ofNat 64 req - p = BitVec.ofNat 64 req := by bv_omega
    rw [hRet]
    exact X86.Entails.trans (by sep_perm) hPost

/-- Post-`get_stride` block 32 of `malloc_usable_size`:
    computes `start = g->mem->storage + stride * idx`, `end = start + stride - 4`,
    and `get_nominal_size(p, end) = req`. -/
private theorem usableSize_blk32_wp
    {runCfg : X86.RunCfg}
    {p gAddr gMeta slotEnd : BitVec 64} {ibByte : BitVec 8}
    {idx stride req remSlack : Nat}
    {R : X86.SepProp} {post : List Val → X86.SepProp}
    {ab : AllocaId → BitVec 64}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hIdxLt32 : idx < 32)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hPost :
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       R) ⊢ post [.int .w64 (BitVec.ofNat 64 req)]) :
    (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     R) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased (MidProg.empty.add 0 malloc_usable_sizeCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg malloc_usable_sizeCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 32
      [Val.int W.w64 (BitVec.ofNat 64 stride),
       Val.int W.w64 (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 idx)),
       Val.int W.w64 gMeta,
       Val.int W.w64 (BitVec.zeroExtend W.w64.bits ibByte),
       Val.int W.w64 p] := by
  prog_steps_block 1
  repeat prog_pure
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    ↓reduceDIte, W.bits]
  have hIbShr : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) >>> 5
      = BitVec.ofNat 8 (min remSlack 5) := by
    have h1 : BitVec.truncate 8 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) = ibByte :=
      us_trunc8_zext64_ib ibByte
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    rw [hIbSlack]; simp [BitVec.toNat_ofNat]; omega
  have hEndEq : BitVec.ofNat 64 stride + gAddr +
      BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx))) *
        BitVec.ofNat 64 stride + 12#64 = slotEnd := by
    have hIdx64 := us_zext64_trunc8_ofNat32 idx hIdxLt32
    rw [hIdx64, ← BitVec.ofNat_mul, ← hSlotEnd]
    exact us_slotEnd_reassoc gAddr (BitVec.ofNat 64 stride) (BitVec.ofNat 64 (idx * stride))
  rw [hIbShr, hEndEq]
  by_cases hLe4 : remSlack ≤ 4
  · have hMin : min remSlack 5 = remSlack := Nat.min_eq_left (by omega)
    have hUle4 : (BitVec.ofNat 8 remSlack).ule 4#8 = true := by
      simp [BitVec.ule, BitVec.toNat_ofNat]; omega
    simp only [hMin, hUle4, ↓reduceIte]
    have hZext := us_zext64_ofNat8 remSlack hLe4
    rw [hZext]
    by_cases h0 : remSlack = 0
    · subst h0
      have hEndP : slotEnd = p + BitVec.ofNat 64 req :=
        us_eq_add_of_sub (by simpa using hEndSubP)
      rw [hEndP] at hPost ⊢
      refine X86.Entails.trans (by simp only [↓reduceIte, X86.emp_sepConj]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if (0 : Nat) = 0 then X86.emp else X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8) ∗
          (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) (p + BitVec.ofNat 64 req) 0 ∗ R))) ?_
      exact usableSize_blk39_wp env (by rw [← hEndP]; exact hEndSubP) hReqSlackBound
        (X86.Entails.trans (by simp only [↓reduceIte, X86.emp_sepConj]; sep_perm) hPost)
    · have hSuf : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack =
          (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 1)) := by
        unfold activeSlotSuffixSep; simp [h0, hLe4]
      rw [hSuf] at hPost ⊢
      refine X86.Entails.trans (by simp only [h0, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 1) ∗ R))) ?_
      exact usableSize_blk39_wp env hEndSubP hReqSlackBound
        (X86.Entails.trans (by simp only [h0, ↓reduceIte]; sep_perm) hPost)
  · have hGe5 : 5 ≤ remSlack := by omega
    have hMin : min remSlack 5 = 5 := Nat.min_eq_right hGe5
    have hNotUle4 : (BitVec.ofNat 8 5).ule 4#8 = false := by decide
    simp only [hMin, hNotUle4, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      ↓reduceDIte, W.bits]
    have hIns5 : BitVec.truncate 8
        (bvInsertBits 0 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)))
          (BitVec.zeroExtend 64 5#8)) = 5#8 := by
      generalize BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ibByte)) = x
      dsimp only [bvInsertBits]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
        hi, show i < 64 by omega, decide_true, Bool.true_and, Nat.sub_zero,
        show ¬(i < 0) by omega, decide_false, Bool.not_false]
      have hM : (2 ^ 8 - 1 : Nat).testBit i = true := by
        have : (2 ^ 8 - 1 : Nat) = 255 := by decide
        rw [this]; revert i hi; decide
      simp [hM]
    simp only [hIns5, beq_self_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    -- Split the 5-byte footer at `slotEnd - 5#64` (`[0#8] ++ leBytes32 remSlack`)
    have hSplit5 : X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) =
        (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
         X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) := by
      rw [X86.ptsTo_append (by simp [AsmCore.leBytes32])]
      have h1 : slotEnd - 5#64 = slotEnd + 0xfffffffffffffffb#64 := add_neg5 slotEnd
      have h2 : slotEnd - 5#64 + BitVec.ofNat 64 [0#8].length = slotEnd + 0xfffffffffffffffc#64 := by
        simp only [List.length_singleton]; exact us_sub5_add1 slotEnd
      rw [h2, h1]
    have hNe0 : remSlack ≠ 0 := by omega
    by_cases hEq5 : remSlack = 5
    · subst hEq5
      have hSuf : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd 5 =
          X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 5#32) := by
        unfold activeSlotSuffixSep; simp
      rw [hSuf, hSplit5] at hPost ⊢
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗ R))) ?_
      refine wpOps_load_u32_w32 rfl ?_
      prog_steps
      simp only [List.getElem_cons_zero, beq_self_eq_true, ↓reduceIte]
      have hAddr5 : slotEnd + 0xfffffffffffffffb#64 = p + BitVec.ofNat 64 req := by
        have h : slotEnd - p = BitVec.ofNat 64 req + 5#64 := by
          rw [← BitVec.ofNat_add]; exact hEndSubP
        bv_omega
      rw [hAddr5] at hPost ⊢
      refine X86.Entails.trans (by simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if (5 : Nat) = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 5#32) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ R))) ?_
      exact usableSize_blk39_wp env hEndSubP hReqSlackBound
        (X86.Entails.trans (by simp only [show (5 : Nat) ≠ 0 by decide, ↓reduceIte]; sep_perm) hPost)
    · have hGt5 : 5 < remSlack := by omega
      have hSuf : activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack =
          (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗
           X86.ptsTo (slotEnd - 5#64) .full ([0#8] ++ AsmCore.leBytes32 (BitVec.ofNat 32 remSlack))) := by
        unfold activeSlotSuffixSep
        simp [show remSlack ≠ 0 by omega, show ¬remSlack ≤ 4 by omega, hEq5]
      rw [hSuf, hSplit5] at hPost ⊢
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      refine wpOps_load_u32_w32 rfl ?_
      prog_steps
      have hGt4 : evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64
          (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 remSlack)) 4#64 = true := by
        dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
        simp only [BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
        exact decide_eq_true (by omega)
      simp only [hGt4, ↓reduceIte]
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      refine wpOps_load_u8_w8 rfl ?_
      prog_steps_block 2
      have hZext32 : BitVec.zeroExtend W.w64.bits (BitVec.ofNat 32 remSlack) = BitVec.ofNat 64 remSlack := by
        dsimp only [W.bits]; bv_omega
      rw [hZext32]
      refine X86.Entails.trans (by simp only [hNe0, ↓reduceIte]; sep_perm :
        _ ⊢ (X86.ptsToU8 (p + BitVec.ofNat 64 req) .full 0#8 ∗
          (if remSlack = 0 then X86.emp else X86.ptsToU8 slotEnd .full 0#8) ∗
          (X86.ptsTo (slotEnd + 0xfffffffffffffffc#64) .full (AsmCore.leBytes32 (BitVec.ofNat 32 remSlack)) ∗
           X86.ptsTo (slotEnd + 0xfffffffffffffffb#64) .full [0#8] ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsToUninit (p + BitVec.ofNat 64 req + 1#64) (remSlack - 6) ∗ R))) ?_
      exact usableSize_blk39_wp env hEndSubP hReqSlackBound
        (X86.Entails.trans (by simp only [hNe0, ↓reduceIte]; sep_perm) hPost)

/-- Post-`get_meta` convergence block 28 of `malloc_usable_size`:
    computes `get_stride(g)`, `start = g->mem->storage + stride * idx`,
    `end = start + stride - 4`, and `get_nominal_size(p, end) = req`. -/
private theorem usableSize_blk28_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {p gAddr gMeta scAddr flV slotEnd : BitVec 64}
    {ibByte : BitVec 8}
    {idx lastIdx sc mapPages stride req remSlack : Nat} {freeable : Bool}
    {R : X86.SepProp} {post : List Val → X86.SepProp}
    {ab : AllocaId → BitVec 64}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvSymSc : ∀ s, (malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_size_classes" false) → env.symAddr s = scAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hLastIdx : BitVec.zeroExtend 32 (BitVec.truncate 8 flV) &&& 31#32 = BitVec.ofNat 32 lastIdx)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc)
    (hScExt8 : BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc)
    (hMapBound : 0 < mapPages → mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hMpPos : 0 < mapPages)
    (hMmapLast : sc = Pure.MMAP_SC → lastIdx = 0)
    (hStrideEq : stride = Pure.groupStride sc lastIdx mapPages)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hPost :
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       R) ⊢ post [.int .w64 (BitVec.ofNat 64 req)]) :
    (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     R ∗ ctx) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased (MidProg.empty.add 0 malloc_usable_sizeCert.toMidFn)
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg malloc_usable_sizeCert.toMidFn.fn ab post post
      (fun o _ => runCfg.onExit o) 28
      [Val.int W.w64 (flV &&& 18446744073709547520#64), Val.int W.w64 gMeta, Val.int W.w64 p] := by
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R ∗ ctx))) ?_
  refine wpOps_load_u8_w8 rfl ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R ∗ ctx))) ?_
  refine wpOps_load_u64_lo8 rfl ?_
  prog_steps
  rw [hIbIdx]
  have hLastMask : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w8 (BitVec.truncate 8 flV &&& 31#8) 0#8
      = decide (lastIdx ≠ 0) := by
    dsimp only [L2.cmpPredInvert, evalCmpPred]
    have h1 : BitVec.truncate 8 flV &&& 31#8 = BitVec.ofNat 8 lastIdx := by
      apply BitVec.eq_of_toNat_eq
      have h := congrArg BitVec.toNat hLastIdx
      simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h ⊢
      have h31a : 31 % 2 ^ 32 = 31 := by decide
      have h31b : 31 % 2 ^ 8 = 31 := by decide
      rw [h31a, Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)] at h
      rw [h31b, Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 8)]
      have hMod : (flV.toNat % 2 ^ 8) % 2 ^ 32 = flV.toNat % 2 ^ 8 :=
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
      rw [hMod] at h; exact h
    rw [h1]
    by_cases h0 : lastIdx = 0
    · subst h0; decide
    · simp only [ne_eq, h0, not_false_eq_true, decide_true]
      have hne : BitVec.ofNat 8 lastIdx ≠ 0#8 := by
        intro hEq; have hN := congrArg BitVec.toNat hEq
        simp [BitVec.toNat_ofNat] at hN; omega
      simp [bne, beq_false_of_ne hne]
  rw [hLastMask]
  by_cases hLast0 : lastIdx = 0
  · subst hLast0
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block
    have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
      rw [hFl]; exact packMetaFlags_mapBytes
    have hStrVal : stride = mapPages * 4096 - 16 := by
      rw [hStrideEq]; unfold Pure.groupStride
      rcases hScCases with hSc48 | rfl
      · simp [hSc48, hMpPos]
      · simp [Pure.MMAP_SC]
    have hMapLe := hMapBound hMpPos
    have hStrBv : (flV &&& 18446744073709547520#64) - 16#64 = BitVec.ofNat 64 stride := by
      rw [hMapBytes, hStrVal]; unfold Pure.PURE_USER_VA_LIMIT at hMapLe; bv_omega
    rw [hStrBv]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
            (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R)) ∗ ctx)) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact usableSize_blk32_wp env (by omega) hIbSlack hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32
      (X86.Entails.trans (by sep_perm) hPost)
  · simp only [ne_eq, hLast0, not_false_eq_true, decide_true, ↓reduceIte]
    have hSc48 : sc < 48 := by
      rcases hScCases with h | h
      · exact h
      · exact absurd (hMmapLast h) hLast0
    prog_steps_block 1
    repeat prog_pure
    refine wpOps_load_u64_lo16 rfl ?_
    prog_steps
    have hSym2Sc : env.symAddr 2 = scAddr := hEnvSymSc 2 (by decide)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗
         activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ R))) ?_
    rw [X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4]
      rw [hSym2Sc, hScExt32]; exact sc_addr_add0 scAddr sc hSc48
    prog_steps_block 2
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
      (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
    have hStrVal : stride = Pure.sizeClassStride sc := by
      rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inl hLast0)
    have hStrBv : BitVec.signExtend W.w64.bits
        (BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4)
        = BitVec.ofNat 64 stride := by
      dsimp only [W.bits]; rw [hStrVal, shl4_sext64_eq_mul16' (by omega)]
      unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
    rw [hStrBv]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
            X86.ptsToU8 slotEnd .full 0#8 ∗
            activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
            (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
             X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗ R)) ∗
           (ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
    refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
    exact usableSize_blk32_wp env (by omega) hIbSlack hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32
      (X86.Entails.trans (by sep_perm) hPost)

/-- Isolated MidProg body proof for `malloc_usable_sizeCert` on a live `.userAlloc` slot. -/
private theorem usableSize_body_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {a1 a2 a3 a4 a5 : Val}
    {p gAddr gMeta maBase ctxAddr scAddr flV secV slotEnd : BitVec 64}
    {avV frV : BitVec 32} {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff stride req remSlack : Nat} {freeable : Bool}
    {Rr : X86.SepProp} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvCtx : env.ctx = ctx)
    (hEnvSymCtx : ∀ s, (malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_context" false) → env.symAddr s = ctxAddr)
    (hEnvSymSc : ∀ s, (malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_size_classes" false) → env.symAddr s = scAddr)
    (hPNe0 : p ≠ 0#64)
    (hAlign16 : (p.truncate 8 &&& 15#8 == 0#8) = true)
    (hBaseEq : p - (BitVec.signExtend W.w64.bits
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff))) <<< 4)) +
        18446744073709551600#64 = gAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
    (hIbSlack : (ibByte >>> 5).toNat = min remSlack 5)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hIdxLe : idx ≤ lastIdx)
    (hTotalLt : totalOff ≤ 65535)
    (hAvail : (avV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hFreed : (frV >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32)
    (hMetaMask : gMeta &&& 0xfffffffffffff000#64 = maBase)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hScBounds : sc < 48 →
      idx * Pure.sizeClassUnits sc ≤ totalOff ∧ totalOff < (idx + 1) * Pure.sizeClassUnits sc)
    (hMapBound : 0 < mapPages → totalOff ≤ mapPages * 256 - 1 ∧ mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hMmapPos : sc = Pure.MMAP_SC → 0 < mapPages)
    (hMmapLast : sc = Pure.MMAP_SC → lastIdx = 0)
    (hStrideEq : stride = Pure.groupStride sc lastIdx mapPages)
    (hSlotEnd : gAddr + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 = slotEnd)
    (hEndSubP : slotEnd - p = BitVec.ofNat 64 (req + remSlack))
    (hReqSlackBound : req + remSlack < Pure.PURE_USER_VA_LIMIT)
    (hRemSlackLt32 : remSlack < 2 ^ 32)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hPost :
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
       Rr) ⊢ post [.int .w64 (BitVec.ofNat 64 req)]) :
    (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
     X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
     X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
     X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
     X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
     X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
     X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
     X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
     X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
     X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
     X86.ptsToU8 slotEnd .full 0#8 ∗
     activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
     Rr ∗ env.ctx) ⊢
    wpProgCall x86V4Arch LeakModel.erased (MidProg.empty.add 0 malloc_usable_sizeCert.toMidFn)
      env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      0 ccSysv6 [.int .w64 p, a1, a2, a3, a4, a5] post := by
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  dsimp only [X86AtomCert.toMidFn]
  prog_steps
  -- `p != 0`
  have hPAndP : (p &&& p == 0#64) = false := by
    rw [BitVec.and_self]; exact beq_false_of_ne hPNe0
  simp only [hPAndP, Bool.false_eq_true, ↓reduceIte]
  -- 16-byte alignment check
  prog_steps
  simp only [W.bits, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, hAlign16, ↓reduceIte]
  -- Load `p[-3]` (`ibByte`)
  prog_enter
  repeat prog_pure
  refine wpOps_load_u8_w8 rfl ?_
  repeat prog_pure
  -- Load `p[-2]` (`u16` `totalOff`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u16_w16 rfl ?_
  repeat prog_pure
  -- Load `p[-4]` (`0#8`)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
      (X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u8_w8 rfl ?_
  prog_steps_block 2
  -- `p[-4] == 0` already stepped into block 8 -> load `g->meta` at `gAddr` and `meta->mem` at `gMeta + 16`
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hBaseEq
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
      (X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 rfl ?_
  prog_steps
  -- `meta->mem == gAddr`
  simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte,
    hBaseEq, beq_self_eq_true, ↓reduceIte]
  -- `last_idx` check (`idx <= last_idx`)
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo8 rfl ?_
  prog_steps
  rw [hIbIdx]
  have hLastIdx : BitVec.zeroExtend 32 (BitVec.truncate 8 flV) &&& 31#32 = BitVec.ofNat 32 lastIdx := by
    rw [hFl]
    have h8 := packMetaFlags_lastIdx (lastIdx := lastIdx) (freeable := freeable) (sc := sc) (mapPages := mapPages) hLastLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h31 : 31 % 2 ^ 32 = 31 := by decide
    have h31' : 31 % 2 ^ 8 = 31 := by decide
    have hMod : (Pure.packMetaFlags lastIdx freeable sc mapPages).toNat % 2 ^ 8 % 2 ^ 32 =
        (Pure.packMetaFlags lastIdx freeable sc mapPages).toNat % 2 ^ 8 :=
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    rw [h31, hMod]
    have h8' := congrArg BitVec.toNat h8
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h31'] at h8'
    rw [h8', Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 8), Nat.mod_eq_of_lt (by omega : lastIdx < 2 ^ 32)]
  have hIdxLt32 : idx < 32 := by omega
  have hIdxSle : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 lastIdx) = true := by
    simp only [BitVec.sle, BitVec.toInt_eq_toNat_cond]
    simp [BitVec.toNat_ofNat]; omega
  simp only [hLastIdx, hIdxSle, ↓reduceIte]
  -- `avail_mask` check
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hAvail, beq_self_eq_true, ↓reduceIte]
  -- `freed_mask` check
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
      (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hFreed, beq_self_eq_true, ↓reduceIte]
  -- `secret` check
  prog_enter
  repeat prog_pure
  have hSym1Ctx : env.symAddr 1 = ctxAddr := hEnvSymCtx 1 (by decide)
  have hSym2Sc : env.symAddr 2 = scAddr := hEnvSymSc 2 (by decide)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hSym1Ctx
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hMetaMask
  prog_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- `sc` load (`u16` at `gMeta + 32`)
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsToU8 slotEnd .full 0#8 ∗
       activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo16 rfl ?_
  prog_steps
  have hSc64 : sc < 64 := by
    rcases hScCases with h | h
    · omega
    · rw [h]; decide
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    rw [hFl]; exact packMetaFlags_sc_insert16 hLastLt hSc64
  have hScExt8 : BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
    rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 32)]
  have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
    rw [hFl]; exact packMetaFlags_mapBytes
  dsimp only [L2.cmpPredInvert, evalCmpPred]
  rw [hScExt32, hScExt8]
  rcases hScCases with hSc48 | hScMmap
  · -- Case 1: `sc < 48`
    have hNotGt47 : (47#8).ult (BitVec.ofNat 8 sc) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    simp only [hNotGt47, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (env.ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗
         activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr))) ?_
    rw [hEnvCtx, X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4]
      have hScAnd : BitVec.ofNat 32 sc &&& 63#32 = BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h63 : 63 % 2 ^ 32 = 63 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod _ 6]; omega
      rw [hSym2Sc, hScAnd]; exact sc_addr_add0 scAddr sc hSc48
    prog_steps
    have hBounds := hScBounds hSc48
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
      (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
    have hTrOff : BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
        = BitVec.ofNat 32 totalOff := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
      rw [Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 16), Nat.mod_eq_of_lt (by omega : totalOff < 2 ^ 64)]
    have hOffGe : evalCmpPred (L2.cmpPredInvert CmpPred.slt) W.w32
        (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)))
        (BitVec.ofNat 32 idx * BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = true := by
      dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
      rw [show BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)) = BitVec.ofNat 32 totalOff from hTrOff]
      have hMul : BitVec.ofNat 32 idx * BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))
          = BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.sle]
      have h1 : (BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc)).toInt = (idx * Pure.sizeClassUnits sc : Nat) := by
        have hLt : idx * Pure.sizeClassUnits sc < 2 ^ 31 :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx ≤ 32) hUnitsLe) (by decide)
        generalize idx * Pure.sizeClassUnits sc = m at hLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.1)
    simp only [hOffGe, ↓reduceIte]
    prog_steps
    have hOffLt : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))).slt
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32) *
          BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))) = true := by
      rw [hTrOff]; dsimp only [W.bits]
      have hIdx1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32 = BitVec.ofNat 32 (idx + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]
      have hU : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = BitVec.ofNat 32 (Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 16),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 64)]
      rw [hIdx1, hU]
      have hMul : BitVec.ofNat 32 (idx + 1) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)
          = BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.slt]
      have h1 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Nat) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have hProdLt : (idx + 1) * Pure.sizeClassUnits sc < 2 ^ 31 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) hUnitsLe) (by decide)
      have h2 : (BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc)).toInt = ((idx + 1) * Pure.sizeClassUnits sc : Nat) := by
        generalize (idx + 1) * Pure.sizeClassUnits sc = m at hProdLt ⊢
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by exact_mod_cast hBounds.2)
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      ↓reduceDIte, hOffLt, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
        (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsToU8 slotEnd .full 0#8 ∗
         activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ ctx ∗
         X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
    refine wpOps_load_u64_w64 rfl ?_
    prog_steps
    rw [hMapBytes]
    by_cases hMp0 : mapPages = 0
    · subst hMp0
      simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
      prog_enter
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
          (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
           X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ ctx ∗
           X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
      refine wpOps_load_u8_w8 rfl ?_
      prog_steps_block 2
      rw [hIbIdx]
      prog_steps_block 1
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
          (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
           X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ ctx ∗
           X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
             (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
      refine wpOps_load_u64_lo16 rfl ?_
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ (X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
          (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
           X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
           X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗ Rr ∗ ctx))) ?_
      refine wpOps_load_u16_w16 ?_ ?_
      · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
          ProofLib.X86.Program.X86EnvCtx.toV4]
        rw [hSym2Sc, hScExt32]; exact sc_addr_add0 scAddr sc hSc48
      prog_steps_block 2
      have hStrVal : stride = Pure.sizeClassStride sc := by
        rw [hStrideEq]; exact Pure.groupStride_multi_slot hSc48 (Or.inr rfl)
      have hStrBv : BitVec.signExtend W.w64.bits
          (BitVec.zeroExtend W.w32.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4)
          = BitVec.ofNat 64 stride := by
        dsimp only [W.bits]; rw [hStrVal, shl4_sext64_eq_mul16' (by omega)]
        unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
      rw [hStrBv]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗
              activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
              (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
               X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
               X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
               X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
               X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
               X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗ Rr)) ∗
             (ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact usableSize_blk32_wp env hIdxLt32 hIbSlack hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32
        (X86.Entails.trans (by sep_perm) hPost)
    · have hMpPos : 0 < mapPages := Nat.pos_of_ne_zero hMp0
      have hMapB := hMapBound hMpPos
      have hNe0 : (BitVec.ofNat 64 (mapPages * 4096) == 0#64) = false := by
        apply beq_false_of_ne
        intro hEq; have hN := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hN
        unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
      prog_steps
      have hShr4 : evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
          (BitVec.ofNat 64 (mapPages * 4096)) (BitVec.ofNat 64 (4#8).toNat) - 1#64
          = BitVec.ofNat 64 (mapPages * 256 - 1) := by
        simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, show (4#8).toNat = 4 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        have h4m : 4 % 2 ^ 64 % 64 = 4 := by decide
        rw [h4m, Nat.shiftRight_eq_div_pow]
        unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
      have hUle : (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)).ule
          (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
            (flV &&& 18446744073709547520#64) (BitVec.ofNat 64 (4#8).toNat) - 1#64) = true := by
        rw [hMapBytes, hShr4, BitVec.ule]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        unfold Pure.PURE_USER_VA_LIMIT at hMapB
        have h1 : totalOff % 2 ^ 16 = totalOff := Nat.mod_eq_of_lt (by omega)
        have h2 : totalOff % 2 ^ 64 = totalOff := Nat.mod_eq_of_lt (by omega)
        have h3 : (mapPages * 256 - 1) % 2 ^ 64 = mapPages * 256 - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2, h3]; exact decide_eq_true hMapB.1
      simp only [hUle, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
              X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
              X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
              X86.ptsToU8 slotEnd .full 0#8 ∗
              activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
              (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
               X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
               X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
               X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗ Rr) ∗ ctx) ∗
             X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
      refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
      exact usableSize_blk28_wp (ctx := ctx) env hEnvSymSc hIbIdx hIbSlack hFl hLastLt hIdxLe hLastIdx
        (Or.inl hSc48) hScExt32 hScExt8 (fun h => (hMapBound h).2) hMpPos hMmapLast hStrideEq
        hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32 hRoSc (X86.Entails.trans (by sep_perm) hPost)
  · -- Case 2: `sc = MMAP_SC`
    subst hScMmap
    have hGt47 : (47#8).ult (BitVec.ofNat 8 Pure.MMAP_SC) = true := by decide
    simp only [hGt47, ↓reduceIte]
    prog_steps
    have hMmapMask : (BitVec.truncate W.w16.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV)) &&& 4032#16 == 4032#16) = true := by
      rw [hFl]; exact packMetaFlags_mmap_mask16 hLastLt
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, hMmapMask, ↓reduceIte]
    prog_enter
    repeat prog_pure
    refine wpOps_load_u64_w64 rfl ?_
    prog_steps
    have hMapPos : 0 < mapPages := hMmapPos rfl
    have hMapB := hMapBound hMapPos
    have hMapNe0 : (flV &&& 18446744073709547520#64 == 0#64) = false := by
      rw [hMapBytes]
      apply beq_false_of_ne
      intro hEq; have hN := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat] at hN
      unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
    simp only [hMapNe0, Bool.false_eq_true, ↓reduceIte]
    prog_steps
    have hShr4 : evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
        (BitVec.ofNat 64 (mapPages * 4096)) (BitVec.ofNat 64 (4#8).toNat) - 1#64
        = BitVec.ofNat 64 (mapPages * 256 - 1) := by
      simp only [Bool.false_eq_true, ↓reduceIte, evalBinOp, W.bits, show (4#8).toNat = 4 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      have h4m : 4 % 2 ^ 64 % 64 = 4 := by decide
      rw [h4m, Nat.shiftRight_eq_div_pow]
      unfold Pure.PURE_USER_VA_LIMIT at hMapB; omega
    have hUle : (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff)).ule
        (evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
          (flV &&& 18446744073709547520#64) (BitVec.ofNat 64 (4#8).toNat) - 1#64) = true := by
      rw [hMapBytes, hShr4, BitVec.ule]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      unfold Pure.PURE_USER_VA_LIMIT at hMapB
      have h1 : totalOff % 2 ^ 16 = totalOff := Nat.mod_eq_of_lt (by omega)
      have h2 : totalOff % 2 ^ 64 = totalOff := Nat.mod_eq_of_lt (by omega)
      have h3 : (mapPages * 256 - 1) % 2 ^ 64 = mapPages * 256 - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2, h3]; exact decide_eq_true hMapB.1
    simp only [hUle, ↓reduceIte]
    rw [hEnvCtx]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
           X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
           (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
            X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
            X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
            X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
            X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
            X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
            X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗ Rr) ∗ ctx)) ?_
    exact usableSize_blk28_wp (ctx := ctx) env hEnvSymSc hIbIdx hIbSlack hFl hLastLt hIdxLe hLastIdx
      (Or.inr rfl) hScExt32 hScExt8 (fun h => (hMapBound h).2) hMapPos hMmapLast hStrideEq
      hSlotEnd hEndSubP hReqSlackBound hRemSlackLt32 hRoSc (X86.Entails.trans (by sep_perm) hPost)

/-! ## 3. Proof of `malloc_usable_size_open_fnSpecAt` -/

private theorem slotEnd_add_eq (a : BitVec 64) (idx stride : Nat) :
    a + 16#64 + BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride - 4#64 =
      a + BitVec.ofNat 64 (12 + (idx + 1) * stride) := by
  rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.sub_eq_add_neg]
  have h12 : (16#64 : BitVec 64) + -4#64 = 12#64 := by decide
  rw [← h12]; ac_rfl

private theorem slotEnd_sub_ptr_eq (a : BitVec 64) (idx stride offUnits req : Nat)
    (hfit : 16 * offUnits + req + 4 ≤ stride) (hStrLt : stride < Pure.PURE_USER_VA_LIMIT) :
    a + BitVec.ofNat 64 (12 + (idx + 1) * stride) -
        (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits)) =
      BitVec.ofNat 64 (req + (stride - 4 - (16 * offUnits + req))) := by
  have h1 : a + BitVec.ofNat 64 (12 + (idx + 1) * stride) -
      (a + BitVec.ofNat 64 (16 + idx * stride) + BitVec.ofNat 64 (16 * offUnits))
      = BitVec.ofNat 64 stride - 4#64 - BitVec.ofNat 64 (16 * offUnits) := by
    rw [Nat.add_mul, Nat.one_mul, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add]
    have hSub : ∀ u v w : BitVec 64, (u + v) - (u + w) = v - w := fun u v w => by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg (-u) w, BitVec.add_comm u v,
          BitVec.add_assoc v u (-u + -w), ← BitVec.add_assoc u (-u) (-w),
          ← BitVec.sub_eq_add_neg u u, BitVec.sub_self, BitVec.zero_add, ← BitVec.sub_eq_add_neg]
    have hL : a + (12#64 + (BitVec.ofNat 64 (idx * stride) + BitVec.ofNat 64 stride)) =
        (a + BitVec.ofNat 64 (idx * stride)) + (12#64 + BitVec.ofNat 64 stride) := by
      ac_rfl
    have hR : a + (16#64 + BitVec.ofNat 64 (idx * stride)) + BitVec.ofNat 64 (16 * offUnits) =
        (a + BitVec.ofNat 64 (idx * stride)) + (16#64 + BitVec.ofNat 64 (16 * offUnits)) := by
      ac_rfl
    rw [hL, hR, hSub]
    rw [BitVec.sub_eq_add_neg (12#64 + BitVec.ofNat 64 stride),
        BitVec.neg_add, BitVec.sub_eq_add_neg (-16#64),
        BitVec.sub_eq_add_neg (BitVec.ofNat 64 stride) 4#64,
        BitVec.sub_eq_add_neg (BitVec.ofNat 64 stride + -4#64)]
    have h4 : (12#64 : BitVec 64) + -16#64 = -4#64 := by decide
    rw [← h4]; ac_rfl
  rw [h1]
  unfold Pure.PURE_USER_VA_LIMIT at hStrLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hModS : stride % 2 ^ 64 = stride := Nat.mod_eq_of_lt (by omega)
  have hModO : 16 * offUnits % 2 ^ 64 = 16 * offUnits := Nat.mod_eq_of_lt (by omega)
  rw [hModS, hModO]
  omega

/-- Full ProofLib V5 proof of `malloc_usable_size(p)` on any live `.userAlloc` block in
    `MallocngHeapInv` over arbitrary `pl : LinkPlacement`: returns `BitVec.ofNat 64 req`. -/
public theorem malloc_usable_size_open_fnSpecAt {runCfg : X86.RunCfg}
    {vm : X86VmResources} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_usable_sizeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false) :
    FnSpecAt runCfg (pl.atomAddr malloc_usable_sizeAtomId) ctx
      (usableSizeOpenFnSpec vm vg pl physAvail slotsAvail st gPos idx aid req offUnits hgPos 0) := by
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr malloc_usable_sizeAtomId
        else match malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun _ => 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 malloc_usable_sizeCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall)
      lookup_sysv6Cc (fun envCtx hSym _ _ => ?_)
    exact x86LowerCert_of_check lookup_sysv6Cc malloc_usable_sizeCert_ok (calleeStack := env.stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun _ hc => by rw [usableSizeCert_callees] at hc; cases hc
        calleeSound := fun _ hc _ _ _ _ => by rw [usableSizeCert_callees] at hc; cases hc
        calleeStacks := fun _ hc => by rw [usableSizeCert_callees] at hc; cases hc
        dataRefAddrs := fun d hd => by
          have hTgt := List.all_eq_true.mp usableSizeCert_dataRefs_targets d hd
          have hUniq := List.all_eq_true.mp usableSizeCert_dataRefs_unique d hd
          have hNe0 : d.symId ≠ 0 := by
            intro h0
            have : (malloc_usable_sizeCert.dataRefs.all fun x => x.symId != 0) = true := by decide
            have hne := List.all_eq_true.mp this d hd
            simp [h0] at hne
          refine ⟨?_, ?_⟩
          · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTgt
            rcases hTgt with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [h1]; exact hCtxDef
            · rw [h1]; exact hScDef
          · rw [hSym]
            dsimp only [env]
            simp only [hNe0, ↓reduceIte]
            cases hfind : malloc_usable_sizeCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
            | none => simp [hfind] at hUniq
            | some d' =>
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
              dsimp only
              rw [hUniq.1, hUniq.2] }
      usableSizeCert_base
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [usableSizeOpenFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w p =>
    cases w with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hPEq, hidx, hsl⟩ => ?_
      let g := st.groups[gPos]'hgPos
      have hInvOpen : MallocngHeapInv vm vg pl physAvail slotsAvail st ⊢
          (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
            MallocngHeapInv vm vg pl physAvail slotsAvail st) := by
        unfold MallocngHeapInv
        refine X86.pure_sepConj_elim_left fun h => ?_
        exact X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hInvOpen) ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hInv, _⟩ => ?_
      obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hsl
      let ma := st.metaAreas[ai]'uf.hai
      obtain ⟨Fheap, hHeapEq⟩ := mallocngHeapInv_focus_getMeta_slot_canary (vm := vm) (vg := vg) (pl := pl)
        (physAvail := physAvail) (slotsAvail := slotsAvail) hInv hgPos uf.hai hidx
      let remSlack := g.stride - Pure.IB - (Pure.UNIT * offUnits + req)
      let totalOff := idx * (g.stride / 16) + offUnits
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      let ibByte := Pure.ibHdrByte idx remSlack
      let slotEnd := g.slotEndAddr idx
      let Rrest : X86.SepProp :=
        (if offUnits == 0 then X86.emp
         else X86.ptsTo (g.slotAddr idx - 4#64) .full ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
              X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        Fheap
      have hUnfoldHeap :
          MallocngHeapInv vm vg pl physAvail slotsAvail st =
          (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
           X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
           X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
           X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
           X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
           X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
           X86.ptsToU8 slotEnd .full 0#8 ∗
           activeSlotSuffixSep (p + BitVec.ofNat 64 req) slotEnd remSlack ∗
           Rrest) := by
        rw [hHeapEq, hsl]
        dsimp only [SlotAt, remSlack, totalOff, flags, ibByte, slotEnd, Rrest]
        rw [activeSlotPrefixSep_focus_ibHdr, ptsTo_ibHeaderBytes_split]
        have hPayEnd : g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + req) = p + BitVec.ofNat 64 req := by
          rw [hPEq, BitVec.ofNat_add, BitVec.add_assoc]
        rw [hPayEnd, ← hPEq, add_neg4, add_neg3, add_neg2]
        unfold MetaSlot
        dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
          Pure.META_OFF_FLAGS, X86.ptsToU8, X86.ptsToU16, X86.ptsToU32, X86.ptsToU64]
        sep_perm
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hUnfoldHeap)) ?_
      simp only [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hInvVa => ?_
      have hPAlign := userAllocFacts_ptr_align16 uf
      have hPNe0 : p ≠ 0#64 := by
        rw [hPEq]
        unfold Pure.GroupDesc.slotAddr Pure.UNIT
        have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
        have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
        have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
          Nat.mul_le_mul_right g.stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hle1
        have hVaBound : g.groupAddr.toNat + 16 + idx * g.stride + 16 * offUnits < 2 ^ 64 := by
          by_cases hmp : 0 < g.mapPages
          · have hmb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.1 hmp
            have h1 : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := hmb.2.2.2.1
            have h2 : g.groupAddr.toNat + g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hmb.2.2.2.2
            unfold Pure.PURE_USER_VA_LIMIT at h2; omega
          · have hmp0 : g.mapPages = 0 := by omega
            have hnb := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.1 hmp0
            have h1 : 12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes := hnb.2.1
            have h2 : g.groupAddr.toNat + g.nestedBytes < Pure.PURE_USER_VA_LIMIT := hnb.2.2
            unfold Pure.PURE_USER_VA_LIMIT at h2; omega
        intro h0
        have hN := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
        have h1 : 16 + idx * g.stride < 2 ^ 64 := by omega
        have hOffLt : 16 * offUnits < 2 ^ 64 := by omega
        dsimp only [g] at hVaBound h1 hOffLt
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hOffLt] at hN
        omega
      have hStrideLt : g.stride < Pure.PURE_USER_VA_LIMIT := by
        rcases uf.hsc_cases with hsc48 | hsc63
        · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48
          unfold Pure.PURE_USER_VA_LIMIT; omega
        · have hmp : 0 < g.mapPages := (uf.hmmap_shape hsc63).2.1
          have hb := uf.hmap_bound hmp
          have hs : g.stride = g.mapPages * 4096 - 16 := by
            unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
          have hle : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := hb.2
          omega
      have hRemLt32 : remSlack < 2 ^ 32 := by
        dsimp only [remSlack]
        rcases uf.hsc_cases with hsc48 | hsc63
        · have h : g.stride < 2 ^ 31 := uf.hstride_lt hsc48
          omega
        · have hSlotWf := uf.gWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
          rw [hsl] at hSlotWf
          have hMmapSlack : g.mapPages * 4096 - (16 + 16 * offUnits + req + 4) < 4096 :=
            hSlotWf.2.2.2.2.2 hsc63
          have hs : g.stride = g.mapPages * 4096 - 16 := by
            unfold Pure.GroupDesc.stride; rw [hsc63]; exact Pure.groupStride_mmap
          rw [hs]; unfold Pure.IB Pure.UNIT; omega
      refine usableSize_body_wp (runCfg := runCfg) (ctx := ctx) (scAddr := pl.atomAddr malloc_size_classesAtomId)
        (stride := g.stride) (req := req) (remSlack := remSlack) (slotEnd := slotEnd)
        env rfl ?_ ?_ hPNe0 ?_ ?_ ?_ ?_ rfl uf.hlast_lt uf.hidx_le uf.htotalOff_le
        (bt_w32_false' uf.hidx_lt32 uf.havail_false)
        (bt_w32_false' uf.hidx_lt32 uf.hfreed_false)
        uf.hmeta_mask uf.hsc_cases ?_ ?_ (fun h63 => (uf.hmmap_shape h63).2.1)
        (fun h63 => (uf.hmmap_shape h63).1) rfl ?_ ?_ ?_ hRemLt32 ?_ ?_
      · intro s hs
        dsimp only [env]
        cases hf : malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s) with
        | none => simp [hf] at hs
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hs
          have hdMem := List.mem_of_find?_eq_some hf
          have hTgt := List.all_eq_true.mp usableSizeCert_dataRefs_targets d hdMem
          have hNe0 : s ≠ 0 := by
            intro h0; subst h0
            have : (malloc_usable_sizeCert.dataRefs.all fun x => x.symId != 0) = true := by decide
            have hne := List.all_eq_true.mp this d hdMem
            have hbeq := List.find?_some hf
            simp [beq_iff_eq] at hbeq hne; exact hne hbeq
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTgt
          have ha0 : d.effAddend = 0 := by
            rcases hTgt with ⟨_, h⟩ | ⟨h1, _⟩
            · exact h
            · rw [hs] at h1; exact absurd h1 (by decide)
          simp only [hNe0, ↓reduceIte, hs, ha0]
          simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_malloc_context]
      · intro s hs
        dsimp only [env]
        cases hf : malloc_usable_sizeCert.dataRefs.find? (fun d => d.symId == s) with
        | none => simp [hf] at hs
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hs
          have hdMem := List.mem_of_find?_eq_some hf
          have hTgt := List.all_eq_true.mp usableSizeCert_dataRefs_targets d hdMem
          have hNe0 : s ≠ 0 := by
            intro h0; subst h0
            have : (malloc_usable_sizeCert.dataRefs.all fun x => x.symId != 0) = true := by decide
            have hne := List.all_eq_true.mp this d hdMem
            have hbeq := List.find?_some hf
            simp [beq_iff_eq] at hbeq hne; exact hne hbeq
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hTgt
          have ha0 : d.effAddend = 0 := by
            rcases hTgt with ⟨h1, _⟩ | ⟨_, h⟩
            · rw [hs] at h1; exact absurd h1 (by decide)
            · exact h
          simp only [hNe0, ↓reduceIte, hs, ha0]
          simp [X86.ObjLink.LinkPlacement.targetBase, hPl.sym_size_classes]
      · rw [hPEq]; exact trunc8_and15_eq_zero' hPAlign.2
      · have htr : BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff)) =
            (BitVec.ofNat 16 totalOff).zeroExtend 32 := by
          apply BitVec.eq_of_toNat_eq; simp [W.bits]
        rw [htr, shl4_sext64_eq_mul16' uf.htotalOff_le, ← add_neg16, hPEq]
        exact get_meta_groupAddr_recover uf.hstride_mod16
      · have h := Pure.ibHdrByte_idx (remSlack := remSlack) uf.hidx_lt32
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
        have hlt : (Pure.ibHdrByte idx remSlack).toNat < 2 ^ 32 :=
          Nat.lt_trans (Pure.ibHdrByte idx remSlack).isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by have := uf.hidx_lt32; omega : idx < 2 ^ 32)]
        exact h
      · rw [Pure.ibHdrByte_shr5 uf.hidx_lt32]; unfold Pure.ibHdrTag5
        split <;> rename_i hEq
        · simp only [beq_iff_eq] at hEq; omega
        · simp only [beq_iff_eq] at hEq; split <;> omega
      · intro hsc48
        have hoff : offUnits < Pure.sizeClassUnits g.sc := uf.hoff_slotted hsc48
        by_cases hidx0 : idx = 0
        · subst hidx0; simp [totalOff]; exact hoff
        · have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
          have hne0 : g.lastIdx ≠ 0 := by omega
          have hstr : g.stride = Pure.sizeClassStride g.sc :=
            Pure.groupStride_multi_slot hsc48 (Or.inl hne0)
          have hdiv : g.stride / 16 = Pure.sizeClassUnits g.sc := by
            rw [hstr]; unfold Pure.sizeClassStride Pure.UNIT; omega
          dsimp only [totalOff]; rw [hdiv, Nat.add_mul, Nat.one_mul]; omega
      · intro hmp
        rcases uf.hmap_bound hmp with ⟨h1, h2⟩
        have h1' : 16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 := h1
        refine ⟨?_, h2⟩
        have hmul16 : 16 * totalOff < (g.lastIdx + 1) * g.stride := by
          have hmod16 : g.stride % 16 = 0 := uf.hstride_mod16
          have hmul_eq : 16 * (g.stride / 16) = g.stride := by omega
          have htot : 16 * totalOff = idx * g.stride + 16 * offUnits := by
            dsimp only [totalOff]; rw [Nat.mul_add, Nat.mul_left_comm, hmul_eq]
          rw [htot]
          have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
          have hidxLe : idx ≤ g.lastIdx := uf.hidx_le
          have hle1 : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
            Nat.mul_le_mul_right g.stride (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hle1; omega
        omega
      · dsimp only [slotEnd]; unfold Pure.GroupDesc.slotEndAddr
        exact slotEnd_add_eq g.groupAddr idx g.stride
      · dsimp only [slotEnd, remSlack]; rw [hPEq]
        unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr Pure.UNIT Pure.IB
        exact slotEnd_sub_ptr_eq g.groupAddr idx g.stride offUnits req uf.hfit hStrideLt
      · dsimp only [remSlack]; unfold Pure.UNIT Pure.IB
        have hfit : 16 * offUnits + req + 4 ≤ g.stride := uf.hfit
        omega
      · intro hsc48
        exact X86.Entails.trans hRodata (rodata_size_classes_u16 pl hsc48)
      · refine X86.pure_sepConj_intro_left rfl ?_
        rw [hUnfoldHeap]
        exact X86.pure_sepConj_intro_left hInvVa X86.Entails.rfl
    | w8 | w16 | w32 =>
      dsimp only; exact X86.pure_sepConj_elim_left False.elim
  | _ =>
    dsimp only; exact X86.pure_sepConj_elim_left False.elim

end VerifiedLibraries.MallocngX86
