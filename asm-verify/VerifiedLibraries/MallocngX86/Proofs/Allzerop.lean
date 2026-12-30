/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.GetMeta

import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers
import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.MallocngX86.Proofs.PosixMemalign
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Generated.X86.AllzeropCert

/-!
# ProofLib V5 Proof of Strong `__malloc_allzerop` (`VerifiedLibraries.MallocngX86.Proofs.Allzerop`)

Verifies `malloc_allzeropAtom` (`__malloc_allzerop(void *p)`, 109 instructions) over arbitrary
`pl : LinkPlacement` from `malloc_allzeropCert` (`ProofLib.X86.Program` Tier 0 `MidProg`):
for any live `.userAlloc` block in `MallocngHeapInv`, validates `get_meta(p)` without modifying
memory and returns `allzeropGroupResult g` (`1#64` for large `mmap` groups and trimmed single-slot
`mmap` groups; `0#64` otherwise).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open AtomSep (Dfrac VaGranularity)
open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering VerifiedLibraries.MallocngX86.Generated.X86.AllzeropCert
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Contract & `AllzeropCert` Metadata Facts -/

/-- Open-state System V AMD64 contract for strong `__malloc_allzerop(p)` on a live `.userAlloc`
    block at `(gPos, idx)` in `MallocngHeapInv`: read-only, returning `allzeropGroupResult g`. -/
@[expose] public def allzeropOpenFnSpec (vm : X86VmResources) (vg : VaGranularity)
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
        let g := st.groups[gPos]'hgPos
        ⌜rets = [.int .w64 (allzeropGroupResult g)]⌝ ∗
        MallocngHeapInv vm vg pl physAvail slotsAvail st }

private theorem allzeropCert_callees : malloc_allzeropCert.callees = [] := by decide

private theorem allzeropCert_dataRefs_targets :
    (malloc_allzeropCert.dataRefs.all fun d =>
      (d.target == .sym "__malloc_context" false && d.effAddend == 0) ||
      (d.target == .sym "__malloc_size_classes" false && d.effAddend == 0)) = true := by
  decide

private theorem allzeropCert_dataRefs_unique :
    (malloc_allzeropCert.dataRefs.all fun d =>
      match malloc_allzeropCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
      | some d' => d'.target == d.target && d'.effAddend == d.effAddend
      | none => false) = true := by
  decide

private theorem allzeropCert_base :
    ((malloc_allzeropCert.callees.all fun c => !c.isGot && decide (c.ccId < 8)) &&
     (malloc_allzeropCert.dataRefs.all fun d => !d.isGot) &&
     !malloc_allzeropCert.hasCallInd && malloc_allzeropCert.switchSites.isEmpty) = true := by
  decide

local dsimproc reduceResolveAliasAZ (L2.Fact.resolveAlias _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local dsimproc reduceResolveAliasAuxAZ (L2.Fact.resolveAliasAux _ _ _) := fun e => do
  if e.hasFVar || e.hasMVar then return .continue
  return .done (← Lean.Meta.withTransparency .default (Lean.Meta.whnf e))

local macro "norm_l2" : tactic =>
  `(tactic| simp only [reduceResolveAliasAZ, reduceResolveAliasAuxAZ,
    List.reverse, List.reverseAux, List.map,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, ↓reduceDIte])

/-! ## 2. Arithmetic Helpers -/

private theorem add_neg4 (p : BitVec 64) : p - 4#64 = p + 0xfffffffffffffffc#64 := by bv_omega
private theorem add_neg3 (p : BitVec 64) : p - 3#64 = p + 0xfffffffffffffffd#64 := by bv_omega
private theorem add_neg2 (p : BitVec 64) : p - 2#64 = p + 0xfffffffffffffffe#64 := by bv_omega
private theorem add_neg16 (p : BitVec 64) : p - 16#64 = p + 0xfffffffffffffff0#64 := by bv_omega

private theorem trunc8_and15_eq_zero {p : BitVec 64} (h : (p &&& 15#64) = 0#64) :
    (p.truncate 8 &&& 15#8 == 0#8) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' := congrArg (fun x : BitVec 64 => x.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi,
    show i < 64 by omega, decide_true, Bool.true_and] at hi' ⊢
  exact hi'

private theorem shl4_sext64_eq_mul16 {n : Nat} (hn : n ≤ 0xffff) :
    ((BitVec.ofNat 16 n).zeroExtend 32 <<< 4).signExtend 64 = BitVec.ofNat 64 (16 * n) := by
  have h1 : (BitVec.ofNat 16 n).zeroExtend 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : n < 65536),
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
  rw [h1]
  have h2 : (BitVec.ofNat 32 n <<< 4) = BitVec.ofNat 32 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32)]; omega
  rw [h2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hlt : (BitVec.ofNat 32 (16 * n)).toNat < 2 ^ 31 := by
    simp [Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32)]; omega
  have hmsb : (BitVec.ofNat 32 (16 * n)).msb = false := by
    rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
  rw [hmsb]
  simp [Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : 16 * n < 2 ^ 64)]

private theorem bt_w32_false {mask : BitVec 32} {idx : Nat} (hidx : idx < 32)
    (hfalse : mask.getLsbD idx = false) :
    (mask >>> ((BitVec.ofNat 32 idx).toNat % 32) &&& 1#32) = 0#32 := by
  have hmod : (BitVec.ofNat 32 idx).toNat % 32 = idx := by
    simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx]
  rw [hmod]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero => simp [hfalse]
  | succ i' =>
    have : (1 : Nat).testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

private theorem leBytes64_take1 (v : BitVec 64) :
    (AsmCore.leBytes64 v).take 1 = [v.truncate 8] := by
  simp only [AsmCore.leBytes64, List.take_succ_cons, List.take_zero]
  apply List.cons.injEq .. |>.mpr
  refine ⟨?_, rfl⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem leBytes64_take2 (v : BitVec 64) :
    (AsmCore.leBytes64 v).take 2 = AsmCore.leBytes16 (v.truncate 16) := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes16, List.take_succ_cons, List.take_zero]
  refine (List.cons.injEq ..).mpr ⟨?_, (List.cons.injEq ..).mpr ⟨?_, rfl⟩⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show i < 16 by omega,
      decide_true, Bool.true_and, Nat.zero_add]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, show 8 + i < 16 by omega,
      decide_true, Bool.true_and]

private theorem wpOps_load_u64_lo8 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w8 (v.truncate 8) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w8 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w8) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w8.bytes = 1 from rfl, leBytes64_take1, ProofLib.V4.Tactics.val_decodeLE_w8]
  exact hCont

private theorem wpOps_load_u64_lo16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w16 (v.truncate 16) :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w16.bytes = 2 from rfl, leBytes64_take2, ProofLib.V4.Tactics.val_decodeLE_w16]
  exact hCont

private theorem wpOps_load_u64_w64 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 64} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w64 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes64 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w64 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w64) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes64]) ?_
  rw [List.drop_zero, show MemW.w64.bytes = 8 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes64]), ProofLib.V4.Tactics.val_decodeLE_w64]
  exact hCont

private theorem wpOps_load_u32_w32 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 32} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w32 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes32 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w32 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w32) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes32]) ?_
  rw [List.drop_zero, show MemW.w32.bytes = 4 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes32]), ProofLib.V4.Tactics.val_decodeLE_w32]
  exact hCont

private theorem wpOps_load_u16_w16 {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {cfg : ProofLib.X86.V4.X86CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {P : MidProg} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → X86.SepProp}
    {base : BitVec 64} {dq : Dfrac} {v : BitVec 16} {F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = base)
    (hCont : (X86.ptsTo base dq (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit rest
        (.int .w16 v :: env) k) :
    (X86.ptsTo base dq (AsmCore.leBytes16 v) ∗ F) ⊢
      wpOps (progArch x86V4Arch .erased P envCtx cfg onExit) .erased envCtx cfg ab onExit
        (.load .w16 addrVar :: rest) env k := by
  have hA : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by rw [hAddr]; bv_omega
  refine wpOps_load_slice_erased (A := progArch x86V4Arch .erased P envCtx cfg onExit)
    (w := .w16) (off := 0) hA (by simp [MemW.bytes, AsmCore.leBytes16]) ?_
  rw [List.drop_zero, show MemW.w16.bytes = 2 from rfl,
    List.take_of_length_le (by simp [AsmCore.leBytes16]), ProofLib.V4.Tactics.val_decodeLE_w16]
  exact hCont

private theorem az_sizeClassUnits_le_8191 : ∀ k : Fin 48, Pure.sizeClassUnits k.val ≤ 8191 := by
  decide

private theorem az_sc_addr_add (a : BitVec 64) (sc : Nat) (h : sc < 48) :
    a + BitVec.zeroExtend 64 (BitVec.ofNat 32 sc) <<< 1 = a + BitVec.ofNat 64 (2 * sc) := by
  bv_omega

private theorem az_trunc32_zext64_ofNat16 (n : Nat) (h : n < 2 ^ 16) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 n)) = BitVec.ofNat 32 n := by
  bv_omega

private theorem az_trunc32_zext64_ofNat32_add1 (n : Nat) (_h : n < 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)) + 1#32 = BitVec.ofNat 32 (n + 1) := by
  bv_omega

private theorem az_trunc32_zext64_ofNat32 (n : Nat) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)) = BitVec.ofNat 32 n := by
  bv_omega

/-! ## 3. Clean Symbolic Body Stepping (`allzerop_body_wp`) -/

/-- Shared block 27 (`allzerop(g)` epilogue after `get_meta` succeeds):
    checks `sc > 47` (returns 1) or `lastIdx == 0 && maplen > 0 && maplen - 16 < stride`. -/
private theorem allzerop_blk27_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {gMeta scAddr flV res : BitVec 64}
    {lastIdx sc mapPages : Nat} {freeable : Bool}
    {R : X86.SepProp} {post : List Val → X86.SepProp}
    {ab : AllocaId → BitVec 64}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvSymSc : ∀ s, (malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_size_classes" false) → env.symAddr s = scAddr)
    (hFl : flV = Pure.packMetaFlags lastIdx freeable sc mapPages)
    (hLastLt : lastIdx < 32)
    (hLastIdx : BitVec.zeroExtend 32 (BitVec.truncate 8 flV) &&& 31#32 = BitVec.ofNat 32 lastIdx)
    (hScCases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc)
    (hScExt8 : BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc)
    (hMapBound : 0 < mapPages → mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hRes : res = if sc = Pure.MMAP_SC ∨
        (lastIdx = 0 ∧ 0 < mapPages ∧ mapPages * 4096 - 16 < Pure.sizeClassStride sc)
      then 1#64 else 0#64)
    (hPost : (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R) ⊢ post [.int .w64 res]) :
    (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R ∗ ctx) ⊢
    wpBlockTerm
      (progArch x86V4Arch LeakModel.erased
        (MidProg.empty.add 0
          { fn := malloc_allzeropCert.l2Fn, cc := malloc_allzeropCert.ccId, abPred := malloc_allzeropCert.abPred })
        env.toV4 env.callCfg fun o _ => runCfg.onExit o)
      LeakModel.erased env.toV4 env.callCfg malloc_allzeropCert.l2Fn ab post post (fun o _ => runCfg.onExit o) 27
      [Val.int W.w64 gMeta] := by
  prog_steps 1
  repeat prog_pure
  refine wpOps_load_u64_lo16 rfl ?_
  prog_steps
  dsimp only [L2.cmpPredInvert, evalCmpPred]
  rw [hScExt32, hScExt8]
  rcases hScCases with hSc48 | hScMmap
  · have hNotGt47 : (47#8).ult (BitVec.ofNat 8 sc) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    simp only [hNotGt47, Bool.false_eq_true, ↓reduceIte]
    prog_steps_block 1
    repeat prog_pure
    have hSym2Sc : env.symAddr 2 = scAddr := hEnvSymSc 2 (by decide)
    -- Duplicate `ctx` and extract `size_classes[sc]` (`u16`)
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (ctx ∗ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R))) ?_
    rw [X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · simp only [envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux,
        List.length_nil, ↓reduceDIte, hSym2Sc]
      have hTr : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 sc)) = BitVec.ofNat 32 sc :=
        az_trunc32_zext64_ofNat32 sc
      have hScAnd : BitVec.ofNat 32 sc &&& 63#32 = BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h63 : 63 % 2 ^ 32 = 63 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod _ 6]; omega
      rw [hTr, hScAnd]; bv_omega
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
        (R ∗ ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
          (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
    refine wpOps_load_u64_lo8 rfl ?_
    prog_steps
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
      prog_enter
      repeat prog_pure
      refine wpOps_load_u64_w64 rfl ?_
      prog_steps
      have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
        rw [hFl]; exact packMetaFlags_mapBytes
      rw [hMapBytes]
      by_cases hMp0 : mapPages = 0
      · subst hMp0
        simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
        prog_steps
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
        have hRes0 : res = BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) := by
          rw [hRes]; simp [show sc ≠ Pure.MMAP_SC by unfold Pure.MMAP_SC; omega]
        rw [← hRes0]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R) ∗
            (ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
        exact X86.Entails.trans (X86.sepConj_elim_left _ _) hPost
      · have hMpPos : 0 < mapPages := Nat.pos_of_ne_zero hMp0
        have hMapLe := hMapBound hMpPos
        have hNe0 : (BitVec.ofNat 64 (mapPages * 4096) == 0#64) = false := by
          apply beq_false_of_ne
          intro hEq; have hN := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat] at hN
          unfold Pure.PURE_USER_VA_LIMIT at hMapLe; omega
        simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
          List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
        have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 :=
          (by decide : ∀ k < 48, Pure.sizeClassUnits k ≤ 8191) sc hSc48
        have hStrideEq : BitVec.signExtend 64
            (BitVec.zeroExtend 32 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) <<< 4)
            = BitVec.ofNat 64 (Pure.sizeClassStride sc) := by
          rw [shl4_sext64_eq_mul16 (by omega)]
          unfold Pure.sizeClassStride Pure.UNIT; congr 1; omega
        have hMapSub : BitVec.ofNat 64 (mapPages * 4096) - 16#64
            = BitVec.ofNat 64 (mapPages * 4096 - 16) := by
          unfold Pure.PURE_USER_VA_LIMIT at hMapLe; bv_omega
        have hCmpEq : (BitVec.ofNat 64 (mapPages * 4096 - 16)).ult
            (BitVec.ofNat 64 (Pure.sizeClassStride sc))
            = decide (mapPages * 4096 - 16 < Pure.sizeClassStride sc) := by
          unfold Pure.PURE_USER_VA_LIMIT at hMapLe
          have hS : Pure.sizeClassStride sc = Pure.sizeClassUnits sc * 16 := by
            unfold Pure.sizeClassStride Pure.UNIT; omega
          simp only [BitVec.ult, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : mapPages * 4096 - 16 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride sc < 2 ^ 64)]
        rw [hMapBytes, hMapSub, hStrideEq, hCmpEq]
        have hResEq : res = BitVec.zeroExtend 64 (BitVec.truncate 32
            (bvInsertBits 0 8 (0#64)
              (if decide (mapPages * 4096 - 16 < Pure.sizeClassStride sc) = true
               then 1#64 else 0#64))) := by
          rw [hRes]
          have hNeMmap : sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
          by_cases hLt : mapPages * 4096 - 16 < Pure.sizeClassStride sc
          · simp only [hNeMmap, false_or, true_and, hMpPos, hLt, ↓reduceIte, decide_true]; decide
          · simp only [hNeMmap, false_or, true_and, hMpPos, hLt, ↓reduceIte, decide_false, Bool.false_eq_true]; decide
        rw [← hResEq]
        refine X86.Entails.trans (by sep_perm :
          _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R) ∗
            (ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
        exact X86.Entails.trans (X86.sepConj_elim_left _ _) hPost
    · simp only [hLast0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      prog_steps
      simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
      have hRes0 : res = BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) := by
        rw [hRes]; simp [show sc ≠ Pure.MMAP_SC by unfold Pure.MMAP_SC; omega, hLast0]
      rw [← hRes0]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R) ∗
          (ctx ∗ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) hPost
  · subst hScMmap
    have hGt47 : (47#8).ult (BitVec.ofNat 8 Pure.MMAP_SC) = true := by decide
    simp only [hGt47, ↓reduceIte]
    prog_steps
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, W.bits]
    have hRes1 : res = BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) := by
      rw [hRes]; simp
    rw [← hRes1]
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗ R) ∗ ctx)) ?_
    exact X86.Entails.trans (X86.sepConj_elim_left _ _) hPost

/-- Isolated MidProg body proof for `malloc_allzeropCert` over atomic memory variables
    (keeping the local context tiny so `prog_steps` discharges every load/branch in milliseconds). -/
private theorem allzerop_body_wp
    {runCfg : X86.RunCfg} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {a1 a2 a3 a4 a5 : Val}
    {p gAddr gMeta maBase ctxAddr scAddr flV secV res : BitVec 64}
    {avV frV : BitVec 32} {ibByte : BitVec 8}
    {idx lastIdx sc mapPages totalOff : Nat} {freeable : Bool}
    {Rr : X86.SepProp} {post : List Val → X86.SepProp}
    (env : ProofLib.X86.Program.X86EnvCtx)
    (hEnvCtx : env.ctx = ctx)
    (hEnvSymCtx : ∀ s, (malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_context" false) → env.symAddr s = ctxAddr)
    (hEnvSymSc : ∀ s, (malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s)).map (·.target) =
        some (.sym "__malloc_size_classes" false) → env.symAddr s = scAddr)
    (hAlign16 : (p.truncate 8 &&& 15#8 == 0#8) = true)
    (hBaseEq : p - (BitVec.signExtend W.w64.bits
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff))) <<< 4)) +
        18446744073709551600#64 = gAddr)
    (hIbIdx : (BitVec.zeroExtend W.w32.bits ibByte &&& 31#32) = BitVec.ofNat 32 idx)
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
    (hRoSc : sc < 48 →
      ctx ⊢ X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
              (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))
    (hRes : res = if sc = Pure.MMAP_SC ∨
        (lastIdx = 0 ∧ 0 < mapPages ∧ mapPages * 4096 - 16 < Pure.sizeClassStride sc)
      then 1#64 else 0#64)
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
       Rr) ⊢ post [.int .w64 res]) :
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
     Rr ∗ env.ctx) ⊢
    wpProgCall x86V4Arch LeakModel.erased (MidProg.empty.add 0 malloc_allzeropCert.toMidFn)
      env.toV4 env.callCfg (fun o _ => runCfg.onExit o)
      0 ccSysv6 [.int .w64 p, a1, a2, a3, a4, a5] post := by
  refine wpProgCall_enter_noAllocas (A := x86V4Arch) (MidProg.lookup_add_eq _ _ _) rfl rfl fun ab _ => ?_
  dsimp only [X86AtomCert.toMidFn]
  prog_steps
  norm_l2
  simp only [hAlign16, ↓reduceIte]
  prog_steps
  simp only [List.getElem_cons_zero, beq_self_eq_true, ↓reduceIte]
  prog_steps 1
  repeat prog_pure
  norm_l2
  simp only [hBaseEq, hIbIdx]
  prog_steps
  dsimp only [W.bits] at hBaseEq ⊢
  simp only [hBaseEq, beq_self_eq_true, ↓reduceIte]
  prog_steps 1
  repeat prog_pure
  -- Load `meta->last_idx` (`u8` at `gMeta + 32#64`) via `wpOps_load_u64_lo8`
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo8 rfl ?_
  prog_steps
  have hLastIdx : (BitVec.zeroExtend 32 (flV.truncate 8) &&& 31#32) = BitVec.ofNat 32 lastIdx := by
    rw [hFl]
    have h8 := packMetaFlags_lastIdx (sc := sc) (mapPages := mapPages) (freeable := freeable) hLastLt
    apply BitVec.eq_of_getLsbD_eq; intro i hi32
    have h8' := congrArg (fun x : BitVec 8 => x.getLsbD i) h8
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
      hi32, decide_true, Bool.true_and] at h8' ⊢
    by_cases hi8 : i < 8
    · simpa [hi8] using h8'
    · have h31 : (31 : Nat).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 8)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hl : lastIdx.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : lastIdx < 2 ^ 8)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi8, h31, hl]
  have hIdxLt32 : idx < 32 := by omega
  have hIdxSle : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 lastIdx) = true :=
    (by decide : ∀ a b : Fin 32, a.val ≤ b.val →
      (BitVec.ofNat 32 a.val).sle (BitVec.ofNat 32 b.val) = true)
      ⟨idx, hIdxLt32⟩ ⟨lastIdx, hLastLt⟩ hIdxLe
  have hTrIdx : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) =
      BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [hLastIdx, hIdxSle, ↓reduceIte]
  -- `avail_mask` check
  prog_steps 1
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hAvail, beq_self_eq_true, ↓reduceIte]
  -- `freed_mask` check
  prog_steps 1
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
      (X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u32_w32 rfl ?_
  prog_steps
  dsimp only [W.bits, L2.cmpPredInvert, evalCmpPred]
  simp only [hFreed, beq_self_eq_true, ↓reduceIte]
  -- `secret` check (`ctx.secret == *(meta & ~0xfff)`)
  prog_steps 1
  repeat prog_pure
  have hSym1Ctx : env.symAddr 1 = ctxAddr := hEnvSymCtx 1 (by decide)
  have hSym2Sc : env.symAddr 2 = scAddr := hEnvSymSc 2 (by decide)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hSym1Ctx
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
      (X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_w64 ?_ ?_
  · exact hMetaMask
  prog_steps
  simp only [beq_self_eq_true, ↓reduceIte]
  -- Load `meta->flags` (`u16` at `gMeta + 32#64`) to extract `sc`
  prog_steps 1
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
      (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
       X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
       X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
       X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
       X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
       X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
       X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
       X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr ∗ env.ctx))) ?_
  refine wpOps_load_u64_lo16 rfl ?_
  prog_steps
  have hSc64 : sc < 64 := by
    rcases hScCases with h | h
    · omega
    · rw [h]; decide
  have hIns6 (x y : BitVec 64) :
      BitVec.truncate 32 (bvInsertBits 0 16 x y) &&& 63#32 = BitVec.truncate 32 y &&& 63#32 := by
    dsimp only [bvInsertBits]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      hi, show i < 64 by omega, decide_true, Bool.true_and, Nat.sub_zero,
      show ¬(i < 0) by omega, decide_false, Bool.not_false]
    by_cases h6 : i < 6
    · have hM : (2 ^ 16 - 1 : Nat).testBit i = true := by
        have : (2 ^ 16 - 1 : Nat) = 65535 := by decide
        rw [this]; revert i h6; decide
      simp [hM]
    · have h63 : (63 : Nat).testBit i = false := by
        have : 63 < 2 ^ i := Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega))
        exact Nat.testBit_lt_two_pow this
      simp [h63]
  have hScExt32 :
      BitVec.truncate W.w32.bits
        (bvInsertBits 0 16 (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV))
          (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV >>> 6))) &&& 63#32
      = BitVec.ofNat 32 sc := by
    dsimp only [W.bits]
    rw [hIns6, hFl]
    have hSc := packMetaFlags_sc (lastIdx := lastIdx) (freeable := freeable) (sc := sc) (mapPages := mapPages) hLastLt hSc64
    have hEq (v : BitVec 16) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) &&& 63#32
        = BitVec.zeroExtend 32 (v &&& 63#16) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, show i < 64 by omega, decide_true, Bool.true_and]
      by_cases h16 : i < 16
      · simp [h16]
      · have h63 : (63 : Nat).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h16, h63]
    rw [hEq, hSc]; bv_omega
  have hScExt8 :
      BitVec.truncate W.w8.bits (BitVec.ofNat 32 sc) = BitVec.ofNat 8 sc := by
    dsimp only [W.bits]; bv_omega
  have hBlk27 := allzerop_blk27_wp (runCfg := runCfg) (ctx := ctx) (ab := ab)
    (R := X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
      X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
      X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
      X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
      X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
      X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
      X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
      X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
      X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr)
    env hEnvSymSc hFl hLastLt hLastIdx hScCases hScExt32 hScExt8
    (fun h => (hMapBound h).2) hRoSc hRes
    (X86.Entails.trans (by sep_perm :
      (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
       (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
        X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
        X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
        X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
        X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
        X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
        X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
        X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
        X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr)) ⊢ _) hPost)
  dsimp only [L2.cmpPredInvert, evalCmpPred]
  rw [hScExt32, hScExt8]
  rcases hScCases with hSc48 | hScMmap
  · -- Case 1: `sc < 48` (slotted group)
    have hNotGt47 : (47#8).ult (BitVec.ofNat 8 sc) = false := by
      simp [BitVec.ult, BitVec.toNat_ofNat]; omega
    simp only [hNotGt47, Bool.false_eq_true, ↓reduceIte]
    prog_steps 1
    repeat prog_pure
    -- Duplicate `env.ctx` to extract `ROData` `size_classes[sc]`
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (env.ctx ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr))) ?_
    rw [hEnvCtx]
    rw [X86.pers_dup_left ctx]
    refine X86.Entails.trans (X86.sepConj_mono (hRoSc hSc48) (X86.Entails.refl _)) ?_
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
            (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) ∗
        (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
         X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr ∗ ctx))) ?_
    refine wpOps_load_u16_w16 ?_ ?_
    · dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64, W.bits, progArch, midArch, x86V4Arch, x86V4ArchWith,
        ProofLib.X86.Program.X86EnvCtx.toV4]
      have hScAnd : BitVec.ofNat 32 sc &&& 63#32 = BitVec.ofNat 32 sc := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h63 : 63 % 2 ^ 32 = 63 := by decide
        rw [h63, Nat.and_two_pow_sub_one_eq_mod _ 6]; omega
      rw [hSym2Sc, hScAnd]; exact az_sc_addr_add scAddr sc hSc48
    prog_steps
    have hBounds := hScBounds hSc48
    have hUnitsLe : Pure.sizeClassUnits sc ≤ 8191 := az_sizeClassUnits_le_8191 ⟨sc, hSc48⟩
    have hTrOff : BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))
        = BitVec.ofNat 32 totalOff :=
      az_trunc32_zext64_ofNat16 totalOff (by omega)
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
      have h1 : (BitVec.ofNat 32 (idx * Pure.sizeClassUnits sc)).toInt = (idx * Pure.sizeClassUnits sc : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      have h2 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat]; omega
      rw [h1, h2]; exact decide_eq_true (by omega)
    simp only [hOffGe, ↓reduceIte]
    prog_steps
    have hOffLt : (BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 16 totalOff))).slt
        ((BitVec.truncate W.w32.bits (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32) *
          BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))) = true := by
      rw [hTrOff]; dsimp only [W.bits]
      have hIdx1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 idx)) + 1#32 = BitVec.ofNat 32 (idx + 1) :=
        az_trunc32_zext64_ofNat32_add1 idx (by omega)
      have hU : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))) = BitVec.ofNat 32 (Pure.sizeClassUnits sc) :=
        az_trunc32_zext64_ofNat16 (Pure.sizeClassUnits sc) (by omega)
      rw [hIdx1, hU]
      have hMul : BitVec.ofNat 32 (idx + 1) * BitVec.ofNat 32 (Pure.sizeClassUnits sc)
          = BitVec.ofNat 32 ((idx + 1) * Pure.sizeClassUnits sc) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits sc < 2 ^ 32)]
      rw [hMul, BitVec.slt]
      have h1 : (BitVec.ofNat 32 totalOff).toInt = (totalOff : Int) := by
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
    prog_steps 1
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm :
      _ ⊢ (X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
        (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
         X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
         X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
         X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
         X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
         X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
         X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
         X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr ∗ ctx ∗
         X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
           (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)))))) ?_
    refine wpOps_load_u64_w64 rfl ?_
    prog_steps
    have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
      rw [hFl]; exact packMetaFlags_mapBytes
    rw [hMapBytes]
    by_cases hMp0 : mapPages = 0
    · subst hMp0
      simp only [Nat.zero_mul, beq_self_eq_true, ↓reduceIte]
      refine X86.Entails.trans (by sep_perm :
        _ ⊢ ((X86.ptsTo (gMeta + 32#64) .full (AsmCore.leBytes64 flV) ∗
              (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
               X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
               X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
               X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
               X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
               X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr) ∗ ctx) ∗
             X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) hBlk27
    · have hMpPos : 0 < mapPages := Nat.pos_of_ne_zero hMp0
      have hMapB := hMapBound hMpPos
      have hNe0 : (BitVec.ofNat 64 (mapPages * 4096) == 0#64) = false := by
        apply beq_false_of_ne
        intro hEq
        have hNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hNat
        unfold Pure.PURE_USER_VA_LIMIT at hMapB
        omega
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
              (X86.ptsTo maBase .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo ctxAddr .full (AsmCore.leBytes64 secV) ∗
               X86.ptsTo (gMeta + 28#64) .full (AsmCore.leBytes32 frV) ∗
               X86.ptsTo (gMeta + 24#64) .full (AsmCore.leBytes32 avV) ∗
               X86.ptsTo (p + 0xfffffffffffffffd#64) .full [ibByte] ∗
               X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
               X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
               X86.ptsTo gAddr .full (AsmCore.leBytes64 gMeta) ∗
               X86.ptsTo (gMeta + 16#64) .full (AsmCore.leBytes64 gAddr) ∗ Rr) ∗ ctx) ∗
             X86.ptsTo (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded
               (AsmCore.leBytes16 (BitVec.ofNat 16 (Pure.sizeClassUnits sc))))) ?_
      exact X86.Entails.trans (X86.sepConj_elim_left _ _) hBlk27
  · -- Case 2: `sc = MMAP_SC` (= 63 > 47): mmap group, returns 1
    subst hScMmap
    have hGt47 : (47#8).ult (BitVec.ofNat 8 Pure.MMAP_SC) = true := by decide
    simp only [hGt47, ↓reduceIte]
    prog_steps
    have hMmapMask : (BitVec.truncate W.w16.bits (BitVec.zeroExtend W.w64.bits (BitVec.truncate 16 flV)) &&& 4032#16 == 4032#16) = true := by
      have hSc := packMetaFlags_sc (lastIdx := lastIdx) (freeable := freeable) (sc := Pure.MMAP_SC) (mapPages := mapPages) hLastLt (by decide)
      rw [hFl]; dsimp only [W.bits]
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
        hi, show i < 64 by omega, decide_true, Bool.true_and]
      by_cases h1 : 6 ≤ i ∧ i < 12
      · have hBit := congrArg (fun x => x.getLsbD (i - 6)) hSc
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ofNat, show i - 6 < 16 by omega, show 6 + (i - 6) = i by omega,
          hi, decide_true, Bool.true_and] at hBit
        have h63 : (63 : Nat).testBit (i - 6) = true :=
          (by decide : ∀ k < 6, (63 : Nat).testBit k = true) (i - 6) (by omega)
        have hMmap : Pure.MMAP_SC.testBit (i - 6) = true :=
          (by decide : ∀ k < 6, Pure.MMAP_SC.testBit k = true) (i - 6) (by omega)
        rw [h63, hMmap, Bool.and_true] at hBit
        have h4032 : (4032 : Nat).testBit i = true :=
          (by decide : ∀ k < 12, 6 ≤ k → (4032 : Nat).testBit k = true) i h1.2 h1.1
        rw [hBit, h4032]; rfl
      · have h4032 : (4032 : Nat).testBit i = false :=
          (by decide : ∀ k < 16, ¬(6 ≤ k ∧ k < 12) → (4032 : Nat).testBit k = false) i hi h1
        simp [h4032]
    simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceDIte, hMmapMask, ↓reduceIte]
    prog_steps 1
    repeat prog_pure
    refine wpOps_load_u64_w64 rfl ?_
    prog_steps
    have hMapPos : 0 < mapPages := hMmapPos rfl
    have hMapB := hMapBound hMapPos
    have hMapBytes : flV &&& 18446744073709547520#64 = BitVec.ofNat 64 (mapPages * 4096) := by
      rw [hFl]; exact packMetaFlags_mapBytes
    have hMapNe0 : evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w64 (flV &&& 18446744073709547520#64) 0#64 = true := by
      dsimp only [L2.cmpPredInvert, evalCmpPred]
      rw [hMapBytes]
      have hne : BitVec.ofNat 64 (mapPages * 4096) ≠ 0#64 := by
        intro hEq
        have hNat := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat] at hNat
        unfold Pure.PURE_USER_VA_LIMIT at hMapB
        omega
      simp [hne]
    simp only [hMapNe0, ↓reduceIte]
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
    exact X86.Entails.trans (by sep_perm) hBlk27

/-! ## 4. Proof of `malloc_allzerop_open_fnSpecAt` -/

/-- Full ProofLib V5 proof of strong `__malloc_allzerop(p)` over arbitrary `pl : LinkPlacement`. -/
public theorem malloc_allzerop_open_fnSpecAt {runCfg : X86.RunCfg}
    {vm : X86VmResources} {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {physAvail slotsAvail : Nat} {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false) :
    FnSpecAt runCfg (pl.atomAddr malloc_allzeropAtomId) ctx
      (allzeropOpenFnSpec vm vg pl physAvail slotsAvail st gPos idx aid req offUnits hgPos 0) := by
  refine fnSpecAt_of_sysv6_len6 rfl ?_
  let env : ProofLib.X86.Program.X86EnvCtx :=
    { symAddr := fun s =>
        if s = 0 then pl.atomAddr malloc_allzeropAtomId
        else match malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s) with
          | some d => pl.targetBase d.target + BitVec.ofInt 64 d.effAddend
          | none => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False
      ctx := ctx
      ctxPers := inferInstance
      stackOf := fun _ => 0
      tls := none }
  let P : MidProg := MidProg.empty.add 0 malloc_allzeropCert.toMidFn
  have hLinked : X86ProgLinked runCfg .erased P env := by
    refine x86ProgLinked_single (fun _ _ _ _ hCall _ => False.elim hCall)
      lookup_sysv6Cc (fun envCtx hSym _ _ => ?_)
    exact x86LowerCert_of_check lookup_sysv6Cc malloc_allzeropCert_ok (calleeStack := env.stackOf)
      { codeLoaded := hCode
        noExtern := hNoExt
        calleeAddrs := fun _ hc => by rw [allzeropCert_callees] at hc; cases hc
        calleeSound := fun _ hc _ _ _ _ => by rw [allzeropCert_callees] at hc; cases hc
        calleeStacks := fun _ hc => by rw [allzeropCert_callees] at hc; cases hc
        dataRefAddrs := fun d hd => by
          have hTgt := List.all_eq_true.mp allzeropCert_dataRefs_targets d hd
          have hUniq := List.all_eq_true.mp allzeropCert_dataRefs_unique d hd
          have hNe0 : d.symId ≠ 0 := by
            intro h0
            have : (malloc_allzeropCert.dataRefs.all fun x => x.symId != 0) = true := by decide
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
            cases hfind : malloc_allzeropCert.dataRefs.find? (fun d' => d'.symId == d.symId) with
            | none => simp [hfind] at hUniq
            | some d' =>
              simp only [hfind, Bool.and_eq_true, beq_iff_eq] at hUniq
              dsimp only
              rw [hUniq.1, hUniq.2] }
      allzeropCert_base
  refine x86_fnSpec_of_midProg_ctx (sym := 0) hLinked lookup_sysv6Cc fun args => ?_
  dsimp only [allzeropOpenFnSpec]
  rw [X86.sepConj_comm, X86.sepConj_assoc]
  refine X86.pure_sepConj_elim_left fun hArgsLen => ?_
  rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hArgsLen
  cases a0 with
  | int w0 p =>
    cases w0 with
    | w64 =>
      dsimp only
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hPre => ?_
      rcases hPre with ⟨hPEq, hidx, hsl⟩
      let g := st.groups[gPos]'hgPos
      have hInvOpen : MallocngHeapInv vm vg pl physAvail slotsAvail st ⊢
          (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
            MallocngHeapInv vm vg pl physAvail slotsAvail st) := by
        unfold MallocngHeapInv
        refine X86.pure_sepConj_elim_left fun h => ?_
        exact X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
      refine X86.Entails.trans (X86.sepConj_mono_left _ hInvOpen) ?_
      rw [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ => ?_
      obtain ⟨ai, uf⟩ := extract_userAllocFacts hInv hgPos hidx hsl
      let ma := st.metaAreas[ai]'uf.hai
      obtain ⟨Fheap, hHeapEq⟩ := mallocngHeapInv_focus_getMeta_slot_canary (vm := vm) (vg := vg) (pl := pl)
        (physAvail := physAvail) (slotsAvail := slotsAvail) hInv hgPos uf.hai hidx
      let remSlack := (g.stride - Pure.IB) - (Pure.UNIT * offUnits + req)
      let totalOff := idx * (g.stride / 16) + offUnits
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      let Rrest : X86.SepProp :=
        (if offUnits == 0 then X86.emp
         else X86.ptsTo (g.slotAddr idx - 4#64) .full
             ([0#8, 0xe0#8] ++ AsmCore.leBytes16 (BitVec.ofNat 16 offUnits)) ∗
           X86.ptsToUninit (g.slotAddr idx) (Pure.UNIT * offUnits - 4)) ∗
        activeSlotSuffixSep (g.slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits + req))
          (g.slotEndAddr idx) remSlack ∗
        X86.ptsToU8 (g.slotEndAddr idx) .full 0#8 ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_PREV) .full g.prevMeta ∗
        X86.ptsToU64 (g.metaAddr + BitVec.ofNat 64 Pure.META_OFF_NEXT) .full g.nextMeta ∗
        Fheap
      have hUnfoldHeap : MallocngHeapInv vm vg pl physAvail slotsAvail st =
          (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
           X86.ptsTo (p + 0xfffffffffffffffd#64) .full [Pure.ibHdrByte idx remSlack] ∗
           X86.ptsTo (p + 0xfffffffffffffffe#64) .full (AsmCore.leBytes16 (BitVec.ofNat 16 totalOff)) ∗
           X86.ptsTo (p + 0xfffffffffffffffc#64) .full [0#8] ∗
           X86.ptsTo g.groupAddr .full (AsmCore.leBytes64 g.metaAddr) ∗
           X86.ptsTo (g.metaAddr + 16#64) .full (AsmCore.leBytes64 g.groupAddr) ∗
           X86.ptsTo (g.metaAddr + 24#64) .full (AsmCore.leBytes32 g.availMask) ∗
           X86.ptsTo (g.metaAddr + 28#64) .full (AsmCore.leBytes32 g.freedMask) ∗
           X86.ptsTo (g.metaAddr + 32#64) .full (AsmCore.leBytes64 flags) ∗
           X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (AsmCore.leBytes64 st.secret) ∗
           X86.ptsTo ma.base .full (AsmCore.leBytes64 st.secret) ∗
           Rrest) := by
        rw [hHeapEq, hsl]
        dsimp only [SlotAt, remSlack, totalOff, flags, Rrest]
        rw [activeSlotPrefixSep_focus_ibHdr, ptsTo_ibHeaderBytes_split]
        rw [← hPEq, add_neg4, add_neg3, add_neg2]
        unfold MetaSlot
        dsimp only [Pure.META_OFF_MEM, Pure.META_OFF_AVAIL_MASK, Pure.META_OFF_FREED_MASK,
          Pure.META_OFF_FLAGS, X86.ptsToU8, X86.ptsToU16, X86.ptsToU32, X86.ptsToU64]
        sep_perm
      refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.Entails.of_eq hUnfoldHeap)) ?_
      simp only [X86.sepConj_assoc]
      refine X86.pure_sepConj_elim_left fun hInvVa => ?_
      refine allzerop_body_wp (runCfg := runCfg) (ctx := ctx) (scAddr := pl.atomAddr malloc_size_classesAtomId) env rfl ?_ ?_ ?_ ?_ ?_ rfl uf.hlast_lt uf.hidx_le uf.htotalOff_le
        (bt_w32_false uf.hidx_lt32 uf.havail_false)
        (bt_w32_false uf.hidx_lt32 uf.hfreed_false)
        uf.hmeta_mask uf.hsc_cases ?_ ?_ (fun h63 => (uf.hmmap_shape h63).2.1) ?_ rfl ?_
      · intro s hs
        dsimp only [env]
        cases hf : malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s) with
        | none => simp [hf] at hs
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hs
          have hdMem := List.mem_of_find?_eq_some hf
          have hTgt := List.all_eq_true.mp allzeropCert_dataRefs_targets d hdMem
          have hNe0 : s ≠ 0 := by
            intro h0; subst h0
            have : (malloc_allzeropCert.dataRefs.all fun x => x.symId != 0) = true := by decide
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
        cases hf : malloc_allzeropCert.dataRefs.find? (fun d => d.symId == s) with
        | none => simp [hf] at hs
        | some d =>
          simp only [hf, Option.map_some, Option.some.injEq] at hs
          have hdMem := List.mem_of_find?_eq_some hf
          have hTgt := List.all_eq_true.mp allzeropCert_dataRefs_targets d hdMem
          have hNe0 : s ≠ 0 := by
            intro h0; subst h0
            have : (malloc_allzeropCert.dataRefs.all fun x => x.symId != 0) = true := by decide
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
      · rw [hPEq]; exact trunc8_and15_eq_zero (userAllocFacts_ptr_align16 uf).2
      · have htr : BitVec.truncate W.w32.bits (BitVec.zeroExtend W.w64.bits (BitVec.ofNat 16 totalOff)) =
            (BitVec.ofNat 16 totalOff).zeroExtend 32 := by
          apply BitVec.eq_of_toNat_eq; simp [W.bits]
        rw [htr, shl4_sext64_eq_mul16 uf.htotalOff_le, ← add_neg16, hPEq]
        exact get_meta_groupAddr_recover uf.hstride_mod16
      · have h := Pure.ibHdrByte_idx (remSlack := remSlack) uf.hidx_lt32
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, W.bits]
        have hlt : (Pure.ibHdrByte idx remSlack).toNat < 2 ^ 32 :=
          Nat.lt_trans (Pure.ibHdrByte idx remSlack).isLt (by decide)
        rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by have := uf.hidx_lt32; omega : idx < 2 ^ 32)]
        exact h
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
        have h2' : g.mapPages * 4096 ≤ Pure.PURE_USER_VA_LIMIT := h2
        refine ⟨?_, h2'⟩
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
          rw [Nat.add_mul, Nat.one_mul] at hle1
          omega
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
