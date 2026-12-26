/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.ABI.V2
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Libcxx.Proofs.Pure.Introsort
public import VerifiedLibraries.Libcxx.Proofs.Pure.StableSort
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortAtoms
public import VerifiedLibraries.Libcxx.Proofs.Runtime.Sort.StableSortDefs
public import VerifiedLibraries.Libcxx.Generated.StdInplaceMergeMov64Sp3Decomp
import ProofLib.Arm64.IPM

/-!
# Shared ProofLib V5 Tier-0 Infrastructure for `std::__1::__inplace_merge<Movable64Sp3*>`

Internal support module (imported privately by `StableSortInplaceMergeBuffered`,
`StableSortInplaceMergeRotate`, and `StableSortInplaceMerge`; never exported in the public cone):
- `inplaceMergeProg`, `inplaceMergeArch`, `wpMergeBlk`, `wpMergeOps`, and `InplaceMergeExtCalls`.
- Stack-frame layout (`MergeFrame`), split/merge/reclaim lemmas, and `wpMerge_B104_reclaim`.
- 16-byte zeroing (`ptsToU64_pair_eq_u128`, `wpMergeOps_store_w128_zero_pair`) and 64-byte slot
  split helpers for `Movable64Sp3At` / `Movable64Sp3MovedAt` / `ptsToUninit`.
- Stride-64 pointer arithmetic, signed-comparison, and negative-offset normalization lemmas.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx.Sort

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Libcxx.Pure.Introsort
open VerifiedLibraries.Libcxx.Pure.StableSort
open VerifiedLibraries.Libcxx.Runtime.Sort
open VerifiedLibraries.Libcxx.Generated.StdInplaceMergeMov64Sp3Decomp

/-! ## 1. `MidProg`, `wpMergeBlk`, & External Callee Assumptions -/

/-- Single-function `MidProg` registering `stdInplaceMergeMov64Sp3_l2` at `sym := 2, cc := 0`
    (matching both top-level calls and self-recursive `call 2 0` in `B39`/`B40`). -/
@[expose] def inplaceMergeProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := stdInplaceMergeMov64Sp3_l2, cc := 0 }

/-- Depth-indexed Tier-0 `V4Arch` for `stdInplaceMergeMov64Sp3_l2`. -/
abbrev inplaceMergeArch (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat) :
    V4Arch SepProp :=
  progArchN arm64V4Arch .erased inplaceMergeProg ext { tlsBase := 0#64 } (fun o _ => onExit o) d

/-- Shorthand for `wpBlockTerm` on `stdInplaceMergeMov64Sp3_l2` at depth `d`. -/
abbrev wpMergeBlk (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp)
    (blkId : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 }
    stdInplaceMergeMov64Sp3_l2 ab post post (fun o _ => onExit o) blkId args

/-- Shorthand for `wpOps` on `stdInplaceMergeMov64Sp3_l2` at depth `d`. -/
abbrev wpMergeOps (ext : Arm64EnvCtx) (onExit : ProcessOutcome → Prop) (d : Nat)
    (ab : AllocaId → BitVec 64) (ops : List Op) (env : List Val)
    (k : List Val → SepProp) : SepProp :=
  wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
    (fun o _ => onExit o) ops env k

/-- External callee contracts registered in `ext`:
    - `sym 0` (`cc 1`): comparator `bool cmp(const Movable64Sp3&, const Movable64Sp3&)`
    - `sym 1` (`cc 2`): `std::_IterOps::iter_swap` on distinct elements
    - `sym 3` (`cc 3`): `std::unique_ptr<Movable64Sp3, __destruct_n&>::~unique_ptr()` -/
structure InplaceMergeExtCalls (ext : Arm64EnvCtx)
    (lt : Movable64Sp3Val → Movable64Sp3Val → Bool)
    (valid : Movable64Sp3Val → Prop) (cmpMem : SepProp) (cmpStack : Nat) : Prop where
  hCmp : ∀ eA eB : Movable64Sp3Val,
    ext.calls 0 1 (movable64Sp3CmpV4Spec 1 lt valid cmpMem cmpStack eA eB)
  hSwap : ∀ (dq1 dq2 : Dfrac) (p1 p2 : BitVec 64) (e1 e2 : Movable64Sp3Val),
    ext.calls 1 2 (V4CallSpec.ofCallSpecExact 2 2 0 (stdIterSwapMov64Sp3Spec dq1 dq2 p1 p2 e1 e2))
  hDtor : ∀ (bufPtr countPtr : BitVec 64) (dqDel : Dfrac) (n : Nat),
    ext.calls 3 3 (V4CallSpec.ofCallSpecExact 3 1 0 (stdDestructNMov64Sp3Spec bufPtr countPtr dqDel n))

/-! ## 2. Stack Frame (`80` B Alloca) & `B104` Reclaim -/

/-- Canonical 80-byte local stack frame layout at `ab 0`:
    - `[ab 0 + 0 .. +40)`: spill slots (`+8` = `len22`, `+16` = `buff_size`, `+24` = `last`, `+32` = `buff`)
    - `[ab 0 + 40]`: `middle` (`s40`)
    - `[ab 0 + 48]` (`x29 - 0x20`): `first` (`s48`)
    - `[ab 0 + 56 .. +80)`: scratch (`+56` = `iter1`/`uptr.__ptr_`, `+64` = `uptr.__deleter_`, `+72` = `iter2`/`count`). -/
@[expose] def MergeFrame (ab : AllocaId → BitVec 64) (s40 s48 : BitVec 64) : SepProp :=
  ptsToUninit (ab 0) 40 ∗
  ptsToU64 (ab 0 + 40#64) .full s40 ∗
  ptsToU64 (ab 0 + 48#64) .full s48 ∗
  ptsToUninit (ab 0 + 56#64) 24

theorem allocaRes_merge_eq (ab : AllocaId → BitVec 64) :
    allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab =
      (⌜(ab 0).toNat ≤ 2 ^ 64 - 80⌝ ∗ ptsToUninit (ab 0) 80) := by
  have hall : stdInplaceMergeMov64Sp3_l2.allocas = [{ size := 80, align := 16 }] := by decide
  rw [hall]
  simp [allocaRes, allocaResAux, sepConj_emp]

theorem ptsToUninit_80_to_init (base : BitVec 64) :
    ptsToUninit base 80 =
      (ptsToUninit base 40 ∗ ptsToUninit (base + 40#64) 8 ∗
       ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 24) := by
  rw [← sepConj_assoc, ← sepConj_assoc,
      ← ptsToUninit_add (addr := base) (m := 40) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 48) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 56) (n := 24) (by omega)]

theorem ptsToUninit_40_split (base : BitVec 64) :
    ptsToUninit base 40 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8) := by
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ← ptsToUninit_add (addr := base) (m := 8) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 16) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 24) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 32) (n := 8) (by omega)]

theorem ptsToUninit_24_split (base : BitVec 64) :
    ptsToUninit base 24 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) := by
  rw [← sepConj_assoc,
      ← ptsToUninit_add (addr := base) (m := 8) (n := 8) (by omega),
      ← ptsToUninit_add (addr := base) (m := 16) (n := 8) (by omega)]

private theorem u64_to_uninit (p v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 v)

theorem mergeFrame_to_uninit80 (ab : AllocaId → BitVec 64) (s40 s48 : BitVec 64) :
    MergeFrame ab s40 s48 ⊢ |==> ptsToUninit (ab 0) 80 := by
  unfold MergeFrame
  ipm enter as [h0, h40, h48, h56]
  ipm update hu40 consuming h40 by (u64_to_uninit _ s40)
  ipm update hu48 consuming h48 by (u64_to_uninit _ s48)
  ipm update intro
  rw [ptsToUninit_80_to_init]
  ipm frame!

theorem spills_u64_to_uninit40 (base : BitVec 64) (v16 v24 v32 : BitVec 64) :
    (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗
     ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24 ∗
     ptsToU64 (base + 32#64) .full v32) ⊢ |==> ptsToUninit base 40 := by
  ipm enter as [h0, h8, h16, h24, h32]
  ipm update hu16 consuming h16 by (u64_to_uninit _ v16)
  ipm update hu24 consuming h24 by (u64_to_uninit _ v24)
  ipm update hu32 consuming h32 by (u64_to_uninit _ v32)
  ipm update intro
  rw [ptsToUninit_40_split]
  ipm frame!

theorem spills_u64_all4_to_uninit40 (base : BitVec 64) (v8 v16 v24 v32 : BitVec 64) :
    (ptsToUninit base 8 ∗ ptsToU64 (base + 8#64) .full v8 ∗
     ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24 ∗
     ptsToU64 (base + 32#64) .full v32) ⊢ |==> ptsToUninit base 40 := by
  ipm enter as [h0, h8, h16, h24, h32]
  ipm update hu8 consuming h8 by (u64_to_uninit _ v8)
  ipm update hu16 consuming h16 by (u64_to_uninit _ v16)
  ipm update hu24 consuming h24 by (u64_to_uninit _ v24)
  ipm update hu32 consuming h32 by (u64_to_uninit _ v32)
  ipm update intro
  rw [ptsToUninit_40_split]
  ipm frame!

@[expose] def slot8 (p : BitVec 64) : Option (BitVec 64) → SepProp
  | none => ptsToUninit p 8
  | some v => ptsToU64 p .full v

theorem spills_u64_slot8_to_uninit40 (base : BitVec 64) (s8 : Option (BitVec 64))
    (v16 v24 v32 : BitVec 64) :
    (ptsToUninit base 8 ∗ slot8 (base + 8#64) s8 ∗
     ptsToU64 (base + 16#64) .full v16 ∗ ptsToU64 (base + 24#64) .full v24 ∗
     ptsToU64 (base + 32#64) .full v32) ⊢ |==> ptsToUninit base 40 := by
  cases s8 with
  | none => exact spills_u64_to_uninit40 base v16 v24 v32
  | some v8 => exact spills_u64_all4_to_uninit40 base v8 v16 v24 v32

theorem uptr_u64_to_uninit24 (base : BitVec 64) (v0 v8 v16 : BitVec 64) :
    (ptsToU64 base .full v0 ∗ ptsToU64 (base + 8#64) .full v8 ∗
     ptsToU64 (base + 16#64) .full v16) ⊢ |==> ptsToUninit base 24 := by
  ipm enter as [h0, h8, h16]
  ipm update hu0 consuming h0 by (u64_to_uninit _ v0)
  ipm update hu8 consuming h8 by (u64_to_uninit _ v8)
  ipm update hu16 consuming h16 by (u64_to_uninit _ v16)
  ipm update intro
  rw [ptsToUninit_24_split]
  ipm frame!

theorem rot_u64_to_uninit24 (base : BitVec 64) (v0 v16 : BitVec 64) :
    (ptsToU64 base .full v0 ∗ ptsToUninit (base + 8#64) 8 ∗
     ptsToU64 (base + 16#64) .full v16) ⊢ |==> ptsToUninit base 24 := by
  ipm enter as [h0, h8, h16]
  ipm update hu0 consuming h0 by (u64_to_uninit _ v0)
  ipm update hu16 consuming h16 by (u64_to_uninit _ v16)
  ipm update intro
  rw [ptsToUninit_24_split]
  ipm frame!

theorem wpMerge_B104 {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {P : SepProp}
    (h : P ⊢ post []) :
    P ⊢ wpMergeBlk ext onExit d ab post 104 [] := by
  prog_steps_block
  exact h

theorem wpMerge_B104_reclaim {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {ab : AllocaId → BitVec 64} {post : List Val → SepProp} {s40 s48 : BitVec 64}
    {P Q : SepProp} (hBound : (ab 0).toNat ≤ 2 ^ 64 - 80)
    (hQ : P ⊢ Q)
    (hEq : post [] = |==> (allocaRes stdInplaceMergeMov64Sp3_l2.allocas ab ∗ Q)) :
    (MergeFrame ab s40 s48 ∗ P) ⊢ wpMergeBlk ext onExit d ab post 104 [] := by
  refine wpMerge_B104 ?_
  rw [hEq, allocaRes_merge_eq]
  ipm enter as [hf, hp]
  ipm update hu consuming hf by (mergeFrame_to_uninit80 ab s40 s48)
  ipm update intro
  ipm goal split left [hu]
  · ipm goal split
    · exact hBound
    · ipm goal exact hu
  · ipm have hq consuming hp by hQ
    ipm goal exact hq

/-! ## 3. 16-Byte Zeroing & 64-Byte `Movable64Sp3` Memory Helpers -/

theorem ptsToU64_pair_eq_u128 (p a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsToU128 p .full (b ++ a) := by
  unfold ptsToU64 ptsToU128
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 (leBytes64 a).length := by
    rw [leBytes64_len]
  have hlen : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
    rw [leBytes64_len, leBytes64_len]; omega
  rw [h8, ← ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) hlen,
      leBytes128_append64 b a]

theorem ptsToU128_zero_eq_u64_pair (p : BitVec 64) :
    ptsToU128 p .full 0#128 =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  have h0 : ((0#64 : BitVec 64) ++ (0#64 : BitVec 64)) = (0#128 : BitVec 128) := by decide
  rw [← h0, ← ptsToU64_pair_eq_u128]

theorem ptsToUninit_mov64Sp3_split_fields (p : BitVec 64) :
    ptsToUninit p 64 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 4 ∗ ptsToUninit (p + 60#64) 4) := by
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
      ← ptsToUninit_add (addr := p) (m := 8) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 16) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 24) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 32) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 40) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 48) (n := 8) (by omega),
      ← ptsToUninit_add (addr := p) (m := 56) (n := 4) (by omega),
      ← ptsToUninit_add (addr := p) (m := 60) (n := 4) (by omega)]

theorem wpMergeOps_store_w128_zero_pair {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} (p a b : BitVec 64) {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = p)
    (hVal : envGet env valVar = .v128 0#128)
    (hCont : (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w128 addrVar valVar :: rest) env k := by
  refine wpOps_store_full_pulled_erased (A := inplaceMergeArch ext onExit d)
    (P := ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ F)
    (F := F) (a := p) (oldBs := leBytes128 (b ++ a)) (v := .v128 0#128)
    (by rw [← sepConj_assoc, ptsToU64_pair_eq_u128]; rfl) hAddr hVal
    (by simp [MemW.bytes, leBytes128]) ?_
  have hEnc : Val.encodeLE .w128 (.v128 0#128) = leBytes128 0#128 := rfl
  rw [hEnc]
  change (ptsToU128 p .full 0#128 ∗ F) ⊢ _
  rw [ptsToU128_zero_eq_u64_pair, sepConj_assoc]
  exact hCont

theorem wpMergeOps_store_w128_zero_pair_at {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop}
    {d : Nat} {ab : AllocaId → BitVec 64} {addrVar valVar : VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} (p p8 a b : BitVec 64) {F : SepProp}
    (hp8 : p + 8#64 = p8)
    (hAddr : (envGet env addrVar).as64 = p)
    (hVal : envGet env valVar = .v128 0#128)
    (hCont : (ptsToU64 p .full 0#64 ∗ ptsToU64 p8 .full 0#64 ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsToU64 p .full a ∗ ptsToU64 p8 .full b ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.store .w128 addrVar valVar :: rest) env k := by
  subst hp8
  exact wpMergeOps_store_w128_zero_pair p a b hAddr hVal hCont

theorem wpMergeOps_call_cmp {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {pA pB : BitVec 64} {eA eB : Movable64Sp3Val} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 pA, .int .w64 pB])
    (hva : valid eA) (hvb : valid eB)
    (hCont : ∀ r0 : BitVec 64, r0.getLsbD 0 = lt eA eB →
      (Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem ∗ F) ⊢
        wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    (Movable64Sp3At pA eA ∗ Movable64Sp3At pB eB ∗ cmpMem ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call 0 1 argVars :: rest) env k := by
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) (lm := .erased)
    (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
    (d := d) (F := F) (by decide) (hExt.hCmp eA eB) ?_ ?_
  · rw [hArgs]
    change _ ⊢ _ ∗ F
    simp only [movable64Sp3CmpV4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      movable64Sp3CmpSpec, CallSpec.fn2, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hva, hvb⟩ (Entails.refl _)))
    sep_perm
  · intro rets
    rw [hArgs]
    change _ ∗ F ⊢ _
    simp only [movable64Sp3CmpV4Spec, V4CallSpec.ofCallSpecExact, mkV4GprSpec,
      movable64Sp3CmpSpec, CallSpec.fn2, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD,
      AbiVal.as64]
    rcases rets with _ | ⟨v0, _ | _⟩
    · exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w r0 =>
        cases w with
        | w64 =>
          dsimp only [matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
          refine Entails.trans (by sep_perm) ?_
          refine pure_sepConj_elim_left fun hr0 => ?_
          exact Entails.trans (by sep_perm) (hCont r0 hr0)
        | _ => exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim
    · cases v0 with
      | int w _ => cases w <;> exact pure_sepConj_elim_left False.elim
      | _ => exact pure_sepConj_elim_left False.elim

theorem wpMergeOps_call_swap {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {a0 a1 p1 p2 : BitVec 64} {dq1 dq2 : Dfrac} {e1 e2 : Movable64Sp3Val} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 a0, .int .w64 a1])
    (hCont : (ptsToU64 a0 dq1 p1 ∗ ptsToU64 a1 dq2 p2 ∗
      Movable64Sp3At p1 e2 ∗ Movable64Sp3At p2 e1 ∗ F) ⊢
        wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest env k) :
    (ptsToU64 a0 dq1 p1 ∗ ptsToU64 a1 dq2 p2 ∗
      Movable64Sp3At p1 e1 ∗ Movable64Sp3At p2 e2 ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call 1 2 argVars :: rest) env k := by
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) (lm := .erased)
    (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
    (d := d) (F := F) (by decide) (hExt.hSwap dq1 dq2 p1 p2 e1 e2) ?_ ?_
  · rw [hArgs]
    change _ ⊢ _ ∗ F
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIterSwapMov64Sp3Spec,
      CallSpec.fn2_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    sep_perm
  · intro rets
    rw [hArgs]
    change _ ∗ F ⊢ _
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdIterSwapMov64Sp3Spec,
      CallSpec.fn2_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
    rcases rets with _ | _
    · dsimp only [matchGprList, List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont
    · exact pure_sepConj_elim_left False.elim

theorem wpMergeOps_call_dtor_zero {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {uptrPtr countPtr : BitVec 64} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 uptrPtr])
    (hCont : (ptsToU64 uptrPtr .full 0#64 ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) rest env k) :
    (ptsToU64 uptrPtr .full 0#64 ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call 3 3 argVars :: rest) env k := by
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) (lm := .erased)
    (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
    (d := d) (F := F) (by decide) (hExt.hDtor 0#64 countPtr .full 0) ?_ ?_
  · rw [hArgs]
    change _ ⊢ _ ∗ F
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      ↓reduceIte, sepConj_emp]
    exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) (Entails.refl _))
  · intro rets
    rw [hArgs]
    change _ ∗ F ⊢ _
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      ↓reduceIte, sepConj_emp]
    rcases rets with _ | _
    · dsimp only [matchGprList, List.reverse_nil, List.nil_append]; exact hCont
    · exact pure_sepConj_elim_left False.elim

theorem wpMergeOps_call_dtor_nz {ext : Arm64EnvCtx} {onExit : ProcessOutcome → Prop} {d : Nat}
    {lt : Movable64Sp3Val → Movable64Sp3Val → Bool}
    {valid : Movable64Sp3Val → Prop} {cmpMem : SepProp} {cmpStack : Nat}
    (hExt : InplaceMergeExtCalls ext lt valid cmpMem cmpStack)
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp}
    {uptrPtr bufPtr countPtr : BitVec 64} {dqDel : Dfrac} {n : Nat} {F : SepProp}
    (hArgs : envGetList env argVars = [.int .w64 uptrPtr])
    (hNz : bufPtr ≠ 0#64) (hn : n < 2 ^ 64)
    (hCont : (ptsToU64 uptrPtr .full 0#64 ∗ ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
      ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗ Movable64Sp3MovedArray bufPtr n ∗ F) ⊢
        wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
          (fun o _ => onExit o) rest env k) :
    (ptsToU64 uptrPtr .full bufPtr ∗ ptsToU64 (uptrPtr + 8#64) dqDel countPtr ∗
      ptsToU64 countPtr dqDel (BitVec.ofNat 64 n) ∗ Movable64Sp3MovedArray bufPtr n ∗ F) ⊢
      wpOps (inplaceMergeArch ext onExit d) .erased ext { tlsBase := 0#64 } ab
        (fun o _ => onExit o) (.call 3 3 argVars :: rest) env k := by
  refine wpProgOps_call_depth_ext (A := arm64V4Arch) (lm := .erased)
    (P := inplaceMergeProg) (ext := ext) (cfg := { tlsBase := 0#64 }) (onExit := fun o _ => onExit o)
    (d := d) (F := F) (by decide) (hExt.hDtor bufPtr countPtr dqDel n) ?_ ?_
  · rw [hArgs]
    change _ ⊢ _ ∗ F
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      hNz, ↓reduceIte]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hn (Entails.refl _)))
    sep_perm
  · intro rets
    rw [hArgs]
    change _ ∗ F ⊢ _
    simp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, stdDestructNMov64Sp3Spec,
      CallSpec.fn1_void, matchGprList, List.map, CallSpec.a64, CallSpec.listGetD, AbiVal.as64,
      hNz, ↓reduceIte]
    rcases rets with _ | _
    · dsimp only [matchGprList, List.reverse_nil, List.nil_append]
      exact Entails.trans (by sep_perm) hCont
    · exact pure_sepConj_elim_left False.elim

/-! ## 4. Stride-64 Pointer & Signed Arithmetic Helpers -/

theorem bv64_add_64_mul (base : BitVec 64) (i k : Nat) :
    base + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (64 * k) =
      base + BitVec.ofNat 64 (64 * (i + k)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod, ← Nat.mul_add]

theorem bv64_add_64_succ (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (64 * i) + 64#64 =
      base + BitVec.ofNat 64 (64 * (i + 1)) := by
  simpa using bv64_add_64_mul base i 1

theorem bv64_sub_64_succ (base : BitVec 64) (i : Nat) :
    base + BitVec.ofNat 64 (64 * (i + 1)) - 64#64 =
      base + BitVec.ofNat 64 (64 * i) := by
  rw [← bv64_add_64_succ]
  bv_omega

theorem bv64_sub_64_mul (base : BitVec 64) {i j : Nat} (hij : i ≤ j) :
    (base + BitVec.ofNat 64 (64 * j)) - (base + BitVec.ofNat 64 (64 * i)) =
      BitVec.ofNat 64 (64 * (j - i)) := by
  have hj : j = i + (j - i) := by omega
  conv => lhs; rw [hj, ← bv64_add_64_mul]
  bv_omega

theorem bv64_ashr6_mul64 (n : Nat) (hn : n < 2 ^ 56) :
    (BitVec.ofNat 64 (64 * n)).sshiftRight 6 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt : 64 * n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 (64 * n)).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
  omega

theorem bv64_shl6 (n : Nat) :
    BitVec.ofNat 64 n <<< 6#64 = BitVec.ofNat 64 (64 * n) := by
  change BitVec.ofNat 64 n <<< (6#64 : BitVec 64).toNat = BitVec.ofNat 64 (64 * n)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem bv64_lshr1 (n : Nat) (hn : n < 2 ^ 56) :
    BitVec.ofNat 64 n >>> 1#64 = BitVec.ofNat 64 (n / 2) := by
  change BitVec.ofNat 64 n >>> (1#64 : BitVec 64).toNat = BitVec.ofNat 64 (n / 2)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow]

theorem bv64_div2_signed (n : Nat) (hn : n < 2 ^ 56) :
    (BitVec.ofNat 64 n + (BitVec.ofNat 64 n >>> 63#64)).sshiftRight 1 = BitVec.ofNat 64 (n / 2) := by
  have hhi : BitVec.ofNat 64 n >>> 63#64 = 0#64 := by
    change BitVec.ofNat 64 n >>> (63#64 : BitVec 64).toNat = 0#64
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 63 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]
    omega
  rw [hhi, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight]
  have hlt : n < 2 ^ 64 := by omega
  have hmsb : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact decide_eq_false (by omega)
  simp only [hmsb, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n / 2 < 2 ^ 64 by omega), Nat.shiftRight_eq_div_pow]

theorem bv64_add_not_half (n : Nat) (hn : 0 < n) (hb : n < 2 ^ 56) :
    BitVec.ofNat 64 n + ~~~(BitVec.ofNat 64 (n / 2)) = BitVec.ofNat 64 (n - n / 2 - 1) := by
  have hnot : ~~~(BitVec.ofNat 64 (n / 2)) = -(BitVec.ofNat 64 (n / 2)) - 1#64 := by
    bv_omega
  rw [hnot]
  bv_omega

theorem bv64_sle_ofNat {a b : Nat} (ha : a < 2 ^ 56) (hb : b < 2 ^ 56) :
    (BitVec.ofNat 64 a).sle (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  rw [BitVec.sle]
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    omega
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    omega
  rw [ha', hb']
  by_cases h : a ≤ b <;> simp [h]

theorem bv64_slt_ofNat {a b : Nat} (ha : a < 2 ^ 56) (hb : b < 2 ^ 56) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt]
  have ha' : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
    omega
  have hb' : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
    omega
  rw [ha', hb']
  by_cases h : a < b <;> simp [h]

private theorem bv64_ptr_eq_iff (base : BitVec 64) {i j : Nat} (hi : i < 2 ^ 56) (hj : j < 2 ^ 56) :
    (base + BitVec.ofNat 64 (64 * i) == base + BitVec.ofNat 64 (64 * j)) = decide (i = j) := by
  by_cases h : i = j
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have h1 : BitVec.ofNat 64 (64 * i) = BitVec.ofNat 64 (64 * j) := by
      have := congrArg (· - base) heq
      simpa using this
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 64 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 64 * j < 2 ^ 64 by omega)] at h2
    omega

theorem bv64_ptr_ne (base : BitVec 64) {i j : Nat} (hi : i < 2 ^ 56) (hj : j < 2 ^ 56)
    (hne : i ≠ j) :
    base + BitVec.ofNat 64 (64 * i) ≠ base + BitVec.ofNat 64 (64 * j) := by
  have h := bv64_ptr_eq_iff base hi hj
  simp only [hne, decide_false, beq_eq_false_iff_ne] at h
  exact h

theorem bv64_add_neg64 (p : BitVec 64) : p + 0xffffffffffffffc0#64 = p - 64#64 := by bv_omega
theorem bv64_add_neg56 (p : BitVec 64) : p + 0xffffffffffffffc8#64 = (p - 64#64) + 8#64 := by bv_omega
theorem bv64_add_neg48 (p : BitVec 64) : p + 0xffffffffffffffd0#64 = (p - 64#64) + 16#64 := by bv_omega
theorem bv64_add_neg40 (p : BitVec 64) : p + 0xffffffffffffffd8#64 = (p - 64#64) + 24#64 := by bv_omega
theorem bv64_add_neg32 (p : BitVec 64) : p + 0xffffffffffffffe0#64 = (p - 64#64) + 32#64 := by bv_omega
theorem bv64_add_neg24 (p : BitVec 64) : p + 0xffffffffffffffe8#64 = (p - 64#64) + 40#64 := by bv_omega
theorem bv64_add_neg16 (p : BitVec 64) : p + 0xfffffffffffffff0#64 = (p - 64#64) + 48#64 := by bv_omega
theorem bv64_add_neg8  (p : BitVec 64) : p + 0xfffffffffffffff8#64 = (p - 64#64) + 56#64 := by bv_omega

theorem bv64_and1_ne0_iff (r0 : BitVec 64) :
    ((r0 &&& 1#64) != 0#64) = r0.getLsbD 0 := by
  have hmod : (r0 &&& 1#64).toNat = r0.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  have hlsb : r0.getLsbD 0 = decide (r0.toNat % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_zero]
  rw [hlsb]
  by_cases h : r0.toNat % 2 = 1
  · have hne : r0 &&& 1#64 ≠ 0#64 := fun heq => by
      have := congrArg BitVec.toNat heq; omega
    simp [h, hne]
  · have heq : r0 &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by omega)
    simp [h, heq]

theorem bv64_and1_eq0_iff (r0 : BitVec 64) :
    ((r0 &&& 1#64) == 0#64) = !r0.getLsbD 0 := by
  have h := bv64_and1_ne0_iff r0
  cases hbit : r0.getLsbD 0 <;> simp_all

theorem bv32_trunc_and1_ne0_iff (r0 : BitVec 64) :
    ((r0.truncate 32 &&& 1#32) != 0#32) = r0.getLsbD 0 := by
  have hmod : (r0.truncate 32 &&& 1#32).toNat = r0.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, show (1#32 : BitVec 32).toNat = 1 from rfl,
        Nat.and_one_is_mod]
    omega
  have h0 : (0#32 : BitVec 32).toNat = 0 := rfl
  have hlsb : r0.getLsbD 0 = decide (r0.toNat % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_zero]
  rw [hlsb]
  by_cases h : r0.toNat % 2 = 1
  · have hne : r0.truncate 32 &&& 1#32 ≠ 0#32 := fun heq => by
      have := congrArg BitVec.toNat heq; omega
    simp [h, hne]
  · have heq : r0.truncate 32 &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by omega)
    simp [h, heq]

/-! ## 5. Pure List & Array Snoc/Take/Drop Helpers -/

theorem mov64Sp3MovedArray_snoc (base : BitVec 64) (n : Nat) :
    Movable64Sp3MovedArray base (n + 1) =
      (Movable64Sp3MovedArray base n ∗ Movable64Sp3MovedAt (base + BitVec.ofNat 64 (64 * n))) := by
  rw [mov64Sp3MovedArray_append base n 1, mov64Sp3MovedArray_succ, mov64Sp3MovedArray_zero,
      sepConj_emp]

theorem ptsToUninit_mov64Sp3_snoc (base : BitVec 64) (n : Nat)
    (hfit : 64 * (n + 1) ≤ 2 ^ 64) :
    ptsToUninit base (64 * (n + 1)) =
      (ptsToUninit base (64 * n) ∗ ptsToUninit (base + BitVec.ofNat 64 (64 * n)) 64) := by
  have h := ptsToUninit_mov64Sp3_split_at base n (n + 1) (by omega) hfit
  simpa using h

theorem sortedBy_take {α : Type} {lt : α → α → Bool} {xs : List α} (h : SortedBy lt xs) (k : Nat) :
    SortedBy lt (xs.take k) := by
  have happ : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
  rw [← happ] at h
  exact (List.pairwise_append.mp h).1

theorem sortedBy_drop {α : Type} {lt : α → α → Bool} {xs : List α} (h : SortedBy lt xs) (k : Nat) :
    SortedBy lt (xs.drop k) := by
  have happ : xs.take k ++ xs.drop k = xs := List.take_append_drop k xs
  rw [← happ] at h
  exact (List.pairwise_append.mp h).2.1

theorem bv64_add_1_ofNat (k : Nat) :
    BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
  rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem bv64_add_64_ofNat (k : Nat) :
    BitVec.ofNat 64 (64 * k) + 64#64 = BitVec.ofNat 64 (64 * (k + 1)) := by
  have h := bv64_add_64_succ 0#64 k
  simpa using h

theorem mov64Sp3_zeroed128_to_movedAt (p : BitVec 64) (e : Movable64Sp3Val) :
    (ptsTo p .full (leBytes128 0#128) ∗
     ptsToU64 (p + 16#64) .full e.w2 ∗ ptsToU64 (p + 24#64) .full 0#64 ∗
     ptsToU64 (p + 32#64) .full 0#64 ∗ ptsToU64 (p + 40#64) .full 0#64 ∗
     ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU32 (p + 56#64) .full e.w7 ∗
     ptsToUninit (p + 60#64) 4) ⊢ Movable64Sp3MovedAt p := by
  have h0 : ptsTo p .full (leBytes128 0#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) :=
    ptsToU128_zero_eq_u64_pair p
  rw [h0, sepConj_assoc]
  exact mov64Sp3MovedAt_of_at _ e.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e)

theorem mov64Sp3_zeroed64_to_movedAt (p : BitVec 64) (e : Movable64Sp3Val) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64 ∗
     ptsToU64 (p + 16#64) .full e.w2 ∗ ptsToU64 (p + 24#64) .full 0#64 ∗
     ptsToU64 (p + 32#64) .full 0#64 ∗ ptsToU64 (p + 40#64) .full 0#64 ∗
     ptsToU64 (p + 48#64) .full 0#64 ∗ ptsToU32 (p + 56#64) .full e.w7 ∗
     ptsToUninit (p + 60#64) 4) ⊢ Movable64Sp3MovedAt p :=
  mov64Sp3MovedAt_of_at _ e.movedFrom (mov64Sp3Val_movedFrom_isMovedFrom e)

theorem take_succ_eq_snoc {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk] :=
  List.take_succ_eq_append_getElem hk

end VerifiedLibraries.Libcxx.Sort

end
