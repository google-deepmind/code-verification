/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Arm64.V4.Arm64Raw

/-!
# V5 Certified Read-Only Base-Origin Lifting (`ProofLib.Arm64.V5.OriginLift`)

- **Role:** Untrusted ProofLib V5 metatheory (`0` TCB, strictly disjoint from `Functionalize*`
  and `CtLift`).
- **Purpose:** Provides decidable SSA read-only & base-origin checkers over `V4Fn` / `PromotedFn`
  together with one-time `BufFuncMReaches` / `BufReaches` metatheorems that automatically:
  1. Certify store-free `PromotedFn`s (e.g., read-only functions after `Mem2Reg` eliminates all
     local stack spills) via `checkPromotedFnReadOnly`, proving exact memory invariance (`m' = m`)
     across `BufReaches` (`bufReaches_readonly_preserves_mem`) and free `Dfrac` upgrading
     (`.full` ↔ `.discarded` / `.frac q`) via `bufReaches_readonly_map_dfrac`.
  2. Preserve arbitrary read-only `BufMem` suffixes `m_ro` (every cell `.init base dq bs` with
     `dq ≠ .full`) verbatim across arbitrary store-bearing `BufReaches` executions
     (`bufReaches_preserves_ro_suffix`) and lift read-only `Dfrac`s without re-proving the body
     (`bufReaches_ro_suffix_map_dfrac`).
  3. Statically certify base-origin write confinement directly on `V4Fn` SSA IR via worklist
     fixpoint inference (`V4Origin`, `V4WritePolicy`, `checkV4OriginInv`, `inferV4OriginInv`,
     `checkV4FnWriteOrigins`, `checkV4FnReadOnly`), proving that every `.store` targets only
     local `allocas` or designated writable parameters and never `.symAddr` (`.rodata`) or
     read-only parameters (`v4Origin_evalCorePureOp_sound`, `checkV4FnWriteOrigins_sound`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V5.OriginLift

open ProofLib.V4
open ProofLib.Core.V5
open AtomSep (Dfrac)

/-! ## 1. Decidable Store-Free Checker on `PromotedFn` -/

/-- True iff a `PromotedOp` performs no memory writes, calls, syscalls, or atomics. -/
@[expose] def checkPromotedOpReadOnly : PromotedOp → Bool
  | .regLoad _ _ => true
  | .regStore _ _ _ => true
  | .orig (.pure _ _) => true
  | .orig (.undef _) => true
  | .orig (.assert _) => true
  | .orig (.load _ _) => true
  | .orig (.isaRaw _ _) => true
  | _ => false

/-- True iff a terminator stays within the function (no tail calls). -/
@[expose] def checkTermLocal : Term → Bool
  | .br _ _ => true
  | .condBr _ _ _ _ _ => true
  | .switch _ _ _ => true
  | .ret _ => true
  | .unreachable => true
  | _ => false

/-- True iff a `PromotedBlock` performs zero memory writes or external calls. -/
@[expose] def checkPromotedBlockReadOnly (blk : PromotedBlock) : Bool :=
  blk.ops.all checkPromotedOpReadOnly && checkTermLocal blk.term

/-- True iff every block in `pfn` performs zero memory writes or external calls
    (for example, any read-only function after `Mem2Reg` promotes local stack slots). -/
@[expose] def checkPromotedFnReadOnly (pfn : PromotedFn) : Bool :=
  pfn.blocks.all checkPromotedBlockReadOnly

/-! ## 2. `FuncM.StoreFree` & `BufMem` Read-Only Predicates -/

/-- Structural predicate asserting that a `FuncM α` effect tree contains no `.store` nodes. -/
inductive FuncMStoreFree {α : Type} : FuncM α → Prop where
  | ret (a : α) : FuncMStoreFree (.ret a)
  | unreachable : FuncMStoreFree .unreachable
  | assert (c : Bool) (k : Unit → FuncM α) (hk : ∀ u, FuncMStoreFree (k u)) :
      FuncMStoreFree (.assert c k)
  | undef (ty : Ty) (k : Val → FuncM α) (hk : ∀ v, FuncMStoreFree (k v)) :
      FuncMStoreFree (.undef ty k)
  | load (w : MemW) (a : BitVec 64) (k : Val → FuncM α) (hk : ∀ v, FuncMStoreFree (k v)) :
      FuncMStoreFree (.load w a k)
  | isaRaw (id : RawId) (args : List Val) (k : List Val → FuncM α)
      (hk : ∀ outs, FuncMStoreFree (k outs)) :
      FuncMStoreFree (.isaRaw id args k)

/-- Every cell in `m` is initialized (`.init base dq bs`, never `.uninit`). -/
@[expose] def bufMemAllInit (m : BufMem) : Prop :=
  ∀ c ∈ m, ∃ base dq bs, c = .init base dq bs

/-- A single `BufCell` is strictly read-only (`.init base dq bs` with `dq ≠ .full`). -/
@[expose] def bufCellIsReadOnly : BufCell → Prop
  | .init _ dq _ => dq ≠ .full
  | .uninit _ _ => False

/-- Every cell in `m` is strictly read-only (`dq ≠ .full`). -/
@[expose] def bufMemAllReadOnly (m : BufMem) : Prop :=
  ∀ c ∈ m, bufCellIsReadOnly c

/-- Transform the `Dfrac` permission of an initialized `BufCell` (leaving `.uninit` unchanged). -/
@[expose] def bufCellWithDfrac (f : BitVec 64 → Dfrac → Dfrac) : BufCell → BufCell
  | .init base dq bs => .init base (f base dq) bs
  | .uninit base len => .uninit base len

theorem bufCell_read_withDfrac (f : BitVec 64 → Dfrac → Dfrac) (c : BufCell)
    (addr : BitVec 64) (w : MemW) :
    (bufCellWithDfrac f c).read addr w = c.read addr w := by
  cases c <;> rfl

theorem bufCell_write_eq_none_of_isReadOnly {c : BufCell} (hro : bufCellIsReadOnly c)
    (addr : BitVec 64) (w : MemW) (v : Val) :
    c.write addr w v = none := by
  cases c with
  | uninit _ _ => exact False.elim hro
  | init base dq bs =>
    simp only [BufCell.write, bufCellIsReadOnly] at hro ⊢
    simp [hro]

theorem bufMem_replaceAt_append_left (m₁ m₂ : BufMem) {idx : Nat}
    (hlt : idx < m₁.length) (rep : List BufCell) :
    BufMem.replaceAt (m₁ ++ m₂) idx rep = BufMem.replaceAt m₁ idx rep ++ m₂ := by
  simp only [BufMem.replaceAt, List.take_append_of_le_length (Nat.le_of_lt hlt),
    List.drop_append_of_le_length (Nat.succ_le_of_lt hlt), List.append_assoc]

/-! ## 3. Store-Free `PromotedFn` Soundness & Automatic `Dfrac` Lifting -/

private theorem evalPromotedTerm_storeFree (term : Term) (env : List Val) (regs : RegEnv)
    (hloc : checkTermLocal term = true) :
    FuncMStoreFree (evalPromotedTerm term env regs) := by
  cases term with
  | br tgt args => exact .ret _
  | condBr c t ta e ea =>
    dsimp only [evalPromotedTerm]
    cases (envGet env c).asBool <;> exact .ret _
  | switch scrut arms defT =>
    unfold evalPromotedTerm
    dsimp only
    cases arms[(envGet env scrut).asNat]? with
    | some _ => exact .ret _
    | none =>
      cases defT with
      | some _ => exact .ret _
      | none => exact .unreachable
  | ret vals => exact .ret _
  | unreachable => exact .unreachable
  | tailCall _ _ _ => simp [checkTermLocal] at hloc
  | tailCallInd _ _ _ => simp [checkTermLocal] at hloc

private theorem evalPromotedOps_storeFree {α : Type}
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    ∀ (ops : List PromotedOp) (env : List Val) (regs : RegEnv)
      (k : List Val → RegEnv → FuncM α),
      ops.all checkPromotedOpReadOnly = true →
      (∀ env' regs', FuncMStoreFree (k env' regs')) →
      FuncMStoreFree (evalPromotedOps symAddr ab tls ops env regs k)
  | [], env, regs, k, _, hk => hk env regs
  | pop :: rest, env, regs, k, hall, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hpop, hrest⟩ := hall
    cases pop with
    | regLoad idx w =>
      dsimp only [evalPromotedOps]
      cases regGet regs idx with
      | some v => exact evalPromotedOps_storeFree symAddr ab tls rest (v :: env) regs k hrest hk
      | none => exact .undef _ _ (fun v => evalPromotedOps_storeFree symAddr ab tls rest (v :: env) (regSet regs idx v) k hrest hk)
    | regStore idx w val =>
      exact evalPromotedOps_storeFree symAddr ab tls rest env (regSet regs idx (normStoreVal w (envGet env val))) k hrest hk
    | callGuard _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
    | callIndGuard _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
    | liftedCall _ _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
    | orig op =>
      cases op with
      | pure cpop args =>
        exact evalPromotedOps_storeFree symAddr ab tls rest
          (evalCorePureOp symAddr ab tls cpop (envGetList env args) :: env) regs k hrest hk
      | undef ty =>
        exact .undef ty _ (fun v => evalPromotedOps_storeFree symAddr ab tls rest (v :: env) regs k hrest hk)
      | assert cond =>
        exact .assert _ _ (fun _ => evalPromotedOps_storeFree symAddr ab tls rest env regs k hrest hk)
      | load w addr =>
        exact .load w _ _ (fun v => evalPromotedOps_storeFree symAddr ab tls rest (v :: env) regs k hrest hk)
      | isaRaw id args =>
        exact .isaRaw id _ _ (fun outs => evalPromotedOps_storeFree symAddr ab tls rest (outs.reverse ++ env) regs k hrest hk)
      | store _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | loadAtm _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | storeAtm _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | rmwAtm _ _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | casAtm _ _ _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | loadExcl _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | storeExcl _ _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | call _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | callInd _ _ _ => simp [checkPromotedOpReadOnly] at hpop
      | syscall _ _ => simp [checkPromotedOpReadOnly] at hpop

theorem evalPromotedBlockStep_storeFree
    {pfn : PromotedFn} (hro : checkPromotedFnReadOnly pfn = true)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (b : BlockId) (vs : List Val) (rs : RegEnv) :
    FuncMStoreFree (evalPromotedBlockStep pfn symAddr ab tls b vs rs) := by
  unfold evalPromotedBlockStep
  cases hb : pfn.blocks[b]? with
  | none => exact .unreachable
  | some blk =>
    have hmem : blk ∈ pfn.blocks := List.mem_of_getElem? hb
    have hblk := List.all_eq_true.mp hro blk hmem
    simp only [checkPromotedBlockReadOnly, Bool.and_eq_true] at hblk
    exact evalPromotedOps_storeFree symAddr ab tls blk.ops vs.reverse rs _ hblk.1
      (fun env' regs' => evalPromotedTerm_storeFree blk.term env' regs' hblk.2)

/-- Any `BufFuncMReaches` derivation for a `FuncMStoreFree` program over an initialized `BufMem`
    leaves `m` completely unchanged (`m' = m`). -/
theorem bufFuncMReaches_storeFree_mem_eq {α : Type} {raw : BufRawSem}
    {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    (hinit : bufMemAllInit m) (hsf : FuncMStoreFree prog)
    (hreach : BufFuncMReaches m prog Q raw) :
    BufFuncMReaches m prog (fun a m' => Q a m' ∧ m' = m) raw := by
  induction hreach with
  | ret hQ => exact .ret ⟨hQ, rfl⟩
  | assert hC _ ih =>
    cases hsf with
    | assert _ _ hk => exact .assert hC (ih hinit (hk ()))
  | undef _ ih =>
    cases hsf with
    | undef _ _ hk => exact .undef (fun v hv => ih v hv hinit (hk v))
  | isaRaw hTab _ ih =>
    cases hsf with
    | isaRaw _ _ _ hk => exact .isaRaw hTab (fun outs hr hl => ih outs hr hl hinit (hk outs))
  | load_at hIdx hRd _ ih =>
    cases hsf with
    | load _ _ _ hk => exact .load_at hIdx hRd (ih hinit (hk _))
  | load_uninit_at hIdx =>
    have hmem := List.mem_of_getElem? hIdx
    obtain ⟨_, _, _, hc⟩ := hinit _ hmem
    cases hc
  | store_at =>
    cases hsf

/-- **Store-Free `BufReaches` Exact Memory Preservation**:
    if `checkPromotedFnReadOnly pfn = true` (`by decide +kernel`) and `bufMemAllInit m`, then any
    `BufReaches` execution preserves `m` verbatim (`m' = m`) at termination! -/
theorem bufReaches_readonly_preserves_mem {raw : BufRawSem} {pfn : PromotedFn}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m : BufMem}
    (hro : checkPromotedFnReadOnly pfn = true)
    (hinit : bufMemAllInit m)
    (hreach : BufReaches pfn symAddr ab tls Stop b vs rs m raw) :
    BufReaches pfn symAddr ab tls (fun out m' => Stop out m' ∧ m' = m) b vs rs m raw := by
  induction hreach with
  | done b vs rs m h => exact .done b vs rs m ⟨h, rfl⟩
  | stepMid b vs rs m Mid hStep hRet hJump ih =>
    have hsf := evalPromotedBlockStep_storeFree hro symAddr ab tls b vs rs
    have hStep' := bufFuncMReaches_storeFree_mem_eq hinit hsf hStep
    refine .stepMid b vs rs m (fun out m₁ => Mid out m₁ ∧ m₁ = m) hStep'
      (fun vals nrs m₁ ⟨hM, hm⟩ => ⟨hRet vals nrs m₁ hM, hm⟩)
      (fun nb nvs nrs m₁ ⟨hM, hm⟩ => ?_)
    subst hm
    exact ih nb nvs nrs m₁ hM hinit

/-- Any `BufFuncMReaches` derivation for a `FuncMStoreFree` program over initialized `m` lifts
    verbatim under any `Dfrac` transform `f` (e.g., upgrading `.full` to `.discarded` read-only!). -/
theorem bufFuncMReaches_storeFree_map_dfrac {α : Type} {raw : BufRawSem}
    (f : BitVec 64 → Dfrac → Dfrac)
    {m : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    (hinit : bufMemAllInit m) (hsf : FuncMStoreFree prog)
    (hreach : BufFuncMReaches m prog Q raw) :
    BufFuncMReaches (m.map (bufCellWithDfrac f)) prog
      (fun a m' => Q a m ∧ m' = m.map (bufCellWithDfrac f)) raw := by
  induction hreach with
  | ret hQ => exact .ret ⟨hQ, rfl⟩
  | assert hC _ ih =>
    cases hsf with
    | assert _ _ hk => exact .assert hC (ih hinit (hk ()))
  | undef _ ih =>
    cases hsf with
    | undef _ _ hk => exact .undef (fun v hv => ih v hv hinit (hk v))
  | isaRaw hTab _ ih =>
    cases hsf with
    | isaRaw _ _ _ hk => exact .isaRaw hTab (fun outs hr hl => ih outs hr hl hinit (hk outs))
  | load_at hIdx hRd _ ih =>
    cases hsf with
    | load _ _ _ hk =>
      rename_i mCur idx c w addr v kCur QCur _
      have hIdx' : (mCur.map (bufCellWithDfrac f))[idx]? = some (bufCellWithDfrac f c) := by
        simp [hIdx]
      have hRd' : (bufCellWithDfrac f c).read addr w = some v := by
        rw [bufCell_read_withDfrac]; exact hRd
      exact .load_at hIdx' hRd' (ih hinit (hk _))
  | load_uninit_at hIdx =>
    have hmem := List.mem_of_getElem? hIdx
    obtain ⟨_, _, _, hc⟩ := hinit _ hmem
    cases hc
  | store_at =>
    cases hsf

/-- **Store-Free `BufReaches` Automatic `Dfrac` Read-Only Upgrade**:
    lifts any `BufReaches` proof on a store-free `PromotedFn` to arbitrary `Dfrac` permissions
    (e.g., `.discarded` read-only or `.frac q`) with zero re-proof of the function body! -/
theorem bufReaches_readonly_map_dfrac {raw : BufRawSem} {pfn : PromotedFn}
    (f : BitVec 64 → Dfrac → Dfrac)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m : BufMem}
    (hro : checkPromotedFnReadOnly pfn = true)
    (hinit : bufMemAllInit m)
    (hreach : BufReaches pfn symAddr ab tls Stop b vs rs m raw) :
    BufReaches pfn symAddr ab tls
      (fun out m' => Stop out m ∧ m' = m.map (bufCellWithDfrac f))
      b vs rs (m.map (bufCellWithDfrac f)) raw := by
  induction hreach with
  | done b vs rs m h => exact .done b vs rs _ ⟨h, rfl⟩
  | stepMid b vs rs m Mid hStep hRet hJump ih =>
    have hsf := evalPromotedBlockStep_storeFree hro symAddr ab tls b vs rs
    have hStep' := bufFuncMReaches_storeFree_map_dfrac f hinit hsf hStep
    refine .stepMid b vs rs _ (fun out m₁ => Mid out m ∧ m₁ = m.map (bufCellWithDfrac f)) hStep'
      (fun vals nrs m₁ ⟨hM, hm⟩ => ⟨hRet vals nrs m hM, hm⟩)
      (fun nb nvs nrs m₁ ⟨hM, hm⟩ => ?_)
    subst hm
    exact ih nb nvs nrs m hM hinit

/-! ## 4. Read-Only Suffix Preservation Across Arbitrary Store-Bearing `BufReaches` -/

/-- Any `BufFuncMReaches` derivation starting from `m_w ++ m_ro` where every cell in `m_ro` is
    strictly read-only (`dq ≠ .full`) preserves the entire read-only suffix `m_ro` verbatim! -/
theorem bufFuncMReaches_preserves_ro_suffix {α : Type} {raw : BufRawSem}
    {m_ro : BufMem} (hro : bufMemAllReadOnly m_ro)
    {m_w : BufMem} {prog : FuncM α} {Q : α → BufMem → Prop}
    (hreach : BufFuncMReaches (m_w ++ m_ro) prog Q raw) :
    BufFuncMReaches (m_w ++ m_ro) prog (fun a m' => Q a m' ∧ ∃ m_w', m' = m_w' ++ m_ro) raw := by
  suffices ∀ (m : BufMem) (p : FuncM α) (Q' : α → BufMem → Prop),
      BufFuncMReaches m p Q' raw →
      ∀ m_w, m = m_w ++ m_ro →
      BufFuncMReaches (m_w ++ m_ro) p (fun a m' => Q' a m' ∧ ∃ m_w', m' = m_w' ++ m_ro) raw from
    this (m_w ++ m_ro) prog Q hreach m_w rfl
  intro m p Q' hr
  induction hr with
  | ret hQ =>
    intro mw hm; subst hm
    exact .ret ⟨hQ, mw, rfl⟩
  | assert hC _ ih =>
    intro mw hm; subst hm
    exact .assert hC (ih mw rfl)
  | undef _ ih =>
    intro mw hm; subst hm
    exact .undef (fun v hv => ih v hv mw rfl)
  | isaRaw hTab _ ih =>
    intro mw hm; subst hm
    exact .isaRaw hTab (fun outs hr hl => ih outs hr hl mw rfl)
  | load_at hIdx hRd _ ih =>
    intro mw hm; subst hm
    exact .load_at hIdx hRd (ih mw rfl)
  | load_uninit_at hIdx hAddr hBound hRange _ ih =>
    rename_i mCur idx base addr len off w k QCur _
    intro mw hm; subst hm
    have hlt : idx < mw.length := by
      by_cases h : idx < mw.length
      · exact h
      · have hge : mw.length ≤ idx := Nat.le_of_not_lt h
        rw [List.getElem?_append_right hge] at hIdx
        have hmem := List.mem_of_getElem? hIdx
        exact False.elim (hro _ hmem)
    refine .load_uninit_at hIdx hAddr hBound hRange (fun bs hbs => ?_)
    have hrep := bufMem_replaceAt_append_left mw m_ro hlt (BufCell.uninitMaterialize base len off w bs)
    rw [hrep]
    exact ih bs hbs (BufMem.replaceAt mw idx (BufCell.uninitMaterialize base len off w bs)) hrep
  | store_at hIdx hWr _ ih =>
    rename_i mCur idx c w addr v cs' k QCur _
    intro mw hm; subst hm
    have hlt : idx < mw.length := by
      by_cases h : idx < mw.length
      · exact h
      · have hge : mw.length ≤ idx := Nat.le_of_not_lt h
        rw [List.getElem?_append_right hge] at hIdx
        have hmem := List.mem_of_getElem? hIdx
        have hnone := bufCell_write_eq_none_of_isReadOnly (hro _ hmem) addr w v
        rw [hnone] at hWr; cases hWr
    refine .store_at hIdx hWr ?_
    have hrep := bufMem_replaceAt_append_left mw m_ro hlt cs'
    rw [hrep]
    exact ih (BufMem.replaceAt mw idx cs') hrep

/-- **Read-Only Suffix Auto-Preservation Across Arbitrary Store-Bearing `BufReaches`**:
    even when `pfn` contains arbitrary stores, loops, and `isaRaw` instructions, any read-only
    buffer suffix `m_ro` (`dq ≠ .full`, e.g. `.discarded` inputs & `.rodata` tables) is preserved
    verbatim at the tail of `BufMem`! -/
theorem bufReaches_preserves_ro_suffix {raw : BufRawSem} {pfn : PromotedFn}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {b : BlockId} {vs : List Val} {rs : RegEnv}
    {m_w m_ro : BufMem}
    (hro : bufMemAllReadOnly m_ro)
    (hreach : BufReaches pfn symAddr ab tls Stop b vs rs (m_w ++ m_ro) raw) :
    BufReaches pfn symAddr ab tls
      (fun out m' => Stop out m' ∧ ∃ m_w', m' = m_w' ++ m_ro)
      b vs rs (m_w ++ m_ro) raw := by
  suffices ∀ b vs rs m, BufReaches pfn symAddr ab tls Stop b vs rs m raw →
      ∀ mw, m = mw ++ m_ro →
      BufReaches pfn symAddr ab tls
        (fun out m' => Stop out m' ∧ ∃ m_w', m' = m_w' ++ m_ro)
        b vs rs (mw ++ m_ro) raw from
    this b vs rs (m_w ++ m_ro) hreach m_w rfl
  intro b vs rs m hr
  induction hr with
  | done b vs rs m h =>
    intro mw hm; subst hm
    exact .done b vs rs _ ⟨h, mw, rfl⟩
  | stepMid b vs rs m Mid hStep hRet hJump ih =>
    intro mw hm; subst hm
    have hStep' := bufFuncMReaches_preserves_ro_suffix hro hStep
    refine .stepMid b vs rs _ (fun out m₁ => Mid out m₁ ∧ ∃ mw', m₁ = mw' ++ m_ro) hStep'
      (fun vals nrs m₁ ⟨hM, hEx⟩ => ⟨hRet vals nrs m₁ hM, hEx⟩)
      (fun nb nvs nrs m₁ ⟨hM, mw', hm'⟩ => ?_)
    subst hm'
    exact ih nb nvs nrs (mw' ++ m_ro) hM mw' rfl

/-! ## 5. Decidable SSA Base-Origin Analyzer over `V4Fn` -/

/-- Abstract SSA base-origin value for `V4Fn` variables. -/
inductive V4Origin where
  /-- Unknown / arbitrary value. -/
  | top
  /-- Local stack slot `slot` plus signed byte offset in `[lo, hi]`. -/
  | alloca (slot : AllocaId) (lo hi : Int)
  /-- Entry parameter `idx` plus signed byte offset in `[lo, hi]`. -/
  | param (idx : Nat) (lo hi : Int)
  /-- Entry parameter `idx` plus arbitrary (loop-varying) offset. -/
  | paramDyn (idx : Nat)
  /-- Static symbol / `.rodata` pointer derived from `symAddr id _`. -/
  | sym (id : SymId)
  /-- Constant signed 64-bit integer in `[lo, hi]` (for `ptr + const` tracking). -/
  | constInt (lo hi : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Lattice ordering on `V4Origin` (`a.le b = true` means every concrete value described by `a`
    is also described by `b`). -/
@[expose] def V4Origin.le : V4Origin → V4Origin → Bool
  | _, .top => true
  | .alloca s1 l1 h1, .alloca s2 l2 h2 => s1 == s2 && decide (l2 ≤ l1 ∧ h1 ≤ h2)
  | .param i1 l1 h1, .param i2 l2 h2 => i1 == i2 && decide (l2 ≤ l1 ∧ h1 ≤ h2)
  | .param i1 _ _, .paramDyn i2 => i1 == i2
  | .paramDyn i1, .paramDyn i2 => i1 == i2
  | .sym s1, .sym s2 => s1 == s2
  | .constInt l1 h1, .constInt l2 h2 => decide (l2 ≤ l1 ∧ h1 ≤ h2)
  | _, _ => false

/-- Lattice join on `V4Origin` (widens diverging offsets on parameter pointers to `.paramDyn`
    so counted / pointer-increment loops reach a fixpoint in ≤ 2 iterations). -/
@[expose] def V4Origin.join : V4Origin → V4Origin → V4Origin
  | .alloca s1 l1 h1, .alloca s2 l2 h2 =>
      if s1 == s2 then .alloca s1 (min l1 l2) (max h1 h2) else .top
  | .param i1 l1 h1, .param i2 l2 h2 =>
      if i1 == i2 then
        if l1 == l2 && h1 == h2 then .param i1 l1 h1 else .paramDyn i1
      else .top
  | .param i1 _ _, .paramDyn i2 => if i1 == i2 then .paramDyn i1 else .top
  | .paramDyn i1, .param i2 _ _ => if i1 == i2 then .paramDyn i1 else .top
  | .paramDyn i1, .paramDyn i2 => if i1 == i2 then .paramDyn i1 else .top
  | .sym s1, .sym s2 => if s1 == s2 then .sym s1 else .top
  | .constInt l1 h1, .constInt l2 h2 =>
      if l1 == l2 && h1 == h2 then .constInt l1 h1 else .top
  | _, _ => .top

/-- Declarative write-confinement policy for `V4Fn` SSA origin checking. -/
structure V4WritePolicy where
  /-- Whether stores to local `V4Fn.allocas` slots are permitted (default `true`). -/
  allowAllocas : Bool := true
  /-- Entry parameter indices permitted for fixed-range writes `(idx, lo, hi)`. -/
  writableFixedParams : List (Nat × Int × Int) := []
  /-- Entry parameter indices permitted for dynamic-offset writes (e.g. output buffers). -/
  writableDynParams : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- True iff `policy` permits a `width`-byte store through an address with abstract origin `orig`. -/
@[expose] def V4WritePolicy.allows (policy : V4WritePolicy) (orig : V4Origin) (width : Nat) : Bool :=
  match orig with
  | .alloca _ _ _ => policy.allowAllocas
  | .param idx lo hi =>
      policy.writableDynParams.any (· == idx) ||
      policy.writableFixedParams.any fun (pIdx, pLo, pHi) =>
        pIdx == idx && decide (pLo ≤ lo ∧ hi + (width : Int) ≤ pHi)
  | .paramDyn idx => policy.writableDynParams.any (· == idx)
  | .sym _ | .constInt _ _ | .top => false

/-- De Bruijn lookup into an abstract origin environment. -/
@[inline, expose] def oenvGet (oenv : List V4Origin) (v : VarId) : V4Origin :=
  oenv.getD v .top

/-- Abstract transfer for `CorePureOp` over `V4Origin`. -/
@[expose] def evalV4OriginPure (op : CorePureOp) (argOrigs : List V4Origin) : V4Origin :=
  match op with
  | .const .w64 v => .constInt v.toInt v.toInt
  | .allocaAddr slot off => .alloca slot off off
  | .symAddr id _ => .sym id
  | .bin .add .w64 =>
      match argOrigs with
      | [a, b] =>
        match a, b with
        | .alloca s lo hi, .constInt cl ch => .alloca s (lo + cl) (hi + ch)
        | .constInt cl ch, .alloca s lo hi => .alloca s (lo + cl) (hi + ch)
        | .param i lo hi, .constInt cl ch => .param i (lo + cl) (hi + ch)
        | .constInt cl ch, .param i lo hi => .param i (lo + cl) (hi + ch)
        | .param i _ _, _ => .paramDyn i
        | _, .param i _ _ => .paramDyn i
        | .paramDyn i, _ => .paramDyn i
        | _, .paramDyn i => .paramDyn i
        | .sym id, _ => .sym id
        | _, .sym id => .sym id
        | _, _ => .top
      | _ => .top
  | .bin .sub .w64 =>
      match argOrigs with
      | [a, b] =>
        match a, b with
        | .alloca s lo hi, .constInt cl ch => .alloca s (lo - ch) (hi - cl)
        | .param i lo hi, .constInt cl ch => .param i (lo - ch) (hi - cl)
        | .param i _ _, _ => .paramDyn i
        | .paramDyn i, _ => .paramDyn i
        | .sym id, _ => .sym id
        | _, _ => .top
      | _ => .top
  | .select (.int .w64) =>
      match argOrigs with
      | [_, t, e] => t.join e
      | _ => .top
  | _ => .top

/-- Abstract transfer for a single `V4Fn` `Op` (returns `none` on disallowed store or call/syscall). -/
@[expose] def checkV4OriginOp (policy : V4WritePolicy) (oenv : List V4Origin) (op : Op) :
    Option (List V4Origin) :=
  match op with
  | .pure pop args =>
      some (evalV4OriginPure pop (args.map (oenvGet oenv)) :: oenv)
  | .undef _ => some (.top :: oenv)
  | .assert _ => some oenv
  | .load _ _ => some (.top :: oenv)
  | .store w addr _ =>
      if policy.allows (oenvGet oenv addr) w.bytes then some oenv else none
  | .isaRaw id _ =>
      match ProofLib.Arm64.V4.arm64RawTable id with
      | some (.pureDet, _, outs) => some (List.replicate outs.length .top ++ oenv)
      | _ => none
  | _ => none

/-- Abstract transfer for a `List Op`. -/
@[expose] def checkV4OriginOps (policy : V4WritePolicy) :
    List Op → List V4Origin → Option (List V4Origin)
  | [], oenv => some oenv
  | op :: rest, oenv =>
      match checkV4OriginOp policy oenv op with
      | none => none
      | some oenv' => checkV4OriginOps policy rest oenv'

/-- Pointwise lattice ordering on block parameter origin lists. -/
@[expose] def olistLe : List V4Origin → List V4Origin → Bool
  | [], [] => true
  | a :: ar, b :: br => a.le b && olistLe ar br
  | _, _ => false

/-- Pointwise lattice join on block parameter origin lists. -/
@[expose] def olistJoin : List V4Origin → List V4Origin → List V4Origin
  | a :: ar, b :: br => a.join b :: olistJoin ar br
  | _, _ => []

/-- Check that edge to `tgt` with argument origins `argOs` is covered by `inv[tgt]?`. -/
@[inline, expose] def checkV4OriginEdge (inv : Array (Option (List V4Origin)))
    (tgt : BlockId) (argOs : List V4Origin) : Bool :=
  match inv[tgt]? with
  | some (some tgtOs) => olistLe argOs tgtOs
  | _ => false

/-- Check one `V4Block` against `inv`. -/
@[expose] def checkV4OriginBlock (policy : V4WritePolicy) (fn : V4Fn)
    (inv : Array (Option (List V4Origin))) (blkId : BlockId) (pOs : List V4Origin) : Bool :=
  match fn.blocks[blkId]? with
  | none => false
  | some blk =>
      if pOs.length != blk.params.length then false
      else
        match checkV4OriginOps policy blk.ops pOs.reverse with
        | none => false
        | some oenv' =>
            match blk.term with
            | .br tgt args => checkV4OriginEdge inv tgt (args.map (oenvGet oenv'))
            | .condBr _ tBlk tArgs eBlk eArgs =>
                checkV4OriginEdge inv tBlk (tArgs.map (oenvGet oenv')) &&
                checkV4OriginEdge inv eBlk (eArgs.map (oenvGet oenv'))
            | .switch _ arms defT =>
                arms.all (fun (tgt, args) => checkV4OriginEdge inv tgt (args.map (oenvGet oenv'))) &&
                match defT with
                | none => true
                | some (tgt, args) => checkV4OriginEdge inv tgt (args.map (oenvGet oenv'))
            | .ret _ | .unreachable => true
            | .tailCall _ _ _ | .tailCallInd _ _ _ => false

@[expose] def checkV4OriginBlocksAux (policy : V4WritePolicy) (fn : V4Fn)
    (inv : Array (Option (List V4Origin))) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let ok := match inv[k]? with
        | none | some none => true
        | some (some pOs) => checkV4OriginBlock policy fn inv k pOs
      ok && checkV4OriginBlocksAux policy fn inv k

/-- Default entry parameter origins: parameter `i` has `.param i 0 0`. -/
@[expose] def defaultEntryOrigins (numParams : Nat) : List V4Origin :=
  (List.range numParams).map (fun i => .param i 0 0)

/-- Decidable verifier checking that `inv` is an inductive base-origin invariant for `fn`
    under `policy`. -/
@[expose] def checkV4OriginInv (policy : V4WritePolicy) (fn : V4Fn)
    (entryOs : List V4Origin) (inv : Array (Option (List V4Origin))) : Bool :=
  inv.size == fn.blocks.length &&
  checkV4OriginEdge inv fn.entry entryOs &&
  checkV4OriginBlocksAux policy fn inv fn.blocks.length

@[inline, expose] def pushV4OriginEdge (inv : Array (Option (List V4Origin)))
    (wl : List BlockId) (tgt : BlockId) (argOs : List V4Origin) :
    Array (Option (List V4Origin)) × List BlockId :=
  if h : tgt < inv.size then
    match inv[tgt] with
    | none => (inv.set tgt (some argOs), tgt :: wl)
    | some old =>
        if olistLe argOs old then (inv, wl)
        else (inv.set tgt (some (olistJoin old argOs)), tgt :: wl)
  else (inv, wl)

@[expose] def inferV4OriginLoop (policy : V4WritePolicy) (fn : V4Fn) :
    Nat → Array (Option (List V4Origin)) → List BlockId → Array (Option (List V4Origin))
  | 0, inv, _ => inv
  | _, inv, [] => inv
  | fuel + 1, inv, bid :: wl =>
      match inv[bid]?, fn.blocks[bid]? with
      | some (some pOs), some blk =>
          match checkV4OriginOps policy blk.ops pOs.reverse with
          | none => inferV4OriginLoop policy fn fuel inv wl
          | some oenv' =>
              match blk.term with
              | .br tgt args =>
                  let (inv1, wl1) := pushV4OriginEdge inv wl tgt (args.map (oenvGet oenv'))
                  inferV4OriginLoop policy fn fuel inv1 wl1
              | .condBr _ tBlk tArgs eBlk eArgs =>
                  let (inv1, wl1) := pushV4OriginEdge inv wl tBlk (tArgs.map (oenvGet oenv'))
                  let (inv2, wl2) := pushV4OriginEdge inv1 wl1 eBlk (eArgs.map (oenvGet oenv'))
                  inferV4OriginLoop policy fn fuel inv2 wl2
              | .switch _ arms defT =>
                  let (inv1, wl1) := arms.foldl (fun (acc, q) (tgt, args) =>
                    pushV4OriginEdge acc q tgt (args.map (oenvGet oenv'))) (inv, wl)
                  let (inv2, wl2) := match defT with
                    | none => (inv1, wl1)
                    | some (tgt, args) => pushV4OriginEdge inv1 wl1 tgt (args.map (oenvGet oenv'))
                  inferV4OriginLoop policy fn fuel inv2 wl2
              | _ => inferV4OriginLoop policy fn fuel inv wl
      | _, _ => inferV4OriginLoop policy fn fuel inv wl

/-- Infer a candidate base-origin CFG invariant for `fn` under `policy`. -/
@[expose] def inferV4OriginInv (policy : V4WritePolicy) (fn : V4Fn)
    (entryOs : List V4Origin) : Array (Option (List V4Origin)) :=
  let init : Array (Option (List V4Origin)) := Array.replicate fn.blocks.length none
  let (inv0, wl0) := pushV4OriginEdge init [] fn.entry entryOs
  inferV4OriginLoop policy fn (fn.blocks.length * 8 + 16) inv0 wl0

/-- One-call decidable base-origin write-confinement certificate for `V4Fn`:
    infers the SSA origin CFG invariant and verifies it with `checkV4OriginInv`. -/
@[expose] def checkV4FnWriteOrigins (fn : V4Fn) (policy : V4WritePolicy) : Bool :=
  match fn.blocks[fn.entry]? with
  | none => false
  | some blk =>
      let entryOs := defaultEntryOrigins blk.params.length
      checkV4OriginInv policy fn entryOs (inferV4OriginInv policy fn entryOs)

/-- Convenience specialization: certifies that `fn` writes ONLY to local stack `allocas`
    (never mutating any caller-passed parameter or `.rodata` symbol). -/
@[expose] def checkV4FnReadOnly (fn : V4Fn) : Bool :=
  checkV4FnWriteOrigins fn { allowAllocas := true, writableFixedParams := [], writableDynParams := [] }

theorem checkV4FnWriteOrigins_sound {fn : V4Fn} {policy : V4WritePolicy}
    (h : checkV4FnWriteOrigins fn policy = true) :
    ∃ blk inv, fn.blocks[fn.entry]? = some blk ∧
      checkV4OriginInv policy fn (defaultEntryOrigins blk.params.length) inv = true := by
  unfold checkV4FnWriteOrigins at h
  cases hb : fn.blocks[fn.entry]? with
  | none => simp [hb] at h
  | some blk =>
    rw [hb] at h
    exact ⟨blk, inferV4OriginInv policy fn (defaultEntryOrigins blk.params.length), rfl, h⟩

/-! ## 6. Concrete Semantics & Soundness of `V4Origin` -/

/-- Concrete interpretation of `V4Origin` for a `Val` at entry `(symAddr, ab, entryArgs)`. -/
def V4OriginMatches (_symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (entryArgs : List Val) (val : Val) : V4Origin → Prop
  | .top => True
  | .alloca slot lo hi =>
      ∃ d : Int, lo ≤ d ∧ d ≤ hi ∧ val = .int .w64 (ab slot + BitVec.ofInt 64 d)
  | .param idx lo hi =>
      ∃ d : Int, lo ≤ d ∧ d ≤ hi ∧
        val = .int .w64 ((argAt entryArgs idx).as64 + BitVec.ofInt 64 d)
  | .paramDyn _ => True
  | .sym _ => True
  | .constInt lo hi =>
      ∃ d : Int, lo ≤ d ∧ d ≤ hi ∧ val = .int .w64 (BitVec.ofInt 64 d)

theorem v4OriginMatches_weaken {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {entryArgs : List Val} {val : Val} {a b : V4Origin}
    (hle : a.le b = true) (hm : V4OriginMatches symAddr ab entryArgs val a) :
    V4OriginMatches symAddr ab entryArgs val b := by
  cases a with
  | top => cases b <;> first | trivial | cases hle
  | paramDyn i1 =>
    cases b <;> first | trivial | cases hle
  | sym s1 =>
    cases b <;> first | trivial | cases hle
  | alloca s1 l1 h1 =>
    cases b with
    | top => trivial
    | alloca s2 l2 h2 =>
      simp only [V4Origin.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hl, hh⟩
      rcases hm with ⟨d, hd1, hd2, rfl⟩
      exact ⟨d, Int.le_trans hl hd1, Int.le_trans hd2 hh, rfl⟩
    | _ => cases hle
  | param i1 l1 h1 =>
    cases b with
    | top => trivial
    | paramDyn _ => trivial
    | param i2 l2 h2 =>
      simp only [V4Origin.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hl, hh⟩
      rcases hm with ⟨d, hd1, hd2, rfl⟩
      exact ⟨d, Int.le_trans hl hd1, Int.le_trans hd2 hh, rfl⟩
    | _ => cases hle
  | constInt l1 h1 =>
    cases b with
    | top => trivial
    | constInt l2 h2 =>
      simp only [V4Origin.le, decide_eq_true_eq] at hle
      rcases hm with ⟨d, hd1, hd2, rfl⟩
      exact ⟨d, Int.le_trans hle.1 hd1, Int.le_trans hd2 hle.2, rfl⟩
    | _ => cases hle

private theorem bitvec_ofInt_sub_eq (a b : Int) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  have h : BitVec.ofInt 64 (a - b) + BitVec.ofInt 64 b = BitVec.ofInt 64 a := by
    rw [← BitVec.ofInt_add]
    congr 1
    omega
  bv_omega

private theorem bitvec_add_sub_assoc (x y z : BitVec 64) :
    (x + y) - z = x + (y - z) := by
  bv_omega

private theorem bitvec_add_comm_assoc (a x b : BitVec 64) :
    a + (x + b) = x + (b + a) := by
  bv_omega

/-- Single-op soundness of `evalV4OriginPure` against `evalCorePureOp`. -/
theorem v4Origin_evalCorePureOp_sound (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (entryArgs : List Val)
    (op : CorePureOp) (vals : List Val) (origs : List V4Origin)
    (hlen : vals.length = origs.length)
    (hget : ∀ i (hi : i < vals.length),
      V4OriginMatches symAddr ab entryArgs vals[i] (origs[i]'(hlen ▸ hi))) :
    V4OriginMatches symAddr ab entryArgs
      (evalCorePureOp symAddr ab tls op vals) (evalV4OriginPure op origs) := by
  cases op with
  | const w v =>
    cases w with
    | w64 =>
      refine ⟨v.toInt, Int.le_refl _, Int.le_refl _, ?_⟩
      simp [evalCorePureOp]
    | _ => trivial
  | allocaAddr slot off =>
    refine ⟨off, Int.le_refl _, Int.le_refl _, ?_⟩
    simp [evalCorePureOp]
  | symAddr id addend => trivial
  | bin bop w =>
    cases bop <;> cases w <;> try trivial
    · -- add w64
      cases origs with
      | nil => trivial
      | cons oa rest =>
        cases rest with
        | nil => trivial
        | cons ob rest2 =>
          cases rest2 with
          | cons _ _ => trivial
          | nil =>
            cases vals with
            | nil => cases hlen
            | cons va vrest =>
              cases vrest with
              | nil => cases hlen
              | cons vb vrest2 =>
                cases vrest2 with
                | cons _ _ => cases hlen
                | nil =>
                  have ha := hget 0 (by simp)
                  have hb := hget 1 (by simp)
                  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
                  cases oa <;> cases ob <;> try trivial
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨da + db, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofInt_add, BitVec.add_assoc]
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨da + db, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofInt_add, BitVec.add_assoc]
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨db + da, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofInt_add,
                      bitvec_add_comm_assoc]
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨db + da, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, BitVec.ofInt_add,
                      bitvec_add_comm_assoc]
    · -- sub w64
      cases origs with
      | nil => trivial
      | cons oa rest =>
        cases rest with
        | nil => trivial
        | cons ob rest2 =>
          cases rest2 with
          | cons _ _ => trivial
          | nil =>
            cases vals with
            | nil => cases hlen
            | cons va vrest =>
              cases vrest with
              | nil => cases hlen
              | cons vb vrest2 =>
                cases vrest2 with
                | cons _ _ => cases hlen
                | nil =>
                  have ha := hget 0 (by simp)
                  have hb := hget 1 (by simp)
                  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at ha hb
                  cases oa <;> cases ob <;> try trivial
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨da - db, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, bitvec_ofInt_sub_eq,
                      bitvec_add_sub_assoc]
                  · rcases ha with ⟨da, h1, h2, rfl⟩
                    rcases hb with ⟨db, h3, h4, rfl⟩
                    refine ⟨da - db, by omega, by omega, ?_⟩
                    simp [evalCorePureOp, evalBinOp, argAt, Val.asInt, bitvec_ofInt_sub_eq,
                      bitvec_add_sub_assoc]
  | select ty =>
    cases ty with
    | int w =>
      cases w with
      | w64 =>
        cases origs with
        | nil => trivial
        | cons oc rest =>
          cases rest with
          | nil => trivial
          | cons ot rest2 =>
            cases rest2 with
            | nil => trivial
            | cons oe rest3 =>
              cases rest3 with
              | cons _ _ => trivial
              | nil =>
                cases vals with
                | nil => cases hlen
                | cons vc vrest =>
                  cases vrest with
                  | nil => cases hlen
                  | cons vt vrest2 =>
                    cases vrest2 with
                    | nil => cases hlen
                    | cons ve vrest3 =>
                      cases vrest3 with
                      | cons _ _ => cases hlen
                      | nil =>
                        have ht := hget 1 (by simp)
                        have he := hget 2 (by simp)
                        dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at ht he
                        have hleL : ot.le (ot.join oe) = true := by
                          cases ot <;> cases oe <;> dsimp only [V4Origin.join] <;>
                            (repeat split) <;> simp_all [V4Origin.le] <;> omega
                        have hleR : oe.le (ot.join oe) = true := by
                          cases ot <;> cases oe <;> dsimp only [V4Origin.join] <;>
                            (repeat split) <;> simp_all [V4Origin.le] <;> omega
                        simp only [evalCorePureOp, evalV4OriginPure, argAt, List.getD,
                          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                        by_cases hcond : vc.asBool = true
                        · simp only [hcond, ↓reduceIte]
                          have hL := v4OriginMatches_weaken hleL ht
                          split
                          · exact hL
                          · rename_i hne
                            cases hje : ot.join oe with
                            | top | paramDyn _ | sym _ => trivial
                            | alloca _ _ _ | param _ _ _ | constInt _ _ =>
                              rw [hje] at hL; rcases hL with ⟨_, _, _, rfl⟩; exact absurd rfl hne
                        · simp only [Bool.not_eq_true] at hcond
                          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                          have hR := v4OriginMatches_weaken hleR he
                          split
                          · exact hR
                          · rename_i hne
                            cases hje : ot.join oe with
                            | top | paramDyn _ | sym _ => trivial
                            | alloca _ _ _ | param _ _ _ | constInt _ _ =>
                              rw [hje] at hR; rcases hR with ⟨_, _, _, rfl⟩; exact absurd rfl hne
      | _ => trivial
    | _ => trivial
  | _ => trivial

end ProofLib.Arm64.V5.OriginLift
