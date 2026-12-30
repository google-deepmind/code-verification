/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Concurrent.Lib.SpinLock
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import Iris.BI.DerivedLaws
import Iris.BI.DerivedLawsLater

/-!
# Verified 3-State Blocking One-Time Initialization (`ProofLib.Arm64.Concurrent.Lib.OnceCell`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Reusable, `{Extra}`-polymorphic Iris-ARM64 3-state blocking lazy one-time
  initialization primitive (modeling `std::sync::Once` / `OnceLock` / `sync.Once` / `pthread_once`):
  - **Memory layout**: a single 4-byte-aligned 32-bit state word at `stateAddr`:
    - `0#32` = uninitialized (`uninit`), holding initialization input resource `Pre` (arbitrary,
      possibly non-timeless) inside the invariant;
    - `1#32` = initializing (`init`), where a single winning thread exclusively holds
      `onceInitTok γ ∗ Pre`;
    - `2#32` = initialized (`done`), holding persistent `∃ v : α, onceDone γ v ∗ P v` for an
      arbitrary persistent predicate `P : α → MtIPropFor Extra` (`∀ v, Persistent (P v)`).
  - **Ghost algebra (`OnceGhostUR α`)**: computable discrete unital 3-state camera with exclusive
    `.uninit`, split initializing pair `.initInv • .initTok = .initBoth` (with persistent core
    `.claimed`), and persistent agreeing `.done (toAgree ⟨v⟩)`.
  - **Verified AArch64 operations** (all preserving `PreservesCalleeRegs`):
    - `onceCell_alloc` / `onceCell_new` (`STLR WZR, [X0]; RET`): allocates `isOnceCell` in state `0`.
    - `onceCell_tryBegin` / `onceCell_tryBegin_done` (`LDAR`+`CMP`+`B.EQ` fast path, `CASAL` claim
      path, `LDAR`+`CMP`+`B.EQ`+`FUTEX_WAIT_PRIVATE(stateAddr, 1, 0)` wait loop): zero-RMW fast
      path once initialized; unique winner transitions `0 → 1` and receives `onceInitTok γ ∗ Pre`;
      concurrent contenders sleep on `FUTEX_WAIT_PRIVATE` and return persistent `onceDone γ v ∗ P v`.
    - `onceCell_complete` (`STLR #2` + `FUTEX_WAKE_PRIVATE(stateAddr, 0x7FFFFFFF)`): mode-polymorphic
      (`m : WpMode`), consumes `onceInitTok γ ∗ P v`, transitions `1 → 2`, wakes all waiters, and
      yields persistent `onceDone γ v ∗ P v`.
    - `onceCell_isInitialized` / `_later` / `_timeless` / `_done` (`LDAR`+`CMP #2`+`CSET EQ`):
      lock-free branchless initialization check.
-/

set_option autoImplicit false

local stepindex Nat

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep.MtIris
open AtomSep (DiscreteVal MachineRegs evalPureInstr? evalMoveWidePure evalAddSubImmPure
  evalAddSubNoCarry subPState evalLogicalImmPure evalLogicalPure evalCondSelectPure applyOptPState)
open Iris Iris.BI Iris.ORA

/-! ## 0. Local BI & Stepping Helpers -/

private theorem uPred_eq_of_bientails {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr
  funext n x
  exact propext ⟨h.1 n x, h.2 n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ _ => uPred_eq_of_bientails sep_assoc⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (α := MtIPropFor Extra) (BIBase.sep (PROP := MtIPropFor Extra)) :=
  ⟨fun _ _ => uPred_eq_of_bientails sep_comm⟩

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q :=
  BIBase.Entails.of_eq h

private theorem pure_sep_elim_l' {Extra : Nat → Iris.GFunctor} {φ : Prop} {P Q : MtIPropFor Extra}
    (h : φ → P ⊢ Q) : iprop(⌜φ⌝ ∗ P) ⊢ Q :=
  (sep_mono (pure_elim' fun hφ => wand_intro (sep_elim_right.trans (h hφ))) .rfl).trans
    (sep_comm.mp.trans wand_elim_right)

private theorem pure_intro_sep_l' {Extra : Nat → Iris.GFunctor} {φ : Prop} {P : MtIPropFor Extra}
    (hφ : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) .rfl)

private theorem exists_elim_sep_l' {Extra : Nat → Iris.GFunctor} {α : Sort _}
    {Φ : α → MtIPropFor Extra} {R Q : MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ R) ⊢ Q) : iprop((∃ x : α, Φ x) ∗ R) ⊢ Q :=
  sep_exists_right.mp.trans (exists_elim h)

private theorem sep_or_l_elim {Extra : Nat → Iris.GFunctor} {A B R Q : MtIPropFor Extra}
    (hA : iprop(A ∗ R) ⊢ Q) (hB : iprop(B ∗ R) ⊢ Q) :
    iprop((A ∨ B) ∗ R) ⊢ Q :=
  sep_or_right.mp.trans (or_elim hA hB)

private theorem dup_persistent {Extra : Nat → Iris.GFunctor} {P : MtIPropFor Extra}
    [Persistent P] : P ⊢ iprop(P ∗ P) :=
  persistent_sep_dup_mp

private theorem wand_app1' {Extra : Nat → Iris.GFunctor} {A B : MtIPropFor Extra} :
    iprop((A -∗ B) ∗ A) ⊢ B :=
  sep_comm.mp.trans wand_elim_right

private theorem wand_app2 {Extra : Nat → Iris.GFunctor} {A B C : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C) ∗ A ∗ B) ⊢ C :=
  (entails_of_eq (Q := iprop(((A -∗ B -∗ C) ∗ A) ∗ B)) (by ac_rfl)).trans
    ((sep_mono wand_app1' .rfl).trans wand_app1')

private theorem wand_app3 {Extra : Nat → Iris.GFunctor} {A B C D : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D) ∗ A ∗ B ∗ C) ⊢ D :=
  (entails_of_eq (Q := iprop(((A -∗ B -∗ C -∗ D) ∗ A ∗ B) ∗ C)) (by ac_rfl)).trans
    ((sep_mono wand_app2 .rfl).trans wand_app1')

private theorem wand_app4 {Extra : Nat → Iris.GFunctor} {A B C D E : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ E) ∗ A ∗ B ∗ C ∗ D) ⊢ E :=
  (entails_of_eq (Q := iprop(((A -∗ B -∗ C -∗ D -∗ E) ∗ A ∗ B ∗ C) ∗ D)) (by ac_rfl)).trans
    ((sep_mono wand_app3 .rfl).trans wand_app1')

private theorem wand_app5 {Extra : Nat → Iris.GFunctor} {A B C D E F : MtIPropFor Extra} :
    iprop((A -∗ B -∗ C -∗ D -∗ E -∗ F) ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ F :=
  (entails_of_eq (Q := iprop(((A -∗ B -∗ C -∗ D -∗ E -∗ F) ∗ A ∗ B ∗ C ∗ D) ∗ E)) (by ac_rfl)).trans
    ((sep_mono wand_app4 .rfl).trans wand_app1')

private theorem forall_wand2 {Extra : Nat → Iris.GFunctor} {α : Sort _}
    {A B C : α → MtIPropFor Extra} (x : α) :
    iprop((∀ y : α, A y -∗ B y -∗ C y) ∗ A x ∗ B x) ⊢ C x :=
  (sep_mono (forall_elim x) .rfl).trans wand_app2

private theorem forall_wand3 {Extra : Nat → Iris.GFunctor} {α : Sort _}
    {A B C D : α → MtIPropFor Extra} (x : α) :
    iprop((∀ y : α, A y -∗ B y -∗ C y -∗ D y) ∗ A x ∗ B x ∗ C x) ⊢ D x :=
  (sep_mono (forall_elim x) .rfl).trans wand_app3

private theorem forall_wand5 {Extra : Nat → Iris.GFunctor} {α : Sort _}
    {A B C D E F : α → MtIPropFor Extra} (x : α) :
    iprop((∀ y : α, A y -∗ B y -∗ C y -∗ D y -∗ E y -∗ F y) ∗ A x ∗ B x ∗ C x ∗ D x ∗ E x) ⊢ F x :=
  (sep_mono (forall_elim x) .rfl).trans wand_app5

private theorem codeWords_dup_trace {Extra : Nat → Iris.GFunctor}
    {basePc pc : BitVec 64} {ws : List (BitVec 32)} {w : BitVec 32} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (hpc : pc = basePc + BitVec.ofNat 64 (4 * i)) :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ R) ⊢
      iprop((codeWord pc w ∗ erasedTrace) ∗ (codeWords basePc ws ∗ erasedTrace ∗ R)) :=
  (sep_mono dup_persistent (sep_mono dup_persistent .rfl)).trans
    ((sep_mono (sep_mono (codeWords_lookup i hget hpc) .rfl) .rfl).trans (entails_of_eq (by ac_rfl)))

private theorem trunc_zext_32 (v : BitVec 32) : (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; have := v.isLt; omega

private theorem mod4_add_mul4 {pc : BitVec 64} (halign : pc.toNat % 4 = 0) (i : Nat) :
    (pc + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 :=
  mod4_add halign (by simp [BitVec.toNat_ofNat])

private theorem pc_add_mul4_succ (pc : BitVec 64) (i : Nat) :
    pc + BitVec.ofNat 64 (4 * i) + 4#64 = pc + BitVec.ofNat 64 (4 * (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem wpModeStop_pure_at {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc' : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (halign : basePc.toNat % 4 = 0)
    (heval : evalPureWord? (basePc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb'))
    (hcont : iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E pc') :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E (basePc + BitVec.ofNat 64 (4 * i)) :=
  wpModeStop_step_run (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord (mod4_add_mul4 halign i) heval)
    ((codeWords_dup_trace i hget rfl).trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

private theorem wpModeStop_seq {Extra : Nat → Iris.GFunctor} {m : WpMode}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (halign : basePc.toNat % 4 = 0)
    (heval : evalPureWord? (basePc + BitVec.ofNat 64 (4 * i)) w rb =
      some (basePc + BitVec.ofNat 64 (4 * i) + 4#64, rb'))
    (hcont : iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb' ∗ R) ⊢
      wpModeStop m prog stop tid E (basePc + BitVec.ofNat 64 (4 * (i + 1)))) :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E (basePc + BitVec.ofNat 64 (4 * i)) :=
  wpModeStop_pure_at i hget halign heval (wpModeStop_congr_pc (pc_add_mul4_succ basePc i) hcont)

private theorem wpStop_seq_lc {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs} {R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (halign : basePc.toNat % 4 = 0)
    (heval : evalPureWord? (basePc + BitVec.ofNat 64 (4 * i)) w rb =
      some (basePc + BitVec.ofNat 64 (4 * i) + 4#64, rb'))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords basePc ws ∗ erasedTrace ∗
      regsOwnAt tid rb' ∗ R) ⊢ wpStop prog stop tid E (basePc + BitVec.ofNat 64 (4 * (i + 1)))) :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpStop prog stop tid E (basePc + BitVec.ofNat 64 (4 * i)) :=
  wpStop_step_run_lc (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord (mod4_add_mul4 halign i) heval)
    ((codeWords_dup_trace i hget rfl).trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans (wpStop_congr_pc (pc_add_mul4_succ basePc i) hcont))

private theorem wpStop_pure_later {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program} {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {basePc pc' : BitVec 64}
    {ws : List (BitVec 32)} {w : BitVec 32} {rb rb' : MachineRegs} {L R : MtIPropFor Extra}
    (i : Nat) (hget : ws[i]? = some w) (halign : basePc.toNat % 4 = 0)
    (heval : evalPureWord? (basePc + BitVec.ofNat 64 (4 * i)) w rb = some (pc', rb'))
    (hcont : iprop((£ 1 : MtIPropFor Extra) ∗ codeWords basePc ws ∗ erasedTrace ∗
      regsOwnAt tid rb' ∗ L ∗ R) ⊢ wpStop prog stop tid E pc') :
    iprop(codeWords basePc ws ∗ erasedTrace ∗ regsOwnAt tid rb ∗ ▷ L ∗ R) ⊢
      wpStop prog stop tid E (basePc + BitVec.ofNat 64 (4 * i)) :=
  wpStop_step_run_later (L := L) (R := iprop(codeWords basePc ws ∗ erasedTrace ∗ R))
    (wpOneStep_evalPureWord (mod4_add_mul4 halign i) heval)
    ((codeWords_dup_trace i hget rfl).trans (entails_of_eq (by ac_rfl)))
    ((entails_of_eq (by ac_rfl)).trans hcont)

/-! ## 1. 3-State One-Time Initialization Ghost Camera (`OnceGhostUR`) -/

/-- Computable discrete unital 3-state camera for lazy one-time initialization:
    - `.uninit`: exclusive token held in the invariant before initialization starts (`0`).
    - `.initInv` / `.initTok`: complementary exclusive halves during initialization (`1`),
      composing to `.initBoth`, both carrying persistent core `.claimed`.
    - `.done ag`: persistent agreeing token after initialization completes (`2`). -/
public inductive OnceGhostUR (α : Type) : Type where
  | empty
  | uninit
  | claimed
  | initInv
  | initTok
  | initBoth
  | done (ag : Iris.Agree (DiscreteVal α))
  | invalid

namespace OnceGhostUR

@[expose] public def opVal {α : Type} : OnceGhostUR α → OnceGhostUR α → OnceGhostUR α
  | .empty, y => y
  | x, .empty => x
  | .claimed, .claimed => .claimed
  | .claimed, .initInv => .initInv
  | .initInv, .claimed => .initInv
  | .claimed, .initTok => .initTok
  | .initTok, .claimed => .initTok
  | .claimed, .initBoth => .initBoth
  | .initBoth, .claimed => .initBoth
  | .claimed, .done a => .done a
  | .done a, .claimed => .done a
  | .initInv, .initTok => .initBoth
  | .initTok, .initInv => .initBoth
  | .done a, .done b => .done (a • b)
  | _, _ => .invalid

@[expose] public def coreVal {α : Type} : OnceGhostUR α → OnceGhostUR α
  | .empty | .uninit => .empty
  | .claimed | .initInv | .initTok | .initBoth => .claimed
  | .done a => .done a
  | .invalid => .invalid

@[expose] public def ValidProp {α : Type} : OnceGhostUR α → Prop
  | .empty | .uninit | .claimed | .initInv | .initTok | .initBoth => True
  | .done a => ✓ a
  | .invalid => False

public instance {α : Type} : Iris.COFE (OnceGhostUR α) := Iris.COFE.ofDiscrete (OnceGhostUR α)
public instance {α : Type} : Iris.OFE.Discrete (OnceGhostUR α) := ⟨fun h => h⟩
public instance {α : Type} (x : OnceGhostUR α) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

public instance {α : Type} : Iris.CMRA (OnceGhostUR α) :=
  Iris.CMRA.ofDiscreteTotal coreVal opVal ValidProp
    (by intro x y z; cases x <;> cases y <;> cases z <;> simp [opVal, ORA.assoc])
    (by intro x y; cases x <;> cases y <;> simp [opVal, ORA.comm])
    (by intro x; cases x <;> simp [coreVal, opVal, Agree.idemp])
    (by intro x; cases x <;> rfl)
    (by
      intro x y hv
      cases x <;> cases y <;> simp only [opVal, ValidProp] at hv ⊢
      all_goals first | trivial | exact hv | exact ORA.valid_op_left hv)
    (by
      intro x y
      cases x <;> cases y
      all_goals first
        | exact ⟨.empty, rfl⟩
        | exact ⟨.claimed, rfl⟩
        | exact ⟨.invalid, rfl⟩
        | (rename_i a; exact ⟨.done a, rfl⟩)
        | (rename_i _ b; exact ⟨.done b, rfl⟩))

public instance {α : Type} : Iris.ORA.Discrete (OnceGhostUR α) where discrete_valid h := h

public instance {α : Type} : Iris.UCMRA (OnceGhostUR α) := Iris.UORA.ofUCMRAData {
  unit := .empty
  unit_valid := trivial
  unit_left_id := by intro x; cases x <;> rfl
  pcore_unit := rfl
}

public instance claimed_coreId {α : Type} : CoreId (OnceGhostUR.claimed : OnceGhostUR α) := ⟨rfl⟩

public instance done_coreId {α : Type} (ag : Iris.Agree (DiscreteVal α)) :
    CoreId (OnceGhostUR.done ag) := ⟨rfl⟩

public theorem claim_update {α : Type} :
    (OnceGhostUR.uninit : OnceGhostUR α) ~~> (OnceGhostUR.initInv • OnceGhostUR.initTok) := by
  intro n mz hv
  cases mz with
  | none => trivial
  | some z =>
    cases z with
    | empty => trivial
    | uninit | claimed | initInv | initTok | initBoth | done _ | invalid => exact False.elim hv

public theorem complete_update {α : Type} (v : α) :
    (OnceGhostUR.initInv • OnceGhostUR.initTok : OnceGhostUR α) ~~>
      OnceGhostUR.done (Iris.toAgree ⟨v⟩) := by
  intro n mz hv
  cases mz with
  | none => exact Agree.toAgree_valid
  | some z =>
    cases z with
    | empty | claimed => exact Agree.toAgree_valid
    | uninit | initInv | initTok | initBoth | done _ | invalid => exact False.elim hv

end OnceGhostUR

/-- Exclusive token handed to the single thread that wins `0 → 1` and authorizes `1 → 2`. -/
public def onceInitTok {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]
    (γ : GName) : MtIPropFor Extra :=
  ownInG (A := OnceGhostUR α) γ .initTok

/-- Persistent witness that initialization of `γ` has started (state `≥ 1`). -/
public def onceClaimed {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]
    (γ : GName) : MtIPropFor Extra :=
  ownInG (A := OnceGhostUR α) γ .claimed

/-- Persistent witness that `OnceCell` `γ` has completed initialization with value `v`. -/
public def onceDone {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]
    (γ : GName) (v : α) : MtIPropFor Extra :=
  ownInG (A := OnceGhostUR α) γ (.done (Iris.toAgree ⟨v⟩))

section OnceGhostLemmas

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]

public instance instTimelessOnceInitTok (γ : GName) :
    Timeless (onceInitTok (Extra := Extra) (α := α) γ) := by
  unfold onceInitTok; infer_instance

public instance instTimelessOnceClaimed (γ : GName) :
    Timeless (onceClaimed (Extra := Extra) (α := α) γ) := by
  unfold onceClaimed; infer_instance

public instance instPersistentOnceClaimed (γ : GName) :
    Persistent (onceClaimed (Extra := Extra) (α := α) γ) := by
  unfold onceClaimed; infer_instance

public instance instTimelessOnceDone (γ : GName) (v : α) :
    Timeless (onceDone (Extra := Extra) γ v) := by
  unfold onceDone; infer_instance

public instance instPersistentOnceDone (γ : GName) (v : α) :
    Persistent (onceDone (Extra := Extra) γ v) := by
  unfold onceDone; infer_instance

public theorem onceInitTok_exclusive (γ : GName) :
    iprop(onceInitTok (Extra := Extra) (α := α) γ ∗ onceInitTok (α := α) γ) ⊢ ⌜False⌝ := by
  unfold onceInitTok
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

public theorem onceInitTok_done_false (γ : GName) (v : α) :
    iprop(onceInitTok (Extra := Extra) (α := α) γ ∗ onceDone γ v) ⊢ ⌜False⌝ := by
  unfold onceInitTok onceDone
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

public theorem onceDone_agree (γ : GName) (v1 v2 : α) :
    iprop(onceDone (Extra := Extra) γ v1 ∗ onceDone γ v2) ⊢ ⌜v1 = v2⌝ := by
  unfold onceDone
  refine (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ?_)
  have h : (⟨v1⟩ : DiscreteVal α) = ⟨v2⟩ := Iris.toAgree_op_valid_iff_eq.mp hv
  exact congrArg DiscreteVal.val h

public theorem onceInitTok_claimed (γ : GName) :
    onceInitTok (Extra := Extra) (α := α) γ ⊢
      iprop(onceInitTok (α := α) γ ∗ onceClaimed (α := α) γ) := by
  unfold onceInitTok onceClaimed
  have heq : (OnceGhostUR.initTok : OnceGhostUR α) =
      OnceGhostUR.initTok • OnceGhostUR.claimed := rfl
  rw [heq]
  exact ownInG_split γ (OnceGhostUR.initTok (α := α)) OnceGhostUR.claimed

public theorem onceDone_claimed (γ : GName) (v : α) :
    onceDone (Extra := Extra) γ v ⊢ onceClaimed (α := α) γ := by
  unfold onceDone onceClaimed
  have heq : (OnceGhostUR.done (Iris.toAgree ⟨v⟩) : OnceGhostUR α) =
      OnceGhostUR.done (Iris.toAgree ⟨v⟩) • OnceGhostUR.claimed := rfl
  rw [heq]
  exact (ownInG_split γ (OnceGhostUR.done (Iris.toAgree ⟨v⟩)) OnceGhostUR.claimed).trans
    sep_elim_right

private theorem uninit_initTok_false (γ : GName) :
    iprop(ownInG (Extra := Extra) (A := OnceGhostUR α) γ .uninit ∗ onceInitTok (α := α) γ) ⊢
      ⌜False⌝ := by
  unfold onceInitTok
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

private theorem uninit_done_false (γ : GName) (v : α) :
    iprop(ownInG (Extra := Extra) (A := OnceGhostUR α) γ .uninit ∗ onceDone γ v) ⊢ ⌜False⌝ := by
  unfold onceDone
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

private theorem initInv_done_false (γ : GName) (v : α) :
    iprop(ownInG (Extra := Extra) (A := OnceGhostUR α) γ .initInv ∗ onceDone γ v) ⊢ ⌜False⌝ := by
  unfold onceDone
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => hv)

end OnceGhostLemmas

/-! ## 2. 3-State `OnceCell` Invariant, Handle & Ghost Allocation -/

/-- 3-state invariant for `OnceCell`:
    - State `0` (`uninit`): `[stateAddr] = 0`, exclusive `.uninit`, and initialization input `Pre`.
    - State `1` (`init`): `[stateAddr] = 1` and invariant half `.initInv` (the unique winner holds
      `onceInitTok γ ∗ Pre` externally).
    - State `2` (`done`): `[stateAddr] = 2` and persistent `∃ v, onceDone γ v ∗ P v`. -/
public def onceCellInv {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]
    (γ : GName) (stateAddr : BitVec 64) (Pre : MtIPropFor Extra)
    (P : α → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop((ptsTo32 stateAddr (.own 1) 0#32 ∗ ownInG (A := OnceGhostUR α) γ .uninit ∗ Pre) ∨
        (ptsTo32 stateAddr (.own 1) 1#32 ∗ ownInG (A := OnceGhostUR α) γ .initInv) ∨
        (ptsTo32 stateAddr (.own 1) 2#32 ∗ ∃ v : α, onceDone γ v ∗ P v))

/-- Persistent handle for an allocated 3-state `OnceCell` at `stateAddr`
    (bundling `mtCpuLse` for `CASAL`). -/
public def isOnceCell {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]
    (N : AtomSep.MtIris.Namespace) (γ : GName) (stateAddr : BitVec 64) (Pre : MtIPropFor Extra)
    (P : α → MtIPropFor Extra) : MtIPropFor Extra :=
  iprop(⌜stateAddr.toNat % 4 = 0 ∧ stateAddr.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
        mtCpuLse ∗
        inv N.mask (onceCellInv γ stateAddr Pre P))

public instance instPersistentIsOnceCell {Extra : Nat → Iris.GFunctor} {α : Type}
    [InConstG Extra (OnceGhostUR α)] (N : AtomSep.MtIris.Namespace) (γ : GName) (stateAddr : BitVec 64)
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra) :
    Persistent (isOnceCell N γ stateAddr Pre P) := by
  unfold isOnceCell; infer_instance

section OnceInvHelpers

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]

private theorem isOnceCell_elim {N : AtomSep.MtIris.Namespace} {γ : GName} {stateAddr : BitVec 64}
    {Pre R Q : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    (h : stateAddr.toNat % 4 = 0 → stateAddr.toNat + 4 ≤ USER_VA_LIMIT →
      iprop(inv N.mask (onceCellInv γ stateAddr Pre P) ∗ R) ⊢ Q) :
    iprop(isOnceCell N γ stateAddr Pre P ∗ R) ⊢ Q := by
  unfold isOnceCell
  exact (entails_of_eq (by ac_rfl : _ =
    iprop(⌜stateAddr.toNat % 4 = 0 ∧ stateAddr.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
      (mtCpuLse ∗ (inv N.mask (onceCellInv γ stateAddr Pre P) ∗ R))))).trans
    (pure_sep_elim_l' fun ⟨hl, hva⟩ => sep_elim_right.trans (h hl hva))

private theorem isOnceCell_elim_lse {N : AtomSep.MtIris.Namespace} {γ : GName} {stateAddr : BitVec 64}
    {Pre R Q : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    (h : stateAddr.toNat % 4 = 0 → stateAddr.toNat + 4 ≤ USER_VA_LIMIT →
      iprop(mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ R) ⊢ Q) :
    iprop(isOnceCell N γ stateAddr Pre P ∗ R) ⊢ Q := by
  unfold isOnceCell
  exact (entails_of_eq (by ac_rfl : _ =
    iprop(⌜stateAddr.toNat % 4 = 0 ∧ stateAddr.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
      (mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ R)))).trans
    (pure_sep_elim_l' fun ⟨hl, hva⟩ => h hl hva)

private theorem onceCellInv_uninit (γ : GName) (stateAddr : BitVec 64)
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra) :
    iprop(ptsTo32 stateAddr (.own 1) 0#32 ∗ ownInG (A := OnceGhostUR α) γ .uninit ∗ Pre) ⊢
      onceCellInv γ stateAddr Pre P :=
  or_intro_l

private theorem onceCellInv_init (γ : GName) (stateAddr : BitVec 64)
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra) :
    iprop(ptsTo32 stateAddr (.own 1) 1#32 ∗ ownInG (A := OnceGhostUR α) γ .initInv) ⊢
      onceCellInv γ stateAddr Pre P :=
  or_intro_l.trans or_intro_r

private theorem onceCellInv_done (γ : GName) (stateAddr : BitVec 64)
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra) :
    iprop(ptsTo32 stateAddr (.own 1) 2#32 ∗ ∃ v : α, onceDone γ v ∗ P v) ⊢
      onceCellInv γ stateAddr Pre P :=
  or_intro_r.trans or_intro_r

private theorem onceCellInv_ptsTo32 (γ : GName) (stateAddr : BitVec 64)
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra) :
    onceCellInv (Extra := Extra) γ stateAddr Pre P ⊢
      iprop(∃ v : BitVec 32,
        ptsTo32 stateAddr (.own 1) v ∗
          (ptsTo32 stateAddr (.own 1) v -∗ onceCellInv γ stateAddr Pre P)) := by
  unfold onceCellInv
  refine or_elim ?_ (or_elim ?_ ?_)
  · refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 stateAddr (.own 1) v ∗
          (ptsTo32 stateAddr (.own 1) v -∗ onceCellInv γ stateAddr Pre P))) 0#32)
    exact sep_comm.mp.trans (onceCellInv_uninit γ stateAddr Pre P)
  · refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 stateAddr (.own 1) v ∗
          (ptsTo32 stateAddr (.own 1) v -∗ onceCellInv γ stateAddr Pre P))) 1#32)
    exact sep_comm.mp.trans (onceCellInv_init γ stateAddr Pre P)
  · refine (sep_mono .rfl (wand_intro ?_)).trans
      (exists_intro (Ψ := fun v : BitVec 32 =>
        iprop(ptsTo32 stateAddr (.own 1) v ∗
          (ptsTo32 stateAddr (.own 1) v -∗ onceCellInv γ stateAddr Pre P))) 2#32)
    exact sep_comm.mp.trans (onceCellInv_done γ stateAddr Pre P)

/-- Ghost allocation of a 3-state `OnceCell` from `mtCpuLse`, a zeroed 4-byte-aligned word, and
    arbitrary (possibly non-timeless) initialization resource `Pre`. -/
public theorem onceCell_alloc (N : AtomSep.MtIris.Namespace) (E : CoPset) {stateAddr : BitVec 64}
    (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra)
    (hl : stateAddr.toNat % 4 = 0) (hva : stateAddr.toNat + 4 ≤ USER_VA_LIMIT) :
    iprop(mtCpuLse (Extra := Extra) ∗ ptsTo32 stateAddr (.own 1) 0#32 ∗ Pre) ⊢
      |={E, E}=> iprop(∃ γ : GName, isOnceCell N γ stateAddr Pre P) := by
  refine fupd_step (ownInG_alloc_fupd (Extra := Extra) (A := OnceGhostUR α) E (a := .uninit) trivial)
    emp_sep.mpr ?_
  refine exists_elim_sep_l' fun γ => ?_
  refine fupd_step (later_intro.trans (inv_alloc_ns (Extra := Extra) N E
      (onceCellInv γ stateAddr Pre P)))
    (R := iprop(mtCpuLse (Extra := Extra)))
    ((entails_of_eq (by ac_rfl : _ =
      iprop((ptsTo32 stateAddr (.own 1) 0#32 ∗ ownInG (A := OnceGhostUR α) γ .uninit ∗ Pre) ∗
            mtCpuLse))).trans
      (sep_mono (onceCellInv_uninit γ stateAddr Pre P) .rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro
  have hok : stateAddr.toNat % 4 = 0 ∧ stateAddr.toNat + 4 ≤ USER_VA_LIMIT := ⟨hl, hva⟩
  refine ((entails_of_eq (by ac_rfl)).trans (pure_intro_sep_l' hok)).trans ?_
  unfold isOnceCell
  exact exists_intro (Ψ := fun γ : GName =>
    iprop(⌜stateAddr.toNat % 4 = 0 ∧ stateAddr.toNat + 4 ≤ USER_VA_LIMIT⌝ ∗
      mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P))) γ

end OnceInvHelpers

/-! ## 3. AArch64 Machine Code Words -/

/-- `STLR WZR, [X0]; RET` initializer for `OnceCell` (2 instructions, 8 bytes). -/
@[expose] public def onceNewWords : List (BitVec 32) :=
  [ 0x889ffc1f#32   -- +0: stlr wzr, [x0]
  , 0xd65f03c0#32 ] -- +4: ret

/-- 3-state blocking `OnceCell` `tryBegin` (22 instructions, 88 bytes):
    1. Fast path (`+0..+8`): `LDAR w1, [x0]; CMP w1, #2; B.EQ done` (zero RMW once initialized).
    2. Claim path (`+12..+36`): `CASAL 0 → 1` on `[x4]`; winner returns `x0 = 1`.
    3. Wait loop (`+40..+76`): `LDAR w1, [x4]; CMP w1, #2; B.EQ done`; `FUTEX_WAIT_PRIVATE(stateAddr, 1, 0)`.
    4. Done (`+80..+84`): returns `x0 = 0`. -/
@[expose] public def onceTryBeginWords : List (BitVec 32) :=
  [ 0x88dffc01#32   -- +0:  ldar  w1, [x0]        (fast path)
  , 0x7100083f#32   -- +4:  cmp   w1, #2          (subs wzr, w1, #2)
  , 0x54000240#32   -- +8:  b.eq  #72             (-> +80 done)
  , 0x91000004#32   -- +12: add   x4, x0, #0      (save stateAddr)
  , 0x52800001#32   -- +16: movz  w1, #0          (expected = 0)
  , 0x52800022#32   -- +20: movz  w2, #1          (desired  = 1)
  , 0x88e1fc82#32   -- +24: casal w1, w2, [x4]    (try 0 -> 1)
  , 0x35000081#32   -- +28: cbnz  w1, #16         (-> +44 wait_check)
  , 0xd2800020#32   -- +32: movz  x0, #1          (winner -> 1)
  , 0xd65f03c0#32   -- +36: ret
  , 0x88dffc81#32   -- +40: ldar  w1, [x4]        (wait_loop)
  , 0x7100083f#32   -- +44: cmp   w1, #2          (wait_check)
  , 0x54000100#32   -- +48: b.eq  #32             (-> +80 done)
  , 0x91000080#32   -- +52: add   x0, x4, #0      (uaddr = stateAddr)
  , 0x52801001#32   -- +56: movz  w1, #128        (FUTEX_WAIT_PRIVATE)
  , 0x52800022#32   -- +60: movz  w2, #1          (val = 1)
  , 0xd2800003#32   -- +64: movz  x3, #0          (timeout = NULL)
  , 0xd2800c48#32   -- +68: movz  x8, #98         (SYS_FUTEX)
  , 0xd4000001#32   -- +72: svc   #0
  , 0x17fffff7#32   -- +76: b     #-36            (-> +40 wait_loop)
  , 0xd2800000#32   -- +80: movz  x0, #0          (done -> 0)
  , 0xd65f03c0#32 ] -- +84: ret

/-- 3-state `OnceCell` `complete` (7 instructions, 28 bytes):
    stores `2` with `STLR` and broadcasts `FUTEX_WAKE_PRIVATE(stateAddr, 0x7FFFFFFF)`. -/
@[expose] public def onceCompleteWords : List (BitVec 32) :=
  [ 0x52800041#32   -- +0:  movz w1, #2
  , 0x889ffc01#32   -- +4:  stlr w1, [x0]
  , 0x52801021#32   -- +8:  movz w1, #129         (FUTEX_WAKE_PRIVATE)
  , 0x32007be2#32   -- +12: orr  w2, wzr, #0x7fffffff (INT_MAX broadcast wake)
  , 0xd2800c48#32   -- +16: movz x8, #98          (SYS_FUTEX)
  , 0xd4000001#32   -- +20: svc  #0
  , 0xd65f03c0#32 ] -- +24: ret

/-- Lock-free branchless `OnceCell` `isInitialized` check (4 instructions, 16 bytes):
    returns `1` if `[x0] == 2` and `0` otherwise. -/
@[expose] public def onceGetFastWords : List (BitVec 32) :=
  [ 0x88dffc00#32   -- +0:  ldar w0, [x0]
  , 0x7100081f#32   -- +4:  cmp  w0, #2          (subs wzr, w0, #2)
  , 0x1a9f17e0#32   -- +8:  cset w0, eq           (csinc w0, wzr, wzr, ne)
  , 0xd65f03c0#32 ] -- +12: ret

/-! ## 4. Pure-Instruction Evaluation Lemmas (`evalPureWord?`) -/

private theorem evalPure_ret (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd65f03c0#32 rb = some (rb.x30, rb) := by
  have hdec : Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]; rfl

private theorem evalPure_add_x4_x0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000004#32 rb = some (pc + 4#64, { rb with x4 := rb.x0 }) := by
  have hdec : Arm64.decode 0x91000004#32 =
      some (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 0#5) 0#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_add_x0_x4 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x91000080#32 rb = some (pc + 4#64, { rb with x0 := rb.x4 }) := by
  have hdec : Arm64.decode 0x91000080#32 =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 4#5) 0#12 false) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_w1_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800001#32 rb = some (pc + 4#64, { rb with x1 := 0#64 }) := by
  have hdec : Arm64.decode 0x52800001#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 0#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_w1_2 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800041#32 rb = some (pc + 4#64, { rb with x1 := 2#64 }) := by
  have hdec : Arm64.decode 0x52800041#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 2#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_w1_128 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801001#32 rb = some (pc + 4#64, { rb with x1 := 128#64 }) := by
  have hdec : Arm64.decode 0x52801001#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 128#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_w1_129 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52801021#32 rb = some (pc + 4#64, { rb with x1 := 129#64 }) := by
  have hdec : Arm64.decode 0x52801021#32 = some (.moveWide .W32 .MOVZ (.gpr 1#5) 129#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_w2_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x52800022#32 rb = some (pc + 4#64, { rb with x2 := 1#64 }) := by
  have hdec : Arm64.decode 0x52800022#32 = some (.moveWide .W32 .MOVZ (.gpr 2#5) 1#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_orr_w2_intmax (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x32007be2#32 rb = some (pc + 4#64, { rb with x2 := 0x7fffffff#64 }) := by
  have hdec : Arm64.decode 0x32007be2#32 =
      some (.logicalImm .W32 .ORR (.gpr 2#5) .xzr 0x7fffffff7fffffff#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalLogicalImmPure, evalLogicalPure,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_x3_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800003#32 rb = some (pc + 4#64, { rb with x3 := 0#64 }) := by
  have hdec : Arm64.decode 0xd2800003#32 = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_x8_98 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800c48#32 rb = some (pc + 4#64, { rb with x8 := 98#64 }) := by
  have hdec : Arm64.decode 0xd2800c48#32 = some (.moveWide .W64 .MOVZ (.gpr 8#5) 98#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_x0_0 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800000#32 rb = some (pc + 4#64, { rb with x0 := 0#64 }) := by
  have hdec : Arm64.decode 0xd2800000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_movz_x0_1 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0xd2800020#32 rb = some (pc + 4#64, { rb with x0 := 1#64 }) := by
  have hdec : Arm64.decode 0xd2800020#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 1#16 0) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalMoveWidePure,
    MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem evalPure_b_neg36 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x17fffff7#32 rb = some (pc + (-36#64), rb) := by
  have hdec : Arm64.decode 0x17fffff7#32 = some (.b (-36#64)) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?]

private theorem evalPure_cbnz_w1_16_zero (pc : BitVec 64) (rb : MachineRegs)
    (hx1 : rb.x1.truncate 32 = 0#32) : evalPureWord? pc 0x35000081#32 rb = some (pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x35000081#32 = some (.cbz .W32 true (.gpr 1#5) 16#64) := by decide
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg,
    MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr,
    BitVec.truncate_eq_setWidth] at hx1 ⊢
  simp [hx1]

private theorem evalPure_cbnz_w1_16_nonzero (pc : BitVec 64) (rb : MachineRegs)
    (hx1 : rb.x1.truncate 32 ≠ 0#32) : evalPureWord? pc 0x35000081#32 rb = some (pc + 16#64, rb) := by
  have hdec : Arm64.decode 0x35000081#32 = some (.cbz .W32 true (.gpr 1#5) 16#64) := by decide
  simp only [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, MachineRegs.readReg,
    MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr, ↓reduceIte]
  have hne : (BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x1) == 0#64) = false :=
    beq_false_of_ne fun h => hx1 (by have := congrArg (BitVec.truncate 32) h; simpa [trunc_zext_32] using this)
  simp [hne]

private theorem subPState_z_eq (v c : BitVec 32) : (subPState v c).z = (v == c) := by
  unfold subPState AtomSep.AddWithCarry
  cases h : v == c with
  | true => have := beq_iff_eq.mp h; subst this; simp only [↓reduceIte, beq_iff_eq]; bv_omega
  | false =>
    have hne : v ≠ c := fun heq => by simp [heq] at h
    simp only [↓reduceIte]; apply beq_false_of_ne; bv_omega

private theorem evalPure_cmp_w1_2_val (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx1 : rb.x1 = v.zeroExtend 64) :
    ∃ ps : PState, ps.z = (v == 2#32) ∧
      evalPureWord? pc 0x7100083f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0x7100083f#32 =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 2#12 false) := by decide
  refine ⟨subPState v 2#32, subPState_z_eq v 2#32, ?_⟩
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState, hx1]

private theorem evalPure_cmp_w0_2_val (pc : BitVec 64) (rb : MachineRegs) (v : BitVec 32)
    (hx0 : rb.x0 = v.zeroExtend 64) :
    ∃ ps : PState, ps.z = (v == 2#32) ∧
      evalPureWord? pc 0x7100081f#32 rb = some (pc + 4#64, rb.setPState ps) := by
  have hdec : Arm64.decode 0x7100081f#32 =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 2#12 false) := by decide
  refine ⟨subPState v 2#32, subPState_z_eq v 2#32, ?_⟩
  simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalAddSubImmPure, evalAddSubNoCarry,
    applyOptPState, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
    MachineRegs.readGpr, MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.setPState, hx0]

private theorem evalPure_beq_72 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000240#32 rb =
      some (if rb.pstate.z then pc + 72#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x54000240#32 = some (.bCond .EQ 72#64) := by decide
  cases hz : rb.pstate.z <;>
    simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, Arm64.ConditionHolds, hz]

private theorem evalPure_beq_32 (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x54000100#32 rb =
      some (if rb.pstate.z then pc + 32#64 else pc + 4#64, rb) := by
  have hdec : Arm64.decode 0x54000100#32 = some (.bCond .EQ 32#64) := by decide
  cases hz : rb.pstate.z <;>
    simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, Arm64.ConditionHolds, hz]

private theorem evalPure_cset_w0_eq (pc : BitVec 64) (rb : MachineRegs) :
    evalPureWord? pc 0x1a9f17e0#32 rb =
      some (pc + 4#64, { rb with x0 := if rb.pstate.z then 1#64 else 0#64 }) := by
  have hdec : Arm64.decode 0x1a9f17e0#32 =
      some (.condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) := by decide
  cases hz : rb.pstate.z <;>
    simp [evalPureWord?, hdec, isPureRegInstr, evalPureInstr?, evalCondSelectPure,
      Arm64.ConditionHolds, MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
      MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, hz]

/-! ## 5. Machine-Code Initializer (`onceCell_new`) -/

section OnceOps

variable {Extra : Nat → Iris.GFunctor} {α : Type} [InConstG Extra (OnceGhostUR α)]

private theorem preserves_writeReg_w0 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 (.gpr 0#5) v) := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; exact .refl rb

private theorem preserves_writeReg_w1 (rb : MachineRegs) (v : BitVec 64) :
    PreservesCalleeRegs rb (rb.writeReg .W32 (.gpr 1#5) v) := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]; exact .refl rb

private theorem preserves_setPState (rb : MachineRegs) (ps : PState) :
    PreservesCalleeRegs rb (rb.setPState ps) := by
  simp [MachineRegs.setPState]; exact .refl rb

private theorem writeReg_w0_x0 (rb : MachineRegs) (v : BitVec 32) :
    (rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)).x0 = v.zeroExtend 64 := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, BitVec.truncate_eq_setWidth]

private theorem writeReg_w1_x1 (rb : MachineRegs) (v : BitVec 32) :
    (rb.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64)).x1 = v.zeroExtend 64 := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr, BitVec.truncate_eq_setWidth]

private theorem writeReg_w1_x4 (rb : MachineRegs) (v : BitVec 64) :
    (rb.writeReg .W32 (.gpr 1#5) v).x4 = rb.x4 := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

private theorem writeReg_w1_x0 (rb : MachineRegs) (v : BitVec 64) :
    (rb.writeReg .W32 (.gpr 1#5) v).x0 = rb.x0 := by
  simp [MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.writeGpr]

/-- Specification of `onceNewWords` (valid in both `.tot` and `.div`, arbitrary non-timeless
    `Pre`): stores `0` with `STLR` and allocates `isOnceCell N γ stateAddr Pre P`. -/
public theorem onceCell_new {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset}
    {stateAddr newPc : BitVec 64} {old : BitVec 32}
    {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb : MachineRegs} {r : ExclRes}
    (halign : newPc.toNat % 4 = 0)
    (hl : stateAddr.toNat % 4 = 0)
    (hva : stateAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = stateAddr) :
    iprop(mtCpuLse ∗ codeWords newPc onceNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
          ptsTo32 stateAddr (.own 1) old ∗ Pre ∗
          (∀ γ : GName, isOnceCell N γ stateAddr Pre P -∗
            regsOwnAt tid rb -∗ exclMonAt tid none -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E newPc := by
  let K : MtIPropFor Extra :=
    iprop(∀ γ : GName, isOnceCell N γ stateAddr Pre P -∗
      regsOwnAt tid rb -∗ exclMonAt tid none -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(mtCpuLse ∗ codeWords newPc onceNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
               ptsTo32 stateAddr (.own 1) old ∗ Pre ∗ K) ⊢ _
  -- +0: stlr wzr, [x0]
  refine wpModeStop_step_run
    (A := iprop(codeWord newPc 0x889ffc1f#32 ∗ regsOwnAt tid rb ∗
      ptsTo32 stateAddr (.own 1) old ∗ exclMonAt tid r ∗ erasedTrace))
    (B := iprop(regsOwnAt tid rb ∗ ptsTo32 stateAddr (.own 1) 0#32 ∗ exclMonAt tid none))
    (R := iprop(mtCpuLse ∗ codeWords newPc onceNewWords ∗ erasedTrace ∗ Pre ∗ K))
    (wpOneStep_stlr32 halign
      (by decide : Arm64.decode 0x889ffc1f#32 = some (.ldarStlr .W32 false (.gpr 0#5) .xzr))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl)
    ((entails_of_eq (by ac_rfl : _ =
      iprop(codeWords newPc onceNewWords ∗ erasedTrace ∗
            (mtCpuLse ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ ptsTo32 stateAddr (.own 1) old ∗ Pre ∗ K)))).trans
      ((codeWords_dup_trace 0 rfl (by bv_omega : newPc = newPc + BitVec.ofNat 64 (4 * 0))).trans
        (entails_of_eq (by ac_rfl)))) ?_
  -- Ghost allocation: ptsTo32 0 ∗ Pre ⊢ |={E, E}=> ∃ γ, isOnceCell N γ stateAddr Pre P
  refine wpModeStop_fupd_step (onceCell_alloc (Extra := Extra) N E Pre P hl hva)
    (R := iprop(codeWords newPc onceNewWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗
      exclMonAt tid none ∗ K))
    (entails_of_eq (by ac_rfl)) (exists_elim_sep_l' fun γ => ?_)
  -- +4: ret
  refine (entails_of_eq (Q := iprop(codeWords newPc onceNewWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ (isOnceCell N γ stateAddr Pre P ∗ exclMonAt tid none ∗ K)))
    (by ac_rfl)).trans ?_
  refine wpModeStop_pure_at 1 rfl halign (evalPure_ret _ rb) ?_
  exact (entails_of_eq (Q := iprop((K ∗ isOnceCell N γ stateAddr Pre P ∗ regsOwnAt tid rb ∗
      exclMonAt tid none) ∗ (codeWords newPc onceNewWords ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans (forall_wand3 γ))

/-! ## 6. Lock-Free `isInitialized` Check (`onceGetFastWords`) -/

private theorem isInit_after_ldar {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc : BitVec 64} {rb : MachineRegs}
    {v : BitVec 32} {K : MtIPropFor Extra} (halign : pc.toNat % 4 = 0)
    (hK : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      rb'.x0 = (if v == 2#32 then 1#64 else 0#64) →
      iprop(regsOwnAt tid rb' ∗ K) ⊢ wpModeStop m prog stop tid E rb.x30) :
    iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
          regsOwnAt tid (rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)) ∗ K) ⊢
      wpModeStop m prog stop tid E (pc + 4#64) := by
  let rb1 := rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)
  have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w0_2_val (pc + BitVec.ofNat 64 (4 * 1)) rb1 v (writeReg_w0_x0 rb v)
  refine wpModeStop_seq 1 rfl halign hcmp ?_
  refine wpModeStop_seq 2 rfl halign (evalPure_cset_w0_eq _ (rb1.setPState ps)) ?_
  let rb3 : MachineRegs := { rb1.setPState ps with x0 := if (rb1.setPState ps).pstate.z then 1#64 else 0#64 }
  have hp3 : PreservesCalleeRegs rb rb3 :=
    (preserves_writeReg_w0 rb _).trans ((preserves_setPState rb1 ps).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  refine wpModeStop_pure_at 3 rfl halign (evalPure_ret _ rb3) (wpModeStop_congr_pc hp3.x30_eq ?_)
  exact (entails_of_eq (Q := iprop((regsOwnAt tid rb3 ∗ K) ∗
    (codeWords pc onceGetFastWords ∗ erasedTrace))) (by ac_rfl)).trans
    (sep_elim_left.trans (hK rb3 hp3 (by simp [rb3, MachineRegs.setPState, hps_z])))

/-- Shared mode-polymorphic invariant opening for `LDAR Wt, [Xn]` on `onceCellInv`. -/
private theorem onceCell_ldar_open {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {word : BitVec 32} {rn rt : Reg}
    {Pre R : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = stateAddr)
    (hl : stateAddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hNotDone : ∀ v : BitVec 32, (v = 0#32 ∨ v = 1#32) →
      iprop(regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64))
    (hDone : iprop(▷ (∃ v : α, onceDone γ v ∗ P v) ∗
        regsOwnAt tid (rb.writeReg .W32 rt ((2#32).zeroExtend 64)) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (onceCellInv γ stateAddr Pre P) ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_inv hsub (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R)) .rfl ?_
  unfold onceCellInv
  have hbranch : ∀ (v : BitVec 32) (G : MtIPropFor Extra),
      (v = 0#32 ∨ v = 1#32) →
      (iprop(ptsTo32 stateAddr (.own 1) v ∗ G) ⊢ onceCellInv γ stateAddr Pre P) →
      iprop(▷ (ptsTo32 stateAddr (.own 1) v ∗ G) ∗
        codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢
        wpOneStepModeStop m prog stop (wpModeStop m prog stop) tid (E \ N.mask) pc
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            ▷ onceCellInv γ stateAddr Pre P ∗ threadContOf m (wpModeStop m prog stop) tid E tn)) := by
    intro v G hv hclose
    refine (sep_mono later_sep.mp .rfl).trans (wpOneStepModeStop_timeless_step
      (A := ptsTo32 stateAddr (.own 1) v)
      (R := iprop(▷ G ∗ codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))
      (entails_of_eq (by ac_rfl)) ?_)
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar32 (dq := .own 1) (v := v) halign hdec hrn hea hl)
      (R := iprop(▷ G ∗ R)) (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) v ∗ ▷ G) ∗
        (regsOwnAt tid (rb.writeReg .W32 rt (v.zeroExtend 64)) ∗ R))) (by ac_rfl)).trans ?_
    exact sep_mono (((sep_mono later_intro .rfl).trans later_sep.mpr).trans (later_mono hclose))
      (hNotDone v hv)
  refine (sep_mono (later_or.mp.trans (or_mono .rfl later_or.mp)) .rfl).trans
    (sep_or_l_elim (hbranch 0#32 _ (Or.inl rfl) (onceCellInv_uninit γ stateAddr Pre P))
      (sep_or_l_elim (hbranch 1#32 _ (Or.inr rfl) (onceCellInv_init γ stateAddr Pre P)) ?_))
  -- State 2 (done)
  let Done : MtIPropFor Extra := iprop(∃ v : α, onceDone γ v ∗ P v)
  change iprop(▷ (ptsTo32 stateAddr (.own 1) 2#32 ∗ Done) ∗
      codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R) ⊢ _
  refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (dup_persistent (P := iprop(▷ Done))))) .rfl).trans ?_
  refine wpOneStepModeStop_timeless_step (A := ptsTo32 stateAddr (.own 1) 2#32)
    (R := iprop(▷ Done ∗ ▷ Done ∗ codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))
    (sep_assoc.mp.trans (sep_mono .rfl (entails_of_eq (by ac_rfl)))) ?_
  refine wpOneStepModeStop_mode_run_of_tot
    (wpOneStep_ldar32 (dq := .own 1) (v := 2#32) halign hdec hrn hea hl)
    (R := iprop(▷ Done ∗ ▷ Done ∗ R)) (entails_of_eq (by ac_rfl)) ?_
  refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
  refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ ▷ Done) ∗
      (▷ Done ∗ regsOwnAt tid (rb.writeReg .W32 rt ((2#32).zeroExtend 64)) ∗ R))) (by ac_rfl)).trans ?_
  exact sep_mono (((sep_mono later_intro .rfl).trans later_sep.mpr).trans
    (later_mono (onceCellInv_done γ stateAddr Pre P))) hDone

/-- Shared mode-polymorphic invariant opening for `LDAR Wt, [Xn]` when `onceDone γ v` is already
    held, ruling out states `0` and `1` via timeless ghost state. -/
private theorem onceCell_ldar_open_done {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {v : α}
    {stateAddr pc : BitVec 64} {word : BitVec 32} {rn rt : Reg}
    {Pre R : MtIPropFor Extra} {P : α → MtIPropFor Extra} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldarStlr .W32 true rn rt))
    (hrn : rn ≠ .sp) (hea : rb.readReg64 rn = stateAddr)
    (hl : stateAddr.toNat % 4 = 0) (hsub : N.mask ⊆ E)
    (hDone : iprop(regsOwnAt tid (rb.writeReg .W32 rt ((2#32).zeroExtend 64)) ∗ R) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    iprop(inv N.mask (onceCellInv γ stateAddr Pre P) ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ R) ⊢
      wpModeStop m prog stop tid E pc := by
  refine wpModeStop_step_inv hsub (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ R)) .rfl ?_
  unfold onceCellInv
  refine (sep_mono (later_or.mp.trans (or_mono .rfl later_or.mp)) .rfl).trans
    (sep_or_l_elim ?_ (sep_or_l_elim ?_ ?_))
  · refine (sep_mono (later_sep.mp.trans (sep_mono .rfl later_sep.mp)) .rfl).trans
      (wpOneStepModeStop_timeless_step (A := ownInG (A := OnceGhostUR α) γ .uninit)
        (R := iprop(▷ ptsTo32 stateAddr (.own 1) 0#32 ∗ ▷ Pre ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ R))
        (entails_of_eq (by ac_rfl)) ?_)
    exact (entails_of_eq (Q := iprop((ownInG (A := OnceGhostUR α) γ .uninit ∗ onceDone γ v) ∗
        (▷ ptsTo32 stateAddr (.own 1) 0#32 ∗ ▷ Pre ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))) (by ac_rfl)).trans
      ((sep_mono (uninit_done_false γ v) .rfl).trans (pure_sep_elim_l' False.elim))
  · refine (sep_mono later_sep.mp .rfl).trans (wpOneStepModeStop_timeless_step
      (A := ownInG (A := OnceGhostUR α) γ .initInv)
      (R := iprop(▷ ptsTo32 stateAddr (.own 1) 1#32 ∗
        codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ R))
      (entails_of_eq (by ac_rfl)) ?_)
    exact (entails_of_eq (Q := iprop((ownInG (A := OnceGhostUR α) γ .initInv ∗ onceDone γ v) ∗
        (▷ ptsTo32 stateAddr (.own 1) 1#32 ∗
          codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ R))) (by ac_rfl)).trans
      ((sep_mono (initInv_done_false γ v) .rfl).trans (pure_sep_elim_l' False.elim))
  · refine (sep_mono later_sep.mp .rfl).trans (wpOneStepModeStop_timeless_step
      (A := ptsTo32 stateAddr (.own 1) 2#32)
      (R := iprop(▷ (∃ v' : α, onceDone γ v' ∗ P v') ∗
        codeWord pc word ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ R))
      (entails_of_eq (by ac_rfl)) ?_)
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_ldar32 (dq := .own 1) (v := 2#32) halign hdec hrn hea hl)
      (R := iprop(▷ (∃ v' : α, onceDone γ v' ∗ P v') ∗ onceDone γ v ∗ R))
      (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗
        ▷ (∃ v' : α, onceDone γ v' ∗ P v')) ∗
        ((regsOwnAt tid (rb.writeReg .W32 rt ((2#32).zeroExtend 64)) ∗ R) ∗ onceDone γ v)))
      (by ac_rfl)).trans ?_
    exact sep_mono (((sep_mono later_intro .rfl).trans later_sep.mpr).trans
      (later_mono (onceCellInv_done γ stateAddr Pre P))) (sep_elim_left.trans hDone)

/-- Mode-polymorphic specification of `onceGetFastWords` returning `▷ (∃ v, onceDone γ v ∗ P v)`
    when initialized (`x0 = 1`) or `x0 = 0` otherwise; supports arbitrary non-timeless `Pre`
    and arbitrary persistent `P`. -/
public theorem onceCell_isInitialized_later {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ ▷ (∃ v : α, onceDone γ v ∗ P v)) ∨ ⌜rb'.x0 = 0#64⌝) -∗
            regsOwnAt tid rb' -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      ((⌜rb'.x0 = 1#64⌝ ∗ ▷ (∃ v : α, onceDone γ v ∗ P v)) ∨ ⌜rb'.x0 = 0#64⌝) -∗
      regsOwnAt tid rb' -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceGetFastWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ K))) (by ac_rfl)).trans
    (isOnceCell_elim fun hl _ => ?_)
  refine (Entails.trans ?_ (onceCell_ldar_open (γ := γ) (Pre := Pre) (P := P)
      (word := 0x88dffc00#32) (rn := .gpr 0#5) (rt := .gpr 0#5)
      (R := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗ K)) halign
      (by decide : Arm64.decode 0x88dffc00#32 = some (.ldarStlr .W32 true (.gpr 0#5) (.gpr 0#5)))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl hsub ?_ ?_))
  · exact (sep_mono .rfl (codeWords_dup_trace 0 rfl (by bv_omega : pc = pc + BitVec.ofNat 64 (4 * 0)))).trans
      (entails_of_eq (by ac_rfl))
  · intro v hv
    have hne : (v == 2#32) = false := by rcases hv with rfl | rfl <;> decide
    refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)) ∗ K)) (by ac_rfl)).trans
      (isInit_after_ldar (v := v) halign fun rb' hp hx0' => ?_)
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hx0'
    refine (pure_intro_sep_l' hp).trans ((pure_intro_sep_l' hx0').trans ?_)
    refine (entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ ⌜rb'.x0 = 0#64⌝ ∗
        regsOwnAt tid rb')) (by ac_rfl)).trans ?_
    exact (sep_mono .rfl (sep_mono .rfl (sep_mono
      (or_intro_r (P := iprop(⌜rb'.x0 = 1#64⌝ ∗ ▷ (∃ v : α, onceDone γ v ∗ P v)))) .rfl))).trans
      (forall_wand3 rb')
  · refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg .W32 (.gpr 0#5) ((2#32).zeroExtend 64)) ∗
        (▷ (∃ v : α, onceDone γ v ∗ P v) ∗ K))) (by ac_rfl)).trans
      (isInit_after_ldar (v := 2#32) halign fun rb' hp hx0' => ?_)
    simp only [beq_self_eq_true, ↓reduceIte] at hx0'
    refine (pure_intro_sep_l' hp).trans ((pure_intro_sep_l' hx0').trans ?_)
    refine (entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗
        (⌜rb'.x0 = 1#64⌝ ∗ ▷ (∃ v : α, onceDone γ v ∗ P v)) ∗ regsOwnAt tid rb')) (by ac_rfl)).trans ?_
    exact (sep_mono .rfl (sep_mono .rfl (sep_mono (or_intro_l (Q := iprop(⌜rb'.x0 = 0#64⌝))) .rfl))).trans
      (forall_wand3 rb')

/-- Mode-polymorphic `onceCell_isInitialized` when `P` is timeless (`.tot` and `.div`). -/
public theorem onceCell_isInitialized_timeless {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] [∀ v, Timeless (P v)] {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v) ∨ ⌜rb'.x0 = 0#64⌝) -∗
            regsOwnAt tid rb' -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      ((⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v) ∨ ⌜rb'.x0 = 0#64⌝) -∗
      regsOwnAt tid rb' -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ K) ⊢ _
  refine (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_)))).trans
    (onceCell_isInitialized_later halign hsub hx0)
  refine forall_intro fun rb' => wand_intro (wand_intro (wand_intro ?_))
  refine (entails_of_eq (Q := iprop(
      ((⌜rb'.x0 = 1#64⌝ ∗ ▷ (∃ v : α, onceDone γ v ∗ P v)) ∨ ⌜rb'.x0 = 0#64⌝) ∗
      (K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb'))) (by ac_rfl)).trans
    (sep_or_l_elim ?_ ?_)
  · refine wpModeStop_fupd_step (E := E)
      (A := iprop(▷ (∃ v : α, onceDone (Extra := Extra) γ v ∗ P v)))
      (B := iprop(∃ v : α, onceDone γ v ∗ P v))
      (R := iprop(⌜rb'.x0 = 1#64⌝ ∗ K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ regsOwnAt tid rb'))
      (fupd_timeless_elim (A := iprop(∃ v : α, onceDone γ v ∗ P v)) (R := iprop(emp))
        sep_emp.mpr (sep_emp.mp.trans Iris.fupd_intro)) (entails_of_eq (by ac_rfl)) ?_
    exact (entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗
        (⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v) ∗ regsOwnAt tid rb')) (by ac_rfl)).trans
      ((sep_mono .rfl (sep_mono .rfl (sep_mono (or_intro_l (Q := iprop(⌜rb'.x0 = 0#64⌝))) .rfl))).trans
        (forall_wand3 rb'))
  · exact (entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ ⌜rb'.x0 = 0#64⌝ ∗
        regsOwnAt tid rb')) (by ac_rfl)).trans
      ((sep_mono .rfl (sep_mono .rfl (sep_mono
        (or_intro_r (P := iprop(⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v))) .rfl))).trans
        (forall_wand3 rb'))

/-- `.div`-mode `onceCell_isInitialized` supporting arbitrary non-timeless `Pre` and arbitrary
    non-timeless persistent `P` (strips `▷` on the `CMP` step after `LDAR`). -/
public theorem onceCell_isInitialized {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v) ∨ ⌜rb'.x0 = 0#64⌝) -∗
            regsOwnAt tid rb' -∗
            wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      ((⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v) ∨ ⌜rb'.x0 = 0#64⌝) -∗
      regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)
  change iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceGetFastWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ K))) (by ac_rfl)).trans
    (isOnceCell_elim fun hl _ => ?_)
  rw [← wpModeStop_div]
  refine (Entails.trans ?_ (onceCell_ldar_open (m := .div) (γ := γ) (Pre := Pre) (P := P)
      (word := 0x88dffc00#32) (rn := .gpr 0#5) (rt := .gpr 0#5)
      (R := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗ K)) halign
      (by decide : Arm64.decode 0x88dffc00#32 = some (.ldarStlr .W32 true (.gpr 0#5) (.gpr 0#5)))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl hsub ?_ ?_))
  · exact (sep_mono .rfl (codeWords_dup_trace 0 rfl (by bv_omega : pc = pc + BitVec.ofNat 64 (4 * 0)))).trans
      (entails_of_eq (by ac_rfl))
  · intro v hv
    have hne : (v == 2#32) = false := by rcases hv with rfl | rfl <;> decide
    refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg .W32 (.gpr 0#5) (v.zeroExtend 64)) ∗ K)) (by ac_rfl)).trans
      (isInit_after_ldar (m := .div) (v := v) halign fun rb' hp hx0' => ?_)
    rw [wpModeStop_div]; simp only [hne, Bool.false_eq_true, ↓reduceIte] at hx0'
    refine (pure_intro_sep_l' hp).trans ((pure_intro_sep_l' hx0').trans ?_)
    exact (entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb'⌝ ∗ ⌜rb'.x0 = 0#64⌝ ∗
        regsOwnAt tid rb')) (by ac_rfl)).trans
      ((sep_mono .rfl (sep_mono .rfl (sep_mono
        (or_intro_r (P := iprop(⌜rb'.x0 = 1#64⌝ ∗ ∃ v : α, onceDone γ v ∗ P v))) .rfl))).trans
        (forall_wand3 rb'))
  · rw [wpModeStop_div]
    let Done : MtIPropFor Extra := iprop(∃ v : α, onceDone γ v ∗ P v)
    let rb1 := rb.writeReg .W32 (.gpr 0#5) ((2#32).zeroExtend 64)
    have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w0_2_val (pc + BitVec.ofNat 64 (4 * 1)) rb1 2#32 (writeReg_w0_x0 rb 2#32)
    have hz : ps.z = true := by simpa using hps_z
    change iprop(▷ Done ∗ regsOwnAt tid rb1 ∗ codeWords pc onceGetFastWords ∗ erasedTrace ∗ K) ⊢ _
    refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid rb1 ∗ ▷ Done ∗ K)) (by ac_rfl)).trans ?_
    refine wpStop_pure_later 1 rfl halign hcmp (wpStop_congr_pc (pc_add_mul4_succ pc 1) ?_)
    rw [← wpModeStop_div]
    refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid (rb1.setPState ps) ∗ (Done ∗ K ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    refine wpModeStop_seq 2 rfl halign (evalPure_cset_w0_eq _ (rb1.setPState ps)) ?_
    let rb3 : MachineRegs := { rb1.setPState ps with x0 := if (rb1.setPState ps).pstate.z then 1#64 else 0#64 }
    have hp3 : PreservesCalleeRegs rb rb3 :=
      (preserves_writeReg_w0 rb _).trans ((preserves_setPState rb1 ps).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine wpModeStop_pure_at 3 rfl halign (evalPure_ret _ rb3) ?_
    rw [wpModeStop_div]; refine wpStop_congr_pc hp3.x30_eq ?_
    refine (pure_intro_sep_l' hp3).trans ((pure_intro_sep_l' (by simp [rb3, MachineRegs.setPState, hz] : rb3.x0 = 1#64)).trans ?_)
    refine (entails_of_eq (Q := iprop((K ∗ ⌜PreservesCalleeRegs rb rb3⌝ ∗
        (⌜rb3.x0 = 1#64⌝ ∗ Done) ∗ regsOwnAt tid rb3) ∗
        (codeWords pc onceGetFastWords ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    exact sep_elim_left.trans
      ((sep_mono .rfl (sep_mono .rfl (sep_mono (or_intro_l (Q := iprop(⌜rb3.x0 = 0#64⌝))) .rfl))).trans
        (forall_wand3 rb3))

/-- Mode-polymorphic `onceCell_isInitialized` when the caller already holds `onceDone γ v`:
    unconditionally returns `x0 = 1#64` (no `Timeless` or `Persistent` needed on `Pre`/`P`). -/
public theorem onceCell_isInitialized_done {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {v : α}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hsub : N.mask ⊆ E) (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ onceDone γ v ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
            regsOwnAt tid rb' -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ -∗
      regsOwnAt tid rb' -∗ wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pc onceGetFastWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ onceDone γ v ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceGetFastWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ K)))
    (by ac_rfl)).trans (isOnceCell_elim fun hl _ => ?_)
  refine (Entails.trans ?_ (onceCell_ldar_open_done (γ := γ) (Pre := Pre) (P := P)
      (word := 0x88dffc00#32) (rn := .gpr 0#5) (rt := .gpr 0#5) (v := v)
      (R := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗ K)) halign
      (by decide : Arm64.decode 0x88dffc00#32 = some (.ldarStlr .W32 true (.gpr 0#5) (.gpr 0#5)))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl hsub ?_))
  · exact (sep_mono .rfl (codeWords_dup_trace 0 rfl (by bv_omega : pc = pc + BitVec.ofNat 64 (4 * 0)))).trans
      (entails_of_eq (by ac_rfl))
  · refine (entails_of_eq (Q := iprop(codeWords pc onceGetFastWords ∗ erasedTrace ∗
        regsOwnAt tid (rb.writeReg .W32 (.gpr 0#5) ((2#32).zeroExtend 64)) ∗ K)) (by ac_rfl)).trans
      (isInit_after_ldar (v := 2#32) halign fun rb' hp hx0' => ?_)
    simp only [beq_self_eq_true, ↓reduceIte] at hx0'
    exact (pure_intro_sep_l' (And.intro hp hx0')).trans
      ((entails_of_eq (Q := iprop(K ∗ ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 1#64⌝ ∗
        regsOwnAt tid rb')) (by ac_rfl)).trans (forall_wand2 rb'))

/-! ## 7. Initialization Completion & Broadcast Wake (`onceCompleteWords`) -/

/-- Mode-polymorphic specification of `onceCompleteWords` (valid in both `.tot` and `.div`,
    arbitrary non-timeless `Pre`, arbitrary persistent `P v`): consumes `onceInitTok γ ∗ P v`,
    transitions `1 → 2` via `STLR`, broadcasts `FUTEX_WAKE_PRIVATE(stateAddr, 0x7FFFFFFF)`,
    and returns persistent `onceDone γ v ∗ P v`. -/
public theorem onceCell_complete {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {v : α}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [Persistent (P v)] {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceCompleteWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            regsOwnAt tid rb' -∗ exclMonAt tid none -∗ onceDone γ v -∗ P v -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
      regsOwnAt tid rb' -∗ exclMonAt tid none -∗ onceDone γ v -∗ P v -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pc onceCompleteWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceCompleteWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗
        onceInitTok (α := α) γ ∗ P v ∗ K))) (by ac_rfl)).trans (isOnceCell_elim fun hl hva => ?_)
  -- +0: movz w1, #2
  let rb1 : MachineRegs := { rb with x1 := 2#64 }
  refine wpModeStop_congr_pc (by simp : pc = pc + BitVec.ofNat 64 (4 * 0)) ?_
  refine (entails_of_eq (Q := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗
      regsOwnAt tid rb ∗ (inv N.mask (onceCellInv γ stateAddr Pre P) ∗ exclMonAt tid r ∗
        onceInitTok (α := α) γ ∗ P v ∗ K))) (by ac_rfl)).trans ?_
  refine wpModeStop_seq 0 rfl halign (evalPure_movz_w1_2 _ rb) ?_
  -- +4: stlr w1, [x0] opening invariant
  refine wpModeStop_step_inv hsub (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
      exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K))
    (entails_of_eq (by ac_rfl)) ?_
  unfold onceCellInv
  refine (sep_mono (later_or.mp.trans (or_mono .rfl later_or.mp)) .rfl).trans
    (sep_or_l_elim ?_ (sep_or_l_elim ?_ ?_))
  · -- Branch 0: impossible (uninit conflicts with onceInitTok)
    refine (sep_mono (later_sep.mp.trans (sep_mono .rfl later_sep.mp)) .rfl).trans
      (wpOneStepModeStop_timeless_step (A := ownInG (A := OnceGhostUR α) γ .uninit)
        (R := iprop(▷ ptsTo32 stateAddr (.own 1) 0#32 ∗ ▷ Pre ∗ codeWords pc onceCompleteWords ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K))
        (entails_of_eq (by ac_rfl)) ?_)
    exact (entails_of_eq (Q := iprop((ownInG (A := OnceGhostUR α) γ .uninit ∗ onceInitTok (α := α) γ) ∗
        (▷ ptsTo32 stateAddr (.own 1) 0#32 ∗ ▷ Pre ∗ codeWords pc onceCompleteWords ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ P v ∗ K))) (by ac_rfl)).trans
      ((sep_mono (uninit_initTok_false γ) .rfl).trans (pure_sep_elim_l' False.elim))
  · -- Branch 1: init (transition 1 -> 2!)
    refine wpOneStepModeStop_timeless_step
      (A := iprop(ptsTo32 stateAddr (.own 1) 1#32 ∗ ownInG (A := OnceGhostUR α) γ .initInv))
      (R := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
        exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K)) .rfl ?_
    refine wpOneStepModeStop_mode_run_of_tot
      (wpOneStep_stlr32 (old := 1#32) (rb := rb1) (r := r) (mod4_add_mul4 halign 1)
        (by decide : Arm64.decode 0x889ffc01#32 = some (.ldarStlr .W32 false (.gpr 0#5) (.gpr 1#5)))
        (by decide) (by simpa [rb1, MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl)
      (R := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗
        ownInG (A := OnceGhostUR α) γ .initInv ∗ onceInitTok (α := α) γ ∗ P v ∗ K))
      ((entails_of_eq (Q := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗
          (ptsTo32 stateAddr (.own 1) 1#32 ∗ ownInG (A := OnceGhostUR α) γ .initInv ∗
            regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K)))
        (by ac_rfl)).trans ((codeWords_dup_trace 1 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    have hupd : iprop(ownInG (Extra := Extra) (A := OnceGhostUR α) γ .initInv ∗
        onceInitTok (α := α) γ) ⊢ |={E \ N.mask, E \ N.mask}=> onceDone γ v := by
      unfold onceInitTok onceDone
      exact (ownInG_update_2 γ (OnceGhostUR.complete_update v)).trans bupd_fupd
    have htrunc : (rb1.readReg64 (.gpr 1#5)).truncate 32 = 2#32 := by
      simp [rb1, MachineRegs.readReg64, MachineRegs.readGpr]
    rw [htrunc]
    refine fupd_step hupd (R := iprop(regsOwnAt tid rb1 ∗ ptsTo32 stateAddr (.own 1) 2#32 ∗
        exclMonAt tid none ∗ codeWords pc onceCompleteWords ∗ erasedTrace ∗ P v ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    refine (entails_of_eq (Q := iprop(onceDone γ v ∗ P v ∗ (ptsTo32 stateAddr (.own 1) 2#32 ∗
        codeWords pc onceCompleteWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗ K)))
      (by ac_rfl)).trans ((sep_mono dup_persistent (sep_mono dup_persistent .rfl)).trans ?_)
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ (onceDone γ v ∗ P v)) ∗
        (codeWords pc onceCompleteWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗
          (exclMonAt tid none ∗ onceDone γ v ∗ P v ∗ K)))) (by ac_rfl)).trans ?_
    refine sep_mono (((sep_mono .rfl (exists_intro (Ψ := fun w : α => iprop(onceDone γ w ∗ P w)) v)).trans
        (onceCellInv_done γ stateAddr Pre P)).trans later_intro)
      (wpModeStop_congr_pc (pc_add_mul4_succ pc 1) ?_)
    -- +8: movz w1, #129; +12: orr w2, wzr, #0x7fffffff; +16: movz x8, #98
    let rb2 : MachineRegs := { rb1 with x1 := 129#64 }
    let rb3 : MachineRegs := { rb2 with x2 := 0x7fffffff#64 }
    let rb4 : MachineRegs := { rb3 with x8 := 98#64 }
    refine wpModeStop_seq 2 rfl halign (evalPure_movz_w1_129 _ rb1) ?_
    refine wpModeStop_seq 3 rfl halign (evalPure_orr_w2_intmax _ rb2) ?_
    refine wpModeStop_seq 4 rfl halign (evalPure_movz_x8_98 _ rb3) ?_
    -- +20: svc #0 (FUTEX_WAKE_PRIVATE(stateAddr, 0x7FFFFFFF))
    refine wpModeStop_step_run
      (A := iprop(codeWord (pc + BitVec.ofNat 64 (4 * 5)) svc0WordU ∗ regsOwnAt tid rb4 ∗ erasedTrace))
      (B := iprop(∃ n : Nat,
        ⌜n ≤ (if (rb4.x2.truncate 32).toInt ≤ 0 then 1 else (rb4.x2.truncate 32).toNat)⌝ ∗
        regsOwnAt tid { rb4 with x0 := BitVec.ofNat 64 n }))
      (R := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗
        exclMonAt tid none ∗ onceDone γ v ∗ P v ∗ K))
      (wpOneStep_futex_wake_private hthreads (mod4_add_mul4 halign 5) (by rfl)
        (by simp [rb4, rb3, rb2, FUTEX_WAKE_PRIVATE]) (by simpa [rb4, rb3, rb2, rb1] using hx0) hl hva)
      ((codeWords_dup_trace 5 rfl rfl).trans (entails_of_eq (by ac_rfl)))
      (exists_elim_sep_l' fun n => sep_assoc.mp.trans (pure_sep_elim_l' fun _ => ?_))
    -- +24: ret
    let rb5 : MachineRegs := { rb4 with x0 := BitVec.ofNat 64 n }
    have hp5 : PreservesCalleeRegs rb rb5 :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine wpModeStop_congr_pc (pc_add_mul4_succ pc 5) ?_
    refine (entails_of_eq (Q := iprop(codeWords pc onceCompleteWords ∗ erasedTrace ∗
        regsOwnAt tid rb5 ∗ (exclMonAt tid none ∗ onceDone γ v ∗ P v ∗ K))) (by ac_rfl)).trans ?_
    refine wpModeStop_pure_at 6 rfl halign (evalPure_ret _ rb5)
      (wpModeStop_congr_pc hp5.x30_eq ((pure_intro_sep_l' hp5).trans ?_))
    exact (entails_of_eq (Q := iprop((K ∗ ⌜PreservesCalleeRegs rb rb5⌝ ∗ regsOwnAt tid rb5 ∗
        exclMonAt tid none ∗ onceDone γ v ∗ P v) ∗ (codeWords pc onceCompleteWords ∗ erasedTrace)))
      (by ac_rfl)).trans (sep_elim_left.trans (forall_wand5 rb5))
  · -- Branch 2: impossible (onceDone conflicts with onceInitTok, no Timeless (P v') needed!)
    refine (sep_mono (later_sep.mp.trans (sep_mono .rfl (later_mono
        (exists_mono fun v' => sep_elim_left)))) .rfl).trans
      (wpOneStepModeStop_timeless_step (A := iprop(∃ v' : α, onceDone (Extra := Extra) γ v'))
        (R := iprop(▷ ptsTo32 stateAddr (.own 1) 2#32 ∗ codeWords pc onceCompleteWords ∗
          erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ K))
        (entails_of_eq (by ac_rfl)) (exists_elim_sep_l' fun v' => ?_))
    exact (entails_of_eq (Q := iprop((onceInitTok (α := α) γ ∗ onceDone γ v') ∗
        (▷ ptsTo32 stateAddr (.own 1) 2#32 ∗ codeWords pc onceCompleteWords ∗ erasedTrace ∗
          regsOwnAt tid rb1 ∗ exclMonAt tid r ∗ P v ∗ K))) (by ac_rfl)).trans
      ((sep_mono (onceInitTok_done_false γ v') .rfl).trans (pure_sep_elim_l' False.elim))

/-- Framed CPS corollary for `onceCell_complete` (valid in both `.tot` and `.div`). -/
public theorem onceCell_complete_frame {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {v : α}
    {stateAddr pc : BitVec 64} {Pre Q F : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [Persistent (P v)] {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = stateAddr)
    (hsplit : Q ⊢ iprop(codeWords pc onceCompleteWords ∗ isOnceCell N γ stateAddr Pre P ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ onceInitTok (α := α) γ ∗ P v ∗ F))
    (hcont : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' →
      iprop(regsOwnAt tid rb' ∗ exclMonAt tid none ∗ onceDone γ v ∗ P v ∗ F) ⊢
        wpModeStop m prog stop tid E rb.x30) :
    Q ⊢ wpModeStop m prog stop tid E pc := by
  refine hsplit.trans ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl ?_))))))).trans
    (onceCell_complete hthreads halign hsub hx0))
  refine forall_intro fun rb' => wand_intro (sep_comm.mp.trans (pure_sep_elim_l' fun hp =>
    wand_intro (wand_intro (wand_intro (wand_intro ?_)))))
  exact (entails_of_eq (by ac_rfl)).trans (hcont rb' hp)

/-! ## 8. Fast-Path, Claim & Blocking Wait (`onceTryBeginWords`) -/

/-- Mode-polymorphic fast-path specification of `onceTryBeginWords` when the caller already holds
    `onceDone γ v`: executes 5 instructions (`LDAR`, `CMP #2`, `B.EQ`, `MOVZ X0, #0`, `RET`),
    performs zero RMWs and zero syscalls, leaves `exclMonAt` untouched, and works in `.tot`/`.div`. -/
public theorem onceCell_tryBegin_done {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName} {v : α}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceTryBeginWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ onceDone γ v ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 0#64⌝ -∗
            regsOwnAt tid rb' -∗
            wpModeStop m prog stop tid E rb.x30)) ⊢
      wpModeStop m prog stop tid E pc := by
  let K : MtIPropFor Extra :=
    iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb' ∧ rb'.x0 = 0#64⌝ -∗
      regsOwnAt tid rb' -∗
      wpModeStop m prog stop tid E rb.x30)
  change iprop(codeWords pc onceTryBeginWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ onceDone γ v ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ onceDone γ v ∗ K)))
    (by ac_rfl)).trans (isOnceCell_elim fun hl _ => ?_)
  -- +0: ldar w1, [x0] -> guaranteed 2#32
  refine (Entails.trans ?_ (onceCell_ldar_open_done (γ := γ) (Pre := Pre) (P := P)
      (word := 0x88dffc01#32) (rn := .gpr 0#5) (rt := .gpr 1#5) (v := v)
      (R := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗ K)) halign
      (by decide : Arm64.decode 0x88dffc01#32 = some (.ldarStlr .W32 true (.gpr 0#5) (.gpr 1#5)))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl hsub ?_))
  · exact (sep_mono .rfl (codeWords_dup_trace 0 rfl (by bv_omega : pc = pc + BitVec.ofNat 64 (4 * 0)))).trans
      (entails_of_eq (by ac_rfl))
  · let rb1 := rb.writeReg .W32 (.gpr 1#5) ((2#32).zeroExtend 64)
    have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w1_2_val (pc + BitVec.ofNat 64 (4 * 1)) rb1 2#32 (writeReg_w1_x1 rb 2#32)
    have hz : ps.z = true := by simpa using hps_z
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid rb1 ∗ K)) (by ac_rfl)).trans ?_
    refine wpModeStop_seq 1 rfl halign hcmp ?_
    refine wpModeStop_pure_at 2 rfl halign
      (by simpa [MachineRegs.setPState, hz] using evalPure_beq_72 _ (rb1.setPState ps))
      (wpModeStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 2) + 72#64 = pc + BitVec.ofNat 64 (4 * 20)) ?_)
    refine wpModeStop_seq 20 rfl halign (evalPure_movz_x0_0 _ (rb1.setPState ps)) ?_
    let rb3 : MachineRegs := { rb1.setPState ps with x0 := 0#64 }
    have hp3 : PreservesCalleeRegs rb rb3 :=
      (preserves_writeReg_w1 rb _).trans ((preserves_setPState rb1 ps).trans
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine wpModeStop_pure_at 21 rfl halign (evalPure_ret _ rb3)
      (wpModeStop_congr_pc hp3.x30_eq ((pure_intro_sep_l' (And.intro hp3 (rfl : rb3.x0 = 0#64))).trans ?_))
    exact (entails_of_eq (Q := iprop((K ∗ ⌜PreservesCalleeRegs rb rb3 ∧ rb3.x0 = 0#64⌝ ∗
        regsOwnAt tid rb3) ∗ (codeWords pc onceTryBeginWords ∗ erasedTrace))) (by ac_rfl)).trans
      (sep_elim_left.trans (forall_wand2 rb3))

private abbrev tryBeginK (prog : Arm64.Program) (stop : MtState → List Arm64.Effect → Prop)
    (tid : Tid) (E : CoPset) (γ : GName) (Pre : MtIPropFor Extra) (P : α → MtIPropFor Extra)
    (rb0 : MachineRegs) : MtIPropFor Extra :=
  iprop(∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb0 rb'⌝ -∗
    ((⌜rb'.x0 = 1#64⌝ ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none) ∨
     (⌜rb'.x0 = 0#64⌝ ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ ∃ r'' : ExclRes, exclMonAt tid r'')) -∗
    regsOwnAt tid rb' -∗ wpStop prog stop tid E rb0.x30)

/-- Shared `+80: movz x0, #0; +84: ret` exit tail for `onceCell_tryBegin` when initialized. -/
private theorem tryBegin_done_tail {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {γ : GName}
    {pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb0 rbC : MachineRegs} {r' : ExclRes}
    (halign : pc.toNat % 4 = 0) (hpC : PreservesCalleeRegs rb0 rbC) :
    iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rbC ∗
          exclMonAt tid r' ∗ (∃ v : α, onceDone γ v ∗ P v) ∗
          tryBeginK prog stop tid E γ Pre P rb0) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 20)) := by
  rw [← wpModeStop_div]
  refine wpModeStop_seq 20 rfl halign (evalPure_movz_x0_0 _ rbC) ?_
  let rbD : MachineRegs := { rbC with x0 := 0#64 }
  have hpD : PreservesCalleeRegs rb0 rbD :=
    hpC.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine wpModeStop_pure_at 21 rfl halign (evalPure_ret _ rbD) ?_
  rw [wpModeStop_div]; refine wpStop_congr_pc hpD.x30_eq ?_
  refine (pure_intro_sep_l' hpD).trans ((pure_intro_sep_l' (rfl : rbD.x0 = 0#64)).trans ?_)
  refine (entails_of_eq (Q := iprop((tryBeginK prog stop tid E γ Pre P rb0 ∗
      ⌜PreservesCalleeRegs rb0 rbD⌝ ∗
      (⌜rbD.x0 = 0#64⌝ ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ exclMonAt tid r') ∗ regsOwnAt tid rbD) ∗
      (codeWords pc onceTryBeginWords ∗ erasedTrace))) (by ac_rfl)).trans ?_
  exact sep_elim_left.trans ((sep_mono .rfl (sep_mono .rfl (sep_mono
    ((sep_mono .rfl (sep_mono .rfl (exists_intro (Ψ := fun r'' => exclMonAt tid r'') r'))).trans
      (or_intro_r (P := iprop(⌜rbD.x0 = 1#64⌝ ∗ onceInitTok (α := α) γ ∗ Pre ∗
        exclMonAt tid none)))) .rfl))).trans (forall_wand3 rbD))

/-- Shared `+44: cmp w1, #2; +48: b.eq #32 (-> +80)` exit path when `w1 = 2#32`. -/
private theorem tryBegin_done_at44 {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop} {tid : Tid} {E : CoPset} {γ : GName}
    {pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb0 rbC : MachineRegs} {r' : ExclRes}
    (halign : pc.toNat % 4 = 0) (hpC : PreservesCalleeRegs rb0 rbC)
    (hx1 : rbC.x1 = (2#32).zeroExtend 64) :
    iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rbC ∗
          exclMonAt tid r' ∗ (∃ v : α, onceDone γ v ∗ P v) ∗
          tryBeginK prog stop tid E γ Pre P rb0) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 11)) := by
  rw [← wpModeStop_div]
  have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w1_2_val (pc + BitVec.ofNat 64 (4 * 11)) rbC 2#32 hx1
  have hz : ps.z = true := by simpa using hps_z
  refine wpModeStop_seq 11 rfl halign hcmp ?_
  refine wpModeStop_pure_at 12 rfl halign
    (by simpa [MachineRegs.setPState, hz] using evalPure_beq_32 _ (rbC.setPState ps)) ?_
  rw [wpModeStop_div]
  refine wpStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 12) + 32#64 = pc + BitVec.ofNat 64 (4 * 20)) ?_
  exact tryBegin_done_tail halign (hpC.trans (preserves_setPState rbC ps))

/-- Shared `+44..+76` futex-wait sleep + branch-back helper when `w1 = v ≠ 2#32`. -/
private theorem tryBegin_futex_sleep {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre K : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    {rb0 rbC : MachineRegs} {v : BitVec 32}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hl : stateAddr.toNat % 4 = 0) (hva : stateAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N.mask ⊆ E) (hpC : PreservesCalleeRegs rb0 rbC)
    (hx1 : rbC.x1 = v.zeroExtend 64) (hne : v ≠ 2#32) (hx4 : rbC.x4 = stateAddr) :
    iprop(codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbC ∗ exclMonAt tid none ∗ K ∗
          ▷ (∀ rbL : MachineRegs, ⌜PreservesCalleeRegs rb0 rbL ∧ rbL.x4 = stateAddr⌝ -∗
            (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL -∗ exclMonAt tid none -∗ K -∗
            wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 10)))) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 11)) := by
  let Loop : MtIPropFor Extra :=
    iprop(∀ rbL : MachineRegs, ⌜PreservesCalleeRegs rb0 rbL ∧ rbL.x4 = stateAddr⌝ -∗
      (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL -∗ exclMonAt tid none -∗ K -∗
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 10)))
  change iprop(codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
               erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbC ∗ exclMonAt tid none ∗
               K ∗ ▷ Loop) ⊢ _
  have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w1_2_val (pc + BitVec.ofNat 64 (4 * 11)) rbC v hx1
  have hz : ps.z = false := by rw [hps_z]; exact beq_false_of_ne hne
  let rb1 := rbC.setPState ps
  let rb2 : MachineRegs := { rb1 with x0 := rb1.x4 }
  let rb3 : MachineRegs := { rb2 with x1 := 128#64 }
  let rb4 : MachineRegs := { rb3 with x2 := 1#64 }
  let rb5 : MachineRegs := { rb4 with x3 := 0#64 }
  let rb6 : MachineRegs := { rb5 with x8 := 98#64 }
  rw [← wpModeStop_div]
  refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
      regsOwnAt tid rbC ∗ (inv N.mask (onceCellInv γ stateAddr Pre P) ∗
        (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))) (by ac_rfl)).trans ?_
  refine wpModeStop_seq 11 rfl halign hcmp ?_
  refine wpModeStop_seq 12 rfl halign (by simpa [rb1, MachineRegs.setPState, hz] using evalPure_beq_32 _ rb1) ?_
  refine wpModeStop_seq 13 rfl halign (evalPure_add_x0_x4 _ rb1) ?_
  refine wpModeStop_seq 14 rfl halign (evalPure_movz_w1_128 _ rb2) ?_
  refine wpModeStop_seq 15 rfl halign (evalPure_movz_w2_1 _ rb3) ?_
  refine wpModeStop_seq 16 rfl halign (evalPure_movz_x3_0 _ rb4) ?_
  refine wpModeStop_seq 17 rfl halign (evalPure_movz_x8_98 _ rb5) ?_
  -- +72: svc #0 (FUTEX_WAIT_PRIVATE(stateAddr, 1, 0))
  rw [wpModeStop_div]
  refine wpStop_futex_wait_inv_lc (dq := .own 1) (rb := rb6) (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))
    hthreads (mod4_add_mul4 halign 18) (by rfl) (by simp [rb6, rb5, rb4, rb3, FUTEX_WAIT]) (by rfl)
    (by simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.setPState] using hx4) hl hva hsub
    ((codeWords_dup_trace 18 rfl rfl).trans (entails_of_eq (by ac_rfl)))
    (onceCellInv_ptsTo32 γ stateAddr Pre P) fun ret _ => ?_
  -- +76: b #-36 (-> +40), stripping ▷ from Loop!
  have hp7_raw : PreservesCalleeRegs rb0 { rb6 with x0 := ret } :=
    hpC.trans ((preserves_setPState rbC ps).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hx4_7_raw : ({ rb6 with x0 := ret } : MachineRegs).x4 = stateAddr := by
    simpa [rb6, rb5, rb4, rb3, rb2, rb1, MachineRegs.setPState] using hx4
  generalize ({ rb6 with x0 := ret } : MachineRegs) = rb7 at hp7_raw hx4_7_raw ⊢
  refine wpStop_congr_pc (pc_add_mul4_succ pc 18) ?_
  refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
      regsOwnAt tid rb7 ∗ ▷ Loop ∗ (exclMonAt tid none ∗ K ∗ (£ 1 : MtIPropFor Extra))))
    (by ac_rfl)).trans ?_
  refine wpStop_pure_later 19 rfl halign (evalPure_b_neg36 _ rb7) ?_
  refine wpStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 19) + (-36#64) = pc + BitVec.ofNat 64 (4 * 10)) ?_
  refine (pure_intro_sep_l' (And.intro hp7_raw hx4_7_raw)).trans ?_
  exact (entails_of_eq (Q := iprop((Loop ∗ ⌜PreservesCalleeRegs rb0 rb7 ∧ rb7.x4 = stateAddr⌝ ∗
      (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb7 ∗ exclMonAt tid none ∗ K) ∗
      (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans
    (sep_elim_left.trans (forall_wand5 rb7))

/-- Blocking wait loop at `+40` of `onceTryBeginWords` proved via Löb induction. -/
private theorem tryBegin_wait_loop {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb0 : MachineRegs}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hl : stateAddr.toNat % 4 = 0) (hva : stateAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N.mask ⊆ E) :
    iprop(codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace) ⊢
      ∀ rbL : MachineRegs, ⌜PreservesCalleeRegs rb0 rbL ∧ rbL.x4 = stateAddr⌝ -∗
        (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL -∗ exclMonAt tid none -∗
        tryBeginK prog stop tid E γ Pre P rb0 -∗
        wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 10)) := by
  let K := tryBeginK prog stop tid E γ Pre P rb0
  let Loop : MtIPropFor Extra :=
    iprop(∀ rbL : MachineRegs, ⌜PreservesCalleeRegs rb0 rbL ∧ rbL.x4 = stateAddr⌝ -∗
      (£ 1 : MtIPropFor Extra) -∗ regsOwnAt tid rbL -∗ exclMonAt tid none -∗ K -∗
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 10)))
  let C : MtIPropFor Extra :=
    iprop(codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace)
  change C ⊢ Loop
  suffices h : (iprop(emp) : MtIPropFor Extra) ⊢ iprop(C -∗ Loop) by
    exact (emp_sep.mpr.trans (sep_mono h .rfl)).trans wand_app1'
  refine mtU_loeb (P := iprop(C -∗ Loop)) (wand_intro ?_)
  have hIH : iprop(C ∗ ▷ (C -∗ Loop)) ⊢ iprop(▷ Loop) :=
    ((sep_mono later_intro .rfl).trans later_sep.mpr).trans (later_mono (sep_comm.mp.trans wand_app1'))
  refine (entails_of_eq (Q := iprop(C ∗ ▷ (C -∗ Loop))) (by ac_rfl)).trans
    ((sep_mono (dup_persistent (P := C)) .rfl).trans
      ((entails_of_eq (Q := iprop(C ∗ (C ∗ ▷ (C -∗ Loop)))) (by ac_rfl)).trans (sep_mono .rfl hIH))) |>.trans ?_
  refine forall_intro fun rbL => wand_intro (sep_comm.mp.trans (pure_sep_elim_l' fun ⟨hpL, hx4L⟩ =>
    wand_intro (wand_intro (wand_intro (wand_intro ?_)))))
  have heaL : rbL.readReg64 (.gpr 4#5) = stateAddr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx4L
  dsimp only [C]
  refine wpStop_step_inv_lc hsub (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
      erasedTrace ∗ regsOwnAt tid rbL ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))
    ((entails_of_eq (Q := iprop(inv N.mask (onceCellInv γ stateAddr Pre P) ∗
        (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
          regsOwnAt tid rbL ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))) (by ac_rfl)).trans
      ((sep_mono dup_persistent .rfl).trans (entails_of_eq (by ac_rfl)))) ?_
  have hsleep_branch : ∀ (v : BitVec 32) (G : MtIPropFor Extra),
      v ≠ 2#32 →
      (iprop(ptsTo32 stateAddr (.own 1) v ∗ G) ⊢ onceCellInv γ stateAddr Pre P) →
      iprop((ptsTo32 stateAddr (.own 1) v ∗ G) ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
        exclMonAt tid none ∗ K ∗ ▷ Loop) ⊢
        wpOneStepModeStop .div prog stop (wpStop prog stop) tid (E \ N.mask)
          (pc + BitVec.ofNat 64 (4 * 10))
          (fun tn => iprop(|={E \ N.mask, E \ N.mask}=>
            onceCellInv γ stateAddr Pre P ∗ threadContOf .div (wpStop prog stop) tid E tn)) := by
    intro v G hne hclose
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_ldar32 (dq := .own 1) (v := v) (mod4_add_mul4 halign 10)
        (by decide : Arm64.decode 0x88dffc81#32 = some (.ldarStlr .W32 true (.gpr 4#5) (.gpr 1#5)))
        (by decide) heaL hl)
      (R := iprop(G ∗ codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
        erasedTrace ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))
      ((entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          (ptsTo32 stateAddr (.own 1) v ∗ G ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
            regsOwnAt tid rbL ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))) (by ac_rfl)).trans
        ((codeWords_dup_trace 10 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) v ∗ G) ∗
        (codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗
          (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid (rbL.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64)) ∗
          exclMonAt tid none ∗ K ∗ ▷ Loop))) (by ac_rfl)).trans ?_
    exact sep_mono hclose (wpStop_congr_pc (pc_add_mul4_succ pc 10)
      (tryBegin_futex_sleep hthreads halign hl hva hsub (hpL.trans (preserves_writeReg_w1 rbL _))
        (writeReg_w1_x1 rbL v) hne (by rw [writeReg_w1_x4]; exact hx4L)))
  refine (sep_mono (entails_of_eq (by unfold onceCellInv; rfl)) .rfl).trans
    (sep_or_l_elim (hsleep_branch 0#32 _ (by decide) (onceCellInv_uninit γ stateAddr Pre P))
      (sep_or_l_elim (hsleep_branch 1#32 _ (by decide) (onceCellInv_init γ stateAddr Pre P)) ?_))
  -- State 2 (done): extract persistent ∃ v, onceDone γ v ∗ P v, exit via +44 -> +80!
  let Done : MtIPropFor Extra := iprop(∃ v : α, onceDone γ v ∗ P v)
  change iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ Done) ∗ codeWords pc onceTryBeginWords ∗
      inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ regsOwnAt tid rbL ∗
      exclMonAt tid none ∗ K ∗ ▷ Loop) ⊢ _
  refine (sep_mono (sep_mono .rfl (dup_persistent (P := Done))) .rfl).trans ?_
  refine wpOneStepModeStop_div_run_of_tot
    (wpOneStep_ldar32 (dq := .own 1) (v := 2#32) (mod4_add_mul4 halign 10)
      (by decide : Arm64.decode 0x88dffc81#32 = some (.ldarStlr .W32 true (.gpr 4#5) (.gpr 1#5)))
      (by decide) heaL hl)
    (R := iprop(Done ∗ Done ∗ codeWords pc onceTryBeginWords ∗
      inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ exclMonAt tid none ∗ K ∗ ▷ Loop))
    ((entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        (ptsTo32 stateAddr (.own 1) 2#32 ∗ Done ∗ Done ∗
          inv N.mask (onceCellInv γ stateAddr Pre P) ∗ regsOwnAt tid rbL ∗
          exclMonAt tid none ∗ K ∗ ▷ Loop))) (by ac_rfl)).trans
      ((codeWords_dup_trace 10 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
  refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
  let rb1 := rbL.writeReg .W32 (.gpr 1#5) ((2#32).zeroExtend 64)
  refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ Done) ∗
      ((codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb1 ∗ exclMonAt tid none ∗
        Done ∗ K) ∗ (inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra) ∗ ▷ Loop))))
    (by ac_rfl)).trans ?_
  exact sep_mono (onceCellInv_done γ stateAddr Pre P) (wpStop_congr_pc (pc_add_mul4_succ pc 10)
    (sep_elim_left.trans (tryBegin_done_at44 halign
      (hpL.trans (preserves_writeReg_w1 rbL _)) (writeReg_w1_x1 rbL 2#32))))

/-- Claim path at `+24: casal w1, w2, [x4]` of `onceTryBeginWords`:
    - Old `0`: transitions `0 → 1`, yields `onceInitTok γ ∗ Pre` with `x0 = 1`.
    - Old `1`: sleeps on `FUTEX_WAIT_PRIVATE` and enters `tryBegin_wait_loop`.
    - Old `2`: extracts persistent `∃ v, onceDone γ v ∗ P v` and returns `x0 = 0`. -/
private theorem tryBegin_claim_casal {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb0 rbC : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hl : stateAddr.toNat % 4 = 0) (hva : stateAddr.toNat + 4 ≤ USER_VA_LIMIT)
    (hsub : N.mask ⊆ E) (hpC : PreservesCalleeRegs rb0 rbC)
    (hx4 : rbC.x4 = stateAddr) (hx1 : rbC.x1.truncate 32 = 0#32) (hx2 : rbC.x2.truncate 32 = 1#32) :
    iprop(mtCpuLse ∗ codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
          erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗
          tryBeginK prog stop tid E γ Pre P rb0) ⊢
      wpStop prog stop tid E (pc + BitVec.ofNat 64 (4 * 6)) := by
  let K := tryBeginK prog stop tid E γ Pre P rb0
  change iprop(mtCpuLse ∗ codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
               erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K) ⊢ _
  have heaC : rbC.readReg64 (.gpr 4#5) = stateAddr := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx4
  have hrsC : (rbC.readReg64 (.gpr 1#5)).truncate 32 = 0#32 := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx1
  have hrtC : (rbC.readReg64 (.gpr 2#5)).truncate 32 = 1#32 := by
    simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx2
  refine wpStop_step_inv_lc hsub (I := onceCellInv γ stateAddr Pre P)
    (R := iprop(mtCpuLse ∗ codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
      erasedTrace ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K))
    ((entails_of_eq (Q := iprop(inv N.mask (onceCellInv γ stateAddr Pre P) ∗
        ((£ 1 : MtIPropFor Extra) ∗ mtCpuLse ∗ codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K))) (by ac_rfl)).trans
      ((sep_mono dup_persistent .rfl).trans (entails_of_eq (by ac_rfl)))) ?_
  refine (sep_mono (entails_of_eq (by unfold onceCellInv; rfl)) .rfl).trans
    (sep_or_l_elim ?_ (sep_or_l_elim ?_ ?_))
  · -- CASAL Branch 0: won 0 -> 1!
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_cas32 (old := 0#32) (rb := rbC) (r := r) (mod4_add_mul4 halign 6)
        (by decide : Arm64.decode 0x88e1fc82#32 = some (.cas .W32 true true (.gpr 1#5) (.gpr 4#5) (.gpr 2#5)))
        (by decide) heaC hl)
      (R := iprop(ownInG (A := OnceGhostUR α) γ .uninit ∗ Pre ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ K))
      ((entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          (mtCpuLse ∗ ptsTo32 stateAddr (.own 1) 0#32 ∗ ownInG (A := OnceGhostUR α) γ .uninit ∗ Pre ∗
            inv N.mask (onceCellInv γ stateAddr Pre P) ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K)))
        (by ac_rfl)).trans ((codeWords_dup_trace 6 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [hrsC, hrtC]; simp only [beq_self_eq_true, ↓reduceIte]
    have hupd : ownInG (Extra := Extra) (A := OnceGhostUR α) γ .uninit ⊢
        |={E \ N.mask, E \ N.mask}=>
          iprop(ownInG (A := OnceGhostUR α) γ .initInv ∗ onceInitTok (α := α) γ) := by
      unfold onceInitTok
      exact (ownInG_update_fupd (E \ N.mask) γ OnceGhostUR.claim_update).trans
        (Iris.fupd_mono (ownInG_split γ (OnceGhostUR.initInv (α := α)) OnceGhostUR.initTok))
    refine fupd_step hupd (R := iprop((£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid (rbC.writeReg .W32 (.gpr 1#5) ((0#32).zeroExtend 64)) ∗
        ptsTo32 stateAddr (.own 1) 1#32 ∗ exclMonAt tid none ∗ Pre ∗
        codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ K))
      (entails_of_eq (by ac_rfl)) ?_
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    let rb6 := rbC.writeReg .W32 (.gpr 1#5) ((0#32).zeroExtend 64)
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 1#32 ∗
        ownInG (A := OnceGhostUR α) γ .initInv) ∗
        (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          (onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none ∗ K ∗
            inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra))))) (by ac_rfl)).trans ?_
    refine sep_mono (onceCellInv_init γ stateAddr Pre P) (wpStop_congr_pc (pc_add_mul4_succ pc 6) ?_)
    -- +28: cbnz w1, #16 (not taken -> +32); +32: movz x0, #1; +36: ret
    rw [← wpModeStop_div]
    refine wpModeStop_seq 7 rfl halign
      (evalPure_cbnz_w1_16_zero _ rb6 (by rw [writeReg_w1_x1, trunc_zext_32])) ?_
    refine wpModeStop_seq 8 rfl halign (evalPure_movz_x0_1 _ rb6) ?_
    let rb7 : MachineRegs := { rb6 with x0 := 1#64 }
    have hp7 : PreservesCalleeRegs rb0 rb7 :=
      hpC.trans ((preserves_writeReg_w1 rbC ((0#32).zeroExtend 64)).trans
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : PreservesCalleeRegs rb6 rb7))
    refine wpModeStop_pure_at 9 rfl halign (evalPure_ret _ rb7) ?_
    rw [wpModeStop_div]; refine wpStop_congr_pc hp7.x30_eq ?_
    refine (pure_intro_sep_l' hp7).trans ((pure_intro_sep_l' (rfl : rb7.x0 = 1#64)).trans ?_)
    refine (entails_of_eq (Q := iprop((K ∗ ⌜PreservesCalleeRegs rb0 rb7⌝ ∗
        (⌜rb7.x0 = 1#64⌝ ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none) ∗ regsOwnAt tid rb7) ∗
        (codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    exact sep_elim_left.trans ((sep_mono .rfl (sep_mono .rfl (sep_mono
      (or_intro_l (Q := iprop(⌜rb7.x0 = 0#64⌝ ∗ (∃ v : α, onceDone γ v ∗ P v) ∗
        ∃ r' : ExclRes, exclMonAt tid r'))) .rfl))).trans (forall_wand3 rb7))
  · -- CASAL Branch 1: another thread is initializing (old = 1) -> sleep & loop!
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_cas32 (old := 1#32) (rb := rbC) (r := r) (mod4_add_mul4 halign 6)
        (by decide : Arm64.decode 0x88e1fc82#32 = some (.cas .W32 true true (.gpr 1#5) (.gpr 4#5) (.gpr 2#5)))
        (by decide) heaC hl)
      (R := iprop(ownInG (A := OnceGhostUR α) γ .initInv ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ K))
      ((entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          (mtCpuLse ∗ ptsTo32 stateAddr (.own 1) 1#32 ∗ ownInG (A := OnceGhostUR α) γ .initInv ∗
            inv N.mask (onceCellInv γ stateAddr Pre P) ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K)))
        (by ac_rfl)).trans ((codeWords_dup_trace 6 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [hrsC, hrtC]
    have hne10 : (1#32 == 0#32) = false := by decide
    simp only [hne10, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    let rb6 := rbC.writeReg .W32 (.gpr 1#5) ((1#32).zeroExtend 64)
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 1#32 ∗
        ownInG (A := OnceGhostUR α) γ .initInv) ∗
        (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          (inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra) ∗
            exclMonAt tid none ∗ K)))) (by ac_rfl)).trans ?_
    refine sep_mono (onceCellInv_init γ stateAddr Pre P) (wpStop_congr_pc (pc_add_mul4_succ pc 6) ?_)
    -- +28: cbnz w1, #16 (taken -> +44) -> sleep & wait loop
    rw [← wpModeStop_div]
    refine wpModeStop_pure_at 7 rfl halign
      (evalPure_cbnz_w1_16_nonzero _ rb6 (by rw [writeReg_w1_x1, trunc_zext_32]; decide)) ?_
    rw [wpModeStop_div]
    refine wpStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 7) + 16#64 = pc + BitVec.ofNat 64 (4 * 11)) ?_
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗
        ((£ 1 : MtIPropFor Extra) ∗ regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ K))) (by ac_rfl)).trans
      ((sep_mono dup_persistent (sep_mono dup_persistent (sep_mono dup_persistent .rfl))).trans ?_)
    refine (entails_of_eq (Q := iprop((codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ K) ∗
        (codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace)))
      (by ac_rfl)).trans ?_
    refine (sep_mono .rfl ((tryBegin_wait_loop (stop := stop) (tid := tid) (rb0 := rb0)
        hthreads halign hl hva hsub).trans later_intro)).trans ?_
    exact (entails_of_eq (by ac_rfl)).trans
      (tryBegin_futex_sleep (stop := stop) (tid := tid) (γ := γ) (Pre := Pre) (P := P) (K := K)
        hthreads halign hl hva hsub (hpC.trans (preserves_writeReg_w1 rbC _))
        (writeReg_w1_x1 rbC 1#32) (by decide) (by rw [writeReg_w1_x4]; exact hx4))
  · -- CASAL Branch 2: already initialized (old = 2) -> +44 -> +80!
    let Done : MtIPropFor Extra := iprop(∃ v : α, onceDone γ v ∗ P v)
    change iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ Done) ∗ mtCpuLse ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K) ⊢ _
    refine (sep_mono (sep_mono .rfl (dup_persistent (P := Done))) .rfl).trans ?_
    refine wpOneStepModeStop_div_run_of_tot
      (wpOneStep_cas32 (old := 2#32) (rb := rbC) (r := r) (mod4_add_mul4 halign 6)
        (by decide : Arm64.decode 0x88e1fc82#32 = some (.cas .W32 true true (.gpr 1#5) (.gpr 4#5) (.gpr 2#5)))
        (by decide) heaC hl)
      (R := iprop(Done ∗ Done ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ K))
      ((entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
          (mtCpuLse ∗ ptsTo32 stateAddr (.own 1) 2#32 ∗ Done ∗ Done ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
            regsOwnAt tid rbC ∗ exclMonAt tid r ∗ K))) (by ac_rfl)).trans
        ((codeWords_dup_trace 6 rfl rfl).trans (entails_of_eq (by ac_rfl)))) ?_
    rw [hrsC, hrtC]
    have hne20 : (2#32 == 0#32) = false := by decide
    simp only [hne20, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans ?_ Iris.fupd_intro; rw [threadContOf_runnable]
    let rb6 := rbC.writeReg .W32 (.gpr 1#5) ((2#32).zeroExtend 64)
    refine (entails_of_eq (Q := iprop((ptsTo32 stateAddr (.own 1) 2#32 ∗ Done) ∗
        (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb6 ∗
          (exclMonAt tid none ∗ Done ∗ K ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
            (£ 1 : MtIPropFor Extra))))) (by ac_rfl)).trans ?_
    refine sep_mono (onceCellInv_done γ stateAddr Pre P) (wpStop_congr_pc (pc_add_mul4_succ pc 6) ?_)
    -- +28: cbnz w1, #16 (taken -> +44) -> tryBegin_done_at44
    rw [← wpModeStop_div]
    refine wpModeStop_pure_at 7 rfl halign
      (evalPure_cbnz_w1_16_nonzero _ rb6 (by rw [writeReg_w1_x1, trunc_zext_32]; decide)) ?_
    rw [wpModeStop_div]
    refine wpStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 7) + 16#64 = pc + BitVec.ofNat 64 (4 * 11)) ?_
    refine (entails_of_eq (Q := iprop((codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid rb6 ∗ exclMonAt tid none ∗ Done ∗ K) ∗
        (inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    exact sep_elim_left.trans (tryBegin_done_at44 halign
      (hpC.trans (preserves_writeReg_w1 rbC _)) (writeReg_w1_x1 rbC 2#32))

/-- Full `.div`-mode specification of `onceTryBeginWords` supporting arbitrary non-timeless `Pre`
    and arbitrary persistent `P`:
    - Fast path (`LDAR`+`CMP #2`+`B.EQ`): returns `x0 = 0` with `∃ v, onceDone γ v ∗ P v`
      (zero RMWs, zero syscalls).
    - Claim path (`CASAL 0 → 1`): unique winner returns `x0 = 1` with `onceInitTok γ ∗ Pre`.
    - Wait path (`LDAR`+`CMP #2`+`FUTEX_WAIT_PRIVATE(stateAddr, 1, 0)`): blocks until initialized
      and returns `x0 = 0` with `∃ v, onceDone γ v ∗ P v`. -/
public theorem onceCell_tryBegin {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread) (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E) (hx0 : rb.x0 = stateAddr) :
    iprop(codeWords pc onceTryBeginWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
          regsOwnAt tid rb ∗ exclMonAt tid r ∗
          (∀ rb' : MachineRegs, ⌜PreservesCalleeRegs rb rb'⌝ -∗
            ((⌜rb'.x0 = 1#64⌝ ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none) ∨
             (⌜rb'.x0 = 0#64⌝ ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ ∃ r' : ExclRes, exclMonAt tid r')) -∗
            regsOwnAt tid rb' -∗ wpStop prog stop tid E rb.x30)) ⊢
      wpStop prog stop tid E pc := by
  let K := tryBeginK prog stop tid E γ Pre P rb
  change iprop(codeWords pc onceTryBeginWords ∗ isOnceCell N γ stateAddr Pre P ∗ erasedTrace ∗
               regsOwnAt tid rb ∗ exclMonAt tid r ∗ K) ⊢ _
  refine (entails_of_eq (Q := iprop(isOnceCell N γ stateAddr Pre P ∗
      (codeWords pc onceTryBeginWords ∗ erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ K)))
    (by ac_rfl)).trans (isOnceCell_elim_lse fun hl hva => ?_)
  rw [← wpModeStop_div]
  -- +0: ldar w1, [x0] (fast path load)
  refine (Entails.trans ?_ (onceCell_ldar_open (m := .div) (γ := γ) (Pre := Pre) (P := P)
      (word := 0x88dffc01#32) (rn := .gpr 0#5) (rt := .gpr 1#5)
      (R := iprop(mtCpuLse ∗ codeWords pc onceTryBeginWords ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
        erasedTrace ∗ exclMonAt tid r ∗ K)) halign
      (by decide : Arm64.decode 0x88dffc01#32 = some (.ldarStlr .W32 true (.gpr 0#5) (.gpr 1#5)))
      (by decide) (by simpa [MachineRegs.readReg64, MachineRegs.readGpr] using hx0) hl hsub ?_ ?_))
  · exact (sep_mono .rfl (sep_mono dup_persistent (codeWords_dup_trace 0 rfl
      (by bv_omega : pc = pc + BitVec.ofNat 64 (4 * 0))))).trans (entails_of_eq (by ac_rfl))
  · -- Fast path saw 0 or 1: proceed to claim path (+4..+24)
    intro v hv
    have hne : v ≠ 2#32 := by rcases hv with rfl | rfl <;> decide
    let rb1 := rb.writeReg .W32 (.gpr 1#5) (v.zeroExtend 64)
    have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w1_2_val (pc + BitVec.ofNat 64 (4 * 1)) rb1 v (writeReg_w1_x1 rb v)
    have hz : ps.z = false := by rw [hps_z]; exact beq_false_of_ne hne
    let rb2 := rb1.setPState ps
    let rb3 : MachineRegs := { rb2 with x4 := rb2.x0 }
    let rb4 : MachineRegs := { rb3 with x1 := 0#64 }
    let rb5 : MachineRegs := { rb4 with x2 := 1#64 }
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid rb1 ∗ (mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ exclMonAt tid r ∗ K)))
      (by ac_rfl)).trans ?_
    refine wpModeStop_seq 1 rfl halign hcmp ?_
    refine wpModeStop_seq 2 rfl halign (by simpa [rb2, MachineRegs.setPState, hz] using evalPure_beq_72 _ rb2) ?_
    rw [wpModeStop_div]
    refine wpStop_seq_lc 3 rfl halign (evalPure_add_x4_x0 _ rb2) ?_
    rw [← wpModeStop_div]
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid rb3 ∗ (mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗
          (£ 1 : MtIPropFor Extra) ∗ exclMonAt tid r ∗ K))) (by ac_rfl)).trans ?_
    refine wpModeStop_seq 4 rfl halign (evalPure_movz_w1_0 _ rb3) ?_
    refine wpModeStop_seq 5 rfl halign (evalPure_movz_w2_1 _ rb4) ?_
    rw [wpModeStop_div]
    have hp5 : PreservesCalleeRegs rb rb5 :=
      (preserves_writeReg_w1 rb (v.zeroExtend 64)).trans ((preserves_setPState rb1 ps).trans
        (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : PreservesCalleeRegs rb2 rb5))
    exact (entails_of_eq (Q := iprop(mtCpuLse ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ (£ 1 : MtIPropFor Extra) ∗
        regsOwnAt tid rb5 ∗ exclMonAt tid r ∗ K)) (by ac_rfl)).trans
      (tryBegin_claim_casal (rb0 := rb) (γ := γ) (Pre := Pre) (P := P) (r := r) hthreads halign hl
        hva hsub hp5 (by simpa [rb5, rb4, rb3, rb2, rb1, MachineRegs.setPState, writeReg_w1_x0] using hx0)
        (by simp [rb5, rb4]) (by simp [rb5]))
  · -- Fast path saw 2: strip ▷ on CMP step, jump to +80 (zero RMW, zero syscall!)
    rw [wpModeStop_div]
    let Done : MtIPropFor Extra := iprop(∃ v : α, onceDone γ v ∗ P v)
    let rb1 := rb.writeReg .W32 (.gpr 1#5) ((2#32).zeroExtend 64)
    have ⟨ps, hps_z, hcmp⟩ := evalPure_cmp_w1_2_val (pc + BitVec.ofNat 64 (4 * 1)) rb1 2#32 (writeReg_w1_x1 rb 2#32)
    have hz : ps.z = true := by simpa using hps_z
    change iprop(▷ Done ∗ regsOwnAt tid rb1 ∗ mtCpuLse ∗ codeWords pc onceTryBeginWords ∗
        inv N.mask (onceCellInv γ stateAddr Pre P) ∗ erasedTrace ∗ exclMonAt tid r ∗ K) ⊢ _
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid rb1 ∗ ▷ Done ∗
        (mtCpuLse ∗ exclMonAt tid r ∗ K ∗ inv N.mask (onceCellInv γ stateAddr Pre P)))) (by ac_rfl)).trans ?_
    refine wpStop_pure_later 1 rfl halign hcmp (wpStop_congr_pc (pc_add_mul4_succ pc 1) ?_)
    rw [← wpModeStop_div]
    refine (entails_of_eq (Q := iprop(codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid (rb1.setPState ps) ∗ (Done ∗ exclMonAt tid r ∗ K ∗
          mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    refine wpModeStop_pure_at 2 rfl halign
      (by simpa [MachineRegs.setPState, hz] using evalPure_beq_72 _ (rb1.setPState ps)) ?_
    rw [wpModeStop_div]
    refine wpStop_congr_pc (by bv_omega : pc + BitVec.ofNat 64 (4 * 2) + 72#64 = pc + BitVec.ofNat 64 (4 * 20)) ?_
    refine (entails_of_eq (Q := iprop((codeWords pc onceTryBeginWords ∗ erasedTrace ∗
        regsOwnAt tid (rb1.setPState ps) ∗ exclMonAt tid r ∗ Done ∗ K) ∗
        (mtCpuLse ∗ inv N.mask (onceCellInv γ stateAddr Pre P) ∗ (£ 1 : MtIPropFor Extra)))) (by ac_rfl)).trans ?_
    exact sep_elim_left.trans (tryBegin_done_tail halign
      ((preserves_writeReg_w1 rb _).trans (preserves_setPState rb1 ps)))

/-- Framed CPS corollary for `onceCell_tryBegin` (`.div` mode). -/
public theorem onceCell_tryBegin_frame {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {N : AtomSep.MtIris.Namespace} {E : CoPset} {γ : GName}
    {stateAddr pc : BitVec 64} {Pre Q F : MtIPropFor Extra} {P : α → MtIPropFor Extra}
    [∀ v, Persistent (P v)] {rb : MachineRegs} {r : ExclRes}
    (hthreads : prog.threading = .multiThread)
    (halign : pc.toNat % 4 = 0)
    (hsub : N.mask ⊆ E)
    (hx0 : rb.x0 = stateAddr)
    (hsplit : Q ⊢ iprop(codeWords pc onceTryBeginWords ∗ isOnceCell N γ stateAddr Pre P ∗
      erasedTrace ∗ regsOwnAt tid rb ∗ exclMonAt tid r ∗ F))
    (hwin : ∀ rb' : MachineRegs, PreservesCalleeRegs rb rb' → rb'.x0 = 1#64 →
      iprop(regsOwnAt tid rb' ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none ∗ F) ⊢
        wpStop prog stop tid E rb.x30)
    (hdone : ∀ (rb' : MachineRegs) (r' : ExclRes), PreservesCalleeRegs rb rb' → rb'.x0 = 0#64 →
      iprop(regsOwnAt tid rb' ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ exclMonAt tid r' ∗ F) ⊢
        wpStop prog stop tid E rb.x30) :
    Q ⊢ wpStop prog stop tid E pc := by
  refine hsplit.trans ((sep_mono .rfl (sep_mono .rfl (sep_mono .rfl (sep_mono .rfl
      (sep_mono .rfl ?_))))).trans (onceCell_tryBegin hthreads halign hsub hx0))
  refine forall_intro fun rb' => wand_intro (sep_comm.mp.trans (pure_sep_elim_l' fun hp =>
    wand_intro (wand_intro ?_)))
  refine (entails_of_eq (Q := iprop(
      ((⌜rb'.x0 = 1#64⌝ ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none) ∨
       (⌜rb'.x0 = 0#64⌝ ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ ∃ r' : ExclRes, exclMonAt tid r')) ∗
      (regsOwnAt tid rb' ∗ F))) (by ac_rfl)).trans (sep_or_l_elim ?_ ?_)
  · refine (entails_of_eq (Q := iprop(⌜rb'.x0 = 1#64⌝ ∗
        (regsOwnAt tid rb' ∗ onceInitTok (α := α) γ ∗ Pre ∗ exclMonAt tid none ∗ F)))
      (by ac_rfl)).trans (pure_sep_elim_l' fun hx0' => hwin rb' hp hx0')
  · refine (entails_of_eq (Q := iprop(⌜rb'.x0 = 0#64⌝ ∗
        ((∃ r' : ExclRes, exclMonAt tid r') ∗
          (regsOwnAt tid rb' ∗ (∃ v : α, onceDone γ v ∗ P v) ∗ F)))) (by ac_rfl)).trans
      (pure_sep_elim_l' fun hx0' => exists_elim_sep_l' fun r' =>
        (entails_of_eq (by ac_rfl)).trans (hdone rb' r' hp hx0'))

end OnceOps

end ProofLib.Arm64.Concurrent.Lib
