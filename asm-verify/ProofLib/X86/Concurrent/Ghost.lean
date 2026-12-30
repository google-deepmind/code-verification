/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Invariants

/-!
# High-Level Iris Ghost State, Protocol Invariants & Structured Memory (`ProofLib.X86.Concurrent.Ghost`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Arm64` imports).
- **Purpose**: Ergonomic Iris ghost-state assertions, code-independent concurrency protocol
  invariants, and structured memory helpers over `X86MtIPropFor Extra` (built purely on
  `Cameras`, `World`, and `Invariants`, independent of `Wp`):
  1. **User-camera helpers (`ownInG_*`) & fraction arithmetic** (`Qp.quarter`, `Qp.threeQuarters`).
  2. **Ghost-state combinators** over `InConstG Extra A`:
     - Exclusive values & tokens: `exclOwn`, `exclTok` (`exclTok_alloc`, `exclTok_excl`).
     - Fractional & half ghost variables: `ghostVar`, `ghostHalf` (`ghostVar_alloc`,
       `ghostVar_split`, `ghostVar_combine`, `ghostVar_agree`, `ghostVar_update`,
       `ghostVar_persist`).
     - One-shot state transitions: `oneShotPending`, `oneShotShot` (`oneShot_alloc`,
       `oneShot_shoot`, `oneShot_agree`, `oneShot_pending_shot_false`, `oneShot_pending_excl`).
     - Authoritative monotone counters: `monoNatAuth`, `monoNatLb` (`monoNat_alloc`,
       `monoNat_lb_get`, `monoNat_agree_le`, `monoNat_update`, `monoNat_persist`).
     - Authoritative additive counters / permit pools: `natAuth`, `natFrag` (`authNat_alloc`,
       `authNat_le`, `authNat_add`, `authNat_sub`, `authNat_split`, `authNat_combine`).
     - Authoritative disjoint sets: `setAuth`, `setElem` (`authSet_alloc`, `authSet_mem`,
       `authSet_excl`, `authSet_insert`, `authSet_delete`).
  3. **Code-independent concurrency protocol invariants**:
     - `ptsTo32_at_zero_or_one`, `SpinLockInv` + `spinLock_alloc`.
     - `LatchHandle`, `LatchProducer`, `LatchConsumer`, `LatchInv` + `latch_alloc`.
     - `OnceInv` + `once_alloc`, `WgInv` + `wg_alloc`, `BarrierInv` + `barrier_alloc`.
     - Pure tagged-pointer Treiber stack helpers: `treiberMaxOps`, `lfValidPtr`, `lfValidNode`,
       `lfPack`, `lfUnpackPtr`, `lfUnpackCnt`, `TreiberGhostUR`, `treiberAuth`, `treiberPermit`,
       `treiberCntLb`, `treiberHistObs`, `treiberPoolMem`, `treiberNodeLink`.
  4. **Structured memory helpers**:
     - Little-endian byte pair & agreement lemmas (`ptsToBytes_leBytes32_agree`,
       `ptsToBytes_leBytes64_agree`, `ptsToBytes_leBytes64_eq_pair`, `ptsToBytes_leBytes64_of_pair`,
       `ptsTo32_read_agree_eq`, `ptsTo64_read_agree_eq`).
     - `ptsToArray32`, `ptsToArray64` (`ptsToU64s`) with append, fractional split/combine,
       `Timeless`/`Persistent`, and indexed element focus/update lemmas.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace X86.Concurrent

open AtomSep (DiscreteVal)
open Iris Iris.BI Iris.OFE Iris.ORA Iris.UORA Iris.CMRA View

/-! ## 0. Private BI & `fupd` Chaining Helpers -/

private theorem uPred_eq_of_equiv {Extra : ExtraGF} {P Q : X86MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q; congr 1; funext n x; exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : ExtraGF} :
    Std.Associative (BIBase.sep (PROP := X86MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : ExtraGF} :
    Std.Commutative (BIBase.sep (PROP := X86MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : ExtraGF} {P Q : X86MtIPropFor Extra} (h : P = Q) :
    P ⊢ Q := by rw [h]

private theorem sep_pure_intro_l {Extra : ExtraGF} {φ : Prop} {P : X86MtIPropFor Extra}
    (hφ : φ) : P ⊢ iprop(⌜φ⌝ ∗ P) :=
  emp_sep.mpr.trans (sep_mono (pure_intro hφ) .rfl)

private theorem exists_elim_sep_l {Extra : ExtraGF} {α : Type}
    {Φ : α → X86MtIPropFor Extra} {P Q : X86MtIPropFor Extra}
    (h : ∀ x : α, iprop(Φ x ∗ P) ⊢ Q) : iprop((∃ x, Φ x) ∗ P) ⊢ Q :=
  wand_elim (exists_elim fun x => wand_intro (h x))

private theorem fupd_step {Extra : ExtraGF} {E1 E2 E3 : CoPset}
    {P A B R Q : X86MtIPropFor Extra}
    (hupd : A ⊢ |={E1, E2}=> B) (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E2, E3}=> Q) : P ⊢ |={E1, E3}=> Q :=
  hsplit.trans ((sep_mono hupd .rfl).trans (fupd_frame_r.trans (fupd_elim hcont)))

private theorem fupd_bupd_step {Extra : ExtraGF} {E1 E2 : CoPset}
    {P A B R Q : X86MtIPropFor Extra}
    (hupd : A ⊢ |==> B) (hsplit : P ⊢ iprop(A ∗ R))
    (hcont : iprop(B ∗ R) ⊢ |={E1, E2}=> Q) : P ⊢ |={E1, E2}=> Q :=
  fupd_step (hupd.trans (bupd_fupd (E := E1))) hsplit hcont

/-! ## 1. `ownInG` & Fraction Arithmetic Helpers -/

section OwnInGExtras

variable {Extra : ExtraGF} {A : Type} [Iris.UCMRA A] [InConstG Extra A]

theorem ownInG_update_2_split (γ : GName) {a1 a2 b1 b2 : A} (hupd : a1 • a2 ~~> b1 • b2) :
    iprop(ownInG (Extra := Extra) γ a1 ∗ ownInG γ a2) ⊢
      |==> iprop(ownInG γ b1 ∗ ownInG γ b2) := by
  rw [← ownInG_op, ← ownInG_op]; exact ownInG_update γ hupd

theorem ownInG_alloc_fupd (E : CoPset) {a : A} (hva : ✓ a) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, ownInG (Extra := Extra) γ a) :=
  (ownInG_alloc hva).trans (bupd_fupd (E := E))

theorem ownInG_update_fupd (E : CoPset) (γ : GName) {a b : A} (hupd : a ~~> b) :
    ownInG (Extra := Extra) γ a ⊢ |={E, E}=> ownInG γ b :=
  (ownInG_update γ hupd).trans (bupd_fupd (E := E))

theorem ownInG_dup (γ : GName) (a : A) [CoreId a] :
    ownInG (Extra := Extra) γ a ⊢ iprop(ownInG γ a ∗ ownInG γ a) :=
  persistent_sep_dup.mp

end OwnInGExtras

theorem dfrac_quarter_op_threeQuarters :
    (DFrac.own Qp.quarter • DFrac.own Qp.threeQuarters : DFrac) = DFrac.own 1 := by
  change DFrac.own (Qp.quarter + Qp.threeQuarters) = DFrac.own 1
  congr 1; apply Subtype.ext; change (1 / 4 : Rat) + (3 / 4 : Rat) = 1; grind

theorem dfrac_threeQuarters_op_invalid :
    ¬ ✓ (DFrac.own Qp.threeQuarters • DFrac.own Qp.threeQuarters : DFrac) := by
  intro hv
  have hle : (Qp.threeQuarters + Qp.threeQuarters).val ≤ 1 := hv
  change (3 / 4 : Rat) + (3 / 4 : Rat) ≤ 1 at hle; grind

/-! ## 2. Exclusive Value & Lock Tokens (`exclOwn`, `exclTok`) -/

/-- Exclusive ownership of a discrete ghost value `a : α` at ghost name `γ`. -/
def exclOwn {Extra : ExtraGF} {α : Type} [InConstG Extra (ExclUR α)]
    (γ : GName) (a : α) : X86MtIPropFor Extra :=
  ownInG (A := ExclUR α) γ (some (.excl ⟨a⟩))

/-- Exclusive unit token at ghost name `γ` (for lock ownership and one-time claims). -/
def exclTok {Extra : ExtraGF} [InConstG Extra ExclTokUR] (γ : GName) : X86MtIPropFor Extra :=
  exclOwn γ ()

section ExclLemmas
variable {Extra : ExtraGF}

instance instTimelessExclOwn {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a : α) :
    Timeless (exclOwn (Extra := Extra) γ a) := by unfold exclOwn; infer_instance
instance instTimelessExclTok [InConstG Extra ExclTokUR] (γ : GName) :
    Timeless (exclTok (Extra := Extra) γ) := by unfold exclTok; infer_instance

theorem exclOwn_alloc {α : Type} [InConstG Extra (ExclUR α)] (a : α) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, exclOwn (Extra := Extra) γ a) := by
  unfold exclOwn; exact ownInG_alloc (A := ExclUR α) (exclUR_valid a)

theorem exclOwn_alloc_fupd {α : Type} [InConstG Extra (ExclUR α)] (E : CoPset) (a : α) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, exclOwn (Extra := Extra) γ a) :=
  (exclOwn_alloc a).trans (bupd_fupd (E := E))

theorem exclOwn_excl {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a b : α) :
    iprop(exclOwn (Extra := Extra) γ a ∗ exclOwn γ b) ⊢ ⌜False⌝ := by
  unfold exclOwn; exact (ownInG_valid_2 γ _ _).trans (pure_mono (exclUR_op_invalid a b))

theorem exclOwn_update {α : Type} [InConstG Extra (ExclUR α)] (γ : GName) (a b : α) :
    exclOwn (Extra := Extra) γ a ⊢ |==> exclOwn γ b := by
  unfold exclOwn; exact ownInG_update γ (exclUR_update a b)

theorem exclTok_alloc [InConstG Extra ExclTokUR] :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ |==> iprop(∃ γ : GName, exclTok (Extra := Extra) γ) :=
  exclOwn_alloc ()

theorem exclTok_alloc_fupd [InConstG Extra ExclTokUR] (E : CoPset) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢ |={E, E}=> iprop(∃ γ : GName, exclTok (Extra := Extra) γ) :=
  exclOwn_alloc_fupd E ()

theorem exclTok_excl [InConstG Extra ExclTokUR] (γ : GName) :
    iprop(exclTok (Extra := Extra) γ ∗ exclTok γ) ⊢ ⌜False⌝ :=
  exclOwn_excl γ () ()

end ExclLemmas

/-! ## 3. Fractional & Half-Ownership Ghost Variables (`ghostVar`, `ghostHalf`) -/

/-- Fractional ghost variable ownership `γ ↪{dq} v`. -/
def ghostVar {Extra : ExtraGF} {α : Type} [InConstG Extra (GhostVarUR α)]
    (γ : GName) (dq : DFrac) (v : α) : X86MtIPropFor Extra :=
  ownInG (A := GhostVarUR α) γ (ghostVarVal dq v)

/-- Half-ownership ghost variable `γ ↪{1/2} v` (classic split between invariant and owner). -/
abbrev ghostHalf {Extra : ExtraGF} {α : Type} [InConstG Extra (GhostVarUR α)]
    (γ : GName) (v : α) : X86MtIPropFor Extra :=
  ghostVar γ (.own (Qp.half 1)) v

section GhostVarLemmas
variable {Extra : ExtraGF} {α : Type} [InConstG Extra (GhostVarUR α)]

instance instTimelessGhostVar (γ : GName) (dq : DFrac) (v : α) :
    Timeless (ghostVar (Extra := Extra) γ dq v) := by unfold ghostVar; infer_instance
instance instPersistentGhostVarDiscard (γ : GName) (v : α) :
    Persistent (ghostVar (Extra := Extra) γ .discard v) := by unfold ghostVar; infer_instance

theorem ghostVar_op (γ : GName) (dq1 dq2 : DFrac) (v : α) :
    ghostVar (Extra := Extra) γ (dq1 • dq2) v = iprop(ghostVar γ dq1 v ∗ ghostVar γ dq2 v) := by
  unfold ghostVar; rw [ghostVarUR_op, ownInG_op]

theorem ghostVar_split (γ : GName) (dq1 dq2 : DFrac) (v : α) :
    ghostVar (Extra := Extra) γ (dq1 • dq2) v ⊢ iprop(ghostVar γ dq1 v ∗ ghostVar γ dq2 v) := by
  rw [ghostVar_op]

theorem ghostVar_combine (γ : GName) (dq1 dq2 : DFrac) (v : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 v ∗ ghostVar γ dq2 v) ⊢ ghostVar γ (dq1 • dq2) v := by
  rw [ghostVar_op]

theorem ghostVar_alloc (v : α) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, ghostVar (Extra := Extra) γ (.own 1) v) := by
  unfold ghostVar; exact ownInG_alloc (A := GhostVarUR α) (ghostVarUR_valid DFrac.valid_own_one v)

theorem ghostVar_alloc_fupd (E : CoPset) (v : α) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, ghostVar (Extra := Extra) γ (.own 1) v) :=
  (ghostVar_alloc v).trans (bupd_fupd (E := E))

theorem ghostVar_valid_2 (γ : GName) (dq1 dq2 : DFrac) (v1 v2 : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 v1 ∗ ghostVar γ dq2 v2) ⊢
      ⌜✓ (dq1 • dq2) ∧ v1 = v2⌝ := by
  unfold ghostVar
  exact (ownInG_valid_2 γ _ _).trans (pure_mono (ghostVarUR_op_valid_iff dq1 dq2 v1 v2).mp)

theorem ghostVar_agree (γ : GName) (dq1 dq2 : DFrac) (v1 v2 : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 v1 ∗ ghostVar γ dq2 v2) ⊢ ⌜v1 = v2⌝ :=
  (ghostVar_valid_2 γ dq1 dq2 v1 v2).trans (pure_mono And.right)

theorem ghostVar_full_excl (γ : GName) (dq : DFrac) (v1 v2 : α) :
    iprop(ghostVar (Extra := Extra) γ (.own 1) v1 ∗ ghostVar γ dq v2) ⊢ ⌜False⌝ :=
  (ghostVar_valid_2 γ (.own 1) dq v1 v2).trans (pure_mono fun h => dfrac_own_one_op_invalid dq h.1)

theorem ghostVar_update (γ : GName) (v v' : α) :
    ghostVar (Extra := Extra) γ (.own 1) v ⊢ |==> ghostVar γ (.own 1) v' := by
  unfold ghostVar; exact ownInG_update γ (ghostVarUR_update v v')

theorem ghostVar_update_2 (γ : GName) {dq1 dq2 : DFrac} (hd : dq1 • dq2 = .own 1) (v1 v2 v' : α) :
    iprop(ghostVar (Extra := Extra) γ dq1 v1 ∗ ghostVar γ dq2 v2) ⊢
      |==> iprop(ghostVar γ dq1 v' ∗ ghostVar γ dq2 v') := by
  unfold ghostVar; exact ownInG_update_2_split γ (ghostVarUR_update_2 hd v1 v2 v')

theorem ghostVar_persist (γ : GName) (dq : DFrac) (v : α) :
    ghostVar (Extra := Extra) γ dq v ⊢ |==> ghostVar γ .discard v := by
  unfold ghostVar; exact ownInG_update γ (ghostVarUR_persist dq v)

theorem ghostHalf_split (γ : GName) (v : α) :
    ghostVar (Extra := Extra) γ (.own 1) v ⊢ iprop(ghostHalf γ v ∗ ghostHalf γ v) := by
  rw [← dfrac_half_op_half]; exact ghostVar_split γ _ _ v

theorem ghostHalf_combine (γ : GName) (v : α) :
    iprop(ghostHalf (Extra := Extra) γ v ∗ ghostHalf γ v) ⊢ ghostVar γ (.own 1) v := by
  rw [← dfrac_half_op_half]; exact ghostVar_combine γ _ _ v

theorem ghostHalf_alloc (v : α) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, ghostHalf (Extra := Extra) γ v ∗ ghostHalf γ v) :=
  (ghostVar_alloc v).trans (BIUpdate.mono (exists_mono fun γ => ghostHalf_split γ v))

theorem ghostHalf_agree (γ : GName) (v1 v2 : α) :
    iprop(ghostHalf (Extra := Extra) γ v1 ∗ ghostHalf γ v2) ⊢ ⌜v1 = v2⌝ :=
  ghostVar_agree γ _ _ v1 v2

theorem ghostHalf_update (γ : GName) (v1 v2 v' : α) :
    iprop(ghostHalf (Extra := Extra) γ v1 ∗ ghostHalf γ v2) ⊢
      |==> iprop(ghostHalf γ v' ∗ ghostHalf γ v') :=
  ghostVar_update_2 γ dfrac_half_op_half v1 v2 v'

end GhostVarLemmas

/-! ## 4. One-Shot State Transitions (`oneShotPending`, `oneShotShot`) -/

/-- Exclusive token witnessing that one-shot ghost cell `γ` has not yet been shot. -/
def oneShotPending {Extra : ExtraGF} {α : Type} [InConstG Extra (OneShotUR α)]
    (γ : GName) : X86MtIPropFor Extra :=
  ownInG (A := OneShotUR α) γ .pending

/-- Persistent witness that one-shot ghost cell `γ` was resolved to `v`. -/
def oneShotShot {Extra : ExtraGF} {α : Type} [InConstG Extra (OneShotUR α)]
    (γ : GName) (v : α) : X86MtIPropFor Extra :=
  ownInG (A := OneShotUR α) γ (.shot (toAgree ⟨v⟩))

section OneShotLemmas
variable {Extra : ExtraGF} {α : Type} [InConstG Extra (OneShotUR α)]

instance instTimelessOneShotPending (γ : GName) :
    Timeless (oneShotPending (Extra := Extra) (α := α) γ) := by
  unfold oneShotPending; infer_instance
instance instTimelessOneShotShot (γ : GName) (v : α) :
    Timeless (oneShotShot (Extra := Extra) γ v) := by unfold oneShotShot; infer_instance
instance instPersistentOneShotShot (γ : GName) (v : α) :
    Persistent (oneShotShot (Extra := Extra) γ v) := by unfold oneShotShot; infer_instance

theorem oneShot_alloc :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, oneShotPending (Extra := Extra) (α := α) γ) := by
  unfold oneShotPending; exact ownInG_alloc (A := OneShotUR α) OneShotUR.pending_valid

theorem oneShot_alloc_fupd (E : CoPset) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, oneShotPending (Extra := Extra) (α := α) γ) :=
  oneShot_alloc.trans (bupd_fupd (E := E))

theorem oneShot_shoot (γ : GName) (v : α) :
    oneShotPending (Extra := Extra) (α := α) γ ⊢ |==> oneShotShot γ v := by
  unfold oneShotPending oneShotShot; exact ownInG_update γ (OneShotUR.shoot_update v)

theorem oneShot_shoot_fupd (E : CoPset) (γ : GName) (v : α) :
    oneShotPending (Extra := Extra) (α := α) γ ⊢ |={E, E}=> oneShotShot γ v :=
  (oneShot_shoot γ v).trans (bupd_fupd (E := E))

theorem oneShot_agree (γ : GName) (v1 v2 : α) :
    iprop(oneShotShot (Extra := Extra) γ v1 ∗ oneShotShot γ v2) ⊢ ⌜v1 = v2⌝ := by
  unfold oneShotShot; exact (ownInG_valid_2 γ _ _).trans (pure_mono OneShotUR.shot_agree)

theorem oneShot_pending_shot_false (γ : GName) (v : α) :
    iprop(oneShotPending (Extra := Extra) (α := α) γ ∗ oneShotShot γ v) ⊢ ⌜False⌝ := by
  unfold oneShotPending oneShotShot
  exact (ownInG_valid_2 γ _ _).trans (pure_mono (OneShotUR.pending_shot_invalid v))

theorem oneShot_pending_excl (γ : GName) :
    iprop(oneShotPending (Extra := Extra) (α := α) γ ∗ oneShotPending (α := α) γ) ⊢ ⌜False⌝ := by
  unfold oneShotPending
  exact (ownInG_valid_2 γ _ _).trans (pure_mono OneShotUR.pending_op_invalid)

end OneShotLemmas

/-! ## 5. Authoritative Monotone Counter (`monoNatAuth`, `monoNatLb`) -/

/-- Authoritative monotone counter ownership `●MN{dq} n`. -/
def monoNatAuth {Extra : ExtraGF} [InConstG Extra MonoNatUR]
    (γ : GName) (dq : DFrac) (n : Nat) : X86MtIPropFor Extra :=
  ownInG (A := MonoNatUR) γ (Iris.MonoNat.auth dq ⟨n⟩)

/-- Persistent monotone lower-bound witness `◯MN n`. -/
def monoNatLb {Extra : ExtraGF} [InConstG Extra MonoNatUR]
    (γ : GName) (n : Nat) : X86MtIPropFor Extra :=
  ownInG (A := MonoNatUR) γ (Iris.MonoNat.lb ⟨n⟩)

section MonoNatLemmas
variable {Extra : ExtraGF} [InConstG Extra MonoNatUR]

instance instTimelessMonoNatAuth (γ : GName) (dq : DFrac) (n : Nat) :
    Timeless (monoNatAuth (Extra := Extra) γ dq n) := by unfold monoNatAuth; infer_instance
instance instTimelessMonoNatLb (γ : GName) (n : Nat) :
    Timeless (monoNatLb (Extra := Extra) γ n) := by unfold monoNatLb; infer_instance
instance instPersistentMonoNatLb (γ : GName) (n : Nat) :
    Persistent (monoNatLb (Extra := Extra) γ n) := by unfold monoNatLb; infer_instance
instance instPersistentMonoNatAuthDiscard (γ : GName) (n : Nat) :
    Persistent (monoNatAuth (Extra := Extra) γ .discard n) := by
  unfold monoNatAuth; infer_instance

theorem monoNat_alloc (n : Nat) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, monoNatAuth (Extra := Extra) γ (.own 1) n) := by
  unfold monoNatAuth
  exact ownInG_alloc (A := MonoNatUR) ((monoNatUR_auth_valid (.own 1) n).mpr DFrac.valid_own_one)

theorem monoNat_alloc_fupd (E : CoPset) (n : Nat) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, monoNatAuth (Extra := Extra) γ (.own 1) n) :=
  (monoNat_alloc n).trans (bupd_fupd (E := E))

theorem monoNat_auth_op (γ : GName) (dq1 dq2 : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ (dq1 • dq2) n =
      iprop(monoNatAuth γ dq1 n ∗ monoNatAuth γ dq2 n) := by
  unfold monoNatAuth; rw [monoNatUR_auth_op, ownInG_op]

theorem monoNat_auth_agree (γ : GName) (dq1 dq2 : DFrac) (n1 n2 : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq1 n1 ∗ monoNatAuth γ dq2 n2) ⊢ ⌜n1 = n2⌝ := by
  unfold monoNatAuth
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ((monoNatUR_auth_op_valid dq1 dq2 n1 n2).mp hv).2)

theorem monoNat_lb_get (γ : GName) (dq : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ dq n ⊢ iprop(monoNatAuth γ dq n ∗ monoNatLb γ n) := by
  unfold monoNatAuth monoNatLb; rw [← ownInG_op, ← Iris.MonoNat.auth_lb_op]

theorem monoNat_lb_le (γ : GName) {m n : Nat} (h : m ≤ n) :
    monoNatLb (Extra := Extra) γ n ⊢ monoNatLb γ m := by
  unfold monoNatLb; rw [Iris.MonoNat.lb_op_le_l ⟨n⟩ ⟨m⟩ h, ownInG_op]; exact sep_elim_left

theorem monoNat_agree_le (γ : GName) (dq : DFrac) (n m : Nat) :
    iprop(monoNatAuth (Extra := Extra) γ dq n ∗ monoNatLb γ m) ⊢ ⌜m ≤ n⌝ := by
  unfold monoNatAuth monoNatLb
  exact (ownInG_valid_2 γ _ _).trans (pure_mono fun hv => ((monoNatUR_both_valid dq n m).mp hv).2)

theorem monoNat_update (γ : GName) {n n' : Nat} (h : n ≤ n') :
    monoNatAuth (Extra := Extra) γ (.own 1) n ⊢ |==> monoNatAuth γ (.own 1) n' := by
  unfold monoNatAuth; exact ownInG_update γ (monoNatUR_update h)

theorem monoNat_persist (γ : GName) (dq : DFrac) (n : Nat) :
    monoNatAuth (Extra := Extra) γ dq n ⊢ |==> monoNatAuth γ .discard n := by
  unfold monoNatAuth; exact ownInG_update γ (monoNatUR_persist dq n)

end MonoNatLemmas

/-! ## 6. Authoritative Additive Counter / Permit Pool (`natAuth`, `natFrag`) -/

/-- Authoritative total `n` of an additive ghost counter / permit pool (`AuthNatUR`). -/
def natAuth {Extra : ExtraGF} [InConstG Extra AuthNatUR] (γ : GName) (n : Nat) :
    X86MtIPropFor Extra :=
  ownInG (A := AuthNatUR) γ (authNatAuth n)

/-- Additive fragment `k` of a ghost counter / permit pool (`AuthNatUR`). -/
def natFrag {Extra : ExtraGF} [InConstG Extra AuthNatUR] (γ : GName) (k : Nat) :
    X86MtIPropFor Extra :=
  ownInG (A := AuthNatUR) γ (authNatFrag k)

section AuthNatLemmas
variable {Extra : ExtraGF} [InConstG Extra AuthNatUR]

instance instTimelessNatAuth (γ : GName) (n : Nat) :
    Timeless (natAuth (Extra := Extra) γ n) := by unfold natAuth; infer_instance
instance instTimelessNatFrag (γ : GName) (k : Nat) :
    Timeless (natFrag (Extra := Extra) γ k) := by unfold natFrag; infer_instance

theorem authNat_zero (γ : GName) :
    natFrag (Extra := Extra) γ 0 = (iprop(emp) : X86MtIPropFor Extra) := by
  unfold natFrag authNatFrag; rw [lcFrag_zero, ownInG_unit]

theorem authNat_op (γ : GName) (a b : Nat) :
    natFrag (Extra := Extra) γ (a + b) = iprop(natFrag γ a ∗ natFrag γ b) := by
  unfold natFrag authNatFrag; rw [lcFrag_op, ownInG_op]

theorem authNat_split (γ : GName) (a b : Nat) :
    natFrag (Extra := Extra) γ (a + b) ⊢ iprop(natFrag γ a ∗ natFrag γ b) := by rw [authNat_op]

theorem authNat_combine (γ : GName) (a b : Nat) :
    iprop(natFrag (Extra := Extra) γ a ∗ natFrag γ b) ⊢ natFrag γ (a + b) := by rw [authNat_op]

theorem authNat_alloc (n : Nat) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, natAuth (Extra := Extra) γ n ∗ natFrag γ n) := by
  have hv : ✓ (authNatAuth n • authNatFrag n) := (authNat_valid_iff n n).mpr (Nat.le_refl n)
  refine (ownInG_alloc (A := AuthNatUR) hv).trans (BIUpdate.mono (exists_mono fun γ => ?_))
  unfold natAuth natFrag; rw [ownInG_op]

theorem authNat_alloc_fupd (E : CoPset) (n : Nat) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, natAuth (Extra := Extra) γ n ∗ natFrag γ n) :=
  (authNat_alloc n).trans (bupd_fupd (E := E))

theorem authNat_le (γ : GName) (n k : Nat) :
    iprop(natAuth (Extra := Extra) γ n ∗ natFrag γ k) ⊢ ⌜k ≤ n⌝ := by
  unfold natAuth natFrag
  exact (ownInG_valid_2 γ _ _).trans (pure_mono (authNat_valid_iff n k).mp)

theorem authNat_add (γ : GName) (n k : Nat) :
    natAuth (Extra := Extra) γ n ⊢ |==> iprop(natAuth γ (n + k) ∗ natFrag γ k) := by
  unfold natAuth natFrag; rw [← ownInG_op]; exact ownInG_update γ (authNat_add_update n k)

theorem authNat_sub (γ : GName) (n k : Nat) :
    iprop(natAuth (Extra := Extra) γ (n + k) ∗ natFrag γ k) ⊢ |==> natAuth γ n := by
  unfold natAuth natFrag; exact ownInG_update_2 γ (authNat_sub_update n k)

end AuthNatLemmas

/-! ## 7. Authoritative Disjoint Sets (`setAuth`, `setElem`) -/

/-- Authoritative ownership of a predicate set `s : α → Prop` (`AuthSetUR α`). -/
def setAuth {Extra : ExtraGF} {α : Type} [InConstG Extra (AuthSetUR α)]
    (γ : GName) (s : α → Prop) : X86MtIPropFor Extra :=
  ownInG (A := AuthSetUR α) γ (authSetAuth s)

/-- Exclusive ownership of a single element `x : α` inside `setAuth γ s`. -/
def setElem {Extra : ExtraGF} {α : Type} [DecidableEq α] [InConstG Extra (AuthSetUR α)]
    (γ : GName) (x : α) : X86MtIPropFor Extra :=
  ownInG (A := AuthSetUR α) γ (authSetElem x)

section AuthSetLemmas
variable {Extra : ExtraGF} {α : Type} [InConstG Extra (AuthSetUR α)]

instance instTimelessSetAuth (γ : GName) (s : α → Prop) :
    Timeless (setAuth (Extra := Extra) γ s) := by unfold setAuth; infer_instance
instance instTimelessSetElem [DecidableEq α] (γ : GName) (x : α) :
    Timeless (setElem (Extra := Extra) γ x) := by unfold setElem; infer_instance

theorem authSet_congr (γ : GName) {s1 s2 : α → Prop} (h : ∀ x, s1 x ↔ s2 x) :
    setAuth (Extra := Extra) γ s1 = setAuth γ s2 := by
  have heq : s1 = s2 := funext fun x => propext (h x); rw [heq]

theorem authSet_alloc (s : α → Prop) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |==> iprop(∃ γ : GName, setAuth (Extra := Extra) γ s) := by
  unfold setAuth; exact ownInG_alloc (A := AuthSetUR α) (authSet_auth_valid s)

theorem authSet_alloc_fupd (E : CoPset) (s : α → Prop) :
    (iprop(emp) : X86MtIPropFor Extra) ⊢
      |={E, E}=> iprop(∃ γ : GName, setAuth (Extra := Extra) γ s) :=
  (authSet_alloc s).trans (bupd_fupd (E := E))

theorem authSet_mem [DecidableEq α] (γ : GName) (s : α → Prop) (x : α) :
    iprop(setAuth (Extra := Extra) γ s ∗ setElem γ x) ⊢ ⌜s x⌝ := by
  unfold setAuth setElem; exact (ownInG_valid_2 γ _ _).trans (pure_mono authSet_elem_mem)

theorem authSet_excl [DecidableEq α] (γ : GName) (x : α) :
    iprop(setElem (Extra := Extra) γ x ∗ setElem γ x) ⊢ ⌜False⌝ := by
  unfold setElem; exact (ownInG_valid_2 γ _ _).trans (pure_mono (authSet_elem_exclusive x))

theorem authSet_insert [DecidableEq α] (γ : GName) {s : α → Prop} {x : α} (hfresh : ¬ s x) :
    setAuth (Extra := Extra) γ s ⊢
      |==> iprop(setAuth γ (fun y => s y ∨ y = x) ∗ setElem γ x) := by
  unfold setAuth setElem; rw [← ownInG_op]; exact ownInG_update γ (authSet_insert_update hfresh)

theorem authSet_delete [DecidableEq α] (γ : GName) (s : α → Prop) (x : α) :
    iprop(setAuth (Extra := Extra) γ s ∗ setElem γ x) ⊢
      |==> setAuth γ (fun y => s y ∧ y ≠ x) := by
  unfold setAuth setElem; exact ownInG_update_2 γ (authSet_delete_update s x)

end AuthSetLemmas

/-! ## 8. Code-Independent Concurrency Protocol Invariants -/

/-! ### 8a. 32-Bit Spinlock / Mutex (`ptsTo32_at_zero_or_one`, `SpinLockInv`) -/

/-- Exclusive 32-bit lock-word ownership constrained to `{0#32, 1#32}` (`false ↦ 0`, `true ↦ 1`). -/
def ptsTo32_at_zero_or_one {Extra : ExtraGF} (addr : BitVec 64) (b : Bool) : X86MtIPropFor Extra :=
  ptsTo32 addr (.own 1) (if b then 1#32 else 0#32)

instance instTimelessPtsTo32ZeroOrOne {Extra : ExtraGF} (addr : BitVec 64) (b : Bool) :
    Timeless (ptsTo32_at_zero_or_one (Extra := Extra) addr b) := by
  unfold ptsTo32_at_zero_or_one; infer_instance

theorem ptsTo32_at_zero_or_one_false {Extra : ExtraGF} (addr : BitVec 64) :
    ptsTo32_at_zero_or_one (Extra := Extra) addr false = ptsTo32 addr (.own 1) 0#32 := by rfl

theorem ptsTo32_at_zero_or_one_true {Extra : ExtraGF} (addr : BitVec 64) :
    ptsTo32_at_zero_or_one (Extra := Extra) addr true = ptsTo32 addr (.own 1) 1#32 := by rfl

/-- Code-independent 32-bit spinlock / mutex invariant body at `lockAddr` protecting `R`:
    `0#32` (`false`) owns `R`, while `1#32` (`true`) means the lock is held and owns `emp`. -/
def SpinLockInv {Extra : ExtraGF} (lockAddr : BitVec 64) (R : X86MtIPropFor Extra) :
    X86MtIPropFor Extra :=
  iprop(∃ b : Bool, ptsTo32 lockAddr (.own 1) (if b then 1#32 else 0#32) ∗
    if b then emp else R)

instance instTimelessSpinLockInv {Extra : ExtraGF} (lockAddr : BitVec 64) (R : X86MtIPropFor Extra)
    [Timeless R] : Timeless (SpinLockInv (Extra := Extra) lockAddr R) := by
  unfold SpinLockInv
  haveI : ∀ b : Bool, Timeless (iprop(ptsTo32 (Extra := Extra) lockAddr (.own 1)
      (if b then 1#32 else 0#32) ∗ if b then emp else R)) := fun b => by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  infer_instance

theorem spinLockInv_unlocked {Extra : ExtraGF} (lockAddr : BitVec 64) (R : X86MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) lockAddr (.own 1) 0#32 ∗ R) ⊢ SpinLockInv lockAddr R :=
  exists_intro (Ψ := fun b : Bool =>
    iprop(ptsTo32 lockAddr (.own 1) (if b then 1#32 else 0#32) ∗ if b then emp else R)) false

theorem spinLockInv_locked {Extra : ExtraGF} (lockAddr : BitVec 64) (R : X86MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) lockAddr (.own 1) 1#32 ⊢ SpinLockInv lockAddr R :=
  sep_emp.mpr.trans (exists_intro (Ψ := fun b : Bool =>
    iprop(ptsTo32 lockAddr (.own 1) (if b then 1#32 else 0#32) ∗ if b then emp else R)) true)

/-- Allocate `inv N (SpinLockInv lockAddr R)` from an unlocked lock word and initial resource `R`. -/
theorem spinLock_alloc {Extra : ExtraGF} (N : Namespace) (E : CoPset)
    (lockAddr : BitVec 64) (R : X86MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) lockAddr (.own 1) 0#32 ∗ R) ⊢
      |={E, E}=> inv N (SpinLockInv lockAddr R) :=
  (spinLockInv_unlocked lockAddr R).trans (inv_alloc_now N E (SpinLockInv lockAddr R))

/-! ### 8b. One-Shot Futex Latch (`LatchHandle`, `LatchProducer`, `LatchConsumer`, `LatchInv`) -/

/-- Ghost-name pair backing a one-shot release/acquire latch:
    `os` prevents duplicate signals; `claim` is exchanged once for payload `R`. -/
structure LatchHandle where
  os : GName
  claim : GName

/-- Exclusive one-shot producer token permitting a single signal transition. -/
def LatchProducer {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)] (γ : LatchHandle) :
    X86MtIPropFor Extra :=
  oneShotPending (α := Unit) γ.os

/-- Exclusive one-shot consumer token exchanged for `R` once the latch is signaled. -/
def LatchConsumer {Extra : ExtraGF} [InConstG Extra ExclTokUR] (γ : LatchHandle) :
    X86MtIPropFor Extra :=
  exclTok γ.claim

instance instTimelessLatchProducer {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)]
    (γ : LatchHandle) : Timeless (LatchProducer (Extra := Extra) γ) := by
  unfold LatchProducer; infer_instance
instance instTimelessLatchConsumer {Extra : ExtraGF} [InConstG Extra ExclTokUR]
    (γ : LatchHandle) : Timeless (LatchConsumer (Extra := Extra) γ) := by
  unfold LatchConsumer; infer_instance

/-- Code-independent one-shot latch invariant body at 32-bit `flag` transferring `R`. -/
def LatchInv {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (γ : LatchHandle) (flag : BitVec 64) (R : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(ptsTo32 flag (.own 1) 0#32 ∨
    (∃ v : BitVec 32, ⌜v ≠ 0#32⌝ ∗ ptsTo32 flag (.own 1) v ∗
      oneShotShot γ.os () ∗ (R ∨ exclTok γ.claim)))

instance instTimelessLatchInv {Extra : ExtraGF}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (γ : LatchHandle) (flag : BitVec 64) (R : X86MtIPropFor Extra) [Timeless R] :
    Timeless (LatchInv (Extra := Extra) γ flag R) := by unfold LatchInv; infer_instance

/-- Allocate `inv N (LatchInv γ flag R)` alongside exclusive `LatchProducer γ` and `LatchConsumer γ`. -/
theorem latch_alloc {Extra : ExtraGF}
    [InConstG Extra (OneShotUR Unit)] [InConstG Extra ExclTokUR]
    (N : Namespace) (E : CoPset) (flag : BitVec 64) (R : X86MtIPropFor Extra) :
    ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢
      |={E, E}=> iprop(∃ γ : LatchHandle,
        inv N (LatchInv γ flag R) ∗ LatchProducer γ ∗ LatchConsumer γ) := by
  refine fupd_bupd_step (oneShot_alloc (Extra := Extra) (α := Unit))
    (R := ptsTo32 flag (.own 1) 0#32) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γ_os => ?_
  refine fupd_bupd_step (exclTok_alloc (Extra := Extra))
    (R := iprop(oneShotPending (α := Unit) γ_os ∗ ptsTo32 flag (.own 1) 0#32)) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γ_claim => ?_
  let γ : LatchHandle := ⟨γ_os, γ_claim⟩
  have hbody : ptsTo32 (Extra := Extra) flag (.own 1) 0#32 ⊢ LatchInv γ flag R := or_intro_l
  refine fupd_step (hbody.trans (inv_alloc_now N E (LatchInv γ flag R)))
    (R := iprop(LatchProducer γ ∗ LatchConsumer γ))
    (by unfold LatchProducer LatchConsumer; exact entails_of_eq (by ac_rfl)) ?_
  exact (exists_intro (Ψ := fun h : LatchHandle =>
    iprop(inv N (LatchInv h flag R) ∗ LatchProducer h ∗ LatchConsumer h)) γ).trans fupd_intro

/-! ### 8c. One-Time Initialization (`OnceInv`), WaitGroup (`WgInv`), & Barrier (`BarrierInv`) -/

/-- Three-state `once` invariant body (`0#32` = uninit holding `RInit`, `1#32` = running,
    `2#32` = complete holding persistent `P` and `oneShotShot γ ()`). -/
def OnceInv {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)]
    (γ : GName) (addr : BitVec 64) (RInit P : X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop((ptsTo32 addr (.own 1) 0#32 ∗ RInit ∗ oneShotPending (α := Unit) γ) ∨
        ptsTo32 addr (.own 1) 1#32 ∨
        (ptsTo32 addr (.own 1) 2#32 ∗ oneShotShot γ () ∗ P))

instance instTimelessOnceInv {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)]
    (γ : GName) (addr : BitVec 64) (RInit P : X86MtIPropFor Extra) [Timeless RInit] [Timeless P] :
    Timeless (OnceInv (Extra := Extra) γ addr RInit P) := by unfold OnceInv; infer_instance

/-- Allocate `inv N (OnceInv γ addr RInit P)` from an uninitialized word `0#32` and `RInit`. -/
theorem once_alloc {Extra : ExtraGF} [InConstG Extra (OneShotUR Unit)]
    (N : Namespace) (E : CoPset) (addr : BitVec 64) (RInit P : X86MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) 0#32 ∗ RInit) ⊢
      |={E, E}=> iprop(∃ γ : GName, inv N (OnceInv γ addr RInit P)) := by
  refine fupd_bupd_step (oneShot_alloc (Extra := Extra) (α := Unit))
    (R := iprop(ptsTo32 addr (.own 1) 0#32 ∗ RInit)) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γ => ?_
  have hbody : iprop(oneShotPending (Extra := Extra) (α := Unit) γ ∗
      ptsTo32 addr (.own 1) 0#32 ∗ RInit) ⊢ OnceInv γ addr RInit P :=
    (entails_of_eq (by ac_rfl)).trans or_intro_l
  exact (hbody.trans (inv_alloc_now N E (OnceInv γ addr RInit P))).trans
    (fupd_mono (exists_intro (Ψ := fun g => inv N (OnceInv g addr RInit P)) γ))

/-- WaitGroup invariant body at 32-bit counter `addr`: couples machine counter `k` to
    authoritative count `natAuth γ k` and remaining-count resource `R k`. -/
def WgInv {Extra : ExtraGF} [InConstG Extra AuthNatUR]
    (γ : GName) (addr : BitVec 64) (R : Nat → X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(∃ k : Nat, ⌜k < 2 ^ 31⌝ ∗ ptsTo32 addr (.own 1) (BitVec.ofNat 32 k) ∗
    natAuth γ k ∗ R k)

instance instTimelessWgInv {Extra : ExtraGF} [InConstG Extra AuthNatUR]
    (γ : GName) (addr : BitVec 64) (R : Nat → X86MtIPropFor Extra) [∀ k, Timeless (R k)] :
    Timeless (WgInv (Extra := Extra) γ addr R) := by unfold WgInv; infer_instance

/-- Allocate `inv N (WgInv γ addr R)` and `natFrag γ k` from initial count `k < 2 ^ 31` and `R k`. -/
theorem wg_alloc {Extra : ExtraGF} [InConstG Extra AuthNatUR]
    (N : Namespace) (E : CoPset) (addr : BitVec 64) (R : Nat → X86MtIPropFor Extra)
    {k : Nat} (hk : k < 2 ^ 31) :
    iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 k) ∗ R k) ⊢
      |={E, E}=> iprop(∃ γ : GName, inv N (WgInv γ addr R) ∗ natFrag γ k) := by
  refine fupd_bupd_step (authNat_alloc (Extra := Extra) k)
    (R := iprop(ptsTo32 addr (.own 1) (BitVec.ofNat 32 k) ∗ R k)) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γ => ?_
  have hbody : iprop(ptsTo32 (Extra := Extra) addr (.own 1) (BitVec.ofNat 32 k) ∗
      natAuth γ k ∗ R k) ⊢ WgInv γ addr R :=
    (sep_pure_intro_l hk).trans (exists_intro (Ψ := fun j : Nat =>
      iprop(⌜j < 2 ^ 31⌝ ∗ ptsTo32 addr (.own 1) (BitVec.ofNat 32 j) ∗ natAuth γ j ∗ R j)) k)
  refine fupd_step (hbody.trans (inv_alloc_now N E (WgInv γ addr R)))
    (R := natFrag γ k) (entails_of_eq (by ac_rfl)) ?_
  exact (exists_intro (Ψ := fun g => iprop(inv N (WgInv g addr R) ∗ natFrag g k)) γ).trans fupd_intro

/-- Multi-generation `n`-thread barrier invariant body at `(countAddr, genAddr)`: couples
    generation `gen` (`MonoNatUR`) and in-phase arrival count `arr < n` (`AuthNatUR`) with
    phase resource `PhaseRes gen arr`. -/
def BarrierInv {Extra : ExtraGF} [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (γGen γArr : GName) (countAddr genAddr : BitVec 64) (n : Nat)
    (PhaseRes : Nat → Nat → X86MtIPropFor Extra) : X86MtIPropFor Extra :=
  iprop(∃ gen : Nat, ∃ arr : Nat, ⌜arr < n ∧ n < 2 ^ 31 ∧ gen < 2 ^ 31⌝ ∗
    ptsTo32 countAddr (.own 1) (BitVec.ofNat 32 arr) ∗
    ptsTo32 genAddr (.own 1) (BitVec.ofNat 32 gen) ∗
    monoNatAuth γGen (.own 1) gen ∗ natAuth γArr arr ∗ PhaseRes gen arr)

instance instTimelessBarrierInv {Extra : ExtraGF} [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (γGen γArr : GName) (countAddr genAddr : BitVec 64) (n : Nat)
    (PhaseRes : Nat → Nat → X86MtIPropFor Extra) [∀ g a, Timeless (PhaseRes g a)] :
    Timeless (BarrierInv (Extra := Extra) γGen γArr countAddr genAddr n PhaseRes) := by
  unfold BarrierInv; infer_instance

/-- Allocate `inv N (BarrierInv γGen γArr countAddr genAddr n PhaseRes)` at generation `0`, `arr = 0`. -/
theorem barrier_alloc {Extra : ExtraGF} [InConstG Extra MonoNatUR] [InConstG Extra AuthNatUR]
    (N : Namespace) (E : CoPset) (countAddr genAddr : BitVec 64) {n : Nat}
    (hn0 : 0 < n) (hn : n < 2 ^ 31) (PhaseRes : Nat → Nat → X86MtIPropFor Extra) :
    iprop(ptsTo32 (Extra := Extra) countAddr (.own 1) 0#32 ∗
          ptsTo32 genAddr (.own 1) 0#32 ∗ PhaseRes 0 0) ⊢
      |={E, E}=> iprop(∃ γGen : GName, ∃ γArr : GName,
        inv N (BarrierInv γGen γArr countAddr genAddr n PhaseRes)) := by
  refine fupd_bupd_step (monoNat_alloc (Extra := Extra) 0)
    (R := iprop(ptsTo32 countAddr (.own 1) 0#32 ∗ ptsTo32 genAddr (.own 1) 0#32 ∗ PhaseRes 0 0))
    emp_sep.mpr ?_
  refine exists_elim_sep_l fun γGen => ?_
  refine fupd_bupd_step (authNat_alloc (Extra := Extra) 0)
    (R := iprop(monoNatAuth γGen (.own 1) 0 ∗ ptsTo32 countAddr (.own 1) 0#32 ∗
      ptsTo32 genAddr (.own 1) 0#32 ∗ PhaseRes 0 0)) emp_sep.mpr ?_
  refine exists_elim_sep_l fun γArr => ?_
  have hbody : iprop((natAuth (Extra := Extra) γArr 0 ∗ natFrag γArr 0) ∗
      monoNatAuth γGen (.own 1) 0 ∗ ptsTo32 countAddr (.own 1) 0#32 ∗
      ptsTo32 genAddr (.own 1) 0#32 ∗ PhaseRes 0 0) ⊢
      BarrierInv γGen γArr countAddr genAddr n PhaseRes := by
    rw [authNat_zero]
    have hre : iprop((natAuth (Extra := Extra) γArr 0 ∗ emp) ∗
        monoNatAuth γGen (.own 1) 0 ∗ ptsTo32 countAddr (.own 1) 0#32 ∗
        ptsTo32 genAddr (.own 1) 0#32 ∗ PhaseRes 0 0) ⊢
        iprop(ptsTo32 countAddr (.own 1) (BitVec.ofNat 32 0) ∗
              ptsTo32 genAddr (.own 1) (BitVec.ofNat 32 0) ∗
              monoNatAuth γGen (.own 1) 0 ∗ natAuth γArr 0 ∗ PhaseRes 0 0) :=
      (sep_mono sep_emp.mp .rfl).trans (entails_of_eq (by ac_rfl))
    refine hre.trans ((sep_pure_intro_l (show 0 < n ∧ n < 2 ^ 31 ∧ 0 < 2 ^ 31 by omega)).trans ?_)
    refine (exists_intro (Ψ := fun a : Nat =>
      iprop(⌜a < n ∧ n < 2 ^ 31 ∧ 0 < 2 ^ 31⌝ ∗
        ptsTo32 countAddr (.own 1) (BitVec.ofNat 32 a) ∗
        ptsTo32 genAddr (.own 1) (BitVec.ofNat 32 0) ∗
        monoNatAuth γGen (.own 1) 0 ∗ natAuth γArr a ∗ PhaseRes 0 a)) 0).trans ?_
    exact exists_intro (Ψ := fun g : Nat =>
      iprop(∃ a : Nat, ⌜a < n ∧ n < 2 ^ 31 ∧ g < 2 ^ 31⌝ ∗
        ptsTo32 countAddr (.own 1) (BitVec.ofNat 32 a) ∗
        ptsTo32 genAddr (.own 1) (BitVec.ofNat 32 g) ∗
        monoNatAuth γGen (.own 1) g ∗ natAuth γArr a ∗ PhaseRes g a)) 0
  exact (hbody.trans (inv_alloc_now N E (BarrierInv γGen γArr countAddr genAddr n PhaseRes))).trans
    (fupd_mono ((exists_intro (Ψ := fun ga =>
      inv N (BarrierInv γGen ga countAddr genAddr n PhaseRes)) γArr).trans
      (exists_intro (Ψ := fun gg =>
        iprop(∃ ga : GName, inv N (BarrierInv gg ga countAddr genAddr n PhaseRes))) γGen)))

/-! ### 8d. Tagged-Pointer Treiber Stack Pure Packing & Ghost Camera (`TreiberGhostUR`) -/

/-- Maximum number of push/pop counter increments without 19-bit wraparound (`2^19 - 1`). -/
@[expose] def treiberMaxOps : Nat := 2 ^ 19 - 1
/-- Valid 8-byte aligned 48-bit user-space pointer (including `0#64` for empty). -/
@[expose] def lfValidPtr (ptr : BitVec 64) : Prop := ptr.toNat < 2 ^ 48 ∧ ptr.toNat % 8 = 0
/-- Valid non-null 8-byte aligned 48-bit user-space node pointer. -/
@[expose] def lfValidNode (ptr : BitVec 64) : Prop := ptr ≠ 0#64 ∧ lfValidPtr ptr
/-- Pack a 48-bit 8-byte-aligned pointer `ptr` and 19-bit ABA counter `cnt` into a 64-bit word. -/
@[expose] def lfPack (ptr : BitVec 64) (cnt : Nat) : BitVec 64 :=
  (ptr <<< 16) ||| BitVec.ofNat 64 (cnt % 2 ^ 19)
/-- Unpack the 48-bit 8-byte-aligned pointer from a packed 64-bit head word. -/
@[expose] def lfUnpackPtr (packed : BitVec 64) : BitVec 64 :=
  (packed >>> 16) &&& 0xFFFFFFFFFFFFFFF8#64
/-- Unpack the 19-bit ABA counter from a packed 64-bit head word. -/
@[expose] def lfUnpackCnt (packed : BitVec 64) : Nat := (packed &&& 0x7FFFF#64).toNat

theorem lfValidPtr_zero : lfValidPtr 0#64 := by simp [lfValidPtr]
theorem lfPack_zero : lfPack 0#64 0 = 0#64 := rfl

private theorem getLsbD_false_of_lt_pow {x : BitVec 64} {k i : Nat}
    (hx : x.toNat < 2 ^ k) (hi : k ≤ i) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD, Nat.testBit]
  have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl

private theorem getLsbD_false_of_mod8 {x : BitVec 64} {i : Nat}
    (hmod : x.toNat % 8 = 0) (hi : i < 3) : x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  have h1 : x.toNat = 8 * (x.toNat / 8) := by omega
  rw [h1]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp [Nat.testBit, Nat.shiftRight_eq_div_pow] <;> omega

private theorem getLsbD_mask_hi {i : Nat} (hi : i < 64) (h3 : 3 ≤ i) :
    (0xFFFFFFFFFFFFFFF8#64).getLsbD i = true :=
  (show ∀ j : Fin 64, 3 ≤ j.val → (0xFFFFFFFFFFFFFFF8#64).getLsbD j.val = true by decide) ⟨i, hi⟩ h3

private theorem getLsbD_mask_cnt {i : Nat} (hi : i < 19) : (0x7FFFF#64).getLsbD i = true :=
  (show ∀ j : Fin 19, (0x7FFFF#64).getLsbD j.val = true by decide) ⟨i, hi⟩

theorem lfUnpackPtr_lfPack {ptr : BitVec 64} {cnt : Nat}
    (hlt : ptr.toNat < 2 ^ 48) (hmod : ptr.toNat % 8 = 0) :
    lfUnpackPtr (lfPack ptr cnt) = ptr := by
  unfold lfUnpackPtr lfPack
  have hc : cnt % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt cnt (by omega)
  generalize cnt % 2 ^ 19 = c at hc
  have hcbv : (BitVec.ofNat 64 c).toNat < 2 ^ 19 := by rw [BitVec.toNat_ofNat]; omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h3 : i < 3
  · have hm : (0xFFFFFFFFFFFFFFF8#64).getLsbD i = false := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_false, getLsbD_false_of_mod8 hmod h3]
  · rw [getLsbD_mask_hi hi (by omega), Bool.and_true]
    by_cases h48 : i < 48
    · have hlt64 : 16 + i < 64 := by omega
      have hc0 : (BitVec.ofNat 64 c).getLsbD (16 + i) = false :=
        getLsbD_false_of_lt_pow hcbv (by omega)
      have hbt : (BitVec.ofNat 64 c)[16 + i]'hlt64 = false := by
        simpa [BitVec.getLsbD_eq_getElem hlt64] using hc0
      simp [hlt64, show ¬ (16 + i < 16) by omega, show 16 + i - 16 = i by omega, hbt]
    · have hc0 : (BitVec.ofNat 64 c).getLsbD (16 + i) = false :=
        getLsbD_false_of_lt_pow hcbv (by omega)
      have hp0 : ptr.getLsbD i = false := getLsbD_false_of_lt_pow hlt (by omega)
      simp [show ¬ (16 + i < 64) by omega, hc0, hp0]

theorem lfUnpackCnt_lfPack {ptr : BitVec 64} {cnt : Nat}
    (hmod : ptr.toNat % 8 = 0) (hcnt : cnt < 2 ^ 19) :
    lfUnpackCnt (lfPack ptr cnt) = cnt := by
  unfold lfUnpackCnt lfPack
  rw [Nat.mod_eq_of_lt hcnt]
  have hcbv : (BitVec.ofNat 64 cnt).toNat = cnt := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h1 : ((ptr <<< 16) ||| BitVec.ofNat 64 cnt) &&& 0x7FFFF#64 = BitVec.ofNat 64 cnt := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h19 : i < 19
    · rw [getLsbD_mask_cnt h19, Bool.and_true]
      by_cases h16 : i < 16
      · simp [Nat.not_le.mpr h16]
      · have hsub : i - 16 < 3 := by omega
        simp [getLsbD_false_of_mod8 hmod hsub]
    · have hm := getLsbD_false_of_lt_pow (x := 0x7FFFF#64) (k := 19) (i := i) (by decide) (by omega)
      have hc0 := getLsbD_false_of_lt_pow (x := BitVec.ofNat 64 cnt) (k := 19) (i := i) (by omega) (by omega)
      rw [hm, Bool.and_false, hc0]
  rw [h1, hcbv]

theorem lfPack_inj {p1 p2 : BitVec 64} {c1 c2 : Nat}
    (hp1 : lfValidPtr p1) (hp2 : lfValidPtr p2) (hc1 : c1 < 2 ^ 19) (hc2 : c2 < 2 ^ 19)
    (heq : lfPack p1 c1 = lfPack p2 c2) : p1 = p2 ∧ c1 = c2 :=
  ⟨by have h := congrArg lfUnpackPtr heq
      rwa [lfUnpackPtr_lfPack hp1.1 hp1.2, lfUnpackPtr_lfPack hp2.1 hp2.2] at h,
   by have h := congrArg lfUnpackCnt heq
      rwa [lfUnpackCnt_lfPack hp1.2 hc1, lfUnpackCnt_lfPack hp2.2 hc2] at h⟩

/-- Per-node exclusive link-word token value for `TreiberFrag`. -/
inductive NodeTokVal : Type
  | empty | own (link : BitVec 64) | invalid
  deriving DecidableEq

@[expose] def NodeTokVal.op : NodeTokVal → NodeTokVal → NodeTokVal
  | .empty, y => y
  | x, .empty => x
  | _, _ => .invalid

@[expose] def NodeTokVal.rel (pool : BitVec 64 → Option (BitVec 64)) (a : BitVec 64) : NodeTokVal → Prop
  | .empty => True
  | .own l => pool a = some l
  | .invalid => False

/-- Authoritative ghost state for a tagged-pointer Treiber stack. -/
@[ext] structure TreiberAuthState : Type where
  cnt  : Nat
  hist : Nat → Option (BitVec 64 × BitVec 64)
  pool : BitVec 64 → Option (BitVec 64)

/-- Fragment camera for a tagged-pointer Treiber stack. -/
@[ext] structure TreiberFrag : Type where
  permits : Nat
  cntLb   : Nat
  histObs : Nat × BitVec 64 × BitVec 64 → Prop
  poolObs : BitVec 64 → Prop
  toks    : BitVec 64 → NodeTokVal

@[expose] def TreiberFrag.opVal (x y : TreiberFrag) : TreiberFrag where
  permits := x.permits + y.permits
  cntLb   := Nat.max x.cntLb y.cntLb
  histObs := fun p => x.histObs p ∨ y.histObs p
  poolObs := fun a => x.poolObs a ∨ y.poolObs a
  toks    := fun a => NodeTokVal.op (x.toks a) (y.toks a)

@[expose] def TreiberFrag.unitVal : TreiberFrag where
  permits := 0; cntLb := 0
  histObs := fun _ => False; poolObs := fun _ => False; toks := fun _ => .empty

@[expose] def TreiberFrag.coreVal (x : TreiberFrag) : TreiberFrag where
  permits := 0; cntLb := x.cntLb
  histObs := x.histObs; poolObs := x.poolObs; toks := fun _ => .empty

@[expose] def TreiberFrag.ValidProp (x : TreiberFrag) : Prop :=
  ∀ a : BitVec 64, x.toks a ≠ .invalid

instance : Iris.COFE TreiberFrag := Iris.COFE.ofDiscrete TreiberFrag
instance : Iris.OFE.Discrete TreiberFrag := ⟨fun h => h⟩
instance (x : TreiberFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance : Iris.CMRA TreiberFrag :=
  Iris.CMRA.ofDiscreteTotal TreiberFrag.coreVal TreiberFrag.opVal TreiberFrag.ValidProp
    (fun a b c => by
      ext
      · exact (Nat.add_assoc _ _ _).symm
      · exact (Nat.max_assoc _ _ _).symm
      · exact _root_.or_assoc.symm
      · exact _root_.or_assoc.symm
      · dsimp only [TreiberFrag.opVal]; cases a.toks _ <;> cases b.toks _ <;> cases c.toks _ <;> rfl)
    (fun a b => by
      ext
      · exact Nat.add_comm _ _
      · exact Nat.max_comm _ _
      · exact _root_.or_comm
      · exact _root_.or_comm
      · dsimp only [TreiberFrag.opVal]; cases a.toks _ <;> cases b.toks _ <;> rfl)
    (fun x => by
      ext
      · exact Nat.zero_add _
      · exact Nat.max_self _
      · exact Iff.of_eq (_root_.or_self _)
      · exact Iff.of_eq (_root_.or_self _)
      · rfl)
    (fun _ => rfl)
    (fun x y h => by
      intro a hinv
      have hy := h a
      simp only [TreiberFrag.opVal, hinv] at hy
      cases hyt : y.toks a <;> simp [hyt, NodeTokVal.op] at hy)
    (fun _ y => ⟨TreiberFrag.coreVal y, rfl⟩)

instance : Iris.ORA.Discrete TreiberFrag where discrete_valid h := h

instance : Iris.UCMRA TreiberFrag := Iris.UORA.ofUCMRAData {
  unit := TreiberFrag.unitVal
  unit_valid := by intro a h; cases h
  unit_left_id := fun {x} => by
    ext
    · exact Nat.zero_add _
    · exact Nat.zero_max _
    · exact ⟨fun h => h.elim False.elim id, fun h => Or.inr h⟩
    · exact ⟨fun h => h.elim False.elim id, fun h => Or.inr h⟩
    · rfl
  pcore_unit := rfl
}

/-- View relation coupling `TreiberAuthState` to `TreiberFrag`. -/
@[expose] def TreiberViewRel : Iris.ViewRel (DiscreteVal TreiberAuthState) TreiberFrag :=
  fun _ st f =>
    st.val.cnt + f.permits ≤ treiberMaxOps ∧
    f.cntLb ≤ st.val.cnt ∧
    (∀ c h nxt, f.histObs (c, h, nxt) → st.val.hist c = some (h, nxt)) ∧
    (∀ a, f.poolObs a → (st.val.pool a).isSome = true) ∧
    (∀ a, NodeTokVal.rel st.val.pool a (f.toks a))

instance instIsViewRelTreiber : Iris.IsViewRel TreiberViewRel :=
  Iris.IsViewRel.ofMonoInc (R := TreiberViewRel)
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha; subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      subst hbf_eq
      rcases hrel with ⟨hperm, hlb, hhist, hpool, htok⟩
      refine ⟨by dsimp [TreiberFrag.opVal, Iris.ORA.op] at hperm; omega,
        (Nat.max_le.mp hlb).1, fun c h nxt ho => hhist c h nxt (Or.inl ho),
        fun a ho => hpool a (Or.inl ho), fun a => ?_⟩
      have hta := htok a
      cases h2 : b2.toks a <;> cases hbf_a : bf.toks a <;>
        simp [Iris.ORA.op, TreiberFrag.opVal, h2, hbf_a, NodeTokVal.op, NodeTokVal.rel] at hta ⊢
      exact hta)
    (rel_validN := fun _ _ f hrel => by
      intro a hinv; have hta := hrel.2.2.2.2 a; rw [hinv] at hta; exact hta)
    (rel_unit := fun _ =>
      ⟨⟨{ cnt := 0, hist := fun _ => none, pool := fun _ => none }⟩,
       ⟨by simp [UORA.unit, TreiberFrag.unitVal, treiberMaxOps], Nat.zero_le _,
        fun _ _ _ h => False.elim h, fun _ h => False.elim h, fun _ => trivial⟩⟩)

instance instIsViewRelDiscreteTreiber : Iris.IsViewRelDiscrete TreiberViewRel :=
  ⟨fun _ _ _ h => h⟩

/-- Single-camera discrete `Iris.View` ghost RA for a tagged-pointer Treiber stack. -/
abbrev TreiberGhostUR : Type := Iris.View TreiberViewRel

private def treiberPermitFrag (k : Nat) : TreiberFrag :=
  { TreiberFrag.unitVal with permits := k }
private def treiberCntLbFrag (c : Nat) : TreiberFrag :=
  { TreiberFrag.unitVal with cntLb := c }
private def treiberHistObsFrag (c : Nat) (h nxt : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with histObs := fun p => p = (c, h, nxt) }
private def treiberPoolObsFrag (a : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with poolObs := fun x => x = a }
private def treiberNodeTokFrag (a link : BitVec 64) : TreiberFrag :=
  { TreiberFrag.unitVal with toks := fun x => if x = a then .own link else .empty }

private instance (c : Nat) : CoreId (treiberCntLbFrag c) := ⟨rfl⟩
private instance (c : Nat) (h nxt : BitVec 64) : CoreId (treiberHistObsFrag c h nxt) := ⟨rfl⟩
private instance (a : BitVec 64) : CoreId (treiberPoolObsFrag a) := ⟨rfl⟩

def treiberAuth {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (st : TreiberAuthState) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (●V (DiscreteVal.mk st))

def treiberPermit {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (k : Nat) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (◯V (treiberPermitFrag k))

def treiberCntLb {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (◯V (treiberCntLbFrag c))

def treiberHistObs {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (c : Nat) (h nxt : BitVec 64) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (◯V (treiberHistObsFrag c h nxt))

def treiberPoolMem {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a : BitVec 64) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (◯V (treiberPoolObsFrag a))

def treiberNodeLink {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a link : BitVec 64) : X86MtIPropFor Extra :=
  ownInG (A := TreiberGhostUR) γ (◯V (treiberNodeTokFrag a link))

instance {Extra : ExtraGF} [InConstG Extra TreiberGhostUR] (γ : GName) (c : Nat) :
    Persistent (treiberCntLb (Extra := Extra) γ c) := by unfold treiberCntLb; infer_instance
instance {Extra : ExtraGF} [InConstG Extra TreiberGhostUR] (γ : GName) (c : Nat) (h nxt : BitVec 64) :
    Persistent (treiberHistObs (Extra := Extra) γ c h nxt) := by unfold treiberHistObs; infer_instance
instance {Extra : ExtraGF} [InConstG Extra TreiberGhostUR] (γ : GName) (a : BitVec 64) :
    Persistent (treiberPoolMem (Extra := Extra) γ a) := by unfold treiberPoolMem; infer_instance

theorem treiberPermit_op {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a b : Nat) :
    treiberPermit (Extra := Extra) γ (a + b) = iprop(treiberPermit γ a ∗ treiberPermit γ b) := by
  unfold treiberPermit; rw [← ownInG_op]; congr 1
  change (◯V (treiberPermitFrag (a + b)) : TreiberGhostUR) =
    ◯V (TreiberFrag.opVal (treiberPermitFrag a) (treiberPermitFrag b))
  congr 1
  ext <;> simp [treiberPermitFrag, TreiberFrag.opVal, TreiberFrag.unitVal, NodeTokVal.op]

theorem treiberPermit_split {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a b : Nat) :
    treiberPermit (Extra := Extra) γ (a + b) ⊢ iprop(treiberPermit γ a ∗ treiberPermit γ b) := by
  rw [treiberPermit_op]

theorem treiberPermit_combine {Extra : ExtraGF} [InConstG Extra TreiberGhostUR]
    (γ : GName) (a b : Nat) :
    iprop(treiberPermit (Extra := Extra) γ a ∗ treiberPermit γ b) ⊢ treiberPermit γ (a + b) := by
  rw [treiberPermit_op]

/-! ## 9. Structured Memory Helpers (`ptsToBytes`, `ptsTo32`/`ptsTo64`, & Word Arrays) -/

private theorem leBytes32_inj {a b : BitVec 32} (h : AsmCore.leBytes32 a = AsmCore.leBytes32 b) :
    a = b := by
  simp only [AsmCore.leBytes32, List.cons.injEq, and_true] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 8
  · have := congrArg (fun bv : BitVec 8 => bv.getLsbD i) h0
    simpa [BitVec.getLsbD_extractLsb', c0] using this
  · by_cases c1 : i < 16
    · have := congrArg (fun bv : BitVec 8 => bv.getLsbD (i - 8)) h1
      simpa [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega] using this
    · by_cases c2 : i < 24
      · have := congrArg (fun bv : BitVec 8 => bv.getLsbD (i - 16)) h2
        simpa [BitVec.getLsbD_extractLsb', show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega] using this
      · have := congrArg (fun bv : BitVec 8 => bv.getLsbD (i - 24)) h3
        simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega] using this

private theorem leBytes64_eq_append (v : BitVec 64) :
    AsmCore.leBytes64 v = AsmCore.leBytes32 (v.truncate 32) ++ AsmCore.leBytes32 (v.extractLsb' 32 32) := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.getLsbD_setWidth, hi]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', hi]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (8 + i) = 40 + i by omega]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (16 + i) = 48 + i by omega]; omega
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show 32 + (24 + i) = 56 + i by omega]; omega

private theorem leBytes64_inj {a b : BitVec 64} (h : AsmCore.leBytes64 a = AsmCore.leBytes64 b) :
    a = b := by
  rw [leBytes64_eq_append, leBytes64_eq_append] at h
  rcases List.append_inj h (by rfl) with ⟨hlo, hhi⟩
  have hlo' := leBytes32_inj hlo
  have hhi' := leBytes32_inj hhi
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h32 : i < 32
  · have := congrArg (fun bv : BitVec 32 => bv.getLsbD i) hlo'
    simpa [BitVec.truncate, BitVec.getLsbD_setWidth, h32] using this
  · have := congrArg (fun bv : BitVec 32 => bv.getLsbD (i - 32)) hhi'
    simpa [BitVec.getLsbD_extractLsb', show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega] using this

section StructuredMem
variable {Extra : ExtraGF}

theorem ptsToBytes_leBytes32_agree (addr : BitVec 64) (dq1 dq2 : DFrac) (v1 v2 : BitVec 32) :
    iprop(ptsToBytes (Extra := Extra) addr dq1 (AsmCore.leBytes32 v1) ∗
          ptsToBytes addr dq2 (AsmCore.leBytes32 v2)) ⊢ ⌜v1 = v2⌝ :=
  (ptsToBytes_agree (addr := addr) (dq1 := dq1) (dq2 := dq2)
    (bs1 := AsmCore.leBytes32 v1) (bs2 := AsmCore.leBytes32 v2) rfl).trans (pure_mono leBytes32_inj)

theorem ptsToBytes_leBytes64_agree (addr : BitVec 64) (dq1 dq2 : DFrac) (v1 v2 : BitVec 64) :
    iprop(ptsToBytes (Extra := Extra) addr dq1 (AsmCore.leBytes64 v1) ∗
          ptsToBytes addr dq2 (AsmCore.leBytes64 v2)) ⊢ ⌜v1 = v2⌝ :=
  (ptsToBytes_agree (addr := addr) (dq1 := dq1) (dq2 := dq2)
    (bs1 := AsmCore.leBytes64 v1) (bs2 := AsmCore.leBytes64 v2) rfl).trans (pure_mono leBytes64_inj)

theorem ptsTo32_read_agree_eq (ms : GhostMtState) (addr : BitVec 64)
    (dq1 dq2 : DFrac) (v1 v2 : BitVec 32) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq1 v1 ∗ ptsTo32 addr dq2 v2) ⊢
      ⌜v1 = v2⌝ := by
  have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq1 v1 ∗ ptsTo32 addr dq2 v2) ⊢
      ⌜ms.shared.mem.readBytes addr 4 = AsmCore.leBytes32 v1⌝ :=
    sep_assoc.mpr.trans (sep_elim_left.trans
      ((ptsTo32_read_agree ms addr dq1 v1).trans (pure_mono And.right)))
  have h2 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo32 addr dq1 v1 ∗ ptsTo32 addr dq2 v2) ⊢
      ⌜ms.shared.mem.readBytes addr 4 = AsmCore.leBytes32 v2⌝ :=
    (sep_mono .rfl sep_comm.mp).trans (sep_assoc.mpr.trans (sep_elim_left.trans
      ((ptsTo32_read_agree ms addr dq2 v2).trans (pure_mono And.right))))
  exact (and_intro h1 h2).trans (pure_elim_left fun e1 => pure_mono fun e2 => leBytes32_inj (e1.symm.trans e2))

theorem ptsTo64_read_agree_eq (ms : GhostMtState) (addr : BitVec 64)
    (dq1 dq2 : DFrac) (v1 v2 : BitVec 64) :
    iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq1 v1 ∗ ptsTo64 addr dq2 v2) ⊢
      ⌜v1 = v2⌝ := by
  have h1 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq1 v1 ∗ ptsTo64 addr dq2 v2) ⊢
      ⌜ms.shared.mem.readBytes addr 8 = AsmCore.leBytes64 v1⌝ :=
    sep_assoc.mpr.trans (sep_elim_left.trans
      ((ptsTo64_read_agree ms addr dq1 v1).trans (pure_mono And.right)))
  have h2 : iprop(ownMtStateAuth (Extra := Extra) ms ∗ ptsTo64 addr dq1 v1 ∗ ptsTo64 addr dq2 v2) ⊢
      ⌜ms.shared.mem.readBytes addr 8 = AsmCore.leBytes64 v2⌝ :=
    (sep_mono .rfl sep_comm.mp).trans (sep_assoc.mpr.trans (sep_elim_left.trans
      ((ptsTo64_read_agree ms addr dq2 v2).trans (pure_mono And.right))))
  exact (and_intro h1 h2).trans (pure_elim_left fun e1 => pure_mono fun e2 => leBytes64_inj (e1.symm.trans e2))

/-- Split or recombine an 8-byte little-endian word into its low and high 4-byte halves. -/
theorem ptsToBytes_leBytes64_eq_pair (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsToBytes (Extra := Extra) addr dq (AsmCore.leBytes64 v) =
      iprop(ptsToBytes addr dq (AsmCore.leBytes32 (v.truncate 32)) ∗
            ptsToBytes (addr + 4#64) dq (AsmCore.leBytes32 (v.extractLsb' 32 32))) := by
  rw [leBytes64_eq_append v]
  exact ptsToBytes_append (addr := addr) (dq := dq) (by simp [AsmCore.leBytes32])

theorem ptsToBytes_leBytes64_of_pair (addr : BitVec 64) (dq : DFrac) (lo hi : BitVec 32) :
    iprop(ptsToBytes (Extra := Extra) addr dq (AsmCore.leBytes32 lo) ∗
          ptsToBytes (addr + 4#64) dq (AsmCore.leBytes32 hi)) ⊢
      ptsToBytes addr dq (AsmCore.leBytes64 (hi ++ lo)) := by
  have hlo : (hi ++ lo).truncate 32 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi',
      ↓reduceIte, decide_true, Bool.true_and]
  have hhi : (hi ++ lo).extractLsb' 32 32 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi',
      show ¬ (32 + i < 32) by omega, ↓reduceIte, decide_true, Bool.true_and,
      show 32 + i - 32 = i by omega]
  rw [ptsToBytes_leBytes64_eq_pair, hlo, hhi]

/-- Contiguous array of 32-bit little-endian words starting at `addr` (4-byte stride). -/
def ptsToArray32 (addr : BitVec 64) (dq : DFrac) : List (BitVec 32) → X86MtIPropFor Extra
  | [] => emp
  | v :: vs => iprop(ptsTo32 addr dq v ∗ ptsToArray32 (addr + 4#64) dq vs)

/-- Contiguous array of 64-bit little-endian words starting at `addr` (8-byte stride). -/
def ptsToArray64 (addr : BitVec 64) (dq : DFrac) : List (BitVec 64) → X86MtIPropFor Extra
  | [] => emp
  | v :: vs => iprop(ptsTo64 addr dq v ∗ ptsToArray64 (addr + 8#64) dq vs)

/-- Alias for contiguous 64-bit word arrays (`ptsToArray64`). -/
abbrev ptsToU64s (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 64)) : X86MtIPropFor Extra :=
  ptsToArray64 addr dq vs

theorem ptsToArray32_nil (addr : BitVec 64) (dq : DFrac) :
    ptsToArray32 (Extra := Extra) addr dq [] = emp := by rfl
theorem ptsToArray32_cons (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) (vs : List (BitVec 32)) :
    ptsToArray32 (Extra := Extra) addr dq (v :: vs) =
      iprop(ptsTo32 addr dq v ∗ ptsToArray32 (addr + 4#64) dq vs) := by rfl
theorem ptsToArray64_nil (addr : BitVec 64) (dq : DFrac) :
    ptsToArray64 (Extra := Extra) addr dq [] = emp := by rfl
theorem ptsToArray64_cons (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) (vs : List (BitVec 64)) :
    ptsToArray64 (Extra := Extra) addr dq (v :: vs) =
      iprop(ptsTo64 addr dq v ∗ ptsToArray64 (addr + 8#64) dq vs) := by rfl

instance instTimelessPtsToArray32 (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 32)) :
    Timeless (ptsToArray32 (Extra := Extra) addr dq vs) := by
  induction vs generalizing addr with
  | nil => rw [ptsToArray32_nil]; infer_instance
  | cons v vs ih => rw [ptsToArray32_cons]; haveI := ih (addr + 4#64); infer_instance

instance instPersistentPtsToArray32Discard (addr : BitVec 64) (vs : List (BitVec 32)) :
    Persistent (ptsToArray32 (Extra := Extra) addr .discard vs) := by
  induction vs generalizing addr with
  | nil => rw [ptsToArray32_nil]; infer_instance
  | cons v vs ih => rw [ptsToArray32_cons]; haveI := ih (addr + 4#64); infer_instance

instance instTimelessPtsToArray64 (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 64)) :
    Timeless (ptsToArray64 (Extra := Extra) addr dq vs) := by
  induction vs generalizing addr with
  | nil => rw [ptsToArray64_nil]; infer_instance
  | cons v vs ih => rw [ptsToArray64_cons]; haveI := ih (addr + 8#64); infer_instance

instance instPersistentPtsToArray64Discard (addr : BitVec 64) (vs : List (BitVec 64)) :
    Persistent (ptsToArray64 (Extra := Extra) addr .discard vs) := by
  induction vs generalizing addr with
  | nil => rw [ptsToArray64_nil]; infer_instance
  | cons v vs ih => rw [ptsToArray64_cons]; haveI := ih (addr + 8#64); infer_instance

theorem ptsToArray32_append (addr : BitVec 64) (dq : DFrac) (xs ys : List (BitVec 32)) :
    ptsToArray32 (Extra := Extra) addr dq (xs ++ ys) =
      iprop(ptsToArray32 addr dq xs ∗ ptsToArray32 (addr + BitVec.ofNat 64 (4 * xs.length)) dq ys) := by
  induction xs generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, ptsToArray32_nil]
    exact (uPred_eq_of_equiv emp_sep).symm
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, ptsToArray32_cons]
    rw [ih (addr + 4#64)]
    have haddr : addr + 4#64 + BitVec.ofNat 64 (4 * xs.length) =
        addr + BitVec.ofNat 64 (4 * (xs.length + 1)) := by bv_omega
    rw [haddr]; ac_rfl

theorem ptsToArray64_append (addr : BitVec 64) (dq : DFrac) (xs ys : List (BitVec 64)) :
    ptsToArray64 (Extra := Extra) addr dq (xs ++ ys) =
      iprop(ptsToArray64 addr dq xs ∗ ptsToArray64 (addr + BitVec.ofNat 64 (8 * xs.length)) dq ys) := by
  induction xs generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, ptsToArray64_nil]
    exact (uPred_eq_of_equiv emp_sep).symm
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, ptsToArray64_cons]
    rw [ih (addr + 8#64)]
    have haddr : addr + 8#64 + BitVec.ofNat 64 (8 * xs.length) =
        addr + BitVec.ofNat 64 (8 * (xs.length + 1)) := by bv_omega
    rw [haddr]; ac_rfl

theorem ptsToArray32_split_frac (addr : BitVec 64) (q1 q2 : Qp) (vs : List (BitVec 32)) :
    ptsToArray32 (Extra := Extra) addr (.own (q1 + q2)) vs =
      iprop(ptsToArray32 addr (.own q1) vs ∗ ptsToArray32 addr (.own q2) vs) := by
  induction vs generalizing addr with
  | nil => simp only [ptsToArray32_nil]; exact (uPred_eq_of_equiv emp_sep).symm
  | cons v vs ih => simp only [ptsToArray32_cons, ptsTo32_split, ih]; ac_rfl

theorem ptsToArray64_split_frac (addr : BitVec 64) (q1 q2 : Qp) (vs : List (BitVec 64)) :
    ptsToArray64 (Extra := Extra) addr (.own (q1 + q2)) vs =
      iprop(ptsToArray64 addr (.own q1) vs ∗ ptsToArray64 addr (.own q2) vs) := by
  induction vs generalizing addr with
  | nil => simp only [ptsToArray64_nil]; exact (uPred_eq_of_equiv emp_sep).symm
  | cons v vs ih => simp only [ptsToArray64_cons, ptsTo64_split, ih]; ac_rfl

/-- Focus index `i` of a 32-bit word array, yielding the element and a wand that recombines
    any updated word `v'` into `vs.set i v'`. -/
theorem ptsToArray32_focus (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 32))
    {i : Nat} (hi : i < vs.length) :
    ptsToArray32 (Extra := Extra) addr dq vs ⊢
      iprop(ptsTo32 (addr + BitVec.ofNat 64 (4 * i)) dq vs[i] ∗
        (∀ v' : BitVec 32,
          ptsTo32 (addr + BitVec.ofNat 64 (4 * i)) dq v' -∗
            ptsToArray32 addr dq (vs.set i v'))) := by
  induction vs generalizing addr i with
  | nil => cases hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, List.set_cons_zero,
        ptsToArray32_cons]
      exact sep_mono .rfl (forall_intro fun v' => wand_intro (entails_of_eq (by ac_rfl)))
    | succ i' =>
      have hi' : i' < vs.length := Nat.lt_of_succ_lt_succ hi
      have haddr : addr + 4#64 + BitVec.ofNat 64 (4 * i') =
          addr + BitVec.ofNat 64 (4 * (i' + 1)) := by bv_omega
      simp only [List.getElem_cons_succ, List.set_cons_succ, ptsToArray32_cons]
      refine (sep_mono .rfl (ih (addr + 4#64) hi')).trans ?_
      rw [haddr]
      refine (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)).trans
        (sep_mono .rfl ?_)
      refine forall_intro fun v' => wand_intro ?_
      have h1 : iprop((ptsTo32 (Extra := Extra) addr dq v ∗
          (∀ w : BitVec 32, ptsTo32 (addr + BitVec.ofNat 64 (4 * (i' + 1))) dq w -∗
            ptsToArray32 (addr + 4#64) dq (vs.set i' w))) ∗
          ptsTo32 (addr + BitVec.ofNat 64 (4 * (i' + 1))) dq v') ⊢
          iprop(ptsTo32 addr dq v ∗
            ((ptsTo32 (addr + BitVec.ofNat 64 (4 * (i' + 1))) dq v' -∗
              ptsToArray32 (addr + 4#64) dq (vs.set i' v')) ∗
             ptsTo32 (addr + BitVec.ofNat 64 (4 * (i' + 1))) dq v')) :=
        (entails_of_eq (by ac_rfl)).trans (sep_mono .rfl (sep_mono (forall_elim v') .rfl))
      exact h1.trans (sep_mono .rfl (wand_elim .rfl))

/-- Focus index `i` of a 64-bit word array, yielding the element and a wand that recombines
    any updated word `v'` into `vs.set i v'`. -/
theorem ptsToArray64_focus (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 64))
    {i : Nat} (hi : i < vs.length) :
    ptsToArray64 (Extra := Extra) addr dq vs ⊢
      iprop(ptsTo64 (addr + BitVec.ofNat 64 (8 * i)) dq vs[i] ∗
        (∀ v' : BitVec 64,
          ptsTo64 (addr + BitVec.ofNat 64 (8 * i)) dq v' -∗
            ptsToArray64 addr dq (vs.set i v'))) := by
  induction vs generalizing addr i with
  | nil => cases hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero, List.set_cons_zero,
        ptsToArray64_cons]
      exact sep_mono .rfl (forall_intro fun v' => wand_intro (entails_of_eq (by ac_rfl)))
    | succ i' =>
      have hi' : i' < vs.length := Nat.lt_of_succ_lt_succ hi
      have haddr : addr + 8#64 + BitVec.ofNat 64 (8 * i') =
          addr + BitVec.ofNat 64 (8 * (i' + 1)) := by bv_omega
      simp only [List.getElem_cons_succ, List.set_cons_succ, ptsToArray64_cons]
      refine (sep_mono .rfl (ih (addr + 8#64) hi')).trans ?_
      rw [haddr]
      refine (sep_assoc.mpr.trans ((sep_mono sep_comm.mp .rfl).trans sep_assoc.mp)).trans
        (sep_mono .rfl ?_)
      refine forall_intro fun v' => wand_intro ?_
      have h1 : iprop((ptsTo64 (Extra := Extra) addr dq v ∗
          (∀ w : BitVec 64, ptsTo64 (addr + BitVec.ofNat 64 (8 * (i' + 1))) dq w -∗
            ptsToArray64 (addr + 8#64) dq (vs.set i' w))) ∗
          ptsTo64 (addr + BitVec.ofNat 64 (8 * (i' + 1))) dq v') ⊢
          iprop(ptsTo64 addr dq v ∗
            ((ptsTo64 (addr + BitVec.ofNat 64 (8 * (i' + 1))) dq v' -∗
              ptsToArray64 (addr + 8#64) dq (vs.set i' v')) ∗
             ptsTo64 (addr + BitVec.ofNat 64 (8 * (i' + 1))) dq v')) :=
        (entails_of_eq (by ac_rfl)).trans (sep_mono .rfl (sep_mono (forall_elim v') .rfl))
      exact h1.trans (sep_mono .rfl (wand_elim .rfl))

/-- Read-only element focus on a 32-bit array (restoring the unchanged list `vs`). -/
theorem ptsToArray32_focus_read (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 32))
    {i : Nat} (hi : i < vs.length) :
    ptsToArray32 (Extra := Extra) addr dq vs ⊢
      iprop(ptsTo32 (addr + BitVec.ofNat 64 (4 * i)) dq vs[i] ∗
        (ptsTo32 (addr + BitVec.ofNat 64 (4 * i)) dq vs[i] -∗ ptsToArray32 addr dq vs)) :=
  (ptsToArray32_focus addr dq vs hi).trans
    (sep_mono .rfl ((forall_elim vs[i]).trans (by rw [List.set_getElem_self])))

/-- Read-only element focus on a 64-bit array (restoring the unchanged list `vs`). -/
theorem ptsToArray64_focus_read (addr : BitVec 64) (dq : DFrac) (vs : List (BitVec 64))
    {i : Nat} (hi : i < vs.length) :
    ptsToArray64 (Extra := Extra) addr dq vs ⊢
      iprop(ptsTo64 (addr + BitVec.ofNat 64 (8 * i)) dq vs[i] ∗
        (ptsTo64 (addr + BitVec.ofNat 64 (8 * i)) dq vs[i] -∗ ptsToArray64 addr dq vs)) :=
  (ptsToArray64_focus addr dq vs hi).trans
    (sep_mono .rfl ((forall_elim vs[i]).trans (by rw [List.set_getElem_self])))

end StructuredMem

end X86.Concurrent
