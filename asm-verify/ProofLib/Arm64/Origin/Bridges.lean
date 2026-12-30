/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA
public import Arm64.Trusted.Process
public import Specs.Dsl.Core
public import Specs.Dsl.Linux
public import Specs.Dsl.Ct
public import ProofLib.Arm64.Origin.Domain
public import ProofLib.Arm64.Origin.StepDefs
public import ProofLib.Arm64.Origin.CfgCheck
public import ProofLib.Arm64.Origin.Lift
public import ProofLib.Arm64.Logic.DslSymbolLookup

/-!
# One-Call Subroutine & ELF Bridges for Certified Read-Only Base-Origin Lifting (`ProofLib.Arm64.Origin.Bridges`)

- **Role:** Untrusted ergonomic bridges (`0` TCB) connecting `ProofLib.Arm64.Origin.Lift` directly
  to `Specs.Dsl.subroutine_ok_with`, `Specs.Dsl.subroutine_ok`, and `Specs.Dsl.ElfLib.uniqueSubroutineOk`
  (and by composition, to `ProofLib.Arm64.CT.computesCt_of_subroutine_ok_ct_lift`).
- **What these eliminate from subroutine proofs:**
  1. Caller frame `R` plumbing (never appears in the unframed functional obligation).
  2. Read-only input preservation (`P_ro` — `pointsToBytes`, `pointsToBytesRO`, `memRegionRO`,
     `.rodata` tables — preserved verbatim without per-buffer disjointness or frame-preservation lemmas).
  3. For read-only / stack-only functions (`subroutine_ok_with_of_readonly_origin_lift`,
     `subroutine_ok_with_of_pure_readonly_origin_lift`): the entire post-memory separation-logic
     obligation is discharged automatically — only register postconditions and calling-convention
     preservation remain.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64 _root_.Arm64.Process
open scoped Specs.Dsl

/-! ## 1. Internal Heap Split Helper -/

private theorem satisfies_sepConj_left {VmExt : Type} [VmMeta VmExt]
    {P Q : Specs.Dsl.SepProp} {m : Mem VmExt} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  rcases h with ⟨_, ⟨h₁, h₂, hd, rfl, hP, _⟩, hmat⟩
  refine ⟨h₁, hP, fun a c hc => hmat.1 a c (by simp [Specs.Dsl.Heap.union, hc]), ?_, ?_, ?_⟩
  · rcases hmat.2.1 with ⟨B, hB⟩
    refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
    · have := (hB γ hγ).1; simp only [Specs.Dsl.Heap.union] at this
      cases h1 : h₁.auth γ with | none => rfl | some _ => rw [h1] at this; cases this
    · have := (hB γ hγ).2 k; simp only [Specs.Dsl.Heap.union] at this
      cases h1 : h₁.frag γ k with | none => rfl | some _ => rw [h1] at this; cases this
  · intro γ; rcases hmat.2.2.1 γ with ⟨B, hB⟩
    refine ⟨B, fun k hk => ?_⟩
    have := hB k hk; simp only [Specs.Dsl.Heap.union] at this
    cases h1 : h₁.frag γ k with | none => rfl | some _ => rw [h1] at this; cases this
  · intro γ am k v ha hf
    exact hmat.2.2.2 γ am k v (by simp [Specs.Dsl.Heap.union, ha]) (by simp [Specs.Dsl.Heap.union, hf])

private theorem satisfies_pure_sepConj {VmExt : Type} [VmMeta VmExt]
    {φ : Prop} {P : Specs.Dsl.SepProp} {m : Mem VmExt}
    (hφ : φ) (hP : m ⊨ P) : m ⊨ ⌜φ⌝ ∗ P := by
  rcases hP with ⟨h, hPh, hmat⟩
  refine ⟨Specs.Dsl.Heap.empty.union h, ⟨Specs.Dsl.Heap.empty, h, ?_, rfl, ⟨rfl, hφ⟩, hPh⟩, ?_⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ hor => by
      rcases hor with ⟨h1', _⟩ | ⟨_, h1'⟩ <;> cases h1'⟩
  · have hunion : Specs.Dsl.Heap.empty.union h = h := by
      cases h; rfl
    rw [hunion]; exact hmat

private theorem satisfies_sepConj_pure {VmExt : Type} [VmMeta VmExt]
    {P : Specs.Dsl.SepProp} {φ : Prop} {m : Mem VmExt}
    (hP : m ⊨ P) (hφ : φ) : m ⊨ P ∗ ⌜φ⌝ := by
  rcases hP with ⟨h, hPh, hmat⟩
  refine ⟨h.union Specs.Dsl.Heap.empty, ⟨h, Specs.Dsl.Heap.empty, ?_, rfl, hPh, ⟨rfl, hφ⟩⟩, ?_⟩
  · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl, fun _ _ _ _ hor => by
      rcases hor with ⟨_, h1'⟩ | ⟨h1', _⟩ <;> cases h1'⟩
  · have hunion : h.union Specs.Dsl.Heap.empty = h := by
      rcases h with ⟨p, a, f⟩
      simp only [Specs.Dsl.Heap.union, Specs.Dsl.Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext γ; cases a γ <;> rfl
      · funext γ k; cases f γ k <;> rfl
    rw [hunion]; exact hmat

/-! ## 2. One-Call `subroutine_ok_with` Lifting Bridges -/

/-- **Certified Read-Only Base-Origin Lifting for General Writable+Read-Only Subroutines**:
    lifts an **unframed** `ExecUntilRet` functional proof (no caller frame `R`, no read-only
    input preservation proof for `P_ro`) into full framed `Specs.Dsl.subroutine_ok_with`!
    `PolicyUntagged` and code-region disjointness are discharged automatically from
    `WellFormedEntry.1` (`UserVaMapped`) and `CoversRw`. -/
theorem subroutine_ok_with_of_origin_lift {α : Type}
    {abi : Specs.Dsl.AbiPolicy} {prog : Program} {codeLoaded : Memory → Prop}
    {base entry_pc : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx : Nat} {policy : WritePolicy}
    {trackedGprs : List Nat} {cursors : List (Nat × Nat × Nat)}
    {P_w P_ro : α → State → Specs.Dsl.SepProp}
    {Q_w : α → State → State → Specs.Dsl.SepProp}
    {spec : Specs.Dsl.Spec α}
    (hchk : checkOriginBytes policy bs entryIdx (AbsState.mkEntry trackedGprs cursors) = true)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hpreEq : ∀ x s0, spec.pre x s0 = P_w x s0 ∗ P_ro x s0)
    (hpostEq : ∀ x s0 sf, spec.post x s0 sf = Q_w x s0 sf ∗ P_ro x s0)
    (hcov : ∀ x s0, CoversRw (P_w x s0) (inWritePolicy policy s0 base))
    (hdom : ∀ x s0 sf, (s0.mem ⊨ P_w x s0 ∗ P_ro x s0) →
      DomSub (Q_w x s0 sf) (inWritePolicy policy s0 base))
    (hUnframed : ∀ (x : α) (s0 : State),
      Specs.Dsl.AapcsEntry s0 entry_pc →
      Specs.Dsl.WellFormedEntry s0 →
      codeLoaded s0.mem →
      Specs.Dsl.CodeIcacheSynced codeLoaded s0.icache →
      (s0.mem ⊨ P_w x s0 ∗ P_ro x s0) →
      ExecUntilRet prog (fun sf =>
        Specs.Dsl.Returned s0 sf ∧
        Specs.Dsl.CallingConventionPreservedWith abi s0 sf ∧
        (sf.mem ⊨ Q_w x s0 sf)) s0) :
    Specs.Dsl.subroutine_ok_with abi prog codeLoaded entry_pc spec Specs.Dsl.WellFormedEntry := by
  intro x R s0 haapcs hwf hcl hic hpreR
  rw [hpreEq x s0] at hpreR
  have hpreNoR : s0.mem ⊨ P_w x s0 ∗ P_ro x s0 := satisfies_sepConj_left hpreR
  have hpreW : s0.mem ⊨ P_w x s0 := satisfies_sepConj_left hpreNoR
  rcases hpreW with ⟨h_w, hPw, hmatW⟩
  have huntag : PolicyUntagged policy s0 base :=
    policyUntagged_of_coversRw_userVa hwf.1 (hcov x s0) hPw hmatW
  have hrxDisj : ∀ a, inWritePolicy policy s0 base a → s0.mem.perm a ≠ some Perm.rx :=
    rx_disjoint_of_coversRw (hcov x s0) hPw hmatW
  have hexec := hUnframed x s0 haapcs hwf hcl hic hpreNoR
  have hreach := hexec.origin_preserves_bytes hchk halign hsmall hcode hcl hic
    (haapcs.1.trans hentryPc) (OriginStateRel.of_mkEntry s0 base trackedGprs cursors)
    huntag hrxDisj
  have hmono : ∀ {s : State} {P Q : State → Prop},
      StepReaches prog P s → (∀ sf, P sf → Q sf) → StepReaches prog Q s := by
    intro s P Q hr hpq
    induction hr with
    | here hp => exact StepReaches.here (hpq _ hp)
    | step hrun hprog _ ih => exact StepReaches.step hrun hprog ih
  refine hmono hreach (fun sf ⟨⟨hret, hcc, hQw⟩, hcells, _⟩ => ?_)
  refine Or.inl ⟨hret, hcc, ?_⟩
  rw [hpostEq x s0 sf]
  exact sepProp_update_writable_auto_frame (hcov x s0) (hdom x s0 sf hpreNoR) hpreR hcells hQw

/-- **Certified Read-Only Base-Origin Lifting for Stack-Only Read-Only Subroutines**:
    for functions that write ONLY to their downward stack frame `[sp - stackLen, sp)` and leave
    all caller-visible memory intact, the ENTIRE post-memory assertion `(stackFrame ∗ P_ro) ∗ R`
    is discharged automatically — the user only proves the register return value and calling
    convention! -/
theorem subroutine_ok_with_of_readonly_origin_lift {α : Type}
    {abi : Specs.Dsl.AbiPolicy} {prog : Program} {codeLoaded : Memory → Prop}
    {base entry_pc : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx stackLen : Nat}
    {trackedGprs : List Nat} {cursors : List (Nat × Nat × Nat)}
    {P_ro : α → State → Specs.Dsl.SepProp}
    {retPost : α → State → State → Prop}
    {spec : Specs.Dsl.Spec α}
    (hchk : checkOriginBytes [.fixed .sp (-(stackLen : Int)) 0] bs entryIdx
      (AbsState.mkEntry trackedGprs cursors) = true)
    (hlen : stackLen ≤ 2 ^ 63)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hpreEq : ∀ x s0, spec.pre x s0 = Specs.Dsl.stackFrame s0 stackLen ∗ P_ro x s0)
    (hpostEq : ∀ x s0 sf,
      spec.post x s0 sf = ⌜retPost x s0 sf⌝ ∗ (Specs.Dsl.stackFrame s0 stackLen ∗ P_ro x s0))
    (hUnframed : ∀ (x : α) (s0 : State),
      Specs.Dsl.AapcsEntry s0 entry_pc →
      Specs.Dsl.WellFormedEntry s0 →
      codeLoaded s0.mem →
      Specs.Dsl.CodeIcacheSynced codeLoaded s0.icache →
      (s0.mem ⊨ Specs.Dsl.stackFrame s0 stackLen ∗ P_ro x s0) →
      ExecUntilRet prog (fun sf =>
        Specs.Dsl.Returned s0 sf ∧
        Specs.Dsl.CallingConventionPreservedWith abi s0 sf ∧
        retPost x s0 sf) s0) :
    Specs.Dsl.subroutine_ok_with abi prog codeLoaded entry_pc spec Specs.Dsl.WellFormedEntry := by
  intro x R s0 haapcs hwf hcl hic hpreR
  rw [hpreEq x s0] at hpreR
  have hpreNoR : s0.mem ⊨ Specs.Dsl.stackFrame s0 stackLen ∗ P_ro x s0 := satisfies_sepConj_left hpreR
  have hpreW : s0.mem ⊨ Specs.Dsl.stackFrame s0 stackLen := satisfies_sepConj_left hpreNoR
  rcases hpreW with ⟨h_w, hPw, hmatW⟩
  have hcov : CoversRw (Specs.Dsl.stackFrame s0 stackLen)
      (inWritePolicy [.fixed .sp (-(stackLen : Int)) 0] s0 base) := by
    refine coversRw_mono (coversRw_stackFrame_anyBase s0 base stackLen (by omega)) (fun a ha => ?_)
    simpa [inWritePolicy] using ha
  have huntag : PolicyUntagged [.fixed .sp (-(stackLen : Int)) 0] s0 base :=
    policyUntagged_of_coversRw_userVa hwf.1 hcov hPw hmatW
  have hrxDisj : ∀ a, inWritePolicy [.fixed .sp (-(stackLen : Int)) 0] s0 base a →
      s0.mem.perm a ≠ some Perm.rx :=
    rx_disjoint_of_coversRw hcov hPw hmatW
  have hexec := hUnframed x s0 haapcs hwf hcl hic hpreNoR
  have hreach := hexec.origin_preserves_bytes hchk halign hsmall hcode hcl hic
    (haapcs.1.trans hentryPc) (OriginStateRel.of_mkEntry s0 base trackedGprs cursors)
    huntag hrxDisj
  have hmono : ∀ {s : State} {P Q : State → Prop},
      StepReaches prog P s → (∀ sf, P sf → Q sf) → StepReaches prog Q s := by
    intro s P Q hr hpq
    induction hr with
    | here hp => exact StepReaches.here (hpq _ hp)
    | step hrun hprog _ ih => exact StepReaches.step hrun hprog ih
  refine hmono hreach (fun sf ⟨⟨hret, hcc, hretP⟩, hcells, hperm⟩ => ?_)
  refine Or.inl ⟨hret, hcc, ?_⟩
  rw [hpostEq x s0 sf]
  have hmem := sepProp_stack_readonly_auto_frame linuxVmMeta_onWrite_readable hlen hpreR hcells hperm
  rcases hmem with ⟨h0, ⟨h1, hR, hd1, rfl, hSP, hRh⟩, hmat⟩
  -- Build `(⌜retPost⌝ ∗ (stackFrame ∗ P_ro)) ∗ R` directly via `Heap.empty`
  refine ⟨(Specs.Dsl.Heap.empty.union h1).union hR,
    ⟨Specs.Dsl.Heap.empty.union h1, hR, ?_, rfl, ⟨Specs.Dsl.Heap.empty, h1, ?_, rfl, ⟨rfl, hretP⟩, hSP⟩, hRh⟩, ?_⟩
  · have he : Specs.Dsl.Heap.empty.union h1 = h1 := by cases h1; rfl
    rw [he]; exact hd1
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ hor => by
      rcases hor with ⟨h1', _⟩ | ⟨_, h1'⟩ <;> cases h1'⟩
  · have he : Specs.Dsl.Heap.empty.union h1 = h1 := by cases h1; rfl
    rw [he]; exact hmat

/-- **Certified Pure Read-Only Lifting** (`policy = []`, zero stores anywhere — not even to stack!):
    leaves `sf.mem = s0.mem` bit-for-bit identical, discharging the entire post-memory assertion
    `(⌜retPost⌝ ∗ P_ro) ∗ R` automatically. -/
theorem subroutine_ok_with_of_pure_readonly_origin_lift {α : Type}
    {abi : Specs.Dsl.AbiPolicy} {prog : Program} {codeLoaded : Memory → Prop}
    {base entry_pc : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx : Nat}
    {trackedGprs : List Nat} {cursors : List (Nat × Nat × Nat)}
    {P_ro : α → State → Specs.Dsl.SepProp}
    {retPost : α → State → State → Prop}
    {spec : Specs.Dsl.Spec α}
    (hchk : checkOriginBytes [] bs entryIdx (AbsState.mkEntry trackedGprs cursors) = true)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, codeLoaded m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hpreEq : ∀ x s0, spec.pre x s0 = P_ro x s0)
    (hpostEq : ∀ x s0 sf, spec.post x s0 sf = ⌜retPost x s0 sf⌝ ∗ P_ro x s0)
    (hUnframed : ∀ (x : α) (s0 : State),
      Specs.Dsl.AapcsEntry s0 entry_pc →
      Specs.Dsl.WellFormedEntry s0 →
      codeLoaded s0.mem →
      Specs.Dsl.CodeIcacheSynced codeLoaded s0.icache →
      (s0.mem ⊨ P_ro x s0) →
      ExecUntilRet prog (fun sf =>
        Specs.Dsl.Returned s0 sf ∧
        Specs.Dsl.CallingConventionPreservedWith abi s0 sf ∧
        retPost x s0 sf) s0) :
    Specs.Dsl.subroutine_ok_with abi prog codeLoaded entry_pc spec Specs.Dsl.WellFormedEntry := by
  intro x R s0 haapcs hwf hcl hic hpreR
  rw [hpreEq x s0] at hpreR
  have hpreNoR : s0.mem ⊨ P_ro x s0 := satisfies_sepConj_left hpreR
  have huntag : PolicyUntagged [] s0 base := fun _ ⟨_, hr, _⟩ => nomatch hr
  have hrxDisj : ∀ a, inWritePolicy [] s0 base a → s0.mem.perm a ≠ some Perm.rx :=
    fun _ ⟨_, hr, _⟩ => nomatch hr
  have hexec := hUnframed x s0 haapcs hwf hcl hic hpreNoR
  have hreach := hexec.origin_preserves_bytes hchk halign hsmall hcode hcl hic
    (haapcs.1.trans hentryPc) (OriginStateRel.of_mkEntry s0 base trackedGprs cursors)
    huntag hrxDisj
  have hmono : ∀ {s : State} {P Q : State → Prop},
      StepReaches prog P s → (∀ sf, P sf → Q sf) → StepReaches prog Q s := by
    intro s P Q hr hpq
    induction hr with
    | here hp => exact StepReaches.here (hpq _ hp)
    | step hrun hprog _ ih => exact StepReaches.step hrun hprog ih
  refine hmono hreach (fun sf ⟨⟨hret, hcc, hretP⟩, hcells, _⟩ => ?_)
  refine Or.inl ⟨hret, hcc, ?_⟩
  rw [hpostEq x s0 sf]
  have hmEq : sf.mem = s0.mem := by
    apply Mem.ext; funext a; exact hcells a (fun ⟨_, hr, _⟩ => nomatch hr)
  rw [hmEq]
  rcases hpreR with ⟨h0, ⟨h1, hR, hd1, rfl, hPro, hRh⟩, hmat⟩
  refine ⟨(Specs.Dsl.Heap.empty.union h1).union hR,
    ⟨Specs.Dsl.Heap.empty.union h1, hR, ?_, rfl, ⟨Specs.Dsl.Heap.empty, h1, ?_, rfl, ⟨rfl, hretP⟩, hPro⟩, hRh⟩, ?_⟩
  · have he : Specs.Dsl.Heap.empty.union h1 = h1 := by cases h1; rfl
    rw [he]; exact hd1
  · exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ hor => by
      rcases hor with ⟨h1', _⟩ | ⟨_, h1'⟩ <;> cases h1'⟩
  · have he : Specs.Dsl.Heap.empty.union h1 = h1 := by cases h1; rfl
    rw [he]; exact hmat

/-! ## 3. ELF64 `ElfLib.uniqueSubroutineOk` Bridges -/

/-- One-call `ElfLib.uniqueSubroutineOk` bridge combining `fastCheckUniqueSym` with
    `subroutine_ok_with_of_origin_lift`. -/
theorem elfLib_uniqueSubroutineOk_of_origin_lift {α : Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {target : List (BitVec 8)} {base entry_pc : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx : Nat} {policy : WritePolicy}
    {trackedGprs : List Nat} {cursors : List (Nat × Nat × Nat)}
    {P_w P_ro : α → State → Specs.Dsl.SepProp}
    {Q_w : α → State → State → Specs.Dsl.SepProp}
    {spec : Specs.Dsl.Spec α}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : AtomSep.DslBridge.fastCheckUniqueSym lib.bytes target entry_pc = true)
    (hchk : checkOriginBytes policy bs entryIdx (AbsState.mkEntry trackedGprs cursors) = true)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, Specs.Dsl.ElfCodeLoaded img m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hpreEq : ∀ x s0, spec.pre x s0 = P_w x s0 ∗ P_ro x s0)
    (hpostEq : ∀ x s0 sf, spec.post x s0 sf = Q_w x s0 sf ∗ P_ro x s0)
    (hcov : ∀ x s0, CoversRw (P_w x s0) (inWritePolicy policy s0 base))
    (hdom : ∀ x s0 sf, (s0.mem ⊨ P_w x s0 ∗ P_ro x s0) →
      DomSub (Q_w x s0 sf) (inWritePolicy policy s0 base))
    (hUnframed : ∀ (x : α) (s0 : State),
      Specs.Dsl.AapcsEntry s0 entry_pc →
      Specs.Dsl.WellFormedEntry s0 →
      Specs.Dsl.ElfCodeLoaded img s0.mem →
      Specs.Dsl.CodeIcacheSynced (Specs.Dsl.ElfCodeLoaded img) s0.icache →
      (s0.mem ⊨ P_w x s0 ∗ P_ro x s0) →
      ExecUntilRet Program.pureMem (fun sf =>
        Specs.Dsl.Returned s0 sf ∧
        Specs.Dsl.CallingConventionPreservedWith .sysv s0 sf ∧
        (sf.mem ⊨ Q_w x s0 sf)) s0) :
    lib.uniqueSubroutineOk (String.ofList (target.map (fun b => Char.ofNat b.toNat))) spec :=
  ⟨img, entry_pc, hparse,
    AtomSep.DslBridge.findUniqueSymAddr_of_fastCheckUniqueSym hparse hsym,
    subroutine_ok_with_of_origin_lift hchk halign hsmall hentryPc hcode
      hpreEq hpostEq hcov hdom hUnframed⟩

/-- One-call `ElfLib.uniqueSubroutineOk` bridge for pure read-only functions (`policy = []`). -/
theorem elfLib_uniqueSubroutineOk_of_pure_readonly_origin_lift {α : Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {target : List (BitVec 8)} {base entry_pc : BitVec 64} {bs : List (BitVec 8)}
    {entryIdx : Nat}
    {trackedGprs : List Nat} {cursors : List (Nat × Nat × Nat)}
    {P_ro : α → State → Specs.Dsl.SepProp}
    {retPost : α → State → State → Prop}
    {spec : Specs.Dsl.Spec α}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : AtomSep.DslBridge.fastCheckUniqueSym lib.bytes target entry_pc = true)
    (hchk : checkOriginBytes [] bs entryIdx (AbsState.mkEntry trackedGprs cursors) = true)
    (halign : base.toNat % 4 = 0)
    (hsmall : bs.length / 4 < 2 ^ 60)
    (hentryPc : entry_pc = base + BitVec.ofNat 64 (4 * entryIdx))
    (hcode : ∀ m, Specs.Dsl.ElfCodeLoaded img m → Specs.Dsl.CodeBytesLoaded base bs m)
    (hpreEq : ∀ x s0, spec.pre x s0 = P_ro x s0)
    (hpostEq : ∀ x s0 sf, spec.post x s0 sf = ⌜retPost x s0 sf⌝ ∗ P_ro x s0)
    (hUnframed : ∀ (x : α) (s0 : State),
      Specs.Dsl.AapcsEntry s0 entry_pc →
      Specs.Dsl.WellFormedEntry s0 →
      Specs.Dsl.ElfCodeLoaded img s0.mem →
      Specs.Dsl.CodeIcacheSynced (Specs.Dsl.ElfCodeLoaded img) s0.icache →
      (s0.mem ⊨ P_ro x s0) →
      ExecUntilRet Program.pureMem (fun sf =>
        Specs.Dsl.Returned s0 sf ∧
        Specs.Dsl.CallingConventionPreservedWith .sysv s0 sf ∧
        retPost x s0 sf) s0) :
    lib.uniqueSubroutineOk (String.ofList (target.map (fun b => Char.ofNat b.toNat))) spec :=
  ⟨img, entry_pc, hparse,
    AtomSep.DslBridge.findUniqueSymAddr_of_fastCheckUniqueSym hparse hsym,
    subroutine_ok_with_of_pure_readonly_origin_lift hchk halign hsmall hentryPc hcode
      hpreEq hpostEq hUnframed⟩

end ProofLib.Arm64.Origin
