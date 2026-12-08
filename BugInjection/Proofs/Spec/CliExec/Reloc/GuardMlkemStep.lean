/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
public import BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore
import BugInjection.Proofs.Spec.CliExec.RadixMem
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval
import BugInjection.Proofs.Spec.CliExec.Reloc.Invariants
import BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy

/-!
# ML-KEM Seed-Guarded Cached Relocatable Steppers (`Reloc.GuardMlkemStep`)

Provides `checkMlkemSeed` + `checkMlkemSeed_sound` (supporting both base-VA and live `SYS_mmap`
region seed buffers), the ML-KEM-guarded cached steppers (`relocStepCachedNoForkGuardMlkem`,
`relocStepCachedGuardMlkem`, `relocRunPow2CachedGuardMlkem`), and their generic demonic soundness
theorem `relocRunPow2CachedGuardMlkem_demonic`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.GuardMlkemStep

public section

set_option autoImplicit false

open Arm64 (Instr Memory Program State Step execInstPure)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet withForcedBinTree withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced ICachePlacedSound StepEntryPlaced btSetStepPlaced lookupStepEntryPlaced
  progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced keepsFrozen_trans
)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  RelocAgrees RelocState allConcreteMemTags cellAgrees_concrete_iff
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr (
  AddrLoc checkAccessLoc checkAccessLoc_sound relocRegPtr relocRegPtr_sound
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalAlu (relocForkCbz relocForkCbz_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall (CellsHavePerm TagsBounded)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  allConcreteMemTags_spec fmToMemory fmToMemory_agrees
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (
  readBytes_base_eq readBytes_eq_of_range region_range_cellAgrees
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecEval (step_pureMem_iff_pure)
open BugInjection.Proofs.Spec.CliExec.Reloc.Invariants (relocForkCbz_preserves_inv)
open BugInjection.Proofs.Spec.CliExec.Reloc.ReadOnlyHeavy (
  relocEvalInst_readOnly_extHeavy relocForkCbz_extSameHeavy
)
open BugInjection.Proofs.Spec.CliExec.Reloc.ExecCore (
  DemonicClosed ExtSameHeavyState ICacheMono RelocCont SigPreserved VisitedOk execInstPure_os_eq
  extSameHeavyState_symm extSameHeavyState_trans icacheMono_refl icacheMono_trans
  icache_step_insert isReadOnlyRelocInst relocCont_of_extSameHeavy_eqNoMem relocEvalInst
  relocEvalInst_sound_sig relocStateEq_eq relocStepCachedNoFork relocStepCachedNoForkReadOnly
  relocTryJoinCbzBy sigPreserved_trans tryJoinLoop withForcedRelocState_eq
)

/-! ## ML-KEM Seed Guard Check (`checkMlkemSeed`) -/

/-- Check that `x0` points to a readable, concrete-tagged 64-byte buffer (either in `[0, 2^47)` or
within a single live `SYS_mmap` region) whose bytes equal `allowedSeed`. -/
@[expose] def checkMlkemSeed (st : RelocState) (allowedSeed : List (BitVec 8)) : Bool :=
  match relocRegPtr st .x0 with
  | none => false
  | some (ea, bp) =>
    match checkAccessLoc st.rm bp ea 64 with
    | none => false
    | some _ =>
      st.fs.mem.canRead ea 64 &&
      allConcreteMemTags st.rm.memTags ea 64 &&
      st.fs.mem.readBytes ea 64 == allowedSeed

theorem checkMlkemSeed_sound {st : RelocState} {env : Nat → BitVec 64} {s : State}
    {allowedSeed : List (BitVec 8)}
    (hag : RelocAgrees st env s)
    (hchk : checkMlkemSeed st allowedSeed = true) :
    s.mem.readBytes (s.readReg64 .x0) 64 = allowedSeed := by
  unfold checkMlkemSeed at hchk
  cases hp : relocRegPtr st .x0 with
  | none => rw [hp] at hchk; nomatch hchk
  | some p =>
    rcases p with ⟨ea, bp⟩; rw [hp] at hchk; dsimp only at hchk
    cases hloc : checkAccessLoc st.rm bp ea 64 with
    | none => rw [hloc] at hchk; nomatch hchk
    | some loc =>
      rw [hloc] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hcr, hconc⟩, hbytes⟩
      obtain ⟨hcan, hreal, hval⟩ :
          loc.canonAddr = ea ∧ loc.realAddr env = s.readReg64 .x0 ∧ loc.Valid st.rm.regions 64 := by
        obtain ⟨_, hbp⟩ := relocRegPtr_sound hag hp
        cases bp with
        | none => exact checkAccessLoc_sound hbp hloc
        | some q => rcases q with ⟨r, off⟩; exact checkAccessLoc_sound hbp hloc
      cases loc with
      | base ea0 =>
        dsimp only [AddrLoc.canonAddr, AddrLoc.realAddr, AddrLoc.Valid] at hcan hreal hval
        subst hcan; rw [← hreal, ← readBytes_base_eq hag hval hcr hconc, hbytes]
      | region r canonEa off =>
        dsimp only [AddrLoc.canonAddr, AddrLoc.realAddr, AddrLoc.Valid] at hcan hreal hval
        rcases hval with ⟨hr, hlive, hbase, hoff⟩
        subst hcan
        have hoff_bv : (BitVec.ofNat 64 off).toNat + 64 ≤ st.rm.regions[r].size := by
          have hent := hag.regionsValid.entries r hr
          have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
          have hnext := hag.regionsValid.next_le
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hoff
        have hca := region_range_cellAgrees hag hr hlive hoff_bv
        rw [← hreal, ← hbytes, FastMem.readBytes_eq (fmToMemory_agrees st.fs.mem), hbase]
        symm
        refine readBytes_eq_of_range fun k hk => ?_
        have hk' := hca k hk
        rw [← hbase, allConcreteMemTags_spec hconc k hk, cellAgrees_concrete_iff] at hk'
        simpa [fmToMemory, hbase] using hk'.symm

/-! ## Guarded ML-KEM Cached Steppers -/

/-- Single read-only non-forking cached step that guards `mlkemFromSeedVa` with `checkMlkemSeed`. -/
@[expose] def relocStepCachedNoForkGuardMlkem (mlkemFromSeedVa : BitVec 64)
    (allowedSeed : List (BitVec 8)) (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  match st.fs.status with
  | .Running =>
    if st.fs.pc == mlkemFromSeedVa then
      if checkMlkemSeed st allowedSeed then relocStepCachedNoForkReadOnly fp ic st else none
    else relocStepCachedNoForkReadOnly fp ic st
  | _ => none

/-- Single cached step guarding `mlkemFromSeedVa` with `checkMlkemSeed`, supporting bounded `cbz`
reconvergence where every step on both diamond branches is also guarded. -/
@[expose] def relocStepCachedGuardMlkem (mlkemFromSeedVa : BitVec 64)
    (allowedSeed : List (BitVec 8)) (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced)
    (st : RelocState) : Option (BinTree StepEntryPlaced × RelocState) :=
  match st.fs.status with
  | .Running =>
    if st.fs.pc == mlkemFromSeedVa && !checkMlkemSeed st allowedSeed then none
    else
      let va := st.fs.pc.toNat
      if va % 4 == 0 && decide (va / 4 < progPlacedWordBound) then
        let idx := va / 4
        match btGet progPlacedDepth ic idx with
        | some (.instr inst) =>
          match relocEvalInst inst st with
          | some st' => some (ic, st')
          | none =>
            match relocForkCbz inst st with
            | some (st0, st1) =>
              relocTryJoinCbzBy (relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed)
                fp ic st0 st1
            | none => none
        | some .unmapped => none
        | none =>
          let e := lookupStepEntryPlaced fp idx
          withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
            match e with
            | .instr inst =>
              match relocEvalInst inst st with
              | some st' => some (ic', st')
              | none =>
                match relocForkCbz inst st with
                | some (st0, st1) =>
                  relocTryJoinCbzBy (relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed)
                    fp ic' st0 st1
                | none => none
            | .unmapped => none
      else none
  | _ => none

/-- Execute up to `2 ^ k` ML-KEM-guarded relocatable steps by recursive doubling. -/
@[expose] def relocRunPow2CachedGuardMlkem (mlkemFromSeedVa : BitVec 64)
    (allowedSeed : List (BitVec 8)) (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → RelocState → Option (BinTree StepEntryPlaced × RelocState)
  | 0, ic, st =>
    match st.fs.status with
    | .Running => relocStepCachedGuardMlkem mlkemFromSeedVa allowedSeed fp ic st
    | _ => some (ic, st)
  | k + 1, ic, st =>
    match st.fs.status with
    | .Running =>
      match relocRunPow2CachedGuardMlkem mlkemFromSeedVa allowedSeed fp k ic st with
      | some (ic1, st1) => relocRunPow2CachedGuardMlkem mlkemFromSeedVa allowedSeed fp k ic1 st1
      | none => none
    | _ => some (ic, st)

/-- Per-state seed-guard obligation at `mlkemFromSeedVa`. -/
abbrev SeedOk (mlkemFromSeedVa : BitVec 64) (allowedSeed : List (BitVec 8)) (u : State) : Prop :=
  u.pc = mlkemFromSeedVa → u.mem.readBytes (u.readReg64 .x0) 64 = allowedSeed

/-! ## Generic Demonic Soundness -/

private theorem relocStepCachedNoForkReadOnly_step {fp : FastProgPlaced} {m0 : Memory}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedNoForkReadOnly fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧ ExtSameHeavyState st' st ∧
    st.fs.status = .Running ∧ st.fs.pc.toNat / 4 < progPlacedWordBound ∧
    btGet progPlacedDepth ic' (st.fs.pc.toNat / 4) ≠ none ∧
    ∀ env s, RelocAgrees st env s → CellsHavePerm st.fs.mem → TagsBounded st.rm →
      m0.KeepsFrozen s.mem →
      (∃ s', Step Program.pureMem s s') ∧
      ∀ s', Step Program.pureMem s s' →
        ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
          m0.KeepsFrozen s'.mem ∧ SigPreserved s s' := by
  unfold relocStepCachedNoForkReadOnly at hstep
  revert hstep; cases hst : st.fs.status <;> intro hstep
  · dsimp only at hstep; split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hmod, hlt⟩
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep; have hlk := hic _ hlt e hget
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInst inst st with
            | none => rw [hev] at hstep; nomatch hstep
            | some st1 =>
              rw [hev] at hstep; dsimp only at hstep; rw [withForcedRelocState_eq] at hstep; injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic, icacheMono_refl ic, relocEvalInst_readOnly_extHeavy hro hev, rfl, hlt,
                by rw [hget]; nofun, fun env s hag hcl htb hkf => ?_⟩
              have hrun : s.status = .Running := hag.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
                have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
                rw [hlk'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
              refine ⟨hex, fun s1 hs1 => ?_⟩
              obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
              exact ⟨env1, hag1, hcl1, htb1, keepsFrozen_trans hkf hkf1, hm1, hp1, ha1⟩
      | none =>
        rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
        obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
        cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
          cases hro : isReadOnlyRelocInst inst with
          | false => rw [hro] at hstep; simp at hstep
          | true =>
            rw [hro] at hstep; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            cases hev : relocEvalInst inst st with
            | none => rw [hev] at hstep; nomatch hstep
            | some st1 =>
              rw [hev] at hstep; dsimp only at hstep; rw [withForcedRelocState_eq] at hstep; injection hstep with hp; injection hp with h1 h2; subst h1 h2
              refine ⟨hic1, hmono1, relocEvalInst_readOnly_extHeavy hro hev, rfl, hlt,
                by rw [hget1]; nofun, fun env s hag hcl htb hkf => ?_⟩
              have hrun : s.status = .Running := hag.status.symm.trans hst
              have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
                have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
                have he' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact he
                rw [he'] at this; exact this
              obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
              refine ⟨hex, fun s1 hs1 => ?_⟩
              obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
              exact ⟨env1, hag1, hcl1, htb1, keepsFrozen_trans hkf hkf1, hm1, hp1, ha1⟩
    · nomatch hstep
  all_goals nomatch hstep

private theorem relocStepCachedNoForkGuardMlkem_demonic {fp : FastProgPlaced} {m0 : Memory}
    {mlkemFromSeedVa : BitVec 64} {allowedSeed : List (BitVec 8)}
    {OtherOk K : State → Prop} {sSig : State}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧ ExtSameHeavyState st' st ∧
    (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
      VisitedOk ic' OtherOk → RelocCont m0 sSig K st' → RelocCont m0 sSig K st) := by
  have finish : (∀ env s, RelocAgrees st env s → SeedOk mlkemFromSeedVa allowedSeed s) →
      relocStepCachedNoForkReadOnly fp ic st = some (ic', st') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧ ExtSameHeavyState st' st ∧
      (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
        VisitedOk ic' OtherOk → RelocCont m0 sSig K st' → RelocCont m0 sSig K st) :=
    fun hseed hnf => by
      obtain ⟨hic', hmono, hheavy, hst, hlt, hget, hst_step⟩ := relocStepCachedNoForkReadOnly_step hfp hic hnf
      refine ⟨hic', hmono, hheavy, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
      obtain ⟨hex, hall⟩ := hst_step env s hag hcl htb hkf
      have hrun : s.status = .Running := hag.status.symm.trans hst
      have hoth : OtherOk s := hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc]; exact hget)
      refine hK_step s hrun ⟨hoth, hseed env s hag⟩ hex fun s1 hs1 => ?_
      obtain ⟨env1, hag1, hcl1, htb1, hkf1, hsig1⟩ := hall s1 hs1
      exact hK' env1 s1 hag1 hcl1 htb1 hkf1 (sigPreserved_trans hsig hsig1)
  unfold relocStepCachedNoForkGuardMlkem at hstep
  revert hstep; cases st.fs.status <;> intro hstep
  · dsimp only at hstep
    by_cases hpc : (st.fs.pc == mlkemFromSeedVa) = true
    · simp only [hpc, ↓reduceIte] at hstep; split at hstep
      · rename_i hchk
        exact finish (fun _ _ hag _ => checkMlkemSeed_sound hag hchk) hstep
      · nomatch hstep
    · simp only [Bool.eq_false_iff.mpr hpc, Bool.false_eq_true, ↓reduceIte] at hstep
      exact finish (fun _ _ hag heq => absurd (beq_iff_eq.mpr (hag.pc.trans heq)) hpc) hstep
  all_goals nomatch hstep

private theorem tryJoinLoopGuardMlkem_demonic {fp : FastProgPlaced} {m0 : Memory}
    {mlkemFromSeedVa : BitVec 64} {allowedSeed : List (BitVec 8)}
    {OtherOk K : State → Prop} {sSig : State}
    (hfp : FastProgSoundPlaced fp m0) :
    ∀ {fuel ic ic' st0 st1 stJ},
      ICachePlacedSound fp ic →
      ExtSameHeavyState st0 st1 →
      tryJoinLoop (relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed)
        fp fuel ic st0 st1 = some (ic', stJ) →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
        VisitedOk ic' OtherOk → RelocCont m0 sSig K stJ →
        RelocCont m0 sSig K st0 ∧ RelocCont m0 sSig K st1)
  | fuel, ic, ic', st0, st1, stJ, hic, hheavy, hloop => by
    unfold tryJoinLoop at hloop; split at hloop
    · rename_i heq_b
      injection hloop with hp; injection hp with h1 h2; subst h1 h2
      simp only [Bool.and_eq_true] at heq_b
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK =>
        ⟨hK, relocCont_of_extSameHeavy_eqNoMem hheavy heq_b.2 hK⟩⟩
    · cases fuel with
      | zero => nomatch hloop
      | succ fuel' =>
        dsimp only at hloop; split at hloop
        · cases hs : relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed fp ic st0 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, st0'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh0, hlift1⟩ := relocStepCachedNoForkGuardMlkem_demonic hfp hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoopGuardMlkem_demonic hfp hic1
              (extSameHeavyState_trans hh0 hheavy) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 OtherOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0', hK1⟩ := hih hK_step hOk hKJ
            exact ⟨hlift1 hK_step hOk1 hK0', hK1⟩
        · cases hs : relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed fp ic st1 with
          | none => rw [hs] at hloop; nomatch hloop
          | some p =>
            rcases p with ⟨ic1, st1'⟩; rw [hs] at hloop
            obtain ⟨hic1, hmono1, hh1, hlift1⟩ := relocStepCachedNoForkGuardMlkem_demonic hfp hic hs
            obtain ⟨hic', hmono2, hih⟩ := tryJoinLoopGuardMlkem_demonic hfp hic1
              (extSameHeavyState_trans hheavy (extSameHeavyState_symm hh1)) hloop
            refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hKJ => ?_⟩
            have hOk1 : VisitedOk ic1 OtherOk :=
              fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
            obtain ⟨hK0, hK1'⟩ := hih hK_step hOk hKJ
            exact ⟨hK0, hlift1 hK_step hOk1 hK1'⟩

/-- Generic demonic soundness for `relocStepCachedGuardMlkem`. -/
theorem relocStepCachedGuardMlkem_demonic {fp : FastProgPlaced} {m0 : Memory}
    {mlkemFromSeedVa : BitVec 64} {allowedSeed : List (BitVec 8)}
    {OtherOk K : State → Prop} {sSig : State}
    {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState}
    (hfp : FastProgSoundPlaced fp m0) (hic : ICachePlacedSound fp ic)
    (hstep : relocStepCachedGuardMlkem mlkemFromSeedVa allowedSeed fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
    (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
      VisitedOk ic' OtherOk → RelocCont m0 sSig K st' → RelocCont m0 sSig K st) := by
  have handle_instr : ∀ {ic1 : BinTree StepEntryPlaced} {inst : Instr},
      ICachePlacedSound fp ic1 → ICacheMono ic ic1 →
      st.fs.status = .Running → st.fs.pc.toNat % 4 = 0 →
      st.fs.pc.toNat / 4 < progPlacedWordBound →
      lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) = .instr inst →
      btGet progPlacedDepth ic1 (st.fs.pc.toNat / 4) ≠ none →
      (∀ env s, RelocAgrees st env s → SeedOk mlkemFromSeedVa allowedSeed s) →
      (match relocEvalInst inst st with
       | some st1 => some (ic1, st1)
       | none => match relocForkCbz inst st with
         | some (st0, st1) =>
           relocTryJoinCbzBy (relocStepCachedNoForkGuardMlkem mlkemFromSeedVa allowedSeed)
             fp ic1 st0 st1
         | none => none) = some (ic', st') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
        VisitedOk ic' OtherOk → RelocCont m0 sSig K st' → RelocCont m0 sSig K st) :=
    fun {ic1 inst} hic1 hmono1 hst hmod hlt hlk hget1 hseed hbr => by
      cases hev : relocEvalInst inst st with
      | some st1 =>
        rw [hev] at hbr; injection hbr with hp; injection hp with h1 h2; subst h1 h2
        refine ⟨hic1, hmono1, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
        have hrun : s.status = .Running := hag.status.symm.trans hst
        have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
          have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
          have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
          rw [hlk'] at this; exact this
        obtain ⟨hex, hall⟩ := relocEvalInst_sound_sig hrun hfetch hag hcl htb hev
        refine hK_step s hrun
          ⟨hOk s (by rw [← hag.pc]; exact hlt) (by rw [← hag.pc]; exact hget1), hseed env s hag⟩
          hex fun s1 hs1 => ?_
        obtain ⟨env1, hag1, hcl1, htb1, hkf1, hm1, hp1, ha1⟩ := hall s1 hs1
        exact hK' env1 s1 hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1)
          (sigPreserved_trans hsig ⟨hm1, hp1, ha1⟩)
      | none =>
        rw [hev] at hbr
        cases hfk : relocForkCbz inst st with
        | none => rw [hfk] at hbr; nomatch hbr
        | some pair =>
          rcases pair with ⟨st0, st1⟩; rw [hfk] at hbr
          obtain ⟨hic', hmono2, hjoin⟩ := tryJoinLoopGuardMlkem_demonic hfp hic1
            (relocForkCbz_extSameHeavy hfk) hbr
          refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' env s hag hcl htb hkf hsig => ?_⟩
          have hrun : s.status = .Running := hag.status.symm.trans hst
          have hfetch : Program.pureMem.fetchMem s.mem s.pc = some inst := by
            have := hfp s.pc s.mem hkf (by rw [← hag.pc]; exact hmod)
            have hlk' : lookupStepEntryPlaced fp (s.pc.toNat / 4) = .instr inst := by rw [← hag.pc]; exact hlk
            rw [hlk'] at this; exact this
          obtain ⟨hne, hor, hkf1⟩ := relocForkCbz_sound hag hfk
          obtain ⟨hcl0, htb0, hcl1, htb1⟩ := relocForkCbz_preserves_inv hfk hcl htb
          obtain ⟨hK0, hK1⟩ := hjoin hK_step hOk hK'
          have hget' : btGet progPlacedDepth ic' (s.pc.toNat / 4) ≠ none := fun hnone =>
            hget1 (hmono2 _ hlt (by rw [hag.pc]; exact hnone))
          refine hK_step s hrun ⟨hOk s (by rw [← hag.pc]; exact hlt) hget', hseed env s hag⟩
            ⟨execInstPure inst s, Step.exec hrun hfetch hne⟩ fun s' hs' => ?_
          rw [(step_pureMem_iff_pure hrun hfetch hne s').mp hs']
          have hos := execInstPure_os_eq inst s
          have hsig' : SigPreserved sSig (execInstPure inst s) :=
            sigPreserved_trans hsig ⟨congrArg (·.sigMask) hos, congrArg (·.sigPending) hos,
              congrArg (·.sigActions) hos⟩
          rcases hor with hag0 | hag1
          · exact hK0 env _ hag0 hcl0 htb0 (keepsFrozen_trans hkf hkf1) hsig'
          · exact hK1 env _ hag1 hcl1 htb1 (keepsFrozen_trans hkf hkf1) hsig'
  unfold relocStepCachedGuardMlkem at hstep
  revert hstep; cases hst : st.fs.status <;> intro hstep
  · dsimp only at hstep; split at hstep
    · nomatch hstep
    · rename_i hguard
      have hseed : ∀ env s, RelocAgrees st env s → SeedOk mlkemFromSeedVa allowedSeed s := by
        intro env s hag heq
        have hpc : (st.fs.pc == mlkemFromSeedVa) = true := beq_iff_eq.mpr (hag.pc.trans heq)
        have hchk : checkMlkemSeed st allowedSeed = true := by
          cases hc : checkMlkemSeed st allowedSeed
          · exfalso; apply hguard; simp [hpc, hc]
          · rfl
        exact checkMlkemSeed_sound hag hchk
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hmod, hlt⟩
        cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
        | some e =>
          rw [hget] at hstep; have hlk := hic _ hlt e hget
          cases e with
          | unmapped => nomatch hstep
          | instr inst =>
            exact handle_instr hic (icacheMono_refl ic) hst hmod hlt hlk (by rw [hget]; nofun) hseed hstep
        | none =>
          rw [hget] at hstep; rw [withForcedBinTree_eq] at hstep
          obtain ⟨hic1, hmono1, hget1⟩ := icache_step_insert hic hlt
          cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
          | unmapped => rw [he] at hstep; nomatch hstep
          | instr inst =>
            rw [he] at hstep hic1 hmono1 hget1; dsimp only at hstep
            exact handle_instr hic1 hmono1 hst hmod hlt he (by rw [hget1]; nofun) hseed hstep
      · nomatch hstep
  all_goals nomatch hstep

/-- Generic demonic soundness for `relocRunPow2CachedGuardMlkem`. -/
theorem relocRunPow2CachedGuardMlkem_demonic {fp : FastProgPlaced} {m0 : Memory}
    {mlkemFromSeedVa : BitVec 64} {allowedSeed : List (BitVec 8)}
    {OtherOk K : State → Prop} {sSig : State}
    (hfp : FastProgSoundPlaced fp m0) :
    ∀ {k : Nat} {ic ic' : BinTree StepEntryPlaced} {st st' : RelocState},
      ICachePlacedSound fp ic →
      relocRunPow2CachedGuardMlkem mlkemFromSeedVa allowedSeed fp k ic st = some (ic', st') →
      ICachePlacedSound fp ic' ∧ ICacheMono ic ic' ∧
      (DemonicClosed (fun u => OtherOk u ∧ SeedOk mlkemFromSeedVa allowedSeed u) K →
        VisitedOk ic' OtherOk → RelocCont m0 sSig K st' → RelocCont m0 sSig K st)
  | 0, ic, ic', st, st', hic, hrun => by
    unfold relocRunPow2CachedGuardMlkem at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · exact relocStepCachedGuardMlkem_demonic hfp hic hrun
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩
  | k + 1, ic, ic', st, st', hic, hrun => by
    unfold relocRunPow2CachedGuardMlkem at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · cases h1 : relocRunPow2CachedGuardMlkem mlkemFromSeedVa allowedSeed fp k ic st with
      | none => rw [h1] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, st1⟩; rw [h1] at hrun
        obtain ⟨hic1, hmono1, hlift1⟩ := relocRunPow2CachedGuardMlkem_demonic hfp hic h1
        obtain ⟨hic', hmono2, hlift2⟩ := relocRunPow2CachedGuardMlkem_demonic hfp hic1 hrun
        refine ⟨hic', icacheMono_trans hmono1 hmono2, fun hK_step hOk hK' => ?_⟩
        have hOk1 : VisitedOk ic1 OtherOk :=
          fun u hlt hne => hOk u hlt (fun hnone => hne (hmono2 _ hlt hnone))
        exact hlift1 hK_step hOk1 (hlift2 hK_step hOk hK')
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, icacheMono_refl ic, fun _ _ hK => hK⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.GuardMlkemStep
