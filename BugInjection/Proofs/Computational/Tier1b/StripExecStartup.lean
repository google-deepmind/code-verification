/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1b.MutantStartup
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

/-!
# Stripped-Execute Aborting Whole-Process Adequacy (`Tier1b.StripExecStartup`)

Composes `MutantStartup.cli_mutant_start_execAt_abort` with `StripExecAvoid` (`stripExecElfImage`,
`stripExecElfImage_loadState`, `loadState_noWeirdExec`, `stripExec_runsTo_sound`) to turn an
aborting-`main` `ExecAt onExit` proof carved on `stripExecMem (inRange badLo badHi) s0.mem` into:
1. a real `ProcessExitsWith Program.pureMem s0 out` witness with `onExit out`, and
2. an unconditional execution-avoidance invariant `∀ u, Steps Program.pureMem s0 u →
   u.status = .Running → ∀ k < 4, inRange badLo badHi (u.pc + k) = false`.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1b.StripExecStartup

open Arm64 (Mem Perm Program State Steps USER_VA_LIMIT)
open Arm64.Process (
  ElfImage MtState ProcessExitsWith ProcessInit ProcessInputs ProcessOutcome ProcessRunsTo
  STACK_BASE_MIN
  arm64ElfCfg insertRegionSorted listReadU16LE listReadU32LE listReadU64LE
  pageAlignDown pageAlignUp parseProgramHeader parseProgramHeaders
  regionAlignedValid regionsDisjointAndAligned
)
open AtomSep (
  Entails ExecAt SepPersistent SepProp cpuProfileOwn emp fullStateWorldTreeAt memPool
  elf_loadState_adequacy_fsTree_at_cpu elf_loadState_adequacy_singleState_fsTree_at_cpu
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.Process (execveAuxvPtr)
open VerifiedLibraries.MuslRust (MuslRustTlsPhdrLayout)
open VerifiedLibraries.Mallocng (mkMallocngIfaceGib2_ctx_of_loaded mkMallocngIfaceGib2_init_heapCore)
open CryptoVerification.SignalSession (
  ArgvFitsInitialStack Inputs LoadablePath PrintableAsciiArg cliProcessInputs
)
open LibsignalBinary.Proofs.SignalSession.Cli.Parity (LoadableFile)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentAuxvEntries transparentRandomAddr
)
open LibsignalBinary.Proofs.LinkBase (LibsignalCliStaticWritable)
open LibsignalBinary.Proofs.Cli.MainExecStartup1 (
  brk_bounds_of_wellFormed cliInputs0 cliMuslAllocDepsGib2 cliMuslAllocDepsGib2_ctx
  cli_loadState_ok cli_loadState_sp_and_cap loadState_eq_with_cpu loadState_mem_eq_of_cpu
  loadState_ok_iff_baseline loadState_ok_of_baseline loadState_sp_eq_of_cpu
)
open LibsignalBinary.Proofs.Cli.MainExecStartup (cliShaHwStorageInv)
open BugInjection.Proofs.Computational.Tier1b.MutantStartup (
  CliMainStepAbortAt MutantCliStartupPlacement MutantStartupCliCtx MutantStartupCoreLoaded
  cli_mutant_start_execAt_abort mutantMkMallocngGib2OnExit
)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  BadFrozen except_ite_err_ok exitsWith_of_processRunsTo inRange loadCellAt_append
  loadState_noWeirdExec regionAlignedValid_of_mem stripExecElfImage
  stripExecElfImage_loadState stripExecMem stripExecState stripExec_avoid_sound
)

/-! ## 1. Frozen-Segment Coverage from ELF64 Program Headers -/

/-- Check whether some non-empty `PT_LOAD` (`p_type = 1`) program header in `ph` has frozen
permissions (`PF_R` or `PF_X`, without `PF_W`) and covers `[lo, hi)` after page alignment. -/
@[expose] def checkPhdrsRangeFrozen (lo hi : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => false
  | n + 1, ph =>
    let pType  := listReadU32LE ph 0
    let pFlags := listReadU32LE ph 4
    let pVaddr := listReadU64LE ph 16
    let pMemsz := listReadU64LE ph 40
    if pType == 1 && pMemsz != 0 && ((pFlags &&& 4) != 0 || (pFlags &&& 1) != 0) &&
       ((pFlags &&& 2) == 0) &&
       decide (pageAlignDown pVaddr ≤ lo) && decide (hi ≤ pageAlignUp (pVaddr + pMemsz)) then
      true
    else
      checkPhdrsRangeFrozen lo hi n (ph.drop 56)

private theorem mem_insertRegionSorted_self (r : Arm64.Snapshot.Region)
    (rs : List Arm64.Snapshot.Region) : r ∈ insertRegionSorted r rs := by
  induction rs with
  | nil => simp [insertRegionSorted]
  | cons q qs ih =>
    unfold insertRegionSorted
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ih

private theorem mem_insertRegionSorted_of_mem {r x : Arm64.Snapshot.Region}
    {rs : List Arm64.Snapshot.Region} (h : r ∈ rs) : r ∈ insertRegionSorted x rs := by
  induction rs with
  | nil => cases h
  | cons q qs ih =>
    unfold insertRegionSorted
    split
    · exact List.mem_cons_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h')

private theorem parseProgramHeader_mono {bytes : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat}
    {ph : List (BitVec 8)} {regs regs' : List Arm64.Snapshot.Region}
    {phdr phdr' : BitVec 64} {mx mx' : Nat}
    (h : parseProgramHeader bytes fileSize ph ePhoff ePhBytes regs phdr mx =
      Except.ok (regs', phdr', mx')) :
    ∀ r ∈ regs, r ∈ regs' := by
  unfold parseProgramHeader Arm64.Process.parseProgramHeaderFor at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · simp only [h0, ↓reduceIte] at h; injection h with h; cases h; exact fun _ hr => hr
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (listReadU32LE ph 0 == 2) = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : (listReadU32LE ph 0 == 3) = true
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h6 : (listReadU32LE ph 0 == 6) = true
        · simp only [h6, ↓reduceIte] at h; injection h with h; cases h; exact fun _ hr => hr
        · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hs : (listReadU32LE ph 0 == 0x6474e551) = true
          · simp only [hs, ↓reduceIte] at h
            split at h
            · cases h
            · injection h with h; cases h; exact fun _ hr => hr
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
            by_cases ho : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
                listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
                listReadU32LE ph 0 == 0x6474e553 ||
                (arm64ElfCfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = true
            · simp only [ho, ↓reduceIte] at h; injection h with h; cases h; exact fun _ hr => hr
            · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
              by_cases h1 : (listReadU32LE ph 0 == 1) = true
              · simp only [h1, ↓reduceIte] at h
                by_cases hm0 : (listReadU64LE ph 40 == 0) = true
                · simp only [hm0, ↓reduceIte] at h; cases h
                · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  have h := (except_ite_err_ok h).2
                  injection h with h; cases h
                  exact fun _ hr => mem_insertRegionSorted_of_mem hr
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseProgramHeaders_mono {bytes : List (BitVec 8)} {fileSize ePhoff ePhBytes : Nat} :
    ∀ {n : Nat} {ph : List (BitVec 8)} {regs regs' : List Arm64.Snapshot.Region}
      {phdr phdr' : BitVec 64} {mx mx' : Nat},
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n ph regs phdr mx =
        Except.ok (regs', phdr', mx') →
      ∀ r ∈ regs, r ∈ regs'
  | 0, _, _, _, _, _, _, _, h => by
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at h
    dsimp only [pure, Except.pure] at h; injection h with h; cases h; exact fun _ hr => hr
  | n + 1, ph, regs, regs', phdr, phdr', mx, mx', h => by
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at h
    dsimp only [bind, Except.bind] at h
    cases h1 : Arm64.Process.parseProgramHeaderFor arm64ElfCfg bytes fileSize ph ePhoff ePhBytes regs phdr mx with
    | error e => rw [h1] at h; cases h
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩
      rw [h1] at h
      exact fun r hr => parseProgramHeaders_mono h r (parseProgramHeader_mono h1 r hr)

private theorem parseProgramHeader_frozen_hit {bytes : List (BitVec 8)}
    {ePhoff ePhBytes lo hi : Nat} {ph : List (BitVec 8)}
    {regs regs' : List Arm64.Snapshot.Region} {phdr phdr' : BitVec 64} {mx mx' : Nat}
    (h : parseProgramHeader bytes bytes.length ph ePhoff ePhBytes regs phdr mx =
      Except.ok (regs', phdr', mx'))
    (htype : listReadU32LE ph 0 = 1)
    (hmemsz : listReadU64LE ph 40 ≠ 0)
    (hrx : ((listReadU32LE ph 4 &&& 4) != 0 || (listReadU32LE ph 4 &&& 1) != 0) = true)
    (hnow : (listReadU32LE ph 4 &&& 2) = 0)
    (hlo : pageAlignDown (listReadU64LE ph 16) ≤ lo)
    (hhi : hi ≤ pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40)) :
    ∃ r ∈ regs', r.perm.frozen = true ∧
      r.start.toNat ≤ lo ∧ hi ≤ r.start.toNat + r.bytes.length := by
  unfold parseProgramHeader Arm64.Process.parseProgramHeaderFor at h
  dsimp only [bind, Except.bind, pure, Except.pure] at h
  have h1 : (listReadU32LE ph 0 == 1) = true := beq_iff_eq.mpr htype
  have h0 : (listReadU32LE ph 0 == 0) = false := by rw [htype]; decide
  have h2 : (listReadU32LE ph 0 == 2) = false := by rw [htype]; decide
  have h3 : (listReadU32LE ph 0 == 3) = false := by rw [htype]; decide
  have h6 : (listReadU32LE ph 0 == 6) = false := by rw [htype]; decide
  have hs : (listReadU32LE ph 0 == 0x6474e551) = false := by rw [htype]; decide
  have ho : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 ||
      (arm64ElfCfg.acceptArmExidx && listReadU32LE ph 0 == 0x70000002)) = false := by
    rw [htype]; decide
  have hm0 : (listReadU64LE ph 40 == 0) = false := beq_false_of_ne hmemsz
  simp only [h0, h2, h3, h6, hs, ho, h1, hm0, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h⟩ := except_ite_err_ok h
  obtain ⟨hf_le, h⟩ := except_ite_err_ok h
  obtain ⟨_, h⟩ := except_ite_err_ok h
  obtain ⟨_, h⟩ := except_ite_err_ok h
  obtain ⟨_, h⟩ := except_ite_err_ok h
  obtain ⟨_, h⟩ := except_ite_err_ok h
  obtain ⟨hf_not_lt, h⟩ := except_ite_err_ok h
  obtain ⟨hva, h⟩ := except_ite_err_ok h
  injection h with h; cases h
  set pFlags := listReadU32LE ph 4
  set pOffset := listReadU64LE ph 8
  set pVaddr := listReadU64LE ph 16
  set pFilesz := listReadU64LE ph 32
  set pMemsz := listReadU64LE ph 40
  have hw_false : ((pFlags &&& 2) != 0) = false := by simp [hnow]
  have hf_eq : pFilesz = pMemsz := by
    have hlt : ¬ (pFilesz < pMemsz) := fun hlt => hf_not_lt (by simp [hlt, hw_false])
    omega
  have hperm_frozen :
      ({ r := (pFlags &&& 4) != 0, w := (pFlags &&& 2) != 0, x := (pFlags &&& 1) != 0 } : Perm).frozen = true := by
    unfold Perm.frozen; simp only [hw_false, Bool.not_false, Bool.and_true]
    exact hrx
  have hps_le : pageAlignDown pVaddr ≤ pVaddr := AtomSep.Pure.pageAlignDown_le pVaddr
  have hpe_ge : pVaddr + pMemsz ≤ pageAlignUp (pVaddr + pMemsz) :=
    AtomSep.Pure.le_pageAlignUp (pVaddr + pMemsz)
  have hlim : arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := rfl
  have hpe_le : pageAlignUp (pVaddr + pMemsz) ≤ 2 ^ 48 := by omega
  have hps_lt : pageAlignDown pVaddr < 2 ^ 64 := by omega
  refine ⟨_, mem_insertRegionSorted_self _ regs, hperm_frozen, ?_, ?_⟩
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hps_lt]; omega
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hps_lt, hf_eq, beq_self_eq_true, ↓reduceIte]
    set regionSize := pageAlignUp (pVaddr + pMemsz) - pageAlignDown pVaddr
    set fileStart := pOffset - (pVaddr - pageAlignDown pVaddr)
    set avail := Nat.min regionSize (bytes.length - fileStart)
    have hav1 : avail ≤ regionSize := Nat.min_le_left _ _
    have hav2 : avail ≤ bytes.length - fileStart := Nat.min_le_right _ _
    have hlen_fb : ((bytes.drop fileStart).take avail).length = avail := by
      rw [List.length_take, List.length_drop]; omega
    have hlen_rb :
        (if regionSize - avail == 0 then (bytes.drop fileStart).take avail
         else (bytes.drop fileStart).take avail ++ List.replicate (regionSize - avail) 0#8).length =
        regionSize := by
      split
      · rename_i hz; simp only [beq_iff_eq] at hz; omega
      · rw [List.length_append, hlen_fb, List.length_replicate]; omega
    rw [hlen_rb]; omega

private theorem parseProgramHeaders_rangeFrozen {bytes : List (BitVec 8)}
    {ePhoff ePhBytes lo hi : Nat} :
    ∀ {n : Nat} {ph : List (BitVec 8)} {regs regs' : List Arm64.Snapshot.Region}
      {phdr phdr' : BitVec 64} {mx mx' : Nat},
      parseProgramHeaders bytes bytes.length ePhoff ePhBytes n ph regs phdr mx =
        Except.ok (regs', phdr', mx') →
      checkPhdrsRangeFrozen lo hi n ph = true →
      ∃ r ∈ regs', r.perm.frozen = true ∧
        r.start.toNat ≤ lo ∧ hi ≤ r.start.toNat + r.bytes.length
  | 0, _, _, _, _, _, _, _, _, hchk => by simp [checkPhdrsRangeFrozen] at hchk
  | n + 1, ph, regs, regs', phdr, phdr', mx, mx', h, hchk => by
    unfold parseProgramHeaders Arm64.Process.parseProgramHeadersFor at h
    dsimp only [bind, Except.bind] at h
    cases h1 : Arm64.Process.parseProgramHeaderFor arm64ElfCfg bytes bytes.length ph ePhoff ePhBytes regs phdr mx with
    | error e => rw [h1] at h; cases h
    | ok res =>
      rcases res with ⟨regs1, phdr1, mx1⟩
      rw [h1] at h
      unfold checkPhdrsRangeFrozen at hchk
      dsimp only at hchk
      split at hchk
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨⟨htype, hmemsz⟩, hrx⟩, hnow⟩, hlo⟩, hhi⟩ := hcond
        obtain ⟨r, hr1, hfr, hst, hen⟩ :=
          parseProgramHeader_frozen_hit h1 htype hmemsz hrx hnow hlo hhi
        exact ⟨r, parseProgramHeaders_mono h r hr1, hfr, hst, hen⟩
      · exact parseProgramHeaders_rangeFrozen h hchk

/-- If `ElfImage.parse bytes = .ok img` and `checkPhdrsRangeFrozen lo hi` succeeds on `bytes`'s
program header table, then every byte in `inRange lo hi` lies in a frozen `PT_LOAD` segment of
`img.segments`. -/
theorem parse_rangeFrozen {bytes : List (BitVec 8)} {img : ElfImage} {lo hi : Nat}
    (hparse : ElfImage.parse bytes = .ok img)
    (hchk : checkPhdrsRangeFrozen lo hi (listReadU16LE bytes 56)
      (bytes.drop (listReadU64LE bytes 32)) = true) :
    ∀ a : BitVec 64, inRange lo hi a = true →
      ∃ r ∈ img.segments, r.perm.frozen = true ∧
        r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length := by
  unfold ElfImage.parse ElfImage.parseFor at hparse
  dsimp only [bind, Except.bind, pure, Except.pure] at hparse
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  have hparse := (except_ite_err_ok hparse).2
  cases hph : Arm64.Process.parseProgramHeadersFor arm64ElfCfg bytes bytes.length
      (listReadU64LE bytes 32) (listReadU16LE bytes 56 * 56) (listReadU16LE bytes 56)
      (bytes.drop (listReadU64LE bytes 32)) [] 0#64 0 with
  | error e => rw [hph] at hparse; cases hparse
  | ok res =>
    rcases res with ⟨regs, phdrVaddr, maxEnd⟩
    rw [hph] at hparse
    cases hsym : Arm64.Process.parseSymtab bytes bytes.length (listReadU64LE bytes 40)
        (listReadU16LE bytes 58) (listReadU16LE bytes 60) with
    | error e => rw [hsym] at hparse; cases hparse
    | ok syms =>
      rw [hsym] at hparse
      have hparse := (except_ite_err_ok hparse).2
      injection hparse with himg; subst himg
      obtain ⟨r, hr, hfr, hst, hen⟩ := parseProgramHeaders_rangeFrozen hph hchk
      intro a ha
      have ha' : lo ≤ a.toNat ∧ a.toNat < hi := by
        unfold inRange at ha; exact of_decide_eq_true ha
      exact ⟨r, hr, hfr, by omega, by omega⟩

private theorem loadCellAt_mem_perm {rs : List Arm64.Snapshot.Region}
    (hdisj : regionsDisjointAndAligned rs = true)
    {r : Arm64.Snapshot.Region} (hr : r ∈ rs)
    {a : BitVec 64} (hlo : r.start.toNat ≤ a.toNat) (hhi : a.toNat < r.start.toNat + r.bytes.length) :
    ∃ vm b, Arm64.Snapshot.loadCellAt rs a = some (some (r.perm, vm), b) := by
  induction rs with
  | nil => cases hr
  | cons x xs ih =>
    have hvx := regionAlignedValid_of_mem hdisj List.mem_cons_self
    unfold regionAlignedValid Arm64.Process.regionAlignedValidFor at hvx
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvx
    have hlim : arm64ElfCfg.vaLimit.toNat = 2 ^ 48 := rfl
    have hdiffX : (a - x.start).toNat < x.bytes.length ↔
        x.start.toNat ≤ a.toNat ∧ a.toNat < x.start.toNat + x.bytes.length := by
      rw [BitVec.toNat_sub]; omega
    rcases List.mem_cons.mp hr with rfl | hr'
    · unfold Arm64.Snapshot.loadCellAt; simp only [List.findSome?_cons]
      have hlt := hdiffX.mpr ⟨hlo, hhi⟩
      simp only [hlt, ↓reduceDIte]; exact ⟨_, _, rfl⟩
    · cases xs with
      | nil => cases hr'
      | cons y ys =>
        simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
          Bool.and_eq_true, decide_eq_true_eq] at hdisj
        have hgap_all : ∀ q ∈ y :: ys, x.start.toNat + x.bytes.length ≤ q.start.toNat := by
          have hord : ∀ (l : List Arm64.Snapshot.Region), regionsDisjointAndAligned l = true →
              ∀ m, (∀ h0, l.head? = some h0 → m ≤ h0.start.toNat) →
              ∀ q ∈ l, m ≤ q.start.toNat := fun l => by
            induction l with
            | nil => intro _ _ _ _ hq; cases hq
            | cons z zs ihz =>
              intro hz m hm q hq
              have hzm := hm z rfl
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact hzm
              · cases zs with
                | nil => cases hq'
                | cons w ws =>
                  simp only [regionsDisjointAndAligned, Arm64.Process.regionsDisjointAndAlignedFor,
                    Bool.and_eq_true, decide_eq_true_eq] at hz
                  exact ihz hz.2 (z.start.toNat + z.bytes.length)
                    (fun _ h0 => by cases h0; exact hz.1.2) q hq' |> Nat.le_trans (by omega)
          exact hord (y :: ys) hdisj.2 (x.start.toNat + x.bytes.length)
            (fun _ h0 => by cases h0; exact hdisj.1.2)
        have hxr := hgap_all r hr'
        have hnotX : ¬((a - x.start).toNat < x.bytes.length) := fun hc => by
          have := hdiffX.mp hc; omega
        unfold Arm64.Snapshot.loadCellAt; simp only [List.findSome?_cons, hnotX, ↓reduceDIte]
        exact ih hdisj.2 hr'

/-- If every byte in `inRange lo hi` lies in some frozen `PT_LOAD` segment of `img.segments`,
then any loaded initial state `s0` satisfies `BadFrozen (inRange lo hi) s0.mem`. -/
theorem loadState_badFrozen_of_seg {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {lo hi : Nat} (hload : img.loadState inputs = .ok s0)
    (hseg : ∀ a : BitVec 64, inRange lo hi a = true →
      ∃ r ∈ img.segments, r.perm.frozen = true ∧
        r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length) :
    BadFrozen (inRange lo hi) s0.mem := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, pure, Except.pure] at hload
  obtain ⟨hwfN, hload⟩ := except_ite_err_ok hload
  have hwf : img.WellFormed = true := by simpa using hwfN
  have hdisj : regionsDisjointAndAligned img.segments = true := by
    unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf
    simp only [Bool.and_eq_true] at hwf; exact hwf.1.1.1.2
  have hload := (except_ite_err_ok (except_ite_err_ok hload).2).2
  cases hstack : Arm64.Process.buildInitialStack img inputs with
  | error _ => rw [hstack] at hload; cases hload
  | ok pr =>
    rcases pr with ⟨sp, stackReg⟩; rw [hstack] at hload
    have hload := (except_ite_err_ok (except_ite_err_ok hload).2).2
    cases hload
    intro a ha
    obtain ⟨r, hr_mem, hr_fr, hr_lo, hr_hi⟩ := hseg a ha
    obtain ⟨vm, b, hcell_seg⟩ := loadCellAt_mem_perm hdisj hr_mem hr_lo hr_hi
    have hcell_base : Arm64.Snapshot.loadCellAt (img.segments ++ [stackReg]) a =
        some (some (r.perm, vm), b) := by
      rw [loadCellAt_append, hcell_seg]
    have hmapZero : ∀ (base : BitVec 64) (len : Nat),
        ((⟨Arm64.Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ : Arm64.Memory).mapZero base len).cells a =
          some (some (r.perm, vm), b) := fun base len => by
      unfold Mem.mapZero; dsimp only
      have hm : (Mem.perm ⟨Arm64.Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ a).mapped = true := by
        unfold Mem.perm; dsimp only; rw [hcell_base]; rfl
      simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hcell_base]
    unfold Mem.perm; dsimp only
    rw [hmapZero]
    exact hr_fr

/-! ## 2. Whole-Process Aborting Adequacy (`cli_mutant_runsTo_stripExec_abort_gib2`) -/

/-- Unconditional (`0`-excuse) `.gib2` whole-process aborting adequacy with `[badLo, badHi)`
execute-avoidance on the real unpatched mutant ELF `elf`. -/
theorem cli_mutant_runsTo_stripExec_abort_gib2 {elf : ElfImage} {i : Inputs}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {entryAddr phdrAddr tdataVaddr : BitVec 64}
    {phnum tlsIdx badLo badHi : Nat} {phdrBytes tdataBytes : List (BitVec 8)}
    {LoadedCtx WritableInit : SepProp}
    [SepPersistent LoadedCtx]
    (hlo : badLo % Arm64.Obj.pageSize = 0)
    (hhi : badHi % Arm64.Obj.pageSize = 0)
    (hentry_out : inRange badLo badHi entryAddr = false)
    (hseg_rx : ∀ r ∈ elf.segments, r.perm.x = true → r.perm = Perm.rx)
    (hbad_seg : ∀ a : BitVec 64, inRange badLo badHi a = true →
      ∃ r ∈ elf.segments, r.perm.frozen = true ∧
        r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + r.bytes.length)
    (hpl : MutantCliStartupPlacement pl entryAddr)
    (htls : MuslRustTlsPhdrLayout phdrAddr phnum tdataVaddr tlsIdx phdrBytes tdataBytes)
    (hwf : elf.WellFormed = true) (hentry : elf.entry = entryAddr)
    (hphdr : elf.phdrVaddr = phdrAddr) (hphent : elf.phent = 56) (hphnum : elf.phnum = phnum)
    (hbrk : elf.brkStart.toNat ≤ STACK_BASE_MIN)
    (hascii : ∀ a ∈ i.argv, PrintableAsciiArg a) (hfit : ArgvFitsInitialStack i.argv)
    (hdirs : ∀ d ∈ i.dirs, LoadablePath d) (hfiles : ∀ f ∈ i.files, LoadableFile f)
    (hcarve : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool (stripExecMem (inRange badLo badHi) s0.mem) (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hcarve_real : ∀ s0 : State, elf.loadState (cliProcessInputs i) = .ok s0 →
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hloaded_core : LoadedCtx ⊢
      MutantStartupCoreLoaded pl phdrAddr tdataVaddr phdrBytes tdataBytes)
    (hloaded_cli : LoadedCtx ⊢ MutantStartupCliCtx pl)
    (hwritable : WritableInit ⊢ LibsignalCliStaticWritable pl)
    (hmain : ∀ s0, elf.loadState (cliProcessInputs i) = .ok s0 →
      CliMainStepAbortAt .gib2 pl (LoadedCtx ∗ emp) s0.sp i onExit
        (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
        phdrAddr entryAddr phnum tdataBytes) :
    ∀ cpu : Arm64.CpuProfile, cpu.Valid → cpu.AuxvConsistent (cliProcessInputs i).init.auxv →
      ∃ s0 : State, elf.loadState (cliProcessInputs i) cpu = .ok s0 ∧
        ProcessRunsTo Program.pureMem (MtState.ofSingle s0) onExit (fun _ => False) ∧
        (∃ out, ProcessExitsWith Program.pureMem (MtState.ofSingle s0) out ∧ onExit out) ∧
        (∀ u, Steps Program.pureMem s0 u → u.status = .Running →
          ∀ k < 4, inRange badLo badHi (u.pc + BitVec.ofNat 64 k) = false) := by
  obtain ⟨sBase, hloadBase⟩ := cli_loadState_ok hwf hbrk hascii hfit hdirs hfiles
  have hwf' := (cli_loadState_sp_and_cap hbrk hascii hfit hloadBase).1
  obtain ⟨hb_min, hb_lim⟩ := brk_bounds_of_wellFormed hwf' hentry hpl.entry_ge_mmap_min hbrk
  have hload'_base : (stripExecElfImage badLo badHi elf).loadState (cliProcessInputs i) =
      .ok (stripExecState (inRange badLo badHi) sBase) :=
    stripExecElfImage_loadState hlo hhi (hentry ▸ hentry_out) hloadBase
  let muslDeps := cliMuslAllocDepsGib2 onExit hpl.cliAll hpl.sym_errno
  have htop : (cliProcessInputs i).init.stackTop.toNat ≤ USER_VA_LIMIT := by
    change ({ stackSize := 8388608, auxv := { hwcap := 0x2319fb#64 } } : ProcessInit).stackTop.toNat ≤
      USER_VA_LIMIT
    decide
  intro cpu hvalid hauxv
  obtain ⟨s0, hload⟩ := loadState_ok_of_baseline hloadBase cpu
  have hs0_eq := loadState_eq_with_cpu hloadBase hload
  have hsp_eq : s0.sp = sBase.sp := loadState_sp_eq_of_cpu hloadBase hload
  have hmem_eq : s0.mem = sBase.mem := loadState_mem_eq_of_cpu hloadBase hload
  have hload' : (stripExecElfImage badLo badHi elf).loadState (cliProcessInputs i) cpu =
      .ok (stripExecState (inRange badLo badHi) s0) :=
    loadState_ok_iff_baseline.mpr
      ⟨stripExecState (inRange badLo badHi) sBase, hload'_base, by subst hs0_eq; rfl⟩
  have hexec_real : (fullStateWorldTreeAt .gib2 s0 ∗ cpuProfileOwn s0.cpu) ⊢
      ExecAt onExit elf.entry := by
    refine Entails.trans (by sep_perm :
        (fullStateWorldTreeAt .gib2 s0 ∗ cpuProfileOwn s0.cpu) ⊢
          fullStateWorldTreeAt .gib2 s0 ∗ cpuProfileOwn s0.cpu ∗ emp) ?_
    exact cli_mutant_start_execAt_abort .gib2 hpl htls hentry hphdr hphent hphnum
      hbrk hascii hfit hvalid hauxv hload (hmem_eq ▸ hcarve_real sBase hloadBase)
      hloaded_core hloaded_cli hwritable
      (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
      (fun γ => by
        have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
        rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
      (by
        have hinit := mkMallocngIfaceGib2_init_heapCore hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
          elf.brkStart (2 ^ 30) 130800 hb_min hb_lim
          (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
        refine Entails.trans (AtomSep.sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
        rw [AtomSep.sepExists_sepConj_left]
        exact Entails.rfl)
      (hsp_eq.symm ▸ hmain sBase hloadBase)
  have hexec : (fullStateWorldTreeAt .gib2 (stripExecState (inRange badLo badHi) s0) ∗
      cpuProfileOwn (stripExecState (inRange badLo badHi) s0).cpu) ⊢
      ExecAt onExit (stripExecElfImage badLo badHi elf).entry := by
    refine Entails.trans (by sep_perm :
        (fullStateWorldTreeAt .gib2 (stripExecState (inRange badLo badHi) s0) ∗
          cpuProfileOwn (stripExecState (inRange badLo badHi) s0).cpu) ⊢
          fullStateWorldTreeAt .gib2 (stripExecState (inRange badLo badHi) s0) ∗
          cpuProfileOwn (stripExecState (inRange badLo badHi) s0).cpu ∗ emp) ?_
    exact cli_mutant_start_execAt_abort .gib2 hpl htls hentry hphdr hphent hphnum
      hbrk hascii hfit hvalid hauxv hload'
      (by dsimp only [stripExecState]; rw [hmem_eq]; exact hcarve sBase hloadBase)
      hloaded_core hloaded_cli hwritable
      (mutantMkMallocngGib2OnExit hpl s0.sp i onExit phdrAddr phnum)
      (fun γ => by
        have hc := mkMallocngIfaceGib2_ctx_of_loaded hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8 γ
        rw [cliMuslAllocDepsGib2_ctx] at hc; exact hc)
      (by
        have hinit := mkMallocngIfaceGib2_init_heapCore hpl.mallocng muslDeps
          (execveAuxvPtr s0.sp (cliInputs0 i))
          (transparentAuxvEntries (cliInputs0 i) phdrAddr 56 phnum entryAddr)
          (transparentRandomAddr (cliInputs0 i)) (cliInputs0 i).init.auxv.randomBytes 0#8
          elf.brkStart (2 ^ 30) 130800 hb_min hb_lim
          (by decide : 2 ^ 30 ≤ AtomSep.VaGranularity.gib2.slotBytes)
        refine Entails.trans (AtomSep.sepConj_mono_left (cliShaHwStorageInv pl) hinit) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ (cliShaHwStorageInv pl)) (AtomSep.bupd_mono ?_)
        rw [AtomSep.sepExists_sepConj_left]
        exact Entails.rfl)
      (hsp_eq.symm ▸ hmain sBase hloadBase)
  have hruns_real := elf_loadState_adequacy_fsTree_at_cpu .gib2 (oom := fun _ => False) htop rfl hload hexec_real
  have hruns' := elf_loadState_adequacy_singleState_fsTree_at_cpu .gib2 (oom := fun _ => False) htop rfl hload'
    (Entails.trans (AtomSep.sepConj_elim_right AtomSep.singleThreadMode _) hexec)
  have hnw := hmem_eq ▸ loadState_noWeirdExec hseg_rx hloadBase
  have hbf := hmem_eq ▸ loadState_badFrozen_of_seg hloadBase hbad_seg
  have havoid := stripExec_avoid_sound hnw hruns' hbf
  exact ⟨s0, hload, hruns_real, exitsWith_of_processRunsTo hruns_real, fun u hu hru => (havoid u hu hru).2⟩

end BugInjection.Proofs.Computational.Tier1b.StripExecStartup
