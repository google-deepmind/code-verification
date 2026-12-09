/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

/-!
# Relocatable Memory Addressing Modes, Permissions & Reads (`Reloc.EvalMemRead`)

Provides `relocEvalAddrMode`, alignment/masking preservation (`isAligned_real_eq_canon`,
`bv64_add_and_not63`), `canRead`/`canWrite` transfer, and uniform `readSized`/`readSimdSized`
agreement over `AddrLoc`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead

public section

set_option autoImplicit false

open Arm64 (AddrMode Mem Memory MemWidth Perm Reg SimdMemSize State)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedBV withForcedBV_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (canWrite_congr_perm)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr

/-! ## Addressing-Mode Evaluation on `RelocState` -/

@[expose] def relocEvalAddrMode (st : RelocState) (addr : AddrMode) :
    Option (BitVec 64 × Option (Nat × BitVec 64) × Option (Reg × BitVec 64 × RegTag)) :=
  match addr with
  | .Offset base off | .UnscaledOffset base off =>
    match relocRegPtr st base with
    | none => none
    | some (bv, none) => withForcedBV (bv + off) fun ea => some (ea, none, none)
    | some (bv, some (r, bo)) =>
      withForcedBV (bv + off) fun ea => withForcedBV (bo + off) fun no => some (ea, some (r, no), none)
  | .PreIndex base off =>
    match relocRegPtr st base with
    | none => none
    | some (bv, none) => withForcedBV (bv + off) fun ea => some (ea, none, some (base, ea, .concrete))
    | some (bv, some (r, bo)) =>
      withForcedBV (bv + off) fun ea => withForcedBV (bo + off) fun no =>
        some (ea, some (r, no), some (base, ea, .ptr r no))
  | .PostIndex base off =>
    match relocRegPtr st base with
    | none => none
    | some (bv, none) => withForcedBV (bv + off) fun wb => some (bv, none, some (base, wb, .concrete))
    | some (bv, some (r, bo)) =>
      withForcedBV (bv + off) fun wb => withForcedBV (bo + off) fun no =>
        some (bv, some (r, bo), some (base, wb, .ptr r no))
  | .RegOffset base index ext amount =>
    let bv := st.fs.readReg64 base
    let iv := Arm64.extendVal .W64 (st.fs.readReg64 index) ext amount
    withForcedBV (bv + iv) fun ea =>
      match getGprTag st.rm index with
      | .concrete =>
        match relocRegPtr st base with
        | some (_, none) => some (ea, none, none)
        | some (_, some (r, bo)) => withForcedBV (bo + iv) fun no => some (ea, some (r, no), none)
        | none => none
      | _ =>
        if (getGprTag st.rm base == .concrete) && (ext == .UXTX || ext == .SXTX) && amount == 0 then
          match relocRegPtr st index with
          | some (_, some (r, io)) => withForcedBV (io + bv) fun no => some (ea, some (r, no), none)
          | _ => none
        else none

theorem relocEvalAddrMode_sound {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {addr : AddrMode}
    {ea : BitVec 64} {bp : Option (Nat × BitVec 64)} {wb : Option (Reg × BitVec 64 × RegTag)}
    (h : relocEvalAddrMode st addr = some (ea, bp, wb)) :
    (match bp with
     | none => (Arm64.evalAddrMode s addr).1 = ea
     | some (r, off) => (Arm64.evalAddrMode s addr).1 = env r + off) ∧
    WbAgrees env wb (Arm64.evalAddrMode s addr).2 := by
  cases addr with
  | Offset base off | UnscaledOffset base off =>
    unfold relocEvalAddrMode at h; dsimp only at h
    cases hrp : relocRegPtr st base with
    | none => rw [hrp] at h; cases h
    | some p =>
      rcases p with ⟨bv, _ | ⟨r, bo⟩⟩ <;>
        (obtain ⟨_, hreal⟩ := relocRegPtr_sound hag hrp; rw [hrp] at h; simp only [withForcedBV_eq] at h
         injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3)
      · simp [Arm64.evalAddrMode, hreal, WbAgrees]
      · simp [Arm64.evalAddrMode, hreal, BitVec.add_assoc, WbAgrees]
  | PreIndex base off =>
    unfold relocEvalAddrMode at h; dsimp only at h
    cases hrp : relocRegPtr st base with
    | none => rw [hrp] at h; cases h
    | some p =>
      rcases p with ⟨bv, _ | ⟨r, bo⟩⟩ <;>
        (obtain ⟨_, hreal⟩ := relocRegPtr_sound hag hrp; rw [hrp] at h; simp only [withForcedBV_eq] at h
         injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3)
      · simp [Arm64.evalAddrMode, hreal, WbAgrees, regTag_agrees_concrete_iff]
      · simp [Arm64.evalAddrMode, hreal, BitVec.add_assoc, WbAgrees, regTag_agrees_ptr_iff]
  | PostIndex base off =>
    unfold relocEvalAddrMode at h; dsimp only at h
    cases hrp : relocRegPtr st base with
    | none => rw [hrp] at h; cases h
    | some p =>
      rcases p with ⟨bv, _ | ⟨r, bo⟩⟩ <;>
        (obtain ⟨_, hreal⟩ := relocRegPtr_sound hag hrp; rw [hrp] at h; simp only [withForcedBV_eq] at h
         injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3)
      · simp [Arm64.evalAddrMode, hreal, WbAgrees, regTag_agrees_concrete_iff]
      · simp [Arm64.evalAddrMode, hreal, BitVec.add_assoc, WbAgrees, regTag_agrees_ptr_iff]
  | RegOffset base index ext amount =>
    unfold relocEvalAddrMode at h; dsimp only at h; simp only [withForcedBV_eq] at h
    cases hti : getGprTag st.rm index with
    | concrete =>
      rw [hti] at h; dsimp only at h; have hi := readReg64_eq_of_concrete hag hti
      cases hrp : relocRegPtr st base with
      | none => rw [hrp] at h; cases h
      | some p =>
        rcases p with ⟨bv, _ | ⟨r, bo⟩⟩
        · obtain ⟨hbv, hreal⟩ := relocRegPtr_sound hag hrp; rw [hrp] at h
          injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
          simp [Arm64.evalAddrMode, hbv, hreal, hi, WbAgrees]
        · obtain ⟨_, hreal⟩ := relocRegPtr_sound hag hrp; rw [hrp] at h
          injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
          simp [Arm64.evalAddrMode, hreal, hi, BitVec.add_assoc, WbAgrees]
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
      rw [hti] at h; dsimp only at h
      cases hc : ((getGprTag st.rm base == .concrete) && (ext == .UXTX || ext == .SXTX) && amount == 0)
      · rw [hc] at h; cases h
      · rw [hc] at h; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨htb, hext⟩, hamt⟩ := hc
        have hb := readReg64_eq_of_concrete hag htb
        cases hrp : relocRegPtr st index with
        | none => rw [hrp] at h; cases h
        | some p =>
          rcases p with ⟨iv, _ | ⟨r, io⟩⟩
          · rw [hrp] at h; cases h
          · obtain ⟨_, hreal⟩ := relocRegPtr_sound hag hrp
            rw [hrp] at h
            injection h with h; injection h with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
            have hev : Arm64.extendVal .W64 (env r + io) ext amount = env r + io := by
              subst hamt
              cases ext <;> rcases hext with h1 | h1 <;>
                first | (simp [Arm64.extendVal]; done) | exact absurd h1 (by decide)
            simp only [Arm64.evalAddrMode, hb, hreal, hev, WbAgrees, and_true]
            rw [BitVec.add_comm (st.fs.readReg64 base), BitVec.add_assoc]

/-! ## Alignment, Cache-Line Masking, Cell Agreement & Permissions -/

theorem isAligned_real_eq_canon {rm : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64}
    (hrv : RegionsCanonValid rm.regions rm.nextCanonBase)
    (henv : EnvValid rm.regions fm env)
    {loc : AddrLoc} {n : Nat} (hval : loc.Valid rm.regions n) (sz : MemWidth) :
    sz.isAligned (loc.realAddr env) = sz.isAligned loc.canonAddr := by
  cases loc with
  | base _ => rfl
  | region r canonEa off =>
    obtain ⟨hr, _, hca, hsz⟩ := hval
    have hent := hrv.entries r hr; have hbnd := henv.bounds r hr
    have hlim : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl; have hpg : Arm64.PAGE_SIZE = 4096 := rfl
    have hc_nat : canonEa.toNat = rm.regions[r].canonBase.toNat + off := by
      rw [hca]; exact bv64_add_ofNat_toNat (by omega)
    have hr_nat : (env r + BitVec.ofNat 64 off).toNat = (env r).toNat + off :=
      bv64_add_ofNat_toNat (by omega)
    have hmod_eq : ∀ d, d ∣ 4096 → (env r + BitVec.ofNat 64 off).toNat % d = canonEa.toNat % d := by
      intro d hd; rw [hr_nat, hc_nat]
      have h1 : (env r).toNat % d = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero (hpg ▸ hbnd.2.1)))
      have h2 : rm.regions[r].canonBase.toNat % d = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hd (Nat.dvd_of_mod_eq_zero (hpg ▸ hent.2.2.2.2.1)))
      rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod, Nat.add_mod, h2, Nat.zero_add, Nat.mod_mod]
    have hand_eq : ∀ (k : Nat) (x y : BitVec 64), k ≤ 3 → x.toNat % 2 ^ k = y.toNat % 2 ^ k →
        x &&& BitVec.ofNat 64 (2 ^ k - 1) = y &&& BitVec.ofNat 64 (2 ^ k - 1) := by
      intro k x y hk hm; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (n := 2) (by omega) hk; omega),
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hm]
    dsimp only [AddrLoc.realAddr, AddrLoc.canonAddr]
    cases sz with
    | B8 => rfl
    | H16 => dsimp only [MemWidth.isAligned]; rw [hand_eq 1 _ _ (by omega) (hmod_eq 2 ⟨2048, rfl⟩)]
    | W32 => dsimp only [MemWidth.isAligned]; rw [hand_eq 2 _ _ (by omega) (hmod_eq 4 ⟨1024, rfl⟩)]
    | X64 => dsimp only [MemWidth.isAligned]; rw [hand_eq 3 _ _ (by omega) (hmod_eq 8 ⟨512, rfl⟩)]

theorem bv64_and_not63_toNat (a : BitVec 64) : (a &&& ~~~63#64).toNat = (a.toNat / 64) * 64 := by
  have h : a &&& ~~~63#64 = BitVec.ofNat 64 ((a.toNat / 64) * 64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    let m := a.toNat
    have hm : a.getLsbD i = m.testBit i := rfl
    change (a.getLsbD i && !(63 : Nat).testBit i) = ((m / 64) * 64).testBit i
    by_cases h6 : i < 6
    · have h1 : (63 : Nat).testBit i = true := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => decide
      have h2 : ((m / 64) * 64).testBit i = false := by
        rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp [show ¬ (6 ≤ i) by omega]
      simp [h1, h2]
    · have hpow : 64 ≤ 2 ^ i := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 6 ≤ i by omega); exact this
      have h1 : (63 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
      have h2 : ((m / 64) * 64).testBit i = m.testBit i := by
        rw [show (64 : Nat) = 2 ^ 6 from rfl, Nat.mul_comm, Nat.testBit_two_pow_mul]
        simp only [show 6 ≤ i by omega, decide_true, Bool.true_and]
        rw [Nat.testBit_div_two_pow, show i - 6 + 6 = i by omega]
      simp [h1, h2, hm]
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; omega)]

theorem bv64_add_and_not63 {x y : BitVec 64} (hx : x.toNat % 64 = 0)
    (hlt : x.toNat + y.toNat < 2 ^ 64) :
    (x + y) &&& ~~~63#64 = x + (y &&& ~~~63#64) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and_not63_toNat, BitVec.toNat_add, BitVec.toNat_add, bv64_and_not63_toNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cellAgrees_at_loc_of_mapped {rm : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64}
    {m : Memory} (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} {n k : Nat} (hval : loc.Valid rm.regions n) (hk : k < n)
    (hmapped : fm.cellAt (loc.canonAddr + BitVec.ofNat 64 k) ≠ none) :
    CellAgrees env
      (fm.cellAt (loc.canonAddr + BitVec.ofNat 64 k))
      (m.cells (loc.realAddr env + BitVec.ofNat 64 k))
      (getMemByteTag rm.memTags (loc.canonAddr + BitVec.ofNat 64 k)) := by
  cases loc with
  | base ea =>
    have hbase : BASE_VA_LIMIT = 2 ^ 47 := rfl
    have h1 : ea.toNat + n ≤ BASE_VA_LIMIT := hval
    have hak : (ea + BitVec.ofNat 64 k).toNat = ea.toNat + k := bv64_add_ofNat_toNat (by omega)
    have hlt : (ea + BitVec.ofNat 64 k).toNat < BASE_VA_LIMIT := by omega
    refine hma.non_region_base (ea + BitVec.ofNat 64 k) (fun r hr ⟨hlive, hlo, hhi⟩ => ?_) hlt
    have hbnd := henv.bounds r hr; have hul : Arm64.USER_VA_LIMIT = 2 ^ 48 := rfl
    set off := (ea + BitVec.ofNat 64 k).toNat - (env r).toNat
    have heq : env r + BitVec.ofNat 64 off = ea + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; rw [bv64_add_ofNat_toNat (by omega)]; omega
    have hnone := henv.disjoint_base r hr hlive off (by omega) (heq ▸ hlt)
    rw [heq] at hnone; exact hmapped hnone
  | region r canonEa off =>
    obtain ⟨hr, hlive, hca, hsz⟩ := hval
    dsimp only [AddrLoc.canonAddr, AddrLoc.realAddr]
    rw [hca, bv64_add_ofNat_add, bv64_add_ofNat_add]
    exact hma.live_region r hr hlive (off + k) (by omega)

private theorem allPerm_iff_forall (m : Memory) (p : Option Perm → Bool) :
    ∀ (n : Nat) (addr : BitVec 64),
      m.allPerm p addr n = true ↔ ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = true
  | 0, _ => by simp [Mem.allPerm]
  | n + 1, addr => by
    simp only [Mem.allPerm, Bool.and_eq_true, allPerm_iff_forall m p n (addr + 1#64)]
    constructor
    · rintro ⟨h0, hr⟩ k hk; cases k with
      | zero => simpa using h0
      | succ k' =>
        rw [show addr + BitVec.ofNat 64 (k' + 1) = (addr + 1#64) + BitVec.ofNat 64 k' by
          rw [bv64_add_ofNat_add, Nat.add_comm 1 k']]
        exact hr k' (by omega)
    · intro h; refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      rw [show (addr + 1#64) + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) by
        rw [bv64_add_ofNat_add, Nat.add_comm 1 k]]
      exact h (k + 1) (by omega)

private theorem allMetaReadable_iff_forall (m : Memory) :
    ∀ (n : Nat) (addr : BitVec 64),
      m.allMetaReadable addr n = true ↔ ∀ k < n, m.metaReadable (addr + BitVec.ofNat 64 k) = true
  | 0, _ => by simp [Mem.allMetaReadable]
  | n + 1, addr => by
    simp only [Mem.allMetaReadable, Bool.and_eq_true, allMetaReadable_iff_forall m n (addr + 1#64)]
    constructor
    · rintro ⟨h0, hr⟩ k hk; cases k with
      | zero => simpa using h0
      | succ k' =>
        rw [show addr + BitVec.ofNat 64 (k' + 1) = (addr + 1#64) + BitVec.ofNat 64 k' by
          rw [bv64_add_ofNat_add, Nat.add_comm 1 k']]
        exact hr k' (by omega)
    · intro h; refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), fun k hk => ?_⟩
      rw [show (addr + 1#64) + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) by
        rw [bv64_add_ofNat_add, Nat.add_comm 1 k]]
      exact h (k + 1) (by omega)

theorem canRead_real_of_canon {rm : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} {n : Nat} (hval : loc.Valid rm.regions n)
    (hcr : fm.canRead loc.canonAddr n = true) :
    m.canRead (loc.realAddr env) n = true ∧
    ∀ k < n, ByteTag.Agrees env
      (fm.read8 (loc.canonAddr + BitVec.ofNat 64 k))
      (m.read8 (loc.realAddr env + BitVec.ofNat 64 k))
      (getMemByteTag rm.memTags (loc.canonAddr + BitVec.ofNat 64 k)) := by
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  rw [FastMem.canRead_eq hcm] at hcr
  simp only [Mem.canRead, Bool.and_eq_true, allPerm_iff_forall, allMetaReadable_iff_forall] at hcr ⊢
  obtain ⟨hperm, hmeta⟩ := hcr
  have hcell : ∀ k < n, CellAgrees env (fm.cellAt (loc.canonAddr + BitVec.ofNat 64 k))
      (m.cells (loc.realAddr env + BitVec.ofNat 64 k))
      (getMemByteTag rm.memTags (loc.canonAddr + BitVec.ofNat 64 k)) := fun k hk =>
    cellAgrees_at_loc_of_mapped henv hma hval hk fun hnone => by
      have hp := hperm k hk; simp [Mem.perm, cm, hnone] at hp
  refine ⟨⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩
  · have hc := hcell k hk; have hp := hperm k hk
    rcases h1 : fm.cellAt _ with _ | ⟨pm1, b1⟩ <;> rcases h2 : m.cells _ with _ | ⟨pm2, b2⟩ <;> rw [h1, h2] at hc
    · simp [Mem.perm, cm, h1] at hp
    · exact False.elim hc
    · exact False.elim hc
    · rcases hc with ⟨rfl, _⟩; rcases pm1 with _ | ⟨p, v⟩
      · simp [Mem.perm, cm, h1] at hp
      · simpa [Mem.perm, cm, h1, h2] using hp
  · have hc := hcell k hk; have hm := hmeta k hk
    rcases h1 : fm.cellAt _ with _ | ⟨pm1, b1⟩ <;> rcases h2 : m.cells _ with _ | ⟨pm2, b2⟩ <;> rw [h1, h2] at hc
    · simp [Mem.metaReadable, h2]
    · exact False.elim hc
    · exact False.elim hc
    · rcases hc with ⟨rfl, _⟩; rcases pm1 with _ | ⟨p, v⟩
      · simp [Mem.metaReadable, h2]
      · simpa [Mem.metaReadable, cm, h1, h2] using hm
  · have hc := hcell k hk; rw [FastMem.read8_eq_of_cellAt, Mem.read8]
    rcases h1 : fm.cellAt _ with _ | ⟨pm1, b1⟩ <;> rcases h2 : m.cells _ with _ | ⟨pm2, b2⟩ <;> rw [h1, h2] at hc
    · have hp := hperm k hk; simp [Mem.perm, cm, h1] at hp
    · exact False.elim hc
    · exact False.elim hc
    · exact hc.2

theorem canWrite_real_of_canon {rm : RelocMeta} {fm : FastMem} {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} {n : Nat} (hval : loc.Valid rm.regions n)
    (hcw : fm.canWrite loc.canonAddr n = true) :
    m.canWrite (loc.realAddr env) n = true := by
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  rw [FastMem.canWrite_eq hcm] at hcw
  simp only [Mem.canWrite, allPerm_iff_forall] at hcw ⊢
  intro k hk; have hp := hcw k hk
  have hc := cellAgrees_at_loc_of_mapped henv hma hval hk fun hnone => by
    simp [Mem.perm, cm, hnone] at hp
  rcases h1 : fm.cellAt _ with _ | ⟨pm1, b1⟩ <;> rcases h2 : m.cells _ with _ | ⟨pm2, b2⟩ <;> rw [h1, h2] at hc
  · simp [Mem.perm, cm, h1] at hp
  · exact False.elim hc
  · exact False.elim hc
  · rcases hc with ⟨rfl, _⟩; rcases pm1 with _ | ⟨p, v⟩
    · simp [Mem.perm, cm, h1] at hp
    · simpa [Mem.perm, cm, h1, h2] using hp

theorem canRead_subrange {fm : FastMem} {ea : BitVec 64} {n k m : Nat}
    (hcr : fm.canRead ea n = true) (hle : k + m ≤ n) :
    fm.canRead (ea + BitVec.ofNat 64 k) m = true := by
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  rw [FastMem.canRead_eq hcm] at hcr ⊢
  simp only [Mem.canRead, Bool.and_eq_true, allPerm_iff_forall, allMetaReadable_iff_forall] at hcr ⊢
  exact ⟨fun j hj => by rw [bv64_add_ofNat_add]; exact hcr.1 (k + j) (by omega),
         fun j hj => by rw [bv64_add_ofNat_add]; exact hcr.2 (k + j) (by omega)⟩

theorem canWrite_subrange {fm : FastMem} {ea : BitVec 64} {n k m : Nat}
    (hcw : fm.canWrite ea n = true) (hle : k + m ≤ n) :
    fm.canWrite (ea + BitVec.ofNat 64 k) m = true := by
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  rw [FastMem.canWrite_eq hcm] at hcw ⊢
  simp only [Mem.canWrite, allPerm_iff_forall] at hcw ⊢
  intro j hj; rw [bv64_add_ofNat_add]; exact hcw (k + j) (by omega)

theorem canWrite_step_of_perm {fm1 fm2 : FastMem} (hp : ∀ a, fm2.perm a = fm1.perm a)
    (addr : BitVec 64) (n : Nat) : fm2.canWrite addr n = fm1.canWrite addr n := by
  let cm1 : Memory := ⟨fm1.cellAt⟩; let cm2 : Memory := ⟨fm2.cellAt⟩
  have h1 : fm1.Agrees cm1 := fun _ => rfl; have h2 : fm2.Agrees cm2 := fun _ => rfl
  rw [FastMem.canWrite_eq h2, FastMem.canWrite_eq h1]
  exact canWrite_congr_perm (fun a => by rw [← FastMem.perm_eq h2, ← FastMem.perm_eq h1, hp a]) addr n

/-! ## Uniform Multi-Byte Reads over `AddrLoc` -/

private theorem bv_getLsbD_of_ge {m : Nat} (v : BitVec m) {k : Nat} (hk : m ≤ k) :
    v.getLsbD k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) hk))

private theorem bv64Byte_zeroExtend_byte (b : BitVec 8) (j : Nat) :
    bv64Byte (b.zeroExtend 64) j = if j = 0 then b else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  split <;> rename_i hj0
  · subst hj0; simp [hi, show i < 64 by omega]
  · simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    rw [bv_getLsbD_of_ge b (by omega), Bool.and_false]

private theorem bv64Byte_zeroExtend_append_zero {n : Nat} (hi : BitVec n) (lo : BitVec 8) :
    bv64Byte ((hi ++ lo).zeroExtend 64) 0 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, Nat.mul_zero, Nat.zero_add,
    hlt, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv64Byte_zeroExtend_append_succ {n : Nat} (hi : BitVec n) (lo : BitVec 8) (j : Nat)
    (hn : n + 8 ≤ 64) :
    bv64Byte ((hi ++ lo).zeroExtend 64) (j + 1) = bv64Byte (hi.zeroExtend 64) j := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  simp only [bv64Byte, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  have hge : ¬ (8 * (j + 1) + i < 8) := by omega
  have hsub : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
  by_cases hlt' : 8 * j + i < n
  · simp [hlt, hge, hsub, show 8 * (j + 1) + i < 64 by omega, show 8 * j + i < 64 by omega]
  · have hhi0 : hi.getLsbD (8 * j + i) = false := bv_getLsbD_of_ge hi (by omega)
    simp only [hlt, decide_true, hge, ↓reduceIte, hsub, hhi0, Bool.and_false]

private theorem bv64Byte_append64_zero (hi : BitVec 56) (lo : BitVec 8) :
    bv64Byte (hi ++ lo) 0 = lo := by
  simpa using bv64Byte_zeroExtend_append_zero hi lo

private theorem bv64Byte_append64_succ (hi : BitVec 56) (lo : BitVec 8) (j : Nat) :
    bv64Byte (hi ++ lo) (j + 1) = bv64Byte (hi.zeroExtend 64) j := by
  simpa using bv64Byte_zeroExtend_append_succ hi lo j (by decide)

theorem readSized_unsigned_agrees_of_loc {rm : RelocMeta} {fm : FastMem}
    {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} (sz : MemWidth) (hval : loc.Valid rm.regions sz.bytes)
    (hcr : fm.canRead loc.canonAddr sz.bytes = true) :
    RegTag.Agrees env (fm.readSized sz false loc.canonAddr)
      (m.readSized sz false (loc.realAddr env))
      (readMemRegTagChecked rm.regions rm.memTags loc.canonAddr sz.bytes
        (fm.readSized sz false loc.canonAddr)) := by
  obtain ⟨_, hbytes⟩ := canRead_real_of_canon henv hma hval hcr
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  have hr8 : ∀ a, cm.read8 a = fm.read8 a := fun a => (FastMem.read8_eq hcm a).symm
  rw [FastMem.readSized_eq hcm, readMemRegTagChecked_eq_slow]
  cases sz with
  | B8 =>
    have hb0 : ByteTag.Agrees env (fm.read8 loc.canonAddr) (m.read8 (loc.realAddr env))
        (getMemByteTag rm.memTags loc.canonAddr) := by simpa using hbytes 0 (by decide)
    have hsub := readSub64ByteTagChecked_agrees henv hb0
    intro j hj
    simp only [Mem.readSized, hr8, Bool.false_eq_true, ↓reduceIte, readMemRegTagCheckedSlow,
      MemWidth.bytes, bv64Byte_zeroExtend_byte]
    cases hs : readSub64ByteTagChecked rm.regions rm.memTags loc.canonAddr (fm.read8 loc.canonAddr) <;>
      (rw [hs] at hsub; match j with
       | 0 => simpa [RegTag.getByte] using hsub
       | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [RegTag.getByte, ByteTag.Agrees])
  | H16 =>
    intro j hj
    simp only [Mem.readSized, Mem.read16, BitVec.add_zero, hr8, Bool.false_eq_true, ↓reduceIte,
      readMemRegTagCheckedSlow, MemWidth.bytes, regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
    match j with
    | 0 => simp only [bv64Byte_zeroExtend_append_zero]
           exact readSub64ByteTagChecked_agrees henv (by simpa using hbytes 0 (by decide))
    | 1 => simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_byte]
           exact readSub64ByteTagChecked_agrees henv (hbytes 1 (by decide))
    | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_byte, ByteTag.Agrees]
  | W32 =>
    intro j hj
    simp only [Mem.readSized, Mem.read32, BitVec.add_zero, hr8, Bool.false_eq_true, ↓reduceIte,
      readMemRegTagCheckedSlow, MemWidth.bytes, regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
    match j with
    | 0 => simp [bv64Byte_zeroExtend_append_zero]
           exact readSub64ByteTagChecked_agrees henv (by simpa using hbytes 0 (by decide))
    | 1 => simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero]
           exact readSub64ByteTagChecked_agrees henv (hbytes 1 (by decide))
    | 2 => simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero]
           exact readSub64ByteTagChecked_agrees henv (hbytes 2 (by decide))
    | 3 => simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_byte]
           exact readSub64ByteTagChecked_agrees henv (hbytes 3 (by decide))
    | 4 | 5 | 6 | 7 => simp [bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_byte, ByteTag.Agrees]
  | X64 =>
    intro j hj
    simp only [Mem.readSized, Mem.read64, BitVec.add_zero, hr8, readMemRegTagCheckedSlow,
      MemWidth.bytes, regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
    match j with
    | 0 => simpa [bv64Byte_append64_zero] using hbytes 0 (by decide)
    | 1 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_zero] using hbytes 1 (by decide)
    | 2 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero] using hbytes 2 (by decide)
    | 3 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero] using hbytes 3 (by decide)
    | 4 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero] using hbytes 4 (by decide)
    | 5 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero] using hbytes 5 (by decide)
    | 6 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_append_zero] using hbytes 6 (by decide)
    | 7 => simpa [bv64Byte_append64_succ, bv64Byte_zeroExtend_append_succ, bv64Byte_zeroExtend_byte] using hbytes 7 (by decide)

theorem readSized_concrete_eq_of_loc {rm : RelocMeta} {fm : FastMem}
    {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} (sz : MemWidth) (signed : Bool) (hval : loc.Valid rm.regions sz.bytes)
    (hcr : fm.canRead loc.canonAddr sz.bytes = true)
    (hconc : allConcreteMemTags rm.memTags loc.canonAddr sz.bytes = true) :
    m.readSized sz signed (loc.realAddr env) = fm.readSized sz signed loc.canonAddr := by
  obtain ⟨_, hbytes⟩ := canRead_real_of_canon henv hma hval hcr
  have heq : ∀ k < sz.bytes, m.read8 (loc.realAddr env + BitVec.ofNat 64 k) =
      fm.read8 (loc.canonAddr + BitVec.ofNat 64 k) := fun k hk => by
    have h := hbytes k hk; rw [allConcreteMemTags_get hconc k hk] at h; exact h
  have h0 : m.read8 (loc.realAddr env) = fm.read8 loc.canonAddr := by
    simpa using heq 0 (by cases sz <;> decide)
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  have hr8 : ∀ a, cm.read8 a = fm.read8 a := fun a => (FastMem.read8_eq hcm a).symm
  rw [FastMem.readSized_eq hcm]
  cases sz with
  | B8 => simp [Mem.readSized, hr8, h0]
  | H16 => simp [Mem.readSized, Mem.read16, hr8, h0, heq 1 (by decide)]
  | W32 => simp [Mem.readSized, Mem.read32, hr8, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide)]
  | X64 => simp [Mem.readSized, Mem.read64, hr8, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
             heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]

private theorem vregTag_mkNorm_lo (lo hi : RegTag) : (VRegTag.mkNorm lo hi).lo = lo := by
  cases lo <;> cases hi <;> rfl
private theorem vregTag_mkNorm_hi (lo hi : RegTag) : (VRegTag.mkNorm lo hi).hi = hi := by
  cases lo <;> cases hi <;> rfl
private theorem zeroExtend128_truncate64 (n : Nat) (x : BitVec n) :
    (x.zeroExtend 128).truncate 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
private theorem zeroExtend128_hi64 (n : Nat) (hn : n ≤ 64) (x : BitVec n) :
    ((x.zeroExtend 128) >>> 64).truncate 64 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  rw [bv_getLsbD_of_ge x (by omega), Bool.and_false]

theorem readSimdSized_agrees_of_loc {rm : RelocMeta} {fm : FastMem}
    {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} (sz : SimdMemSize) (hval : loc.Valid rm.regions sz.bytes)
    (hcr : fm.canRead loc.canonAddr sz.bytes = true) :
    VRegTag.Agrees env (fm.readSimdSized sz loc.canonAddr) (m.readSimdSized sz (loc.realAddr env))
      (readSimdMemVRegTagChecked rm.regions rm.memTags loc.canonAddr sz (fm.readSimdSized sz loc.canonAddr)) := by
  cases sz with
  | B8 =>
    refine ⟨by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_lo]; simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.readSized, FastMem.readSized, zeroExtend128_truncate64 8] using readSized_unsigned_agrees_of_loc henv hma .B8 hval hcr,
            by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_hi]; simp [Mem.readSimdSized, FastMem.readSimdSized, zeroExtend128_hi64 8 (by decide), regTag_agrees_concrete_iff]⟩
  | H16 =>
    refine ⟨by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_lo]; simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.readSized, FastMem.readSized, zeroExtend128_truncate64 16] using readSized_unsigned_agrees_of_loc henv hma .H16 hval hcr,
            by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_hi]; simp [Mem.readSimdSized, FastMem.readSimdSized, zeroExtend128_hi64 16 (by decide), regTag_agrees_concrete_iff]⟩
  | S32 =>
    refine ⟨by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_lo]; simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.readSized, FastMem.readSized, zeroExtend128_truncate64 32] using readSized_unsigned_agrees_of_loc henv hma .W32 hval hcr,
            by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_hi]; simp [Mem.readSimdSized, FastMem.readSimdSized, zeroExtend128_hi64 32 (by decide), regTag_agrees_concrete_iff]⟩
  | D64 =>
    refine ⟨by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_lo]; simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.readSized, FastMem.readSized, zeroExtend128_truncate64 64] using readSized_unsigned_agrees_of_loc henv hma .X64 hval hcr,
            by dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_hi]; simp [Mem.readSimdSized, FastMem.readSimdSized, zeroExtend128_hi64 64 (by decide), regTag_agrees_concrete_iff]⟩
  | Q128 =>
    have hcr0 : fm.canRead loc.canonAddr 8 = true := by simpa using canRead_subrange hcr (k := 0) (m := 8) (by decide)
    have hcr1 : fm.canRead (loc.shift 8).canonAddr 8 = true := by
      rw [AddrLoc.canonAddr_shift]; exact canRead_subrange hcr (k := 8) (m := 8) (by decide)
    have hlo := readSized_unsigned_agrees_of_loc henv hma .X64 (hval.mono (by decide)) hcr0
    have hhi := readSized_unsigned_agrees_of_loc henv hma .X64 (hval.shift_valid (n1 := 8) (n2 := 8)) hcr1
    have hlo_ap : ∀ (a b : BitVec 64), (a ++ b).truncate 64 = b := fun a b => by
      apply BitVec.eq_of_getLsbD_eq; intro i h
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, h, decide_true,
        Bool.true_and, ↓reduceIte]
    have hhi_ap : ∀ (a b : BitVec 64), ((a ++ b) >>> 64).truncate 64 = a := fun a b => by
      apply BitVec.eq_of_getLsbD_eq; intro i h
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_append, h, decide_true, Bool.true_and, show ¬ (64 + i < 64) by omega,
        ↓reduceIte, show 64 + i - 64 = i by omega]
    rw [AddrLoc.canonAddr_shift, AddrLoc.realAddr_shift] at hhi
    refine ⟨?_, ?_⟩
    · dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_lo]
      simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.read128, FastMem.read128,
        Mem.readSized, FastMem.readSized, hlo_ap] using hlo
    · dsimp only [readSimdMemVRegTagChecked]; rw [vregTag_mkNorm_hi]
      simpa [Mem.readSimdSized, FastMem.readSimdSized, Mem.read128, FastMem.read128,
        Mem.readSized, FastMem.readSized, hhi_ap] using hhi

theorem readSimdSized_concrete_eq_of_loc {rm : RelocMeta} {fm : FastMem}
    {env : Nat → BitVec 64} {m : Memory}
    (henv : EnvValid rm.regions fm env) (hma : RelocMemAgrees rm fm env m)
    {loc : AddrLoc} (sz : SimdMemSize) (hval : loc.Valid rm.regions sz.bytes)
    (hcr : fm.canRead loc.canonAddr sz.bytes = true)
    (hconc : allConcreteMemTags rm.memTags loc.canonAddr sz.bytes = true) :
    m.readSimdSized sz (loc.realAddr env) = fm.readSimdSized sz loc.canonAddr := by
  obtain ⟨_, hbytes⟩ := canRead_real_of_canon henv hma hval hcr
  have heq : ∀ k < sz.bytes, m.read8 (loc.realAddr env + BitVec.ofNat 64 k) =
      fm.read8 (loc.canonAddr + BitVec.ofNat 64 k) := fun k hk => by
    have h := hbytes k hk; rw [allConcreteMemTags_get hconc k hk] at h; exact h
  have h0 : m.read8 (loc.realAddr env) = fm.read8 loc.canonAddr := by
    simpa using heq 0 (by cases sz <;> decide)
  let cm : Memory := ⟨fm.cellAt⟩; have hcm : fm.Agrees cm := fun _ => rfl
  have hr8 : ∀ a, cm.read8 a = fm.read8 a := fun a => (FastMem.read8_eq hcm a).symm
  rw [FastMem.readSimdSized_eq hcm]
  cases sz with
  | B8 => simp [Mem.readSimdSized, hr8, h0]
  | H16 => simp [Mem.readSimdSized, Mem.read16, hr8, h0, heq 1 (by decide)]
  | S32 => simp [Mem.readSimdSized, Mem.read32, hr8, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide)]
  | D64 => simp [Mem.readSimdSized, Mem.read64, hr8, h0, heq 1 (by decide), heq 2 (by decide), heq 3 (by decide),
             heq 4 (by decide), heq 5 (by decide), heq 6 (by decide), heq 7 (by decide)]
  | Q128 =>
    have h8 : ∀ k < 8, m.read8 (loc.realAddr env + 8#64 + BitVec.ofNat 64 k) =
        fm.read8 (loc.canonAddr + 8#64 + BitVec.ofNat 64 k) := fun k hk => by
      rw [bv64_add_ofNat_add, bv64_add_ofNat_add]; exact heq (8 + k) (by change 8 + k < 16; omega)
    have h8_0 : m.read8 (loc.realAddr env + 8#64) = fm.read8 (loc.canonAddr + 8#64) := by
      simpa using h8 0 (by decide)
    simp [Mem.readSimdSized, Mem.read128, Mem.read64, hr8, h0, heq 1 (by decide),
      heq 2 (by decide), heq 3 (by decide), heq 4 (by decide), heq 5 (by decide),
      heq 6 (by decide), heq 7 (by decide), h8_0, h8 1 (by decide), h8 2 (by decide),
      h8 3 (by decide), h8 4 (by decide), h8 5 (by decide), h8 6 (by decide), h8 7 (by decide)]

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
