/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import bhAnsBudgetTight, ramMPrimWordsAt, restrictAnsPred, eqOnAnsPred appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight -- proof-setup: allow-public-import PrefRelocLinearOK appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import ramMPrimCountAt appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import ramRunHaltsFlat, RAMPhaseHaltsFlat appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer2BitsTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux, advHaltSitesAux appear in public signatures
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Output-Length-Capping Wrapper for Compiled Two-Stage Prefix Transducers (`FlatPrefixWrap`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).
Wraps any compiled 2-stage transducer `R : TwoStageRAMTransducer` (`R.r ≤ 252`) into
`wrapHaltCap2 ℓ R : TwoStageRAMTransducer` (`r := R.r + 4 ≤ 256`) using 4 fresh scratch registers
(`rTag4`, `rCap4`, `rPtr4`, `rLen4`):

* `initP`, `chDoneP`, `finishP`: pure register embedding `liftRegs4` (0 extra instructions, 0 extra steps).
* `handlePreP`: `wrapHaltCapByTag (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1)` — inspects the first bit of
  input `bs = BitCodec.encode gq` from `mem[1] % 2` (0 new touched cells since `1 ∈ range (ws.length + 1)`
  whenever `bs ≠ []`), selects `cap0 = 2 ^ 17 + 1` (for `.inl _`) or `cap1 = 18 * ℓ + 2 ^ 26 + 1`
  (for `.inr _`), and redirects every `.halt ptr len` through a 3-instruction trampoline to a shared
  9-instruction check stub that emits `[]` (Catch-C early abort) if `len > cap` and executes the
  original `.halt ptr len` otherwise (`+13` worst-case time, `+11` extra steps, covered by `+16` fuel).
* `resumeP`: `wrapHaltCapConst (2 ^ 17)` — no input tag prologue, shared 5-instruction check stub
  capping output length at `2 ^ 17` (`≤ bhAnsBudgetTight S ℓ gq` for every paused query).
* `handlePostP`: `wrapHaltCapByTag (2 ^ 17) (18 * ℓ + 2 ^ 26)` — tag-selected `bhAnsBudgetTight`
  output-length cap with Catch-C `[]` early abort.

On every honest `MPrimSessHonest ℓ` execution path (where every output is within `bhAnsBudgetTight`
and every paused query has `bhAnsBudgetTight = 2 ^ 17` and `chBits.length = 768`), `wrapHaltCap2 ℓ R`
never aborts and matches `R` identically modulo the register projection `proj4`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec bitsToNat evalRAMPhase natFieldBits packBits
  packBitsAux ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt runRAMHandleLoop
  runRAMStage1Loop specAnsAt stepFuel supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (ramMPrimWordsAt restrictAnsPred
  specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PrefRelocLinearOK
  prefPhaseHaltSum prefPhaseLenSum prefPhaseQuerySum progHaltCount progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkBase (oracleComp_bind_congr_support)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length unpackWords_length
  wordsFor_zero writeWords_cons writeWords_in)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. 4-Register Embedding, Snapshot Projection & `liftRegs4` -/

section LiftRegs4

/-- Embed `Fin r` into the lower `r` registers of `Fin (r + 4)`. -/
@[expose] def emb4 {r : ℕ} (i : Fin r) : Fin (r + 4) := ⟨i.val, by omega⟩

/-- Four fresh scratch registers above `0 .. r - 1`. -/
@[expose] def rTag4 {r : ℕ} : Fin (r + 4) := ⟨r, by omega⟩
@[expose] def rCap4 {r : ℕ} : Fin (r + 4) := ⟨r + 1, by omega⟩
@[expose] def rPtr4 {r : ℕ} : Fin (r + 4) := ⟨r + 2, by omega⟩
@[expose] def rLen4 {r : ℕ} : Fin (r + 4) := ⟨r + 3, by omega⟩

theorem emb4_val {r : ℕ} (i : Fin r) : (emb4 i).val = i.val := rfl

theorem emb4_injective {r : ℕ} : Function.Injective (emb4 (r := r)) := by
  intro i j h; exact Fin.ext (congrArg (Fin.val : Fin (r + 4) → ℕ) h)

theorem emb4_ne_rTag4 {r : ℕ} (i : Fin r) : emb4 i ≠ rTag4 := by
  intro h; have := congrArg Fin.val h; dsimp [emb4, rTag4] at this; omega

theorem emb4_ne_rPtr4 {r : ℕ} (i : Fin r) : emb4 i ≠ rPtr4 := by
  intro h; have := congrArg Fin.val h; dsimp [emb4, rPtr4] at this; omega

/-- Project `RAMData (r + 4)` back to `RAMData r` by restricting registers to `emb4`. -/
@[expose] def proj4Data {r : ℕ} (d : RAMData (r + 4)) : RAMData r :=
  ⟨fun i => d.regs (emb4 i), d.mem⟩

/-- Project `RAMSnapshot (r + 4)` back to `RAMSnapshot r`. -/
@[expose] def proj4 {r : ℕ} (s : RAMSnapshot (r + 4)) : RAMSnapshot r :=
  ⟨proj4Data s.data, s.touched⟩

theorem proj4_empty (r : ℕ) : proj4 (RAMSnapshot.empty (r + 4)) = RAMSnapshot.empty r := rfl

theorem proj4Data_set_emb4 {r : ℕ} (d : RAMData (r + 4)) (i : Fin r) (v : ℕ) :
    proj4Data (d.set (emb4 i) v) = (proj4Data d).set i v := by
  cases d with
  | mk regs mem =>
      simp only [proj4Data, RAMData.set]
      congr 1
      funext j
      by_cases h : j = i
      · subst h; simp
      · have hne : emb4 j ≠ emb4 i := fun heq => h (emb4_injective heq)
        simp [Function.update, h, hne]

theorem proj4Data_set_hi {r : ℕ} (d : RAMData (r + 4)) (k : Fin (r + 4)) (hk : r ≤ k.val) (v : ℕ) :
    proj4Data (d.set k v) = proj4Data d := by
  cases d with
  | mk regs mem =>
      simp only [proj4Data, RAMData.set]
      congr 1
      funext j
      have hne : emb4 j ≠ k := by
        intro heq; have := congrArg Fin.val heq; dsimp [emb4] at this; omega
      simp [Function.update, hne]

/-- Map a `RAMTransducerMid` snapshot via `f`. -/
@[expose] def mapMidSnap {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r₁ r₂ : ℕ}
    (f : RAMSnapshot r₁ → RAMSnapshot r₂) :
    RAMTransducerMid G aOut r₁ → RAMTransducerMid G aOut r₂
  | .done b snap => .done b (f snap)
  | .paused t snap cont => .paused t (f snap) cont

/-- Lift a `RAMCond r` to `RAMCond (r + 4)` via `emb4`. -/
@[expose] def liftCond4 {r : ℕ} : RAMCond r → RAMCond (r + 4)
  | .eq i j => .eq (emb4 i) (emb4 j)
  | .lt i j => .lt (emb4 i) (emb4 j)

/-- Lift a `RAMInstr r` to `RAMInstr (r + 4)` via `emb4`, preserving jump/branch targets. -/
@[expose] def liftInstr4 {r : ℕ} : RAMInstr r → RAMInstr (r + 4)
  | .const d v => .const (emb4 d) v
  | .copy d s => .copy (emb4 d) (emb4 s)
  | .bin f d i j => .bin f (emb4 d) (emb4 i) (emb4 j)
  | .load d a => .load (emb4 d) (emb4 a)
  | .store a s => .store (emb4 a) (emb4 s)
  | .jump t => .jump t
  | .branch c t => .branch (liftCond4 c) t
  | .rand d s => .rand (emb4 d) (emb4 s)
  | .query p l o n => .query (emb4 p) (emb4 l) (emb4 o) (emb4 n)
  | .macro m p l o n => .macro m (emb4 p) (emb4 l) (emb4 o) (emb4 n)
  | .halt p l => .halt (emb4 p) (emb4 l)

/-- Pure register embedding of a `RAMProgram r` into `RAMProgram (r + 4)`. -/
@[expose] def liftRegs4 {r : ℕ} (p : RAMProgram r) : RAMProgram (r + 4) :=
  p.map liftInstr4

@[simp] theorem liftRegs4_length {r : ℕ} (p : RAMProgram r) :
    (liftRegs4 p).length = p.length := List.length_map _

theorem liftInstr4_bits {r : ℕ} (i : RAMInstr r) :
    ramInstrBits (liftInstr4 i) = ramInstrBits i := by
  cases i with
  | branch c t => cases c <;> rfl
  | _ => rfl

theorem liftRegs4_instrSum {r : ℕ} (p : RAMProgram r) :
    ((liftRegs4 p).map ramInstrBits).sum = (p.map ramInstrBits).sum := by
  unfold liftRegs4
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => liftInstr4_bits i

theorem liftRegs4_querySites_len {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advQuerySitesAux pc (liftRegs4 p)).length = (advQuerySitesAux pc p).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := liftRegs4_querySites_len (pc + 1) rest
      cases i <;> simp [liftRegs4, liftInstr4, advQuerySitesAux] at ih ⊢ <;> exact ih

theorem liftRegs4_haltSites_len {r : ℕ} :
    ∀ (pc : ℕ) (p : RAMProgram r),
      (advHaltSitesAux pc (liftRegs4 p)).length = (advHaltSitesAux pc p).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := liftRegs4_haltSites_len (pc + 1) rest
      cases i <;> simp [liftRegs4, liftInstr4, advHaltSitesAux] at ih ⊢ <;> exact ih

theorem liftRegs4_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 252) (p : RAMProgram r) :
    relocPhaseBitsTight (liftRegs4 p) ≤ relocPhaseBitsTight p + 20 := by
  have hr4 : natFieldBits (r + 4) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  unfold relocPhaseBitsTight ramProgramBits
  rw [liftRegs4_length, liftRegs4_instrSum, liftRegs4_querySites_len, liftRegs4_haltSites_len]
  omega

end LiftRegs4

/-! ## §2. Output-Length-Capping Wrappers (`wrapHaltCapConst`, `wrapHaltCapByTag`, `wrapHaltCap2`) -/

section WrapDefs

/-- Number of `.halt` instructions in `xs`. -/
@[expose] def haltCountAux {r : ℕ} : List (RAMInstr r) → ℕ
  | [] => 0
  | .halt _ _ :: rest => haltCountAux rest + 1
  | _ :: rest => haltCountAux rest

theorem haltCountAux_eq_progHaltCount {r : ℕ} :
    ∀ (xs : List (RAMInstr r)), haltCountAux xs = progHaltCount xs
  | [] => rfl
  | i :: rest => by
      have ih := haltCountAux_eq_progHaltCount rest
      unfold progHaltCount at ih ⊢
      cases i <;> simp [haltCountAux, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr, ih]

theorem haltCountAux_eq_advHaltSites {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), haltCountAux xs = (advHaltSitesAux pc xs).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := haltCountAux_eq_advHaltSites (pc + 1) rest
      cases i <;> simp [haltCountAux, advHaltSitesAux, ih]

theorem haltCountAux_le_length {r : ℕ} :
    ∀ (xs : List (RAMInstr r)), haltCountAux xs ≤ xs.length
  | [] => le_rfl
  | i :: rest => by
      have ih := haltCountAux_le_length rest
      cases i <;> simp [haltCountAux] <;> omega

/-- 3-instruction halt trampoline for `.halt ptr len`, jumping to `checkPC`. -/
@[expose] def haltTramp {r : ℕ} (checkPC : ℕ) (ptr len : Fin r) : RAMProgram (r + 4) :=
  [ .copy rPtr4 (emb4 ptr),
    .copy rLen4 (emb4 len),
    .jump checkPC ]

/-- Concatenated 3-instruction trampolines for every `.halt` site in `xs`. -/
@[expose] def haltTramps {r : ℕ} (checkPC : ℕ) : List (RAMInstr r) → RAMProgram (r + 4)
  | [] => []
  | .halt ptr len :: rest => haltTramp checkPC ptr len ++ haltTramps checkPC rest
  | _ :: rest => haltTramps checkPC rest

@[simp] theorem haltTramps_length {r : ℕ} (checkPC : ℕ) :
    ∀ (xs : List (RAMInstr r)), (haltTramps checkPC xs).length = 3 * haltCountAux xs
  | [] => rfl
  | i :: rest => by
      have ih := haltTramps_length checkPC rest
      cases i <;> (simp [haltTramps, haltTramp, haltCountAux, ih]; try omega)

/-- Body translator: shifts in-range jump/branch targets by `shift` (sending out-of-range targets to
`oobPC`), maps each `.halt` at ordinal `hIdx` to `.jump (trampBase + 3 * hIdx)`, and lifts all other
instructions via `liftInstr4`. -/
@[expose] def wrapBodyAux {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ℕ → List (RAMInstr r) → RAMProgram (r + 4)
  | _, [] => []
  | hIdx, instr :: rest =>
      match instr with
      | .jump t =>
          .jump (if t < pLen then t + shift else oobPC) ::
            wrapBodyAux shift pLen trampBase oobPC hIdx rest
      | .branch c t =>
          .branch (liftCond4 c) (if t < pLen then t + shift else oobPC) ::
            wrapBodyAux shift pLen trampBase oobPC hIdx rest
      | .halt _ _ =>
          .jump (trampBase + 3 * hIdx) ::
            wrapBodyAux shift pLen trampBase oobPC (hIdx + 1) rest
      | i =>
          liftInstr4 i :: wrapBodyAux shift pLen trampBase oobPC hIdx rest

@[simp] theorem wrapBodyAux_length {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)),
      (wrapBodyAux shift pLen trampBase oobPC hIdx xs).length = xs.length
  | _, [] => rfl
  | hIdx, i :: rest => by
      cases i <;> simp [wrapBodyAux, wrapBodyAux_length]

/-- 5-instruction constant-cap check stub at `checkPC`. -/
@[expose] def checkConstStub {r : ℕ} (cap checkPC : ℕ) : RAMProgram (r + 4) :=
  [ .const rCap4 cap,
    .branch (.lt rCap4 rLen4) (checkPC + 3),
    .halt rPtr4 rLen4,
    .const rCap4 0,
    .halt rCap4 rCap4 ]

/-- Constant-cap output-length wrapper (`shift = 0`, works on arbitrary including empty inputs). -/
@[expose] def wrapHaltCapConst {r : ℕ} (cap : ℕ) (p : RAMProgram r) : RAMProgram (r + 4) :=
  let checkPC := p.length
  let trampBase := p.length + 5
  let oobPC := trampBase + 3 * haltCountAux p
  wrapBodyAux 0 p.length trampBase oobPC 0 p ++ checkConstStub cap checkPC ++ haltTramps checkPC p

/-- 4-instruction input-tag prologue (`rTag4 := mem[1] % 2`). -/
@[expose] def tagPrologue {r : ℕ} : RAMProgram (r + 4) :=
  [ .const rTag4 1,
    .load rTag4 rTag4,
    .const rCap4 2,
    .bin .mod rTag4 rTag4 rCap4 ]

/-- 9-instruction tag-selected-cap check stub at `checkPC` (`rTag4 = 0 → cap0`, else `cap1`). -/
@[expose] def checkTagStub {r : ℕ} (cap0 cap1 checkPC : ℕ) : RAMProgram (r + 4) :=
  [ .const rCap4 0,
    .branch (.eq rTag4 rCap4) (checkPC + 4),
    .const rCap4 cap1,
    .jump (checkPC + 5),
    .const rCap4 cap0,
    .branch (.lt rCap4 rLen4) (checkPC + 7),
    .halt rPtr4 rLen4,
    .const rCap4 0,
    .halt rCap4 rCap4 ]

/-- Input-first-bit-selected output-length wrapper (`shift = 4`, for nonempty `BitCodec.encode gq`
inputs). -/
@[expose] def wrapHaltCapByTag {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) : RAMProgram (r + 4) :=
  let checkPC := p.length + 4
  let trampBase := p.length + 13
  let oobPC := trampBase + 3 * haltCountAux p
  tagPrologue ++ wrapBodyAux 4 p.length trampBase oobPC 0 p ++
    checkTagStub cap0 cap1 checkPC ++ haltTramps checkPC p

/-- Complete output-length-capping wrapper for a 2-stage compiled prefix transducer `R` at `ℓ`. -/
@[expose] def wrapHaltCap2 (ℓ : ℕ) (R : TwoStageRAMTransducer) : TwoStageRAMTransducer where
  r := R.r + 4
  initP := liftRegs4 R.initP
  handlePreP := wrapHaltCapByTag (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1) R.handlePreP
  chDoneP := liftRegs4 R.chDoneP
  resumeP := wrapHaltCapConst (2 ^ 17) R.resumeP
  handlePostP := wrapHaltCapByTag (2 ^ 17) (18 * ℓ + 2 ^ 26) R.handlePostP
  finishP := liftRegs4 R.finishP
  tInit := R.tInit
  tPre := R.tPre + 16
  tCD := R.tCD
  tRes := R.tRes + 16
  tPost := R.tPost + 16
  tFin := R.tFin
  tPreK := R.tPreK.map (· + 16)
  tPostK := R.tPostK.map (· + 16)

end WrapDefs

/-! ## §3. Static Length, Site Count & Tight Relocation-Bit Bounds -/

section StaticBounds

private theorem advQuerySitesAux_len_shift_w {r : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc₁ xs).length = (advQuerySitesAux pc₂ xs).length
  | _, _, [] => rfl
  | pc₁, pc₂, i :: rest => by
      have ih := advQuerySitesAux_len_shift_w (pc₁ + 1) (pc₂ + 1) rest
      cases i <;> simp [advQuerySitesAux, ih]

private theorem advHaltSitesAux_len_shift_w {r : ℕ} :
    ∀ (pc₁ pc₂ : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc₁ xs).length = (advHaltSitesAux pc₂ xs).length
  | _, _, [] => rfl
  | pc₁, pc₂, i :: rest => by
      have ih := advHaltSitesAux_len_shift_w (pc₁ + 1) (pc₂ + 1) rest
      cases i <;> simp [advHaltSitesAux, ih]

private theorem advQuerySitesAux_append_len_w {r : ℕ} :
    ∀ (pc : ℕ) (xs ys : List (RAMInstr r)),
      (advQuerySitesAux pc (xs ++ ys)).length =
        (advQuerySitesAux pc xs).length + (advQuerySitesAux 0 ys).length
  | pc, [], ys => by simp [advQuerySitesAux, advQuerySitesAux_len_shift_w pc 0 ys]
  | pc, i :: rest, ys => by
      have ih := advQuerySitesAux_append_len_w (pc + 1) rest ys
      cases i <;> (simp [advQuerySitesAux, ih]; try omega)

private theorem advHaltSitesAux_append_len_w {r : ℕ} :
    ∀ (pc : ℕ) (xs ys : List (RAMInstr r)),
      (advHaltSitesAux pc (xs ++ ys)).length =
        (advHaltSitesAux pc xs).length + (advHaltSitesAux 0 ys).length
  | pc, [], ys => by simp [advHaltSitesAux, advHaltSitesAux_len_shift_w pc 0 ys]
  | pc, i :: rest, ys => by
      have ih := advHaltSitesAux_append_len_w (pc + 1) rest ys
      cases i <;> (simp [advHaltSitesAux, ih]; try omega)

private theorem wrapBodyAux_querySites_len {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (pc hIdx : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc (wrapBodyAux shift pLen trampBase oobPC hIdx xs)).length =
        (advQuerySitesAux pc xs).length
  | _, _, [] => rfl
  | pc, hIdx, i :: rest => by
      cases i <;>
        simp [wrapBodyAux, liftInstr4, advQuerySitesAux,
          wrapBodyAux_querySites_len shift pLen trampBase oobPC (pc + 1)]

private theorem wrapBodyAux_haltSites_len {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (pc hIdx : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc (wrapBodyAux shift pLen trampBase oobPC hIdx xs)).length = 0
  | _, _, [] => rfl
  | pc, hIdx, i :: rest => by
      cases i <;>
        simp [wrapBodyAux, liftInstr4, advHaltSitesAux,
          wrapBodyAux_haltSites_len shift pLen trampBase oobPC (pc + 1)]

private theorem haltTramps_querySites_len {r : ℕ} (checkPC : ℕ) :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc (haltTramps checkPC xs)).length = 0
  | _, [] => rfl
  | pc, i :: rest => by
      cases i with
      | halt ptr len =>
          rw [haltTramps, advQuerySitesAux_append_len_w]
          simp [haltTramp, advQuerySitesAux, haltTramps_querySites_len checkPC 0 rest]
      | _ => exact haltTramps_querySites_len checkPC pc rest

private theorem haltTramps_haltSites_len {r : ℕ} (checkPC : ℕ) :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)),
      (advHaltSitesAux pc (haltTramps checkPC xs)).length = 0
  | _, [] => rfl
  | pc, i :: rest => by
      cases i with
      | halt ptr len =>
          rw [haltTramps, advHaltSitesAux_append_len_w]
          simp [haltTramp, advHaltSitesAux, haltTramps_haltSites_len checkPC 0 rest]
      | _ => exact haltTramps_haltSites_len checkPC pc rest

theorem wrapHaltCapConst_length {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (wrapHaltCapConst cap p).length = p.length + 5 + 3 * haltCountAux p := by
  simp [wrapHaltCapConst, checkConstStub]; omega

theorem wrapHaltCapByTag_length {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (wrapHaltCapByTag cap0 cap1 p).length = p.length + 13 + 3 * haltCountAux p := by
  simp [wrapHaltCapByTag, tagPrologue, checkTagStub]; omega

theorem wrapHaltCapConst_querySites_len {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapConst cap p)).length = (advQuerySitesAux 0 p).length := by
  unfold wrapHaltCapConst
  rw [advQuerySitesAux_append_len_w, advQuerySitesAux_append_len_w]
  rw [wrapBodyAux_querySites_len, haltTramps_querySites_len]
  simp [checkConstStub, advQuerySitesAux]

theorem wrapHaltCapConst_haltSites_len {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (advHaltSitesAux 0 (wrapHaltCapConst cap p)).length = 2 := by
  unfold wrapHaltCapConst
  rw [advHaltSitesAux_append_len_w, advHaltSitesAux_append_len_w]
  rw [wrapBodyAux_haltSites_len, haltTramps_haltSites_len]
  simp [checkConstStub, advHaltSitesAux]

theorem wrapHaltCapByTag_querySites_len {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = (advQuerySitesAux 0 p).length := by
  unfold wrapHaltCapByTag
  rw [advQuerySitesAux_append_len_w, advQuerySitesAux_append_len_w, advQuerySitesAux_append_len_w]
  rw [wrapBodyAux_querySites_len, haltTramps_querySites_len]
  simp [tagPrologue, checkTagStub, advQuerySitesAux]

theorem wrapHaltCapByTag_haltSites_len {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (advHaltSitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = 2 := by
  unfold wrapHaltCapByTag
  rw [advHaltSitesAux_append_len_w, advHaltSitesAux_append_len_w, advHaltSitesAux_append_len_w]
  rw [wrapBodyAux_haltSites_len, haltTramps_haltSites_len]
  simp [tagPrologue, checkTagStub, advHaltSitesAux]

private theorem wrapBodyAux_instrSum_le {r : ℕ} (shift pLen trampBase oobPC : ℕ)
    (hShift : pLen + shift < 2 ^ 23) (hOob : oobPC < 2 ^ 23) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)),
      trampBase + 3 * (hIdx + haltCountAux xs) ≤ oobPC →
      ((wrapBodyAux shift pLen trampBase oobPC hIdx xs).map ramInstrBits).sum ≤
        (xs.map ramInstrBits).sum + 48 * xs.length
  | _, [], _ => by simp [wrapBodyAux]
  | hIdx, i :: rest, hB => by
      have hNF : ∀ v < 2 ^ 23, natFieldBits v ≤ 48 := fun v hv =>
        (natFieldBits_le_of_lt_pow (k := 23) hv).trans (by decide)
      cases i with
      | jump t =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob hIdx rest
            (by simpa [haltCountAux] using hB)
          have ht : natFieldBits (if t < pLen then t + shift else oobPC) ≤ 48 := by
            split_ifs with hlt
            · exact hNF _ (by omega)
            · exact hNF _ hOob
          simp only [wrapBodyAux, List.map_cons, List.sum_cons, List.length_cons, ramInstrBits] at ih ⊢
          omega
      | branch c t =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob hIdx rest
            (by simpa [haltCountAux] using hB)
          have ht : natFieldBits (if t < pLen then t + shift else oobPC) ≤ 48 := by
            split_ifs with hlt
            · exact hNF _ (by omega)
            · exact hNF _ hOob
          cases c <;>
            (simp only [wrapBodyAux, liftCond4, emb4_val, List.map_cons, List.sum_cons,
              List.length_cons, ramInstrBits] at ih ⊢; omega)
      | halt ptr len =>
          have hB' : trampBase + 3 * (hIdx + 1 + haltCountAux rest) ≤ oobPC := by
            simp only [haltCountAux] at hB; omega
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob (hIdx + 1) rest hB'
          have hTr : natFieldBits (trampBase + 3 * hIdx) ≤ 48 := hNF _ (by omega)
          simp only [wrapBodyAux, List.map_cons, List.sum_cons, List.length_cons, ramInstrBits] at ih ⊢; omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob hIdx rest
            (by simpa [haltCountAux] using hB)
          simp only [wrapBodyAux, liftInstr4, emb4_val, List.map_cons, List.sum_cons,
            List.length_cons, ramInstrBits] at ih ⊢; omega

private theorem haltTramps_instrSum_le {r : ℕ} (hr : r ≤ 252) (checkPC : ℕ)
    (hChk : checkPC < 2 ^ 23) :
    ∀ (xs : List (RAMInstr r)),
      ((haltTramps checkPC xs).map ramInstrBits).sum ≤ 140 * haltCountAux xs
  | [] => by simp [haltTramps, haltCountAux]
  | i :: rest => by
      have ih := haltTramps_instrSum_le hr checkPC hChk rest
      have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
        (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
      have hC : natFieldBits checkPC ≤ 48 :=
        (natFieldBits_le_of_lt_pow (k := 23) hChk).trans (by decide)
      cases i with
      | halt ptr len =>
          have h1 := hR rPtr4; have h2 := hR (emb4 ptr)
          have h3 := hR rLen4; have h4 := hR (emb4 len)
          simp only [haltTramps, haltTramp, haltCountAux, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits] at ih ⊢
          omega
      | _ => exact ih

theorem wrapHaltCapConst_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 252)
    (cap : ℕ) (hCap : cap < 2 ^ 27) (p : RAMProgram r)
    (hLen : p.length + 5 + 3 * haltCountAux p < 2 ^ 23) :
    relocPhaseBitsTight (wrapHaltCapConst cap p) ≤
      relocPhaseBitsTight p + 48 * p.length + 1469 * haltCountAux p + 6000 := by
  have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
  have hReg4 : natFieldBits (r + 4) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hLenB : natFieldBits (p.length + 5 + 3 * haltCountAux p) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) hLen).trans (by decide)
  have hCapB : natFieldBits cap ≤ 56 :=
    (natFieldBits_le_of_lt_pow (k := 27) hCap).trans (by decide)
  have hChk3 : natFieldBits (p.length + 3) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have h0B : natFieldBits 0 ≤ 2 := (natFieldBits_le_of_lt_pow (k := 0) (by decide))
  have hBody := wrapBodyAux_instrSum_le 0 p.length (p.length + 5)
    (p.length + 5 + 3 * haltCountAux p) (by omega) hLen 0 p (by omega)
  have hTr := haltTramps_instrSum_le hr p.length (by omega) p
  have hStub : ((checkConstStub (r := r) cap p.length).map ramInstrBits).sum ≤ 300 := by
    have h1 := hR rCap4; have h2 := hR rPtr4; have h3 := hR rLen4
    simp only [checkConstStub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ramInstrBits]
    omega
  have hSum : ((wrapHaltCapConst cap p).map ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + 48 * p.length + 140 * haltCountAux p + 300 := by
    unfold wrapHaltCapConst
    simp only [List.map_append, List.sum_append]
    omega
  unfold relocPhaseBitsTight ramProgramBits
  rw [wrapHaltCapConst_length, wrapHaltCapConst_querySites_len, wrapHaltCapConst_haltSites_len]
  omega

theorem wrapHaltCapByTag_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 252)
    (cap0 cap1 : ℕ) (hCap0 : cap0 < 2 ^ 27) (hCap1 : cap1 < 2 ^ 27) (p : RAMProgram r)
    (hLen : p.length + 13 + 3 * haltCountAux p < 2 ^ 23) :
    relocPhaseBitsTight (wrapHaltCapByTag cap0 cap1 p) ≤
      relocPhaseBitsTight p + 48 * p.length + 1469 * haltCountAux p + 10000 := by
  have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
  have hReg4 : natFieldBits (r + 4) ≤ 20 :=
    (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hLenB : natFieldBits (p.length + 13 + 3 * haltCountAux p) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) hLen).trans (by decide)
  have hCap0B : natFieldBits cap0 ≤ 56 :=
    (natFieldBits_le_of_lt_pow (k := 27) hCap0).trans (by decide)
  have hCap1B : natFieldBits cap1 ≤ 56 :=
    (natFieldBits_le_of_lt_pow (k := 27) hCap1).trans (by decide)
  have hC4 : natFieldBits (p.length + 4 + 4) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have hC5 : natFieldBits (p.length + 4 + 5) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have hC7 : natFieldBits (p.length + 4 + 7) ≤ 48 :=
    (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have h0B : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) (by decide)
  have h1B : natFieldBits 1 ≤ 4 := natFieldBits_le_of_lt_pow (k := 1) (by decide)
  have h2B : natFieldBits 2 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  have hProl : ((tagPrologue (r := r)).map ramInstrBits).sum ≤ 250 := by
    have h1 := hR rTag4; have h2 := hR rCap4
    simp only [tagPrologue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ramInstrBits]
    omega
  have hBody := wrapBodyAux_instrSum_le 4 p.length (p.length + 13)
    (p.length + 13 + 3 * haltCountAux p) (by omega) hLen 0 p (by omega)
  have hTr := haltTramps_instrSum_le hr (p.length + 4) (by omega) p
  have hStub : ((checkTagStub (r := r) cap0 cap1 (p.length + 4)).map ramInstrBits).sum ≤ 600 := by
    have h1 := hR rTag4; have h2 := hR rCap4; have h3 := hR rPtr4; have h4 := hR rLen4
    simp only [checkTagStub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ramInstrBits]
    omega
  have hSum : ((wrapHaltCapByTag cap0 cap1 p).map ramInstrBits).sum ≤
      (p.map ramInstrBits).sum + 48 * p.length + 140 * haltCountAux p + 850 := by
    unfold wrapHaltCapByTag
    simp only [List.map_append, List.sum_append]
    omega
  unfold relocPhaseBitsTight ramProgramBits
  rw [wrapHaltCapByTag_length, wrapHaltCapByTag_querySites_len, wrapHaltCapByTag_haltSites_len]
  omega

private theorem querySites_eq_progQueryCount {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length = progQueryCount xs
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := querySites_eq_progQueryCount (pc + 1) rest
      unfold progQueryCount at ih ⊢
      cases i <;> simp [advQuerySitesAux, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr, ih]

/-- Complete static-resource certificate for `wrapHaltCap2 ℓ R`:
`r ≤ 256`, `relocTransducer2BitsTight ≤ 1,500,000,000`, total phase length `≤ 2,510,000`,
and exact preservation of all 6 query-site counts. -/
theorem wrapHaltCap2_static_bounds {D_comp : ℕ} (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6)
    (R : TwoStageRAMTransducer) (hr : R.r ≤ 252) (hDesc : R.descBits ≤ 229691774)
    (hLin : PrefRelocLinearOK R D_comp) :
    let Rw := wrapHaltCap2 ℓ R
    Rw.r ≤ 256 ∧
    relocTransducer2BitsTight Rw ≤ 1500000000 ∧
    Rw.initP.length + Rw.handlePreP.length + Rw.chDoneP.length +
      Rw.resumeP.length + Rw.handlePostP.length + Rw.finishP.length ≤ 2510000 ∧
    (advQuerySitesAux 0 Rw.initP).length = (advQuerySitesAux 0 R.initP).length ∧
    (advQuerySitesAux 0 Rw.handlePreP).length = (advQuerySitesAux 0 R.handlePreP).length ∧
    (advQuerySitesAux 0 Rw.chDoneP).length = (advQuerySitesAux 0 R.chDoneP).length ∧
    (advQuerySitesAux 0 Rw.resumeP).length = (advQuerySitesAux 0 R.resumeP).length ∧
    (advQuerySitesAux 0 Rw.handlePostP).length = (advQuerySitesAux 0 R.handlePostP).length ∧
    (advQuerySitesAux 0 Rw.finishP).length = (advQuerySitesAux 0 R.finishP).length := by
  obtain ⟨_, _, hLenSum, hQSum, hHSum, _⟩ := hLin
  unfold prefPhaseLenSum at hLenSum
  unfold prefPhaseQuerySum at hQSum
  unfold prefPhaseHaltSum at hHSum
  have hQ0 := querySites_eq_progQueryCount 0 R.initP
  have hQ1 := querySites_eq_progQueryCount 0 R.handlePreP
  have hQ2 := querySites_eq_progQueryCount 0 R.chDoneP
  have hQ3 := querySites_eq_progQueryCount 0 R.resumeP
  have hQ4 := querySites_eq_progQueryCount 0 R.handlePostP
  have hQ5 := querySites_eq_progQueryCount 0 R.finishP
  have hH0 := haltCountAux_eq_progHaltCount R.initP
  have hH1 := haltCountAux_eq_progHaltCount R.handlePreP
  have hH2 := haltCountAux_eq_progHaltCount R.chDoneP
  have hH3 := haltCountAux_eq_progHaltCount R.resumeP
  have hH4 := haltCountAux_eq_progHaltCount R.handlePostP
  have hH5 := haltCountAux_eq_progHaltCount R.finishP
  have hA0 := haltCountAux_eq_advHaltSites 0 R.initP
  have hA1 := haltCountAux_eq_advHaltSites 0 R.handlePreP
  have hA2 := haltCountAux_eq_advHaltSites 0 R.chDoneP
  have hA3 := haltCountAux_eq_advHaltSites 0 R.resumeP
  have hA4 := haltCountAux_eq_advHaltSites 0 R.handlePostP
  have hA5 := haltCountAux_eq_advHaltSites 0 R.finishP
  have hBase : relocTransducer2BitsTight R ≤ 1350000000 := by
    unfold relocTransducer2BitsTight relocPhaseBitsTight
    rw [hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, ← hA0, ← hA1, ← hA2, ← hA3, ← hA4, ← hA5,
      hH0, hH1, hH2, hH3, hH4, hH5]
    unfold TwoStageRAMTransducer.descBits at hDesc
    have h1 : R.initP.length + R.handlePreP.length + R.chDoneP.length +
        R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ 2500000 := hLenSum
    have h2 : progQueryCount R.initP + progQueryCount R.handlePreP + progQueryCount R.chDoneP +
        progQueryCount R.resumeP + progQueryCount R.handlePostP + progQueryCount R.finishP ≤ 2000 := hQSum
    have h3 : progHaltCount R.initP + progHaltCount R.handlePreP + progHaltCount R.chDoneP +
        progHaltCount R.resumeP + progHaltCount R.handlePostP + progHaltCount R.finishP ≤ 2000 := hHSum
    have h4 : ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.chDoneP +
        ramProgramBits R.resumeP + ramProgramBits R.handlePostP + ramProgramBits R.finishP ≤ 229691774 := hDesc
    calc
      _ = (ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.chDoneP +
            ramProgramBits R.resumeP + ramProgramBits R.handlePostP + ramProgramBits R.finishP) +
          443 * (R.initP.length + R.handlePreP.length + R.chDoneP.length +
            R.resumeP.length + R.handlePostP.length + R.finishP.length) +
          4929 * (progQueryCount R.initP + progQueryCount R.handlePreP + progQueryCount R.chDoneP +
            progQueryCount R.resumeP + progQueryCount R.handlePostP + progQueryCount R.finishP) +
          1409 * (progHaltCount R.initP + progHaltCount R.handlePreP + progHaltCount R.chDoneP +
            progHaltCount R.resumeP + progHaltCount R.handlePostP + progHaltCount R.finishP) + 3036 := by ring
      _ ≤ 229691774 + 443 * 2500000 + 4929 * 2000 + 1409 * 2000 + 3036 := by omega
      _ ≤ 1350000000 := by decide
  have hI := liftRegs4_relocPhaseBitsTight_le hr R.initP
  have hC := liftRegs4_relocPhaseBitsTight_le hr R.chDoneP
  have hF := liftRegs4_relocPhaseBitsTight_le hr R.finishP
  have hP := wrapHaltCapByTag_relocPhaseBitsTight_le hr (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1)
    (by omega) (by omega) R.handlePreP (by omega)
  have hR := wrapHaltCapConst_relocPhaseBitsTight_le hr (2 ^ 17) (by omega) R.resumeP (by omega)
  have hO := wrapHaltCapByTag_relocPhaseBitsTight_le hr (2 ^ 17) (18 * ℓ + 2 ^ 26)
    (by omega) (by omega) R.handlePostP (by omega)
  refine ⟨by dsimp [wrapHaltCap2]; omega, ?_, ?_,
    liftRegs4_querySites_len 0 _, wrapHaltCapByTag_querySites_len _ _ _,
    liftRegs4_querySites_len 0 _, wrapHaltCapConst_querySites_len _ _,
    wrapHaltCapByTag_querySites_len _ _ _, liftRegs4_querySites_len 0 _⟩
  · dsimp only [wrapHaltCap2, relocTransducer2BitsTight] at hBase ⊢
    omega
  · dsimp only [wrapHaltCap2]
    rw [liftRegs4_length, wrapHaltCapByTag_length, liftRegs4_length, wrapHaltCapConst_length,
      wrapHaltCapByTag_length, liftRegs4_length]
    omega

end StaticBounds

/-! ## §4. Phase Execution, `RAMPhaseHaltsFlat`, `RAMPhaseCanonQueriesWhere`, & Honest Equality -/

section ExecutionSemantics

theorem ramLoad_proj4 {r : ℕ} (w : ℕ) (snap_w : RAMSnapshot (r + 4)) (bs : List Bool) :
    (∀ c_w, ramLoad w snap_w bs = some c_w →
      ∃ c, ramLoad w (proj4 snap_w) bs = some c ∧
        c_w.pc = 0 ∧ c.pc = 0 ∧ c_w.time = 0 ∧ c.time = 0 ∧
        c_w.queries = 0 ∧ c.queries = 0 ∧
        c_w.touched = c.touched ∧ proj4Data c_w.data = c.data) ∧
    (∀ c, ramLoad w (proj4 snap_w) bs = some c →
      ∃ c_w, ramLoad w snap_w bs = some c_w ∧
        c_w.pc = 0 ∧ c.pc = 0 ∧ c_w.time = 0 ∧ c.time = 0 ∧
        c_w.queries = 0 ∧ c.queries = 0 ∧
        c_w.touched = c.touched ∧ proj4Data c_w.data = c.data) ∧
    (ramLoad w snap_w bs = none ↔ ramLoad w (proj4 snap_w) bs = none) := by
  unfold ramLoad proj4 proj4Data
  dsimp only
  split_ifs with h
  · refine ⟨?_, ?_, by simp⟩
    · intro c_w hc; injection hc with hc; subst hc
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro c hc; injection hc with hc; subst hc
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ hc => (by cases hc), fun _ hc => (by cases hc), by simp⟩

/-- When `bs = b :: tl` and `0 < w`, `ramLoad` places `mem[1] % 2 = if b then 1 else 0` and
touches address `1`. -/
theorem ramLoad_mem1_mod2 {r : ℕ} {w : ℕ} (hw0 : 0 < w) (snap : RAMSnapshot r)
    (b : Bool) (tl : List Bool) {c₀ : RAMCfg r} (hLoad : ramLoad w snap (b :: tl) = some c₀) :
    c₀.data.mem 1 % 2 = (if b then 1 else 0) ∧ 1 ∈ c₀.touched := by
  unfold ramLoad at hLoad
  dsimp only at hLoad
  split_ifs at hLoad with hFit
  · injection hLoad with hEq; subst hEq
    have hwPos : 1 ≤ (packBits w (b :: tl)).length := by
      rw [packBits_length hw0]
      unfold wordsFor
      simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons]
      have : w ≤ tl.length + 1 + w - 1 := by omega
      exact (Nat.le_div_iff_mul_le hw0).2 (by omega)
    have hPackCons : packBits w (b :: tl) =
        bitsToNat ((b :: tl).take w) :: packBitsAux w (wordsFor w (b :: tl).length - 1) ((b :: tl).drop w) := by
      unfold packBits
      cases hW : wordsFor w (b :: tl).length with
      | zero => rw [packBits_length hw0] at hwPos; omega
      | succ k => simp [packBitsAux]
    have hTake : (b :: tl).take w = b :: tl.take (w - 1) := by
      cases w with
      | zero => omega
      | succ w' => simp
    have hMem1 : writeWords snap.data.mem 0 ((b :: tl).length :: packBits w (b :: tl)) 1 =
        bitsToNat (b :: tl.take (w - 1)) := by
      rw [hPackCons, hTake]
      simp [writeWords]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hMem1, bitsToNat]
      cases b <;> simp
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (by omega))

/-! ### Part 4A: `liftRegs4` Step & Phase Transfer -/

private def projStep4 {r : ℕ} (shift : ℕ) : RAMStep (r + 4) → RAMStep r
  | .fault => .fault
  | .halt out c' => .halt out ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩
  | .next c' => .next ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩

private theorem support_restrictAnsPred_subset_ansAt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} (P : (q : spec.Domain) → spec.Range q → Prop)
    (hPSub : ∀ q a, P q a → ShortAnsAt spec ansBudget q a) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + spec) α) (x : α),
      x ∈ support (simulateQ (restrictAnsPred (spec := spec) P) oa) →
      x ∈ supportAnsAt (spec := spec) ansBudget oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportAnsAt, simulateQ_pure] using hx
  | query_bind q mx ih =>
      intro x hx
      rcases q with u | sq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hx
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hx
        unfold supportAnsAt; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v x hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hx
        obtain ⟨⟨a, ha⟩, _, hav⟩ := (mem_support_bind_iff _ _ _).1 hx
        unfold supportAnsAt
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        exact (mem_support_bind_iff _ _ _).2 ⟨⟨a, hPSub sq a ha⟩, by simp, ih a x hav⟩

private theorem supportAnsAt_subset_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ansBudget : spec.Domain → ℕ} :
    ∀ {α : Type} (oa : OracleComp (unifSpec + spec) α) (x : α),
      x ∈ supportAnsAt (spec := spec) ansBudget oa → x ∈ support oa := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro x hx; simpa [supportAnsAt, simulateQ_pure] using hx
  | query_bind q mx ih =>
      intro x hx
      rcases q with u | sq
      · unfold supportAnsAt at hx; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt] at hx
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hx
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v x hv⟩
      · unfold supportAnsAt at hx
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hx
        obtain ⟨⟨a, _⟩, _, hav⟩ := (mem_support_bind_iff _ _ _).1 hx
        exact (mem_support_bind_iff _ _ _).2 ⟨a, by simp, ih a x hav⟩

private theorem ramStep_liftInstr4_at {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w shift : ℕ) {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {c_w : RAMCfg (r + 4)} {c : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr) (hProg : prog[c_w.pc]? = some (liftInstr4 instr))
    (hPC : c_w.pc = c.pc + shift) (hTime : c_w.time = c.time + shift)
    (hQ : c_w.queries = c.queries) (hTch : c_w.touched = c.touched)
    (hData : proj4Data c_w.data = c.data)
    (hShift0 : shift = 0 ∨ match instr with | .jump _ | .branch _ _ => False | _ => True) :
    projStep4 shift <$> ramStep (spec := spec) w RAMMacros.none prog c_w =
      ramStep (spec := spec) w RAMMacros.none p c := by
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => by
    have := congrArg RAMData.regs hData; exact congrFun this i
  have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
  have hPC1 : c_w.pc + 1 - shift = c.pc + 1 := by omega
  have hTm1 : c_w.time + 1 - shift = c.time + 1 := by omega
  unfold ramStep; rw [hp, hProg]
  cases instr with
  | const d v =>
      dsimp only [liftInstr4]
      split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | copy d s =>
      simp [projStep4, liftInstr4, hReg, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | bin f d i j =>
      dsimp only [liftInstr4]; rw [hReg i, hReg j]
      split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | load d a =>
      simp [projStep4, liftInstr4, hReg, hMem, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | store a s =>
      simp [projStep4, liftInstr4, hReg, hMem, hPC1, hTm1, hQ, hTch, proj4Data]
  | jump t =>
      rcases hShift0 with rfl | hF; · simp [projStep4, liftInstr4, hTime, hQ, hTch, hData]
      exact False.elim hF
  | branch cnd t =>
      rcases hShift0 with rfl | hF
      · cases cnd <;> simp [projStep4, liftInstr4, liftCond4, hReg, hPC, hTime, hQ, hTch, hData]
      exact False.elim hF
  | rand d s =>
      dsimp only [liftInstr4]; rw [hReg s, map_bind]
      refine bind_congr fun v => ?_
      split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | query ptr len out outLen =>
      dsimp only [liftInstr4]; rw [hReg ptr, hReg len, hReg out, hMem]
      split_ifs with hF
      · cases hDec : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
        | none => simp [projStep4]
        | some qrem =>
            rcases qrem with ⟨q, rem⟩
            rw [map_bind]
            refine bind_congr fun ans => ?_
            split_ifs with hF2
            · simp only [map_pure, projStep4, hPC1, hQ, hTch,
                show c_w.time + 1 + wordsFor w (c.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length - shift =
                  c.time + 1 + wordsFor w (c.data.regs len) +
                  (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q'))).length by omega]
              congr 1; congr 1; simp only [proj4Data]; congr 1; congr 1; funext j
              by_cases hje : j = outLen
              · subst hje; simp
              · simp [Function.update, hje, show emb4 j ≠ emb4 outLen from fun h => hje (emb4_injective h), hReg]
            · simp [projStep4]
      · simp [projStep4]
  | «macro» id ptr len out outLen =>
      dsimp only [liftInstr4]; rw [hReg ptr, hReg len, hMem]
      split_ifs <;> simp [RAMMacros.none, simulateQ_pure, projStep4]
  | halt ptr len =>
      dsimp only [liftInstr4]; rw [hReg ptr, hReg len, hMem]
      split_ifs <;> simp [projStep4, hPC, hQ, hTch, hData,
        show c_w.time + 1 + wordsFor w (c.data.regs len) - shift =
          c.time + 1 + wordsFor w (c.data.regs len) by omega]

private theorem ramStep_liftInstr4_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w shift : ℕ} {prog : RAMProgram (r + 4)} {c_w : RAMCfg (r + 4)} {instr : RAMInstr r}
    {tagInv : RAMData (r + 4) → Prop}
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hProg : prog[c_w.pc]? = some (liftInstr4 instr))
    (hPC : shift ≤ c_w.pc) (hTime : shift ≤ c_w.time) (hTag : tagInv c_w.data)
    (hNoJump : ∀ t, instr ≠ .jump t) (hNoBr : ∀ c t, instr ≠ .branch c t) (hNoHalt : ∀ p l, instr ≠ .halt p l) :
    ∀ st ∈ support (ramStep (spec := spec) w RAMMacros.none prog c_w),
      match st with
      | .fault => True
      | .halt _ _ => False
      | .next c_w' => shift ≤ c_w'.pc ∧ shift ≤ c_w'.time ∧ tagInv c_w'.data := by
  intro st hmem
  unfold ramStep at hmem; rw [hProg] at hmem
  cases instr with
  | jump t => exact absurd rfl (hNoJump t)
  | branch c t => exact absurd rfl (hNoBr c t)
  | halt p l => exact absurd rfl (hNoHalt p l)
  | const d v =>
      dsimp only [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) v (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | copy d s =>
      simp only [liftInstr4, support_pure, Set.mem_singleton_iff] at hmem; subst hmem
      exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) _ (emb4_ne_rTag4 d) hTag⟩
  | bin f d i j =>
      dsimp only [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) _ (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | load d a =>
      simp only [liftInstr4, support_pure, Set.mem_singleton_iff] at hmem; subst hmem
      exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) _ (emb4_ne_rTag4 d) hTag⟩
  | store a s =>
      simp only [liftInstr4, support_pure, Set.mem_singleton_iff] at hmem; subst hmem
      exact ⟨by dsimp; omega, by dsimp; omega, hTagMem _ c_w.data.mem _ hTag⟩
  | «macro» _ _ _ _ _ =>
      dsimp only [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [RAMMacros.none, support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem <;> trivial
  | rand d s =>
      dsimp only [liftInstr4] at hmem
      obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hmem
      split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) v.val (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | query ptr len out outLen =>
      dsimp only [liftInstr4] at hmem
      split_ifs at hmem with hF
      · cases hDec : BitCodec.decode (α := spec.Domain)
            (unpackWords w c_w.data.mem (c_w.data.regs (emb4 ptr)) (c_w.data.regs (emb4 len))) with
        | none => rw [hDec] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; trivial
        | some qrem =>
            rw [hDec] at hmem
            obtain ⟨ans, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hmem
            split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
            · exact ⟨by dsimp; omega, by dsimp; omega,
                hTagMem _ c_w.data.mem _ (hTagPres _ (emb4 outLen) _ (emb4_ne_rTag4 outLen) hTag)⟩
            · trivial
      · simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; trivial

private theorem ramStep_liftRegs4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w : ℕ) (p : RAMProgram r)
    (c_w : RAMCfg (r + 4)) (c : RAMCfg r)
    (hPC : c_w.pc = c.pc) (hTime : c_w.time = c.time) (hQ : c_w.queries = c.queries)
    (hTch : c_w.touched = c.touched) (hData : proj4Data c_w.data = c.data) :
    projStep4 0 <$> ramStep (spec := spec) w RAMMacros.none (liftRegs4 p) c_w =
      ramStep (spec := spec) w RAMMacros.none p c := by
  have hGet : (liftRegs4 p)[c_w.pc]? = Option.map liftInstr4 p[c.pc]? := by
    rw [hPC, liftRegs4, List.getElem?_map]
  cases hp : p[c.pc]? with
  | none => unfold ramStep; rw [hGet, hp]; simp [projStep4]
  | some instr =>
      exact ramStep_liftInstr4_at w 0 hp (by rw [hGet, hp]; rfl)
        (by omega) (by omega) hQ hTch hData (Or.inl rfl)

private theorem ramStepWithin_liftRegs4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r)
    (c_w : RAMCfg (r + 4)) (c : RAMCfg r)
    (hPC : c_w.pc = c.pc) (hTime : c_w.time = c.time) (hQ : c_w.queries = c.queries)
    (hTch : c_w.touched = c.touched) (hData : proj4Data c_w.data = c.data) :
    let projStep : RAMStep (r + 4) → RAMStep r := fun st =>
      match st with
      | .fault => .fault
      | .halt out c' => .halt out ⟨c'.pc, proj4Data c'.data, c'.time, c'.queries, c'.touched⟩
      | .next c' => .next ⟨c'.pc, proj4Data c'.data, c'.time, c'.queries, c'.touched⟩
    projStep <$> ramStepWithin (spec := spec) w RAMMacros.none maxTime (liftRegs4 p) c_w =
      ramStepWithin (spec := spec) w RAMMacros.none maxTime p c := by
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => by
    have := congrArg RAMData.regs hData; exact congrFun this i
  have hGet : (liftRegs4 p)[c_w.pc]? = Option.map liftInstr4 p[c.pc]? := by
    rw [hPC, liftRegs4, List.getElem?_map]
  intro projStep
  unfold ramStepWithin
  rw [hGet]
  cases hp : p[c.pc]? with
  | none => simp [projStep]
  | some instr =>
      have hPre : ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs =
          ramInstrPreCost w RAMMacros.none instr c.data.regs := by
        cases instr <;> simp [liftInstr4, ramInstrPreCost, hReg]
      dsimp only [Option.map_some]
      rw [hTime, hPre]
      split_ifs with hLe
      · have hStep := ramStep_liftRegs4 (spec := spec) w p c_w c hPC hTime hQ hTch hData
        rw [← hStep, bind_map_left, map_bind]
        refine bind_congr fun st => ?_
        cases st <;> (dsimp only [projStep, projStep4]; try simp only [Nat.sub_zero]; try split_ifs) <;> simp
      · simp [projStep]

private theorem ramRunWithin_liftRegs4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime : ℕ) (p : RAMProgram r) :
    ∀ (fuel : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r),
      c_w.pc = c.pc → c_w.time = c.time → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data →
      (Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none (liftRegs4 p) maxTime fuel c_w =
        (Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none p maxTime fuel c
  | 0, _, _, _, _, _, _, _ => by simp [ramRunWithin]
  | fuel + 1, c_w, c, hPC, hTime, hQ, hTch, hData => by
      have hStep := ramStepWithin_liftRegs4 (spec := spec) w maxTime p c_w c hPC hTime hQ hTch hData
      unfold ramRunWithin
      rw [← hStep, bind_map_left, map_bind, map_bind]
      refine bind_congr fun st => ?_
      cases st with
      | next c_w' =>
          exact ramRunWithin_liftRegs4 w maxTime p fuel c_w'
            ⟨c_w'.pc, proj4Data c_w'.data, c_w'.time, c_w'.queries, c_w'.touched⟩
            rfl rfl rfl rfl rfl
      | halt out c_w' => simp [proj4]
      | fault => simp

theorem evalRAMPhase_liftRegs4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w T : ℕ) (p : RAMProgram r) (snap_w : RAMSnapshot (r + 4)) (bs : List Bool) :
    Prod.map id proj4 <$>
        evalRAMPhase (spec := spec) w RAMMacros.none (liftRegs4 p) T snap_w bs =
      evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs := by
  unfold evalRAMPhase ramRunPhase
  obtain ⟨hL1, _, hLNone⟩ := ramLoad_proj4 w snap_w bs
  cases hLw : ramLoad w snap_w bs with
  | none =>
      have hL : ramLoad w (proj4 snap_w) bs = none := hLNone.1 hLw
      rw [hL]; simp [proj4_empty]
  | some c_w0 =>
      obtain ⟨c₀, hL0, hPC, hPC0, hT, hT0, hQ, hQ0, hTch, hData⟩ := hL1 c_w0 hLw
      rw [hL0]
      dsimp only
      have hRun := ramRunWithin_liftRegs4 (spec := spec) w T p T c_w0 c₀
        (by omega) (by omega) (by omega) hTch hData
      rw [map_bind]
      refine Eq.trans (b := ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none (liftRegs4 p) T T c_w0) >>= fun o =>
          match o with | some pr => pure pr | none => pure ([], RAMSnapshot.empty r)) ?_ ?_
      · rw [bind_map_left]
        refine bind_congr fun o => ?_
        cases o <;> simp [proj4_empty]
      · rw [hRun, bind_map_left]
        refine bind_congr fun o => ?_
        cases o <;> simp

private theorem ramRunHaltsFlat_liftRegs4_and_canon {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r),
      c_w.pc = c.pc → c_w.time = c.time → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data →
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) →
      ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c →
      ramMPrimCountAt spec w p T ansBudget fuel qRem c →
      ramMPrimWordsAt spec w p T ansBudget fuel wRem c →
      ramCanonQueriesWhere spec w qBufOK p T ansBudget fuel c →
      ramRunHaltsFlat spec w (liftRegs4 p) T Q S ansBudget memOK
        (fun out snap_w' tU qP' qG' wP' =>
          tU ≤ T ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
          ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧
          post out (proj4 snap_w'))
        fuel qP qG wP c_w ∧
      ramCanonQueriesWhere spec w qBufOK (liftRegs4 p) T ansBudget fuel c_w
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _ => False.elim hH
  | fuel + 1, qP, qG, wP, qRem, wRem, c_w, c, hPC, hTime, hQ, hTch, hData, hQG0,
      hH, hCnt, hWds, hCan => by
      obtain ⟨ht, hq, htc, hm, hpre, hst⟩ := hH
      obtain ⟨hCanHead, hCanStep⟩ := hCan
      have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => by
        have := congrArg RAMData.regs hData; exact congrFun this i
      have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
      have hGet : (liftRegs4 p)[c_w.pc]? = Option.map liftInstr4 p[c.pc]? := by
        rw [hPC, liftRegs4, List.getElem?_map]
      have hPreW : ramQueryPreOK w (liftRegs4 p) Q S memOK c_w := by
        unfold ramQueryPreOK at hpre ⊢
        rw [hGet]
        cases hp : p[c.pc]? with
        | none => trivial
        | some instr =>
            rw [hp] at hpre
            cases instr <;> first | trivial | (simpa [liftInstr4, hReg, hQ, hTch] using hpre)
      have hCanHeadW : match (liftRegs4 p)[c_w.pc]? with
          | some (.query ptr len _ _) =>
              c_w.time + 1 + wordsFor w (c_w.data.regs len) ≤ T →
              qBufOK (c_w.data.regs len)
                (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len))
          | _ => True := by
        rw [hGet]
        cases hp : p[c.pc]? with
        | none => trivial
        | some instr =>
            rw [hp] at hCanHead
            cases instr <;> first | trivial | (simpa [liftInstr4, hReg, hMem, hTime] using hCanHead)
      have hStepEq := ramStepWithin_liftRegs4 (spec := spec) w T p c_w c hPC hTime hQ hTch hData
      have hMemProj : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none T (liftRegs4 p) c_w),
          (match st with
            | .fault => .fault
            | .halt out c' => .halt out ⟨c'.pc, proj4Data c'.data, c'.time, c'.queries, c'.touched⟩
            | .next c' => .next ⟨c'.pc, proj4Data c'.data, c'.time, c'.queries, c'.touched⟩) ∈
          supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
        intro st hst'
        unfold supportAnsAt at hst' ⊢
        rw [← hStepEq, simulateQ_map, support_map]
        exact Set.mem_image_of_mem _ hst'
      have hBoth : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none T (liftRegs4 p) c_w),
          (match st with
            | .fault => False
            | .next c_w' =>
                let isP : Bool :=
                  match (liftRegs4 p)[c_w.pc]? with
                  | some (.query ptr len _ _) =>
                      (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len)).head? ==
                        some false
                  | _ => false
                let isQ : Bool :=
                  match (liftRegs4 p)[c_w.pc]? with
                  | some (.query _ _ _ _) => true
                  | _ => false
                let qP' := if isP then qP + 1 else qP
                let qG' := if isQ && !isP then qG + 1 else qG
                let wP' := if isP then wP + (c_w'.time - c_w.time - 1) else wP
                ramRunHaltsFlat spec w (liftRegs4 p) T Q S ansBudget memOK
                  (fun out snap_w' tU qP'' qG'' wP'' =>
                    tU ≤ T ∧ qP'' ≤ qP + qRem ∧ wP'' ≤ wP + wRem ∧
                    ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG'' = 0) ∧
                    post out (proj4 snap_w'))
                  fuel qP' qG' wP' c_w' ∧
                ramCanonQueriesWhere spec w qBufOK (liftRegs4 p) T ansBudget fuel c_w'
            | .halt out c_w' =>
                c_w'.time ≤ T ∧ c_w'.queries ≤ Q ∧ c_w'.touched.card ≤ S ∧ memOK c_w'.touched ∧
                (c_w'.time ≤ T ∧ qP ≤ qP + qRem ∧ wP ≤ wP + wRem ∧
                  ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
                  post out (proj4 ⟨c_w'.data, c_w'.touched⟩))) := by
        intro st hmem
        have hmemP := hMemProj st hmem
        have h1 := hst _ hmemP
        have h2 := hCnt _ hmemP
        have h3 := hWds _ hmemP
        have h4 := hCanStep _ hmemP
        cases st with
        | fault => exact h1
        | halt out c_w' =>
            dsimp only at h1
            exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1,
              h1.1, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0, h1.2.2.2.2⟩
        | next c_w' =>
            dsimp only at h1 h2 h3 h4 ⊢
            let c' : RAMCfg r := ⟨c_w'.pc, proj4Data c_w'.data, c_w'.time, c_w'.queries, c_w'.touched⟩
            rw [hGet]
            cases hp : p[c.pc]? with
            | none =>
                -- Impossible since step succeeded, or simply recurse with same counters
                rw [hp] at h2 h3
                exact ramRunHaltsFlat_liftRegs4_and_canon fuel qP qG wP qRem wRem c_w' c'
                  rfl rfl rfl rfl rfl hQG0 h1 h2 h3 h4
            | some instr =>
                rw [hp] at h2 h3 hCanHead
                cases instr with
                | query ptr len outR outLen =>
                    dsimp only [Option.map_some, liftInstr4]
                    simp only [hReg ptr, hReg len, hMem]
                    by_cases hHead : (unpackWords w c.data.mem (c.data.regs ptr)
                        (c.data.regs len)).head? = some false
                    · simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false,
                        ↓reduceIte] at h2 h3 ⊢
                      have hdw : c_w'.time - c_w.time - 1 = c'.time - c.time - 1 := by
                        dsimp only [c']; omega
                      rw [hdw]
                      obtain ⟨hSubF, hSubC⟩ := ramRunHaltsFlat_liftRegs4_and_canon fuel
                        (qP + 1) qG (wP + (c'.time - c.time - 1)) (qRem - 1)
                        (wRem - (c'.time - c.time - 1)) c_w' c'
                        rfl rfl rfl rfl rfl hQG0 h1 h2.2 h3.2 h4
                      refine ⟨ramRunHaltsFlat_mono (fun o sn tU qP'' qG'' wP'' hp' => ?_) hSubF, hSubC⟩
                      exact ⟨hp'.1, by omega, by omega, hp'.2.2.2.1, hp'.2.2.2.2⟩
                    · have hBeqF : ((unpackWords w c.data.mem (c.data.regs ptr)
                          (c.data.regs len)).head? == some false) = false := by
                        simpa [beq_iff_eq] using hHead
                      simp only [hHead, hBeqF, Bool.false_eq_true, ↓reduceIte,
                        Bool.not_false, Bool.and_true] at h2 h3 ⊢
                      have hQG0' : (∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG + 1 = 0 := by
                        intro hNoS
                        have hPreT : c.time + 1 + wordsFor w (c.data.regs len) ≤ T := by
                          -- Since `ramStepWithin` returned `.next c'` on `.query`, preCost ≤ T!
                          unfold supportAnsAt at hmemP
                          unfold ramStepWithin at hmemP
                          rw [hp] at hmemP
                          by_cases hLe : c.time + ramInstrPreCost w RAMMacros.none
                              (.query ptr len outR outLen) c.data.regs ≤ T
                          · dsimp only [ramInstrPreCost] at hLe; omega
                          · simp [hLe, simulateQ_pure] at hmemP
                        exact absurd (hNoS _ _ (hCanHead hPreT)) hHead
                      exact ramRunHaltsFlat_liftRegs4_and_canon fuel qP (qG + 1) wP qRem wRem c_w' c'
                        rfl rfl rfl rfl rfl hQG0' h1 h2 h3 h4
                | _ =>
                    dsimp only [Option.map_some, liftInstr4]
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
                    exact ramRunHaltsFlat_liftRegs4_and_canon fuel qP qG wP qRem wRem c_w' c'
                      rfl rfl rfl rfl rfl hQG0 h1 h2 h3 h4
      refine ⟨⟨by omega, by omega, by rw [hTch]; omega, by rwa [hTch], hPreW, fun st hmem => ?_⟩,
        ?_, fun st hmem => ?_⟩
      · have h := hBoth st hmem
        cases st with
        | fault => exact h
        | next c_w' =>
            dsimp only at h ⊢
            cases hQat : (liftRegs4 p)[c_w.pc]? with
            | none => simpa [hQat] using h.1
            | some ins => cases ins <;> simpa [hQat] using h.1
        | halt out c_w' => exact h
      · cases hQat : (liftRegs4 p)[c_w.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => simpa [hQat] using hCanHeadW
            | _ => trivial
      · have h := hBoth st hmem
        cases st with
        | next c_w' => exact h.2
        | _ => trivial

theorem liftRegs4_phaseHaltsFlat_and_canon {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap_w : RAMSnapshot (r + 4)} {bs : List Bool}
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) bs)
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ →
      ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ →
      ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) bs) :
    RAMPhaseHaltsFlat spec w (liftRegs4 p) T Q S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
        post out (proj4 snap_w'))
      snap_w bs ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (liftRegs4 p) T ansBudget snap_w bs := by
  obtain ⟨c₀, hLoad0, hRun0⟩ := hHalt
  obtain ⟨hL1, hL2, _⟩ := ramLoad_proj4 w snap_w bs
  obtain ⟨c_w0, hLoadW, hPCw, hPC0, hTw, hT0, hQw, hQ0, hTch, hData⟩ := hL2 c₀ hLoad0
  have hMain := ramRunHaltsFlat_liftRegs4_and_canon T 0 0 0 qRem wRem c_w0 c₀
    (by omega) (by omega) (by omega) hTch hData (fun _ => rfl) hRun0
    (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  refine ⟨⟨c_w0, hLoadW, ?_⟩, fun c_w' hLw' => ?_⟩
  · exact ramRunHaltsFlat_mono (fun o sn tU qP qG wP h =>
      ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hMain.1
  · rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hMain.2

/-! ### Part 4B: Unified Body & Check-Stub Simulation for `wrapHaltCapConst` and `wrapHaltCapByTag` -/

/-- Exact instruction lookup inside `wrapBodyAux`. -/
private theorem wrapBodyAux_getElem? {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)) (i : ℕ),
      i < xs.length →
      (wrapBodyAux shift pLen trampBase oobPC hIdx xs)[i]? =
        match xs[i]? with
        | some (.jump t) => some (.jump (if t < pLen then t + shift else oobPC))
        | some (.branch c t) =>
            some (.branch (liftCond4 c) (if t < pLen then t + shift else oobPC))
        | some (.halt _ _) => some (.jump (trampBase + 3 * (hIdx + haltCountAux (xs.take i))))
        | some instr => some (liftInstr4 instr)
        | none => none
  | _, [], _, hi => by simp at hi
  | hIdx, instr :: rest, 0, _ => by
      cases instr <;> simp [wrapBodyAux, haltCountAux]
  | hIdx, instr :: rest, i + 1, hi => by
      have hi' : i < rest.length := by simp at hi; omega
      cases instr with
      | halt ptr len =>
          have ih := wrapBodyAux_getElem? shift pLen trampBase oobPC (hIdx + 1) rest i hi'
          simp only [wrapBodyAux, List.getElem?_cons_succ, List.take_succ_cons, haltCountAux] at ih ⊢
          rw [ih]
          cases hr : rest[i]? with
          | none => rfl
          | some j =>
              cases j with
              | halt _ _ => simp; omega
              | _ => rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
      | rand _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
          have ih := wrapBodyAux_getElem? shift pLen trampBase oobPC hIdx rest i hi'
          simp [wrapBodyAux, List.getElem?_cons_succ, List.take_succ_cons, haltCountAux, ih]

/-- Exact 3-instruction trampoline lookup inside `haltTramps`. -/
private theorem haltTramps_getElem? {r : ℕ} (checkPC : ℕ) :
    ∀ (xs : List (RAMInstr r)) (i : ℕ) (ptr len : Fin r),
      xs[i]? = some (.halt ptr len) →
      let k := haltCountAux (xs.take i)
      (haltTramps checkPC xs)[3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      (haltTramps checkPC xs)[3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      (haltTramps checkPC xs)[3 * k + 2]? = some (.jump checkPC)
  | [], _, _, _, h => by simp at h
  | instr :: rest, 0, ptr, len, h => by
      simp at h; subst h
      simp [haltTramps, haltTramp, haltCountAux]
  | instr :: rest, i + 1, ptr, len, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := haltTramps_getElem? checkPC rest i ptr len h
      cases instr with
      | halt p0 l0 =>
          dsimp only at ih ⊢
          have hk : haltCountAux ((RAMInstr.halt p0 l0 :: rest).take (i + 1)) =
              haltCountAux (rest.take i) + 1 := rfl
          rw [hk, haltTramps]
          have h1 : 3 * (haltCountAux (rest.take i) + 1) = 3 + 3 * haltCountAux (rest.take i) := by
            omega
          have h2 : 3 * (haltCountAux (rest.take i) + 1) + 1 =
              3 + (3 * haltCountAux (rest.take i) + 1) := by omega
          have h3 : 3 * (haltCountAux (rest.take i) + 1) + 2 =
              3 + (3 * haltCountAux (rest.take i) + 2) := by omega
          have hTL : (haltTramp checkPC p0 l0).length = 3 := rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [h1, List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.1
          · rw [h2, List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.2.1
          · rw [h3, List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.2.2
      | _ =>
          simpa [haltTramps, haltCountAux] using ih

private theorem ite_true_w {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [h, ↓reduceIte]

private theorem ite_false_w {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [h, ↓reduceIte]

/-- Helper: deterministic single non-oracle instruction step inside `ramStepWithin`. -/
private theorem ramStepWithin_eq_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r} {st : RAMStep r}
    (hp : p[c.pc]? = some instr)
    (hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hStep : ramStep (spec := spec) w RAMMacros.none p c = pure st)
    (hTime : match st with | .next c' => c'.time ≤ maxTime | .halt _ c' => c'.time ≤ maxTime | .fault => True) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure st := by
  unfold ramStepWithin
  rw [hp]
  dsimp only
  rw [ite_true_w hPre, hStep, pure_bind]
  cases st with
  | next c' => exact ite_true_w hTime
  | halt out c' => exact ite_true_w hTime
  | fault => rfl

/-- Abstract specification of the check stub at `checkPC` shared by `wrapHaltCapConst` and
`wrapHaltCapByTag`. -/
private structure CheckStubOK {r : ℕ} (prog : RAMProgram (r + 4)) (checkPC cap w T S : ℕ)
    (memOK : Finset ℕ → Prop) (tagInv : RAMData (r + 4) → Prop) : Prop where
  hRun : ∀ {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      {qBufOK : ℕ → List Bool → Prop}
      {post : List Bool → RAMSnapshot (r + 4) → ℕ → ℕ → ℕ → ℕ → Prop}
      (fuel qP qG wP : ℕ) (c : RAMCfg (r + 4)) (a n : ℕ),
      8 ≤ fuel →
      c.pc = checkPC →
      c.data.regs rPtr4 = a →
      c.data.regs rLen4 = n →
      tagInv c.data →
      Fits w (a + wordsFor w n) →
      c.time + 7 + wordsFor w n ≤ T + 16 →
      c.queries ≤ T + 16 →
      (c.touched ∪ Finset.Ico a (a + wordsFor w n)).card ≤ S →
      memOK c.touched →
      memOK (c.touched ∪ Finset.Ico a (a + wordsFor w n)) →
      (∀ (d' : RAMData (r + 4)), proj4Data d' = proj4Data c.data →
        (n ≤ cap →
          post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
            (c.time + 5 + wordsFor w n) qP qG wP ∧
          post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
            (c.time + 6 + wordsFor w n) qP qG wP ∧
          post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
            (c.time + 3 + wordsFor w n) qP qG wP) ∧
        (cap < n →
          post [] ⟨d', c.touched⟩ (c.time + 6) qP qG wP ∧
          post [] ⟨d', c.touched⟩ (c.time + 7) qP qG wP ∧
          post [] ⟨d', c.touched⟩ (c.time + 4) qP qG wP)) →
      ∀ (ansBudget : spec.Domain → ℕ),
      ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK post fuel qP qG wP c ∧
      ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget fuel c ∧
      (n ≤ cap →
        ∃ c_end,
          ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) fuel c =
            pure (some (unpackWords w c.data.mem a n, c_end)) ∧
          proj4 ⟨c_end.data, c_end.touched⟩ =
            ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩)

/-- Helper: execute one deterministic `.const` / `.copy` / `.bin` / `.jump` / `.branch` step inside
`ramRunHaltsFlat`, `ramCanonQueriesWhere`, and `ramRunWithin`. -/
private theorem step_det_flat {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S : ℕ} {prog : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {fuel qP qG wP : ℕ} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : prog[c.pc]? = some instr)
    (hNoQ : match instr with | .query _ _ _ _ => False | _ => True)
    (hcT : c.time ≤ maxTime) (hcQ : c.queries ≤ Q) (hcS : c.touched.card ≤ S) (hcM : memOK c.touched)
    (hStep : ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c = pure (.next c'))
    (hNext : ramRunHaltsFlat spec w prog maxTime Q S ansBudget memOK post fuel qP qG wP c' ∧
             ramCanonQueriesWhere spec w qBufOK prog maxTime ansBudget fuel c') :
    ramRunHaltsFlat spec w prog maxTime Q S ansBudget memOK post (fuel + 1) qP qG wP c ∧
    ramCanonQueriesWhere spec w qBufOK prog maxTime ansBudget (fuel + 1) c ∧
    ramRunWithin (spec := spec) w RAMMacros.none prog maxTime (fuel + 1) c =
      ramRunWithin (spec := spec) w RAMMacros.none prog maxTime fuel c' := by
  have hPreQ : ramQueryPreOK w prog Q S memOK c := by
    unfold ramQueryPreOK; rw [hp]
    cases instr with
    | query _ _ _ _ => exact False.elim hNoQ
    | _ => trivial
  have hCanH : match prog[c.pc]? with
      | some (.query ptr len _ _) =>
          c.time + 1 + wordsFor w (c.data.regs len) ≤ maxTime →
          qBufOK (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
      | _ => True := by
    rw [hp]
    cases instr with
    | query _ _ _ _ => exact False.elim hNoQ
    | _ => trivial
  have hSupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c), st = .next c' := by
    intro st hmem
    unfold supportAnsAt at hmem
    rw [hStep, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact hmem
  refine ⟨⟨hcT, hcQ, hcS, hcM, hPreQ, fun st hmem => ?_⟩,
    ⟨hCanH, fun st hmem => ?_⟩, ?_⟩
  · have hEq := hSupp st hmem; subst hEq
    dsimp only
    rw [hp]
    cases instr <;> first | exact False.elim hNoQ | exact hNext.1
  · have hEq := hSupp st hmem; subst hEq
    exact hNext.2
  · conv_lhs => unfold ramRunWithin
    rw [hStep, pure_bind]

/-- Helper: execute a deterministic `.halt` step inside `ramRunHaltsFlat`, `ramCanonQueriesWhere`,
and `ramRunWithin`. -/
private theorem step_halt_flat {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w maxTime Q S : ℕ} {prog : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {fuel qP qG wP : ℕ} {c c' : RAMCfg r} {ptr len : Fin r} {out : List Bool}
    (hp : prog[c.pc]? = some (.halt ptr len))
    (hcT : c.time ≤ maxTime) (hcQ : c.queries ≤ Q) (hcS : c.touched.card ≤ S) (hcM : memOK c.touched)
    (hStep : ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c = pure (.halt out c'))
    (hEndT : c'.time ≤ maxTime) (hEndQ : c'.queries ≤ Q) (hEndS : c'.touched.card ≤ S)
    (hEndM : memOK c'.touched) (hPost : post out ⟨c'.data, c'.touched⟩ c'.time qP qG wP) :
    ramRunHaltsFlat spec w prog maxTime Q S ansBudget memOK post (fuel + 1) qP qG wP c ∧
    ramCanonQueriesWhere spec w qBufOK prog maxTime ansBudget (fuel + 1) c ∧
    ramRunWithin (spec := spec) w RAMMacros.none prog maxTime (fuel + 1) c =
      pure (some (out, c')) := by
  have hSupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c), st = .halt out c' := by
    intro st hmem
    unfold supportAnsAt at hmem
    rw [hStep, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact hmem
  refine ⟨⟨hcT, hcQ, hcS, hcM, by unfold ramQueryPreOK; rw [hp]; trivial, fun st hmem => ?_⟩,
    ⟨by rw [hp]; trivial, fun st hmem => ?_⟩, ?_⟩
  · have hEq := hSupp st hmem; subst hEq; exact ⟨hEndT, hEndQ, hEndS, hEndM, hPost⟩
  · have hEq := hSupp st hmem; subst hEq; trivial
  · unfold ramRunWithin; rw [hStep, pure_bind]

/-- Shared 4-instruction output-length-check tail starting at `pc0` with `rCap4 = cap`:
`[.branch (.lt rCap4 rLen4) (pc0 + 2), .halt rPtr4 rLen4, .const rCap4 0, .halt rCap4 rCap4]`. -/
private theorem checkSuffix4_ok {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T S pc0 cap : ℕ} {prog : RAMProgram (r + 4)}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 4) → ℕ → ℕ → ℕ → ℕ → Prop}
    (hP0 : prog[pc0]? = some (.branch (.lt rCap4 rLen4) (pc0 + 2)))
    (hP1 : prog[pc0 + 1]? = some (.halt rPtr4 rLen4))
    (hP2 : prog[pc0 + 2]? = some (.const rCap4 0))
    (hP3 : prog[pc0 + 3]? = some (.halt rCap4 rCap4))
    (fuel qP qG wP : ℕ) (c : RAMCfg (r + 4)) (a n : ℕ)
    (hFuel : 2 ≤ fuel) (hPC : c.pc = pc0)
    (hPtr : c.data.regs rPtr4 = a) (hLen : c.data.regs rLen4 = n) (hCap : c.data.regs rCap4 = cap)
    (hFitA : Fits w (a + wordsFor w n))
    (hTime : c.time + 3 + wordsFor w n ≤ T + 16) (hQ : c.queries ≤ T + 16)
    (hCard : (c.touched ∪ Finset.Ico a (a + wordsFor w n)).card ≤ S)
    (hMem0 : memOK c.touched) (hMem1 : memOK (c.touched ∪ Finset.Ico a (a + wordsFor w n)))
    (hPost : ∀ (d' : RAMData (r + 4)), proj4Data d' = proj4Data c.data →
      (n ≤ cap → post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
        (c.time + 2 + wordsFor w n) qP qG wP) ∧
      (cap < n → post [] ⟨d', c.touched⟩ (c.time + 3) qP qG wP))
    (ansBudget : spec.Domain → ℕ) :
    ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK post (fuel + 1) qP qG wP c ∧
    ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget (fuel + 1) c ∧
    (n ≤ cap → ∃ c_end,
      ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (fuel + 1) c =
        pure (some (unpackWords w c.data.mem a n, c_end)) ∧
      proj4 ⟨c_end.data, c_end.touched⟩ = ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  by_cases hLe : n ≤ cap
  · have hNotLt : ¬ (cap < n) := by omega
    let c1 : RAMCfg (r + 4) := { c with pc := pc0 + 1, time := c.time + 1 }
    have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c = pure (.next c1) :=
      ramStepWithin_eq_pure (hPC ▸ hP0) (by simp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hPC, hP0]; simp [hCap, hLen, hNotLt, c1]) (by dsimp [c1]; omega)
    let cEnd : RAMCfg (r + 4) :=
      { c1 with time := c.time + 2 + wordsFor w n, touched := c.touched ∪ Finset.Ico a (a + wordsFor w n) }
    have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c1 =
        pure (.halt (unpackWords w c.data.mem a n) cEnd) :=
      ramStepWithin_eq_pure hP1 (by simp [ramInstrPreCost, c1, hLen]; omega)
        (by unfold ramStep; rw [hP1]; dsimp only [c1]; rw [hPtr, hLen, ite_true_w hFitA])
        (by dsimp [cEnd]; omega)
    have hEnd := step_halt_flat (spec := spec) (ansBudget := ansBudget) (qBufOK := qBufOK)
      (Q := T + 16) (post := post) (fuel := f + 1) (qP := qP) (qG := qG) (wP := wP) (c := c1) (c' := cEnd)
      hP1 (by dsimp [c1]; omega) hQ hCard0 hMem0 hS1 (by dsimp [cEnd]; omega) hQ hCard hMem1
      ((hPost c.data rfl).1 hLe)
    have hTop := step_det_flat (Q := T + 16) (c := c) (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 hS0 ⟨hEnd.1, hEnd.2.1⟩
    exact ⟨hTop.1, hTop.2.1, fun _ => ⟨cEnd, by rw [hTop.2.2, hEnd.2.2], by simp [proj4, cEnd, c1]⟩⟩
  · have hLt : cap < n := by omega
    let c1 : RAMCfg (r + 4) := { c with pc := pc0 + 2, time := c.time + 1 }
    have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c = pure (.next c1) :=
      ramStepWithin_eq_pure (hPC ▸ hP0) (by simp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hPC, hP0]; simp [hCap, hLen, hLt, c1]) (by dsimp [c1]; omega)
    let c2 : RAMCfg (r + 4) := { c1 with pc := pc0 + 3, data := c.data.set rCap4 0, time := c.time + 2 }
    have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c1 = pure (.next c2) :=
      ramStepWithin_eq_pure hP2 (by simp [ramInstrPreCost, c1]; omega)
        (by unfold ramStep; rw [hP2]; dsimp only [c1]; rw [ite_true_w h0Fit]) (by dsimp [c2]; omega)
    let cEnd : RAMCfg (r + 4) := { c2 with time := c.time + 3, touched := c.touched }
    have hS2 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c2 = pure (.halt [] cEnd) :=
      ramStepWithin_eq_pure hP3 (by simp [ramInstrPreCost, c2, RAMData.set, wordsFor_zero]; omega)
        (by unfold ramStep; rw [hP3]; dsimp only [c2, RAMData.set]
            simp only [Function.update_self, wordsFor_zero, Nat.add_zero, ite_true_w h0Fit]
            have hUnp : unpackWords w c.data.mem 0 0 = [] := by simp [unpackWords, wordsFor_zero]
            rw [hUnp]; congr 1; congr 1; dsimp [cEnd, c2, c1, RAMData.set]; rw [Finset.Ico_self, Finset.union_empty])
        (by dsimp [cEnd]; omega)
    have hEnd := step_halt_flat (spec := spec) (ansBudget := ansBudget) (qBufOK := qBufOK)
      (Q := T + 16) (post := post) (fuel := f) (qP := qP) (qG := qG) (wP := wP) (c := c2) (c' := cEnd)
      hP3 (by dsimp [c2]; omega) hQ hCard0 hMem0 hS2 (by dsimp [cEnd]; omega) hQ hCard0 hMem0
      ((hPost c2.data (proj4Data_set_hi c.data rCap4 (by dsimp [rCap4]; omega) 0)).2 hLt)
    have hM1 := step_det_flat (Q := T + 16) (c := c1) hP2 trivial (by dsimp [c1]; omega) hQ hCard0 hMem0 hS1 ⟨hEnd.1, hEnd.2.1⟩
    have hTop := step_det_flat (Q := T + 16) (c := c) (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 hS0 ⟨hM1.1, hM1.2.1⟩
    exact ⟨hTop.1, hTop.2.1, fun h => absurd h hLe⟩

/-- `checkConstStub` satisfies `CheckStubOK`. -/
private theorem checkConstStub_ok {r : ℕ} (cap w T S : ℕ) (p : RAMProgram r)
    (hCapFit : Fits w cap) (memOK : Finset ℕ → Prop) :
    CheckStubOK (wrapHaltCapConst cap p) p.length cap w T S memOK (fun _ => True) := by
  constructor
  intro ι spec _ _ qBufOK post fuel qP qG wP c a n hFuel hPC hPtr hLen _ hFitA hTime hQ
    hCard hMem0 hMem1 hPost ansBudget
  have hAt : ∀ j < 5, (wrapHaltCapConst cap p)[p.length + j]? = (checkConstStub (r := r) cap p.length)[j]? := fun j hj => by
    unfold wrapHaltCapConst; rw [List.append_assoc, List.getElem?_append_right (by simp)]
    rw [show p.length + j - (wrapBodyAux 0 p.length (p.length + 5) (p.length + 5 + 3 * haltCountAux p) 0 p).length = j by simp]
    exact List.getElem?_append_left (by simp [checkConstStub]; exact hj)
  have hP0 := hAt 0 (by decide); have hP1 := hAt 1 (by decide); have hP2 := hAt 2 (by decide)
  have hP3 := hAt 3 (by decide); have hP4 := hAt 4 (by decide)
  simp only [Nat.add_zero, checkConstStub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3 hP4
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
  let c1 : RAMCfg (r + 4) := { c with pc := p.length + 1, data := c.data.set rCap4 cap, time := c.time + 1 }
  have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapConst cap p) c = pure (.next c1) :=
    ramStepWithin_eq_pure (hPC ▸ hP0) (by simp [ramInstrPreCost]; omega)
      (by unfold ramStep; rw [hPC, hP0]; dsimp only; rw [ite_true_w hCapFit]) (by dsimp [c1]; omega)
  have hP1Data : proj4Data c1.data = proj4Data c.data := proj4Data_set_hi c.data rCap4 (by dsimp [rCap4]; omega) cap
  have hTail := checkSuffix4_ok (spec := spec) (T := T) (S := S) (pc0 := p.length + 1) (cap := cap)
    (memOK := memOK) (qBufOK := qBufOK) (post := post) hP1 (by simpa [Nat.add_assoc] using hP2)
    (by simpa [Nat.add_assoc] using hP3) (by simpa [Nat.add_assoc] using hP4)
    (f + 2) qP qG wP c1 a n (by omega) rfl
    (by dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega)]; exact hPtr)
    (by dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega)]; exact hLen)
    (by simp [c1, RAMData.set]) hFitA (by dsimp [c1]; omega) hQ hCard hMem0 hMem1
    (fun d' hd' => ⟨fun hLe => by simpa [c1, Nat.add_assoc] using ((hPost d' (hd'.trans hP1Data)).1 hLe).2.2,
      fun hLt => by simpa [c1, Nat.add_assoc] using ((hPost d' (hd'.trans hP1Data)).2 hLt).2.2⟩) ansBudget
  have hTop := step_det_flat (Q := T + 16) (c := c) (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 hS0 ⟨hTail.1, hTail.2.1⟩
  refine ⟨hTop.1, hTop.2.1, fun hLe => ?_⟩
  obtain ⟨c_end, hRun, hPr⟩ := hTail.2.2 hLe
  exact ⟨c_end, by rw [hTop.2.2, hRun]; rfl, by simpa [c1, hP1Data] using hPr⟩

/-- `checkTagStub` satisfies `CheckStubOK` with `tagInv := fun d => d.regs rTag4 = (if b then 1 else 0)`
and `cap := if b then cap1 else cap0`. -/
private theorem checkTagStub_ok {r : ℕ} (cap0 cap1 w T S : ℕ) (p : RAMProgram r) (b : Bool)
    (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1) (memOK : Finset ℕ → Prop) :
    CheckStubOK (wrapHaltCapByTag cap0 cap1 p) (p.length + 4) (if b then cap1 else cap0) w T S memOK
      (fun d => d.regs rTag4 = (if b then 1 else 0)) := by
  constructor
  intro ι spec _ _ qBufOK post fuel qP qG wP c a n hFuel hPC hPtr hLen hTag hFitA hTime hQ
    hCard hMem0 hMem1 hPost ansBudget
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hStubAt : ∀ j < 9, (wrapHaltCapByTag cap0 cap1 p)[p.length + 4 + j]? =
      (checkTagStub (r := r) cap0 cap1 (p.length + 4))[j]? := fun j hj => by
    unfold wrapHaltCapByTag; rw [List.append_assoc, List.append_assoc]
    have hPrefLen : (tagPrologue (r := r) ++
        wrapBodyAux 4 p.length (p.length + 13) (p.length + 13 + 3 * haltCountAux p) 0 p).length = p.length + 4 := by simp [tagPrologue]
    rw [← List.append_assoc (tagPrologue (r := r)), List.getElem?_append_right (by rw [hPrefLen]; omega),
      hPrefLen, Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simp [checkTagStub]; exact hj)
  have hP0 := hStubAt 0 (by decide); have hP1 := hStubAt 1 (by decide); have hP2 := hStubAt 2 (by decide)
  have hP3 := hStubAt 3 (by decide); have hP4 := hStubAt 4 (by decide); have hP5 := hStubAt 5 (by decide)
  have hP6 := hStubAt 6 (by decide); have hP7 := hStubAt 7 (by decide); have hP8 := hStubAt 8 (by decide)
  simp only [Nat.add_zero, checkTagStub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 8 := ⟨fuel - 8, by omega⟩
  have hFrom5 : ∀ (c5 : RAMCfg (r + 4)) (f5 : ℕ), 2 ≤ f5 →
      c5.pc = p.length + 4 + 5 → c5.data.regs rPtr4 = a → c5.data.regs rLen4 = n →
      c5.data.regs rCap4 = (if b then cap1 else cap0) → c5.data.mem = c.data.mem →
      c5.touched = c.touched → c5.queries = c.queries → proj4Data c5.data = proj4Data c.data →
      (c5.time = c.time + 3 ∨ c5.time = c.time + 4) →
      ramRunHaltsFlat spec w (wrapHaltCapByTag cap0 cap1 p) (T + 16) (T + 16) S ansBudget memOK post (f5 + 1) qP qG wP c5 ∧
      ramCanonQueriesWhere spec w qBufOK (wrapHaltCapByTag cap0 cap1 p) (T + 16) ansBudget (f5 + 1) c5 ∧
      (n ≤ (if b then cap1 else cap0) → ∃ c_end,
        ramRunWithin (spec := spec) w RAMMacros.none (wrapHaltCapByTag cap0 cap1 p) (T + 16) (f5 + 1) c5 =
          pure (some (unpackWords w c.data.mem a n, c_end)) ∧
        proj4 ⟨c_end.data, c_end.touched⟩ = ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩) := by
    intro c5 f5 hf5 h5PC h5Ptr h5Len h5Cap h5Mem h5Tch h5Q h5Proj h5Time
    have hT := checkSuffix4_ok (spec := spec) (T := T) (S := S) (pc0 := p.length + 4 + 5) (cap := if b then cap1 else cap0)
      (memOK := memOK) (qBufOK := qBufOK) (post := post) hP5 (by simpa [Nat.add_assoc] using hP6)
      (by simpa [Nat.add_assoc] using hP7) (by simpa [Nat.add_assoc] using hP8)
      f5 qP qG wP c5 a n hf5 h5PC h5Ptr h5Len h5Cap hFitA (by rcases h5Time with h | h <;> omega)
      (by rw [h5Q]; omega) (by rw [h5Tch]; exact hCard) (by rwa [h5Tch]) (by rwa [h5Tch])
      (fun d' hd' => ⟨fun hLe => by
          rw [h5Mem, h5Tch]
          rcases h5Time with h3 | h4
          · rw [show c5.time + 2 + wordsFor w n = c.time + 5 + wordsFor w n by omega]; exact ((hPost d' (hd'.trans h5Proj)).1 hLe).1
          · rw [show c5.time + 2 + wordsFor w n = c.time + 6 + wordsFor w n by omega]; exact ((hPost d' (hd'.trans h5Proj)).1 hLe).2.1,
        fun hLt => by
          rw [h5Tch]
          rcases h5Time with h3 | h4
          · rw [show c5.time + 3 = c.time + 6 by omega]; exact ((hPost d' (hd'.trans h5Proj)).2 hLt).1
          · rw [show c5.time + 3 = c.time + 7 by omega]; exact ((hPost d' (hd'.trans h5Proj)).2 hLt).2.1⟩) ansBudget
    simpa [h5Mem, h5Tch, h5Proj] using hT
  let c1 : RAMCfg (r + 4) := { c with pc := p.length + 4 + 1, data := c.data.set rCap4 0, time := c.time + 1 }
  have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c = pure (.next c1) :=
    ramStepWithin_eq_pure (hPC ▸ hP0) (by simp [ramInstrPreCost]; omega)
      (by unfold ramStep; rw [hPC, hP0]; dsimp only; rw [ite_true_w h0Fit]) (by dsimp [c1]; omega)
  have hC1Cap : c1.data.regs rCap4 = 0 := by simp [c1, RAMData.set]
  have hC1Tag : c1.data.regs rTag4 = (if b then 1 else 0) := by
    dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rTag4, rCap4] at this; omega)]; exact hTag
  have hC1Ptr : c1.data.regs rPtr4 = a := by
    dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega)]; exact hPtr
  have hC1Len : c1.data.regs rLen4 = n := by
    dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega)]; exact hLen
  have hP1Data : proj4Data c1.data = proj4Data c.data := proj4Data_set_hi c.data rCap4 (by dsimp [rCap4]; omega) 0
  cases b with
  | false =>
      let c2 : RAMCfg (r + 4) := { c1 with pc := p.length + 4 + 4, time := c.time + 2 }
      have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c1 = pure (.next c2) :=
        ramStepWithin_eq_pure hP1 (by simp [ramInstrPreCost, c1]; omega) (by unfold ramStep; rw [hP1]; simp only [hC1Tag, hC1Cap]; simp [c2, c1]) (by dsimp [c2]; omega)
      let c5 : RAMCfg (r + 4) := { c2 with pc := p.length + 4 + 5, data := c1.data.set rCap4 cap0, time := c.time + 3 }
      have hS4 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c2 = pure (.next c5) :=
        ramStepWithin_eq_pure hP4 (by simp [ramInstrPreCost, c2]; omega) (by unfold ramStep; rw [hP4]; dsimp only [c2]; rw [ite_true_w hCap0Fit]) (by dsimp [c5]; omega)
      have hTail := hFrom5 c5 (f + 4) (by omega) rfl
        (by dsimp [c5, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega)]; exact hC1Ptr)
        (by dsimp [c5, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega)]; exact hC1Len)
        (by simp [c5, RAMData.set]) rfl rfl rfl (by rw [← hP1Data]; exact proj4Data_set_hi c1.data rCap4 (by dsimp [rCap4]; omega) cap0) (Or.inl rfl)
      have hM4 := step_det_flat (c := c2) hP4 trivial (by dsimp [c2]; omega) hQ hCard0 hMem0 hS4 ⟨hTail.1, hTail.2.1⟩
      have hM1 := step_det_flat (c := c1) hP1 trivial (by dsimp [c1]; omega) hQ hCard0 hMem0 hS1 ⟨hM4.1, hM4.2.1⟩
      have hTop := step_det_flat (c := c) (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 hS0 ⟨hM1.1, hM1.2.1⟩
      exact ⟨hTop.1, hTop.2.1, fun hLe => let ⟨c_end, hRun, hPr⟩ := hTail.2.2 hLe; ⟨c_end, by rw [hTop.2.2, hM1.2.2, hM4.2.2, hRun], hPr⟩⟩
  | true =>
      let c2 : RAMCfg (r + 4) := { c1 with pc := p.length + 4 + 2, time := c.time + 2 }
      have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c1 = pure (.next c2) :=
        ramStepWithin_eq_pure hP1 (by simp [ramInstrPreCost, c1]; omega) (by unfold ramStep; rw [hP1]; simp only [hC1Tag, hC1Cap]; simp [c2, c1]) (by dsimp [c2]; omega)
      let c3 : RAMCfg (r + 4) := { c2 with pc := p.length + 4 + 3, data := c1.data.set rCap4 cap1, time := c.time + 3 }
      have hS2 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c2 = pure (.next c3) :=
        ramStepWithin_eq_pure hP2 (by simp [ramInstrPreCost, c2]; omega) (by unfold ramStep; rw [hP2]; dsimp only [c2]; rw [ite_true_w hCap1Fit]) (by dsimp [c3]; omega)
      let c5 : RAMCfg (r + 4) := { c3 with pc := p.length + 4 + 5, time := c.time + 4 }
      have hS3 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c3 = pure (.next c5) :=
        ramStepWithin_eq_pure hP3 (by simp [ramInstrPreCost, c3]; omega) (by unfold ramStep; rw [hP3]) (by dsimp [c5]; omega)
      have hTail := hFrom5 c5 (f + 3) (by omega) rfl
        (by dsimp [c5, c3, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega)]; exact hC1Ptr)
        (by dsimp [c5, c3, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega)]; exact hC1Len)
        (by simp [c5, c3, RAMData.set]) rfl rfl rfl (by rw [← hP1Data]; exact proj4Data_set_hi c1.data rCap4 (by dsimp [rCap4]; omega) cap1) (Or.inr rfl)
      have hM3 := step_det_flat (c := c3) hP3 trivial (by dsimp [c3]; omega) hQ hCard0 hMem0 hS3 ⟨hTail.1, hTail.2.1⟩
      have hM2 := step_det_flat (c := c2) hP2 trivial (by dsimp [c2]; omega) hQ hCard0 hMem0 hS2 ⟨hM3.1, hM3.2.1⟩
      have hM1 := step_det_flat (c := c1) hP1 trivial (by dsimp [c1]; omega) hQ hCard0 hMem0 hS1 ⟨hM2.1, hM2.2.1⟩
      have hTop := step_det_flat (c := c) (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 hS0 ⟨hM1.1, hM1.2.1⟩
      exact ⟨hTop.1, hTop.2.1, fun hLe => let ⟨c_end, hRun, hPr⟩ := hTail.2.2 hLe; ⟨c_end, by rw [hTop.2.2, hM1.2.2, hM2.2.2, hM3.2.2, hRun], hPr⟩⟩

/-- Layout contract shared by `wrapHaltCapConst` (`shift = 0`) and `wrapHaltCapByTag` (`shift = 4`). -/
private structure WrapProgLayout {r : ℕ} (prog : RAMProgram (r + 4)) (p : RAMProgram r)
    (shift checkPC trampBase : ℕ) : Prop where
  hShiftLe : shift ≤ 4
  hBody : ∀ i < p.length, prog[i + shift]? =
    match p[i]? with
    | some (.jump t) => some (.jump (if t < p.length then t + shift else prog.length))
    | some (.branch c t) => some (.branch (liftCond4 c) (if t < p.length then t + shift else prog.length))
    | some (.halt _ _) => some (.jump (trampBase + 3 * haltCountAux (p.take i)))
    | some instr => some (liftInstr4 instr)
    | none => none
  hTramp : ∀ (i : ℕ) (ptr len : Fin r), p[i]? = some (.halt ptr len) →
    let k := haltCountAux (p.take i)
    prog[trampBase + 3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
    prog[trampBase + 3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
    prog[trampBase + 3 * k + 2]? = some (.jump checkPC)

private theorem wrapHaltCapConst_layout {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    WrapProgLayout (wrapHaltCapConst cap p) p 0 p.length (p.length + 5) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    have hLen : (wrapHaltCapConst cap p).length = p.length + 5 + 3 * haltCountAux p :=
      wrapHaltCapConst_length cap p
    rw [hLen]
    unfold wrapHaltCapConst; dsimp only
    simp only [Nat.add_zero]
    rw [List.append_assoc, List.getElem?_append_left (by simp; exact hi)]
    rw [wrapBodyAux_getElem? 0 p.length (p.length + 5) (p.length + 5 + 3 * haltCountAux p) 0 p i hi]
    simp
  · intro i ptr len hpi
    obtain ⟨h0, h1, h2⟩ := haltTramps_getElem? p.length p i ptr len hpi
    have hPref : (wrapBodyAux 0 p.length (p.length + 5) (p.length + 5 + 3 * haltCountAux p) 0 p ++
        checkConstStub cap p.length).length = p.length + 5 := by simp [checkConstStub]
    unfold wrapHaltCapConst; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref, Nat.add_sub_cancel_left]; exact h0
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref,
        show p.length + 5 + 3 * haltCountAux (p.take i) + 1 - (p.length + 5) =
          3 * haltCountAux (p.take i) + 1 by omega]; exact h1
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref,
        show p.length + 5 + 3 * haltCountAux (p.take i) + 2 - (p.length + 5) =
          3 * haltCountAux (p.take i) + 2 by omega]; exact h2

private theorem wrapHaltCapByTag_layout {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    WrapProgLayout (wrapHaltCapByTag cap0 cap1 p) p 4 (p.length + 4) (p.length + 13) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i hi
    have hLen : (wrapHaltCapByTag cap0 cap1 p).length = p.length + 13 + 3 * haltCountAux p :=
      wrapHaltCapByTag_length cap0 cap1 p
    rw [hLen]
    unfold wrapHaltCapByTag; dsimp only
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp [tagPrologue])]
    have hSub : i + 4 - (tagPrologue (r := r)).length = i := by simp [tagPrologue]
    rw [hSub, List.getElem?_append_left (by simp; exact hi)]
    rw [wrapBodyAux_getElem? 4 p.length (p.length + 13) (p.length + 13 + 3 * haltCountAux p) 0 p i hi]
    simp
  · intro i ptr len hpi
    obtain ⟨h0, h1, h2⟩ := haltTramps_getElem? (p.length + 4) p i ptr len hpi
    have hPref : ((tagPrologue (r := r) ++
        wrapBodyAux 4 p.length (p.length + 13) (p.length + 13 + 3 * haltCountAux p) 0 p) ++
        checkTagStub cap0 cap1 (p.length + 4)).length = p.length + 13 := by
      simp [tagPrologue, checkTagStub]
    unfold wrapHaltCapByTag; dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref, Nat.add_sub_cancel_left]; exact h0
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref,
        show p.length + 13 + 3 * haltCountAux (p.take i) + 1 - (p.length + 13) =
          3 * haltCountAux (p.take i) + 1 by omega]; exact h1
    · rw [List.getElem?_append_right (by rw [hPref]; omega), hPref,
        show p.length + 13 + 3 * haltCountAux (p.take i) + 2 - (p.length + 13) =
          3 * haltCountAux (p.take i) + 2 by omega]; exact h2

/-- Any `c` satisfying `ramRunHaltsAt ... fuel c` has `c.pc < p.length`. -/
private theorem pc_lt_length_of_ramRunHaltsAt_w {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c) :
    c.pc < p.length := by
  cases fuel with
  | zero => exact False.elim h
  | succ f' =>
      by_contra hGe
      have hNone : p[c.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
      have hFault : RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
        unfold supportAnsAt ramStepWithin; rw [hNone]; simp [simulateQ_pure]
      exact h.2.2.2.2.2 .fault hFault

set_option maxHeartbeats 800000 in
/-- Non-halt body step coupling under ANY predicate `P` implying `ShortAnsAt ansBudget`:
if `p[c.pc]? = some instr` (not `.halt`) and `ramRunHaltsAt` holds on `c` at `fuel + 1`, then
under `restrictAnsPred P`, `ramStepWithin (T + 16) prog c_w` maps onto `ramStepWithin T p c` via
`projCfg`, never faults, and preserves `pc + shift`, `time + shift`, `queries`, `touched`,
`proj4Data`, and `tagInv`. -/
private theorem ramStepWithin_wrapBody_nonHalt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S shift checkPC trampBase fuel : ℕ}
    {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {tagInv : RAMData (r + 4) → Prop}
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hLayout : WrapProgLayout prog p shift checkPC trampBase)
    {c_w : RAMCfg (r + 4)} {c : RAMCfg r} {instr : RAMInstr r}
    (hPC : c_w.pc = c.pc + shift) (hTime : c_w.time = c.time + shift)
    (hQ : c_w.queries = c.queries) (hTch : c_w.touched = c.touched)
    (hData : proj4Data c_w.data = c.data) (hTag : tagInv c_w.data)
    (hp : p[c.pc]? = some instr)
    (hNotHalt : match instr with | .halt _ _ => False | _ => True)
    (hHalt : ramRunHaltsAt spec w p T Q S ansBudget memOK post (fuel + 1) c) :
    let projStep : RAMStep (r + 4) → RAMStep r := fun st =>
      match st with
      | .fault => .fault
      | .halt out c' => .halt out ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩
      | .next c' => .next ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩
    (∀ st ∈ supportAnsAt (spec := spec) ansBudget
        (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w),
      match st with
      | .next c_w' =>
          ∃ c', RAMStep.next c' ∈ supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) ∧
            c_w'.pc = c'.pc + shift ∧ c_w'.time = c'.time + shift ∧
            c_w'.queries = c'.queries ∧ c_w'.touched = c'.touched ∧
            proj4Data c_w'.data = c'.data ∧ tagInv c_w'.data
      | _ => False) ∧
    ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
      projStep <$> simulateQ (restrictAnsPred (spec := spec) P)
          (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w) =
        simulateQ (restrictAnsPred (spec := spec) P)
          (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  obtain ⟨ht, _, _, _, _, hst⟩ := hHalt
  have hShiftLe := hLayout.hShiftLe
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => by
    have := congrArg RAMData.regs hData; exact congrFun this i
  have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
  have hPcLt : c.pc < p.length := by
    by_contra hGe; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hp; cases hp
  have hPreOk : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T := by
    by_contra hGt
    have hFault : RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
        (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
      unfold supportAnsAt ramStepWithin; rw [hp]; dsimp only
      rw [ite_false_w hGt]; simp [simulateQ_pure]
    exact hst .fault hFault
  have hProgAt := hLayout.hBody c.pc hPcLt
  rw [hp, ← hPC] at hProgAt
  -- Helper: prove both goals at once when `ramStepWithin prog c_w = pure (.next c_w')` and `ramStepWithin p c = pure (.next c')`
  have hDet : ∀ (c_w' : RAMCfg (r + 4)) (c' : RAMCfg r),
      ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w = pure (.next c_w') →
      ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') →
      c_w'.pc = c'.pc + shift → c_w'.time = c'.time + shift →
      c_w'.queries = c'.queries → c_w'.touched = c'.touched →
      proj4Data c_w'.data = c'.data → tagInv c_w'.data →
      (∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w),
        match st with
        | .next c_w' =>
            ∃ c', RAMStep.next c' ∈ supportAnsAt (spec := spec) ansBudget
              (ramStepWithin (spec := spec) w RAMMacros.none T p c) ∧
              c_w'.pc = c'.pc + shift ∧ c_w'.time = c'.time + shift ∧
              c_w'.queries = c'.queries ∧ c_w'.touched = c'.touched ∧
              proj4Data c_w'.data = c'.data ∧ tagInv c_w'.data
        | _ => False) ∧
      ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
        (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
        (fun st : RAMStep (r + 4) => match st with
          | .fault => .fault
          | .halt out c' => .halt out ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩
          | .next c' => .next ⟨c'.pc - shift, proj4Data c'.data, c'.time - shift, c'.queries, c'.touched⟩) <$>
            simulateQ (restrictAnsPred (spec := spec) P)
              (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w) =
          simulateQ (restrictAnsPred (spec := spec) P)
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
    intro c_w' c' hSw hSp h1 h2 h3 h4 h5 h6
    refine ⟨fun st hmem => ?_, fun P _ => ?_⟩
    · unfold supportAnsAt at hmem; rw [hSw, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem
      refine ⟨c', ?_, h1, h2, h3, h4, h5, h6⟩
      unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp
    · rw [hSw, hSp, simulateQ_pure, simulateQ_pure, map_pure]
      congr 1; congr 1
      rcases c' with ⟨pc', d', t', q', tch'⟩
      dsimp only at h1 h2 h3 h4 h5
      have hpc : c_w'.pc - shift = pc' := by omega
      have htm : c_w'.time - shift = t' := by omega
      simp [hpc, htm, h3, h4, h5]
  by_cases hJ : (∃ t, instr = .jump t) ∨ (∃ cnd t, instr = .branch cnd t)
  · rcases hJ with ⟨t, rfl⟩ | ⟨cnd, t, rfl⟩
    · have hTime1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreOk; omega
      let c' : RAMCfg r := { c with pc := t, time := c.time + 1 }
      have hSp : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') :=
        ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]) hTime1
      have hNextH : ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c' :=
        hst (.next c') (by unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp)
      have htLt : t < p.length := pc_lt_length_of_ramRunHaltsAt_w hNextH
      dsimp only at hProgAt
      rw [ite_true_w htLt] at hProgAt
      refine hDet
        { c_w with pc := t + shift, time := c_w.time + 1 } c'
        (ramStepWithin_eq_pure hProgAt (by simp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hProgAt]) (by dsimp; omega))
        hSp rfl (by dsimp [c']; omega) hQ hTch hData hTag
    · have hTime1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreOk; omega
      let holds : Bool := match cnd with
        | .eq i j => decide (c.data.regs i = c.data.regs j)
        | .lt i j => decide (c.data.regs i < c.data.regs j)
      let c' : RAMCfg r := { c with pc := if holds then t else c.pc + 1, time := c.time + 1 }
      have hSp : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') :=
        ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]; cases cnd <;> simp [holds, c']) hTime1
      have hNextH : ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c' :=
        hst (.next c') (by unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp)
      have hPC'Lt : c'.pc < p.length := pc_lt_length_of_ramRunHaltsAt_w hNextH
      dsimp only at hProgAt
      cases hh : holds with
      | true =>
          have htLt : t < p.length := by simpa [c', hh] using hPC'Lt
          rw [ite_true_w htLt] at hProgAt
          refine hDet { c_w with pc := t + shift, time := c_w.time + 1 } c'
            (ramStepWithin_eq_pure hProgAt (by simp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hProgAt]; cases cnd <;> simp [liftCond4, holds, hReg] at hh ⊢ <;> simp [hh]) (by dsimp; omega))
            hSp (by dsimp [c']; rw [hh]; rfl) (by dsimp [c']; omega) hQ hTch hData hTag
      | false =>
          refine hDet { c_w with pc := c_w.pc + 1, time := c_w.time + 1 } c'
            (ramStepWithin_eq_pure hProgAt (by simp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hProgAt]; cases cnd <;> simp [liftCond4, holds, hReg] at hh ⊢ <;> simp [hh]) (by dsimp; omega))
            hSp (by dsimp [c']; rw [hh]; dsimp; omega) (by dsimp [c']; omega) hQ hTch hData hTag
  · have hKind : match instr with | .jump _ | .branch _ _ | .halt _ _ => False | _ => True := by
      cases instr with
      | jump t => exact hJ (Or.inl ⟨t, rfl⟩)
      | branch cnd t => exact hJ (Or.inr ⟨cnd, t, rfl⟩)
      | halt _ _ => exact hNotHalt
      | _ => trivial
    have hProgLift : prog[c_w.pc]? = some (liftInstr4 instr) := by
      cases instr with
      | jump _ | branch _ _ | halt _ _ => exact False.elim hKind
      | _ => exact hProgAt
    have hPreW : c_w.time + ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs ≤ T + 16 := by
      have hPreEq : ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs =
          ramInstrPreCost w RAMMacros.none instr c.data.regs := by
        cases instr <;> simp [liftInstr4, ramInstrPreCost, hReg]
      rw [hPreEq]; omega
    let trim : ∀ {k : ℕ}, ℕ → RAMStep k → OracleComp (unifSpec + spec) (RAMStep k) := fun maxT st =>
      match st with
      | .next c' => if c'.time ≤ maxT then pure (.next c') else pure .fault
      | .halt out c' => if c'.time ≤ maxT then pure (.halt out c') else pure .fault
      | .fault => pure .fault
    have hStepW_eq : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w =
        ramStep (spec := spec) w RAMMacros.none prog c_w >>= trim (T + 16) := by
      unfold ramStepWithin; rw [hProgLift]; dsimp only; rw [ite_true_w hPreW]; rfl
    have hStepP_eq : ramStepWithin (spec := spec) w RAMMacros.none T p c =
        ramStep (spec := spec) w RAMMacros.none p c >>= trim T := by
      unfold ramStepWithin; rw [hp]; dsimp only; rw [ite_true_w hPreOk]; rfl
    have hBaseEq : projStep4 shift <$> ramStep (spec := spec) w RAMMacros.none prog c_w =
        ramStep (spec := spec) w RAMMacros.none p c :=
      ramStep_liftInstr4_at w shift hp hProgLift hPC hTime hQ hTch hData
        (Or.inr (by cases instr with | jump _ | branch _ _ => exact False.elim hKind | _ => trivial))
    have hSuppInfo : ∀ st_w ∈ supportAnsAt (spec := spec) ansBudget
        (ramStep (spec := spec) w RAMMacros.none prog c_w),
        ∃ c_w', st_w = .next c_w' ∧
          let c' : RAMCfg r :=
            ⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩
          c_w'.pc = c'.pc + shift ∧ c_w'.time = c'.time + shift ∧
          c'.time ≤ T ∧ c_w'.time ≤ T + 16 ∧ tagInv c_w'.data ∧
          RAMStep.next c' ∈ supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
      intro st_w hmem
      have hSup := ramStep_liftInstr4_support (shift := shift) hTagPres hTagMem hProgLift (by omega) (by omega) hTag
        (fun t h => hJ (Or.inl ⟨t, h⟩)) (fun c t h => hJ (Or.inr ⟨c, t, h⟩))
        (fun p l h => by subst h; exact hNotHalt) st_w (supportAnsAt_subset_support _ _ hmem)
      have hProjMem : projStep4 shift st_w ∈ supportAnsAt (spec := spec) ansBudget
          (ramStep (spec := spec) w RAMMacros.none p c) := by
        unfold supportAnsAt at hmem ⊢; rw [← hBaseEq, simulateQ_map, support_map]
        exact Set.mem_image_of_mem _ hmem
      cases st_w with
      | fault =>
          exfalso; apply hst .fault
          unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
          exact (mem_support_bind_iff _ _ _).2 ⟨.fault, hProjMem, by simp [trim, simulateQ_pure]⟩
      | halt _ _ => exact False.elim hSup
      | next c_w' =>
          obtain ⟨hPcGe, hTmGe, hTag'⟩ := hSup
          let c' : RAMCfg r :=
            ⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩
          have hTmLe : c'.time ≤ T := by
            by_contra hGt; apply hst .fault
            unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
            refine (mem_support_bind_iff _ _ _).2 ⟨.next c', hProjMem, ?_⟩
            simp [trim, hGt, simulateQ_pure]
          refine ⟨c_w', rfl, by dsimp [c']; omega, by dsimp [c']; omega, hTmLe,
            by dsimp [c'] at hTmLe; omega, hTag', ?_⟩
          unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
          refine (mem_support_bind_iff _ _ _).2 ⟨.next c', hProjMem, ?_⟩
          simp [trim, hTmLe, simulateQ_pure, c']
    refine ⟨fun st hmem => ?_, fun P hPSub => ?_⟩
    · unfold supportAnsAt at hmem; rw [hStepW_eq, simulateQ_bind] at hmem
      obtain ⟨st_w, hst_w, htr⟩ := (mem_support_bind_iff _ _ _).1 hmem
      obtain ⟨c_w', rfl, hPC', hTm', _, hTmW, hTag', hInP⟩ := hSuppInfo st_w hst_w
      simp only [trim, hTmW, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htr
      subst htr
      exact ⟨_, hInP, hPC', hTm', rfl, rfl, rfl, hTag'⟩
    · change projStep4 shift <$> simulateQ (restrictAnsPred (spec := spec) P)
          (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w) = _
      rw [hStepW_eq, hStepP_eq, simulateQ_bind, simulateQ_bind, map_bind,
        ← hBaseEq, simulateQ_map, bind_map_left]
      refine oracleComp_bind_congr_support _ _ _ fun st_w hst_w => ?_
      obtain ⟨c_w', rfl, _, _, hTm', hTmW, _, _⟩ :=
        hSuppInfo st_w (support_restrictAnsPred_subset_ansAt P hPSub _ st_w hst_w)
      simp [trim, hTm', hTmW, simulateQ_pure, projStep4]

set_option maxHeartbeats 800000 in
/-- Unified body-simulation theorem: transfers `ramRunHaltsAt` + `ramMPrimCountAt` +
`ramMPrimWordsAt` + `ramCanonQueriesWhere` from `p` (budget `T`) to `prog` (budget `T + 16`),
and simultaneously proves exact `restrictAnsPred P` `ramRunWithin` equivalence when every `P`-path
halts with output length `≤ cap`. -/
private theorem wrapBody_haltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S shift checkPC trampBase cap : ℕ}
    {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {tagInv : RAMData (r + 4) → Prop}
    (hw0 : 0 < w)
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hLayout : WrapProgLayout prog p shift checkPC trampBase)
    (hStub : CheckStubOK prog checkPC cap w T S memOK tagInv)
    (hQLe : Q ≤ T) :
    ∀ (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r),
      c_w.pc = c.pc + shift → c_w.time = c.time + shift → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data → tagInv c_w.data →
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) →
      ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c →
      ramMPrimCountAt spec w p T ansBudget fuel qRem c →
      ramMPrimWordsAt spec w p T ansBudget fuel wRem c →
      ramCanonQueriesWhere spec w qBufOK p T ansBudget fuel c →
      ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK
        (fun out snap_w' tU qP' qG' wP' =>
          tU ≤ T + 16 ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
          ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧
          (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
        (fuel + 12) qP qG wP c_w ∧
      ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget (fuel + 12) c_w ∧
      ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
        (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
        (∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
            (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)),
          match res with | some (out, _) => out.length ≤ cap | none => True) →
        simulateQ (restrictAnsPred (spec := spec) P)
          ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
            ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (fuel + 12) c_w) =
        simulateQ (restrictAnsPred (spec := spec) P)
          ((Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
            ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _ => False.elim hH
  | fuel + 1, qP, qG, wP, qRem, wRem, c_w, c, hPC, hTime, hQ, hTch, hData, hTag, hQG0,
      hH, hCnt, hWds, hCan => by
      obtain ⟨ht, hq, htc, hm, hpre, hst⟩ := hH
      obtain ⟨hCanHead, hCanStep⟩ := hCan
      have hShiftLe := hLayout.hShiftLe
      have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => by
        have := congrArg RAMData.regs hData; exact congrFun this i
      have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
      cases hp : p[c.pc]? with
      | none =>
          exfalso
          have hFault : RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
              (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
            unfold supportAnsAt ramStepWithin; rw [hp]; simp [simulateQ_pure]
          exact hst .fault hFault
      | some instr =>
          have hPcLt : c.pc < p.length := by
            by_contra hGe
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)] at hp; cases hp
          have hPreOk : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T := by
            by_contra hGt
            have hFault : RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
                (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
              unfold supportAnsAt ramStepWithin; rw [hp]; dsimp only
              rw [ite_false_w hGt]; simp [simulateQ_pure]
            exact hst .fault hFault
          have hProgAt := hLayout.hBody c.pc hPcLt
          rw [hp, ← hPC] at hProgAt
          by_cases hIsHalt : ∃ ptr len, instr = .halt ptr len
          · rcases hIsHalt with ⟨ptr, len, rfl⟩
            let a := c.data.regs ptr
            let n := c.data.regs len
            let nw := wordsFor w n
            have hFitA : Fits w (a + nw) := by
              by_contra hNF
              have hFault : RAMStep.fault ∈ supportAnsAt (spec := spec) ansBudget
                  (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
                unfold supportAnsAt ramStepWithin; rw [hp]; dsimp only
                rw [ite_true_w hPreOk]; unfold ramStep; rw [hp]; dsimp only [a, n, nw] at hNF ⊢
                rw [ite_false_w hNF]; simp [simulateQ_pure]
              exact hst .fault hFault
            let cH : RAMCfg r :=
              { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
            have hOrigStep : ramStepWithin (spec := spec) w RAMMacros.none T p c =
                pure (.halt (unpackWords w c.data.mem a n) cH) := by
              refine ramStepWithin_eq_pure hp hPreOk ?_
                (by dsimp [cH, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega)
              unfold ramStep; rw [hp]; dsimp only [a, n, nw]; rw [ite_true_w hFitA]
            have hHaltMem : RAMStep.halt (unpackWords w c.data.mem a n) cH ∈
                supportAnsAt (spec := spec) ansBudget
                  (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
              unfold supportAnsAt; rw [hOrigStep, simulateQ_pure]; simp
            obtain ⟨hCHt, hCHq, hCHs, hCHm, hCHp⟩ := hst _ hHaltMem
            let k := haltCountAux (p.take c.pc)
            obtain ⟨hTr0, hTr1, hTr2⟩ := hLayout.hTramp c.pc ptr len hp
            let c1 : RAMCfg (r + 4) := { c_w with pc := trampBase + 3 * k, time := c_w.time + 1 }
            let c2 : RAMCfg (r + 4) :=
              { c1 with pc := trampBase + 3 * k + 1, data := c_w.data.set rPtr4 a, time := c_w.time + 2 }
            let c3 : RAMCfg (r + 4) :=
              { c2 with pc := trampBase + 3 * k + 2, data := c2.data.set rLen4 n, time := c_w.time + 3 }
            let c4 : RAMCfg (r + 4) := { c3 with pc := checkPC, time := c_w.time + 4 }
            have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w =
                pure (.next c1) :=
              ramStepWithin_eq_pure hProgAt (by simp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hProgAt]) (by dsimp [c1]; omega)
            have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c1 =
                pure (.next c2) :=
              ramStepWithin_eq_pure hTr0 (by simp [ramInstrPreCost, c1]; omega)
                (by unfold ramStep; rw [hTr0]; simp [c1, c2, hReg, a]) (by dsimp [c2]; omega)
            have hS2 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c2 =
                pure (.next c3) :=
              ramStepWithin_eq_pure hTr1 (by simp [ramInstrPreCost, c2]; omega)
                (by
                  unfold ramStep; rw [hTr1]; dsimp only
                  have hLReg : c2.data.regs (emb4 len) = n := by
                    dsimp [c2, RAMData.set]; rw [Function.update_of_ne (emb4_ne_rPtr4 len)]; exact hReg len
                  rw [hLReg])
                (by dsimp [c3]; omega)
            have hS3 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c3 =
                pure (.next c4) :=
              ramStepWithin_eq_pure hTr2 (by simp [ramInstrPreCost, c3]; omega)
                (by unfold ramStep; rw [hTr2]) (by dsimp [c4]; omega)
            have hC4Ptr : c4.data.regs rPtr4 = a := by
              dsimp [c4, c3, c2, RAMData.set]
              rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rLen4] at this; omega)]
              simp
            have hC4Len : c4.data.regs rLen4 = n := by simp [c4, c3, RAMData.set]
            have hC4Proj : proj4Data c4.data = c.data := by
              dsimp [c4, c3, c2]
              rw [proj4Data_set_hi _ rLen4 (by dsimp [rLen4]; omega),
                proj4Data_set_hi _ rPtr4 (by dsimp [rPtr4]; omega), hData]
            have hC4Tag : tagInv c4.data :=
              hTagPres _ rLen4 n (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rTag4] at this; omega)
                (hTagPres _ rPtr4 a (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rTag4] at this; omega) hTag)
            have hC4Mem : c4.data.mem = c.data.mem := hMem
            have hC4Tch : c4.touched = c.touched := hTch
            have hC4Time : c4.time + 7 + nw ≤ T + 16 := by
              dsimp [c4, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega
            have hStubRes := hStub.hRun (spec := spec) (qBufOK := qBufOK)
              (post := fun out snap_w' tU qP' qG' wP' =>
                tU ≤ T + 16 ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
                ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧
                (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
              (fuel + 9) qP qG wP c4 a n (by omega) rfl hC4Ptr hC4Len hC4Tag hFitA hC4Time
              (by dsimp [c4, c3, c2, c1]; omega)
              (by dsimp [c4, c3, c2, c1]; rw [hTch]; exact hCHs)
              (by dsimp [c4, c3, c2, c1]; rwa [hTch])
              (by dsimp [c4, c3, c2, c1]; rw [hTch]; exact hCHm)
              (fun d' hd' => by
                have hdC : proj4Data d' = c.data := hd'.trans hC4Proj
                refine ⟨fun hLe => ?_, fun hLt => ?_⟩
                · have hOutLen : (unpackWords w c4.data.mem a n).length ≤ cap := by
                    rw [unpackWords_length hw0]; exact hLe
                  have hPostOK : post (unpackWords w c4.data.mem a n)
                      (proj4 ⟨d', c4.touched ∪ Finset.Ico a (a + nw)⟩) := by
                    rw [hC4Mem]; simpa [proj4, hdC, hC4Tch, cH] using hCHp
                  refine ⟨⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0,
                      Or.inr ⟨hOutLen, hPostOK⟩⟩,
                    ⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0,
                      Or.inr ⟨hOutLen, hPostOK⟩⟩,
                    ⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0,
                      Or.inr ⟨hOutLen, hPostOK⟩⟩⟩
                · refine ⟨⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0, Or.inl rfl⟩,
                    ⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0, Or.inl rfl⟩,
                    ⟨by omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0, Or.inl rfl⟩⟩)
              ansBudget
            have hM3 := step_det_flat hTr2 trivial (by dsimp [c3]; omega) (by dsimp [c3, c2, c1]; omega)
              (by dsimp [c3, c2, c1]; rwa [hTch]) (by dsimp [c3, c2, c1]; rwa [hTch])
              hS3 ⟨hStubRes.1, hStubRes.2.1⟩
            have hM2 := step_det_flat hTr1 trivial (by dsimp [c2]; omega) (by dsimp [c2, c1]; omega)
              (by dsimp [c2, c1]; rwa [hTch]) (by dsimp [c2, c1]; rwa [hTch])
              hS2 ⟨hM3.1, hM3.2.1⟩
            have hM1 := step_det_flat hTr0 trivial (by dsimp [c1]; omega) (by dsimp [c1]; omega)
              (by dsimp [c1]; rwa [hTch]) (by dsimp [c1]; rwa [hTch])
              hS1 ⟨hM2.1, hM2.2.1⟩
            have hM0 := step_det_flat hProgAt trivial (by omega) (by omega)
              (by rwa [hTch]) (by rwa [hTch]) hS0 ⟨hM1.1, hM1.2.1⟩
            refine ⟨hM0.1, hM0.2.1, fun P _ hPLen => ?_⟩
            have hRunP : ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c =
                pure (some (unpackWords w c.data.mem a n, cH)) := by
              unfold ramRunWithin; rw [hOrigStep, pure_bind]
            have hnLe : n ≤ cap := by
              have hMem : some (unpackWords w c.data.mem a n, cH) ∈
                  support (simulateQ (restrictAnsPred (spec := spec) P)
                    (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c)) := by
                rw [hRunP, simulateQ_pure]; simp
              have hLen := hPLen _ hMem
              dsimp only at hLen
              rwa [unpackWords_length hw0] at hLen
            obtain ⟨c_end, hRunEnd, hEndProj⟩ := hStubRes.2.2 hnLe
            have hRunW : ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (fuel + 13) c_w =
                pure (some (unpackWords w c.data.mem a n, c_end)) := by
              rw [hM0.2.2, hM1.2.2, hM2.2.2, hM3.2.2, hRunEnd, hC4Mem]
            rw [hRunW, hRunP, map_pure, map_pure, simulateQ_pure, simulateQ_pure]
            simp [hEndProj, hC4Proj, hC4Tch, cH, nw]
          · obtain ⟨hStepSupp, hStepEq⟩ := ramStepWithin_wrapBody_nonHalt hTagPres hTagMem hLayout
              hPC hTime hQ hTch hData hTag hp
              (by cases instr with | halt ptr len => exact hIsHalt ⟨ptr, len, rfl⟩ | _ => trivial)
              ⟨ht, hq, htc, hm, hpre, hst⟩
            have hPreW : ramQueryPreOK w prog (T + 16) S memOK c_w := by
              unfold ramQueryPreOK at hpre ⊢
              rw [hp] at hpre
              rw [hProgAt]
              cases instr with
              | query ptr len outR outLen =>
                  dsimp only [liftInstr4]
                  rw [hReg ptr, hReg len, hQ, hTch]
                  exact ⟨by omega, hpre.2.1, hpre.2.2⟩
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | rand _ | halt _ _ | «macro» _ _ _ _ _ => trivial
            have hCanHeadW : match prog[c_w.pc]? with
                | some (.query ptr len _ _) =>
                    c_w.time + 1 + wordsFor w (c_w.data.regs len) ≤ T + 16 →
                    qBufOK (c_w.data.regs len)
                      (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len))
                | _ => True := by
              rw [hProgAt]
              cases instr with
              | query ptr len outR outLen =>
                  intro _
                  simp only [hReg ptr, hReg len, hMem]
                  rw [hp] at hCanHead
                  exact hCanHead (by dsimp [ramInstrPreCost] at hPreOk; omega)
              | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
              | rand _ | halt _ _ | «macro» _ _ _ _ _ => trivial
            have hStepInd : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
                (ramStepWithin (spec := spec) w RAMMacros.none (T + 16) prog c_w),
                match st with
                | .fault => False
                | .halt _ _ => False
                | .next c_w' =>
                    let isP : Bool :=
                      match prog[c_w.pc]? with
                      | some (.query ptr len _ _) =>
                          (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len)).head? ==
                            some false
                      | _ => false
                    let isQ : Bool :=
                      match prog[c_w.pc]? with
                      | some (.query _ _ _ _) => true
                      | _ => false
                    let qP' := if isP then qP + 1 else qP
                    let qG' := if isQ && !isP then qG + 1 else qG
                    let wP' := if isP then wP + (c_w'.time - c_w.time - 1) else wP
                    ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK
                      (fun out snap_w' tU qP'' qG'' wP'' =>
                        tU ≤ T + 16 ∧ qP'' ≤ qP + qRem ∧ wP'' ≤ wP + wRem ∧
                        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG'' = 0) ∧
                        (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
                      (fuel + 12) qP' qG' wP' c_w' ∧
                    ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget (fuel + 12) c_w' := by
              intro st hmem
              have hInfo := hStepSupp st hmem
              cases st with
              | fault => exact hInfo
              | halt _ _ => exact hInfo
              | next c_w' =>
                  obtain ⟨c', hc'Mem, hPC', hTime', hQ', hTch', hData', hTag'⟩ := hInfo
                  have hH' := hst (.next c') hc'Mem
                  have hCnt' := hCnt (.next c') hc'Mem
                  have hWds' := hWds (.next c') hc'Mem
                  have hCan' := hCanStep (.next c') hc'Mem
                  dsimp only at hH' hCnt' hWds' hCan' ⊢
                  rw [hp] at hCnt' hWds' hCanHead
                  rw [hProgAt]
                  cases instr with
                  | query ptr len outR outLen =>
                      dsimp only [liftInstr4]
                      simp only [hReg ptr, hReg len, hMem]
                      by_cases hHead : (unpackWords w c.data.mem (c.data.regs ptr)
                          (c.data.regs len)).head? = some false
                      · simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false,
                          ↓reduceIte] at hCnt' hWds' ⊢
                        have hdw : c_w'.time - c_w.time - 1 = c'.time - c.time - 1 := by omega
                        rw [hdw]
                        obtain ⟨hSubF, hSubC, _⟩ := wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem
                          hLayout hStub hQLe fuel (qP + 1) qG (wP + (c'.time - c.time - 1))
                          (qRem - 1) (wRem - (c'.time - c.time - 1)) c_w' c'
                          hPC' hTime' hQ' hTch' hData' hTag' hQG0 hH' hCnt'.2 hWds'.2 hCan'
                        refine ⟨ramRunHaltsFlat_mono (fun o sn tU qP'' qG'' wP'' hp' => ?_) hSubF, hSubC⟩
                        exact ⟨hp'.1, by omega, by omega, hp'.2.2.2.1, hp'.2.2.2.2⟩
                      · have hBeqF : ((unpackWords w c.data.mem (c.data.regs ptr)
                            (c.data.regs len)).head? == some false) = false := by
                          simpa [beq_iff_eq] using hHead
                        simp only [hHead, hBeqF, Bool.false_eq_true, ↓reduceIte,
                          Bool.not_false, Bool.and_true] at hCnt' hWds' ⊢
                        have hQG0' : (∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG + 1 = 0 :=
                          fun hNoS => absurd (hNoS _ _ (hCanHead (by dsimp [ramInstrPreCost] at hPreOk; omega))) hHead
                        obtain ⟨hSubF, hSubC, _⟩ := wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem
                          hLayout hStub hQLe fuel qP (qG + 1) wP qRem wRem c_w' c'
                          hPC' hTime' hQ' hTch' hData' hTag' hQG0' hH' hCnt' hWds' hCan'
                        exact ⟨hSubF, hSubC⟩
                  | halt ptr len => exact False.elim (hIsHalt ⟨ptr, len, rfl⟩)
                  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
                  | rand _ | «macro» _ _ _ _ _ =>
                      dsimp only [liftInstr4]
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
                      obtain ⟨hSubF, hSubC, _⟩ := wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem
                        hLayout hStub hQLe fuel qP qG wP qRem wRem c_w' c'
                        hPC' hTime' hQ' hTch' hData' hTag' hQG0 hH' hCnt' hWds' hCan'
                      exact ⟨hSubF, hSubC⟩
            refine ⟨⟨by omega, by omega, by rw [hTch]; omega, by rwa [hTch], hPreW, fun st hmem => ?_⟩,
              ⟨?_, fun st hmem => ?_⟩, fun P hPSub hPLen => ?_⟩
            · have h := hStepInd st hmem
              cases st with
              | fault => exact h
              | halt _ _ => exact False.elim h
              | next c_w' =>
                  dsimp only at h ⊢
                  cases hQat : prog[c_w.pc]? with
                  | none => simpa [hQat] using h.1
                  | some ins => cases ins <;> simpa [hQat] using h.1
            · cases hQat : prog[c_w.pc]? with
              | none => trivial
              | some ins =>
                  cases ins with
                  | query _ _ _ _ => simpa [hQat] using hCanHeadW
                  | _ => trivial
            · have h := hStepInd st hmem
              cases st with
              | next c_w' => exact h.2
              | _ => trivial
            · -- Prove `restrictAnsPred P` equivalence of `ramRunWithin` via `hStepEq` + IH!
              have hStepP := hStepEq P hPSub
              unfold ramRunWithin
              rw [map_bind, map_bind, simulateQ_bind, simulateQ_bind, ← hStepP, bind_map_left]
              refine oracleComp_bind_congr_support _ _ _ fun st hstP => ?_
              have hInfo := hStepSupp st (support_restrictAnsPred_subset_ansAt P hPSub _ st hstP)
              cases st with
              | fault => exact False.elim hInfo
              | halt _ _ => exact False.elim hInfo
              | next c_w' =>
                  obtain ⟨c', hc'Mem, hPC', hTime', hQ', hTch', hData', hTag'⟩ := hInfo
                  have hProjEq : (⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift,
                      c_w'.queries, c_w'.touched⟩ : RAMCfg r) = c' := by
                    rcases c' with ⟨pc', d', t', q', tch'⟩
                    dsimp only at hPC' hTime' hQ' hTch' hData'
                    have h1 : c_w'.pc - shift = pc' := by omega
                    have h2 : c_w'.time - shift = t' := by omega
                    simp [h1, h2, hQ', hTch', hData']
                  dsimp only
                  rw [hProjEq]
                  have hH' := hst (.next c') hc'Mem
                  have hCnt' := hCnt (.next c') hc'Mem
                  have hWds' := hWds (.next c') hc'Mem
                  have hCan' := hCanStep (.next c') hc'Mem
                  dsimp only at hH' hCnt' hWds' hCan'
                  rw [hp] at hCnt' hWds'
                  have hPLen' : ∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
                      (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c')),
                      match res with | some (out, _) => out.length ≤ cap | none => True := by
                    intro res hres
                    apply hPLen res
                    unfold ramRunWithin
                    rw [simulateQ_bind, ← hStepP, bind_map_left]
                    refine (mem_support_bind_iff _ _ _).2 ⟨.next c_w', hstP, ?_⟩
                    dsimp only; rw [hProjEq]; exact hres
                  cases instr with
                  | query ptr len outR outLen =>
                      by_cases hHead : (unpackWords w c.data.mem (c.data.regs ptr)
                          (c.data.regs len)).head? = some false
                      · simp only [hHead, ↓reduceIte] at hCnt' hWds'
                        exact (wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem hLayout hStub hQLe
                          fuel 0 0 0 (qRem - 1) (wRem - (c'.time - c.time - 1)) c_w' c'
                          hPC' hTime' hQ' hTch' hData' hTag' (fun _ => rfl)
                          hH' hCnt'.2 hWds'.2 hCan').2.2 P hPSub hPLen'
                      · simp only [hHead, ↓reduceIte] at hCnt' hWds'
                        exact (wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem hLayout hStub hQLe
                          fuel 0 0 0 qRem wRem c_w' c'
                          hPC' hTime' hQ' hTch' hData' hTag' (fun _ => rfl)
                          hH' hCnt' hWds' hCan').2.2 P hPSub hPLen'
                  | halt ptr len => exact False.elim (hIsHalt ⟨ptr, len, rfl⟩)
                  | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
                  | rand _ | «macro» _ _ _ _ _ =>
                      exact (wrapBody_haltsFlat_and_honest hw0 hTagPres hTagMem hLayout hStub hQLe
                        fuel 0 0 0 qRem wRem c_w' c'
                        hPC' hTime' hQ' hTch' hData' hTag' (fun _ => rfl)
                        hH' hCnt' hWds' hCan').2.2 P hPSub hPLen'

/-- Helper: monotonic fuel bump for `ramRunHaltsFlat`, `ramCanonQueriesWhere`, and `ramRunWithin`
(used to lift `T + 12` to `T + 16` for `wrapHaltCapConst`). -/
private theorem ramRunHaltsFlat_fuel_mono {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
  {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
  ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
    f₁ ≤ f₂ →
    ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₁ qP qG wP c →
    ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₂ qP qG wP c
| 0, _, _, _, _, _, _, h => False.elim h
| _ + 1, 0, _, _, _, _, hLe, _ => absurd hLe (by omega)
| f₁ + 1, f₂ + 1, _, _, _, _, hLe, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
    ⟨ht, hq, htc, hm, hpre, fun st hmem => by
      have h := hst st hmem
      cases st with
      | fault => exact h
      | next c' => exact ramRunHaltsFlat_fuel_mono (by omega) h
      | halt out c' => exact h⟩

private theorem ramCanonQueriesWhere_fuel_mono_of_halts {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
  {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
  {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
  ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
    f₁ ≤ f₂ →
    ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₁ qP qG wP c →
    ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget f₁ c →
    ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget f₂ c
| 0, _, _, _, _, _, _, hH, _ => False.elim hH
| _ + 1, 0, _, _, _, _, hLe, _, _ => absurd hLe (by omega)
| f₁ + 1, f₂ + 1, _, _, _, _, hLe, ⟨_, _, _, _, _, hst⟩, ⟨hHead, hStep⟩ =>
    ⟨hHead, fun st hmem => by
      have h1 := hst st hmem
      have h2 := hStep st hmem
      cases st with
      | next c' => exact ramCanonQueriesWhere_fuel_mono_of_halts (by omega) h1 h2
      | _ => trivial⟩

private theorem ramRunWithin_fuel_eq_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    (P : (q : spec.Domain) → spec.Range q → Prop)
    (hPSub : ∀ q a, P q a → ShortAnsAt spec ansBudget q a) :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r},
      f₁ ≤ f₂ →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₁ qP qG wP c →
      simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none p maxTime f₂ c) =
      simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none p maxTime f₁ c)
  | 0, _, _, _, _, _, _, hH => False.elim hH
  | _ + 1, 0, _, _, _, _, hLe, _ => absurd hLe (by omega)
  | f₁ + 1, f₂ + 1, _, _, _, _, hLe, ⟨_, _, _, _, _, hst⟩ => by
      unfold ramRunWithin
      rw [simulateQ_bind, simulateQ_bind]
      refine oracleComp_bind_congr_support _ _ _ fun st hmem => ?_
      have h := hst st (support_restrictAnsPred_subset_ansAt P hPSub _ st hmem)
      cases st with
      | fault => exact False.elim h
      | halt out c' => rfl
      | next c' => exact ramRunWithin_fuel_eq_of_halts P hPSub (by omega) h

private theorem wrap_evalRAMPhase_honest_finish {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T cap : ℕ} {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {snap_w : RAMSnapshot (r + 4)} {bs : List Bool} {c_w0 c_wMid : RAMCfg (r + 4)} {c₀ : RAMCfg r}
    {P : (q : spec.Domain) → spec.Range q → Prop}
    (hLoadW : ramLoad w snap_w bs = some c_w0)
    (hLoad0 : ramLoad w (proj4 snap_w) bs = some c₀)
    (hRunEq : simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 16) c_w0) =
      simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 12) c_wMid))
    (hEq12 : (∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)),
        match res with | some (out, _) => out.length ≤ cap | none => True) →
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 12) c_wMid) =
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none p T T c₀))
    (hPLen : ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs)),
      pr.1.length ≤ cap) :
    simulateQ (restrictAnsPred (spec := spec) P)
      (Prod.map id proj4 <$>
        evalRAMPhase (spec := spec) w RAMMacros.none prog (T + 16) snap_w bs) =
    simulateQ (restrictAnsPred (spec := spec) P)
      (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs) := by
  have hRunPLen : ∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
      (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)),
      match res with | some (out, _) => out.length ≤ cap | none => True := by
    intro res hres
    cases res with
    | none => trivial
    | some pr =>
        exact hPLen (pr.1, ⟨pr.2.data, pr.2.touched⟩) (by
          unfold evalRAMPhase ramRunPhase; rw [hLoad0]; dsimp only; rw [simulateQ_bind]
          exact (mem_support_bind_iff _ _ _).2 ⟨some pr, hres, by simp [simulateQ_pure]⟩)
  have hEq12' := hEq12 hRunPLen
  unfold evalRAMPhase ramRunPhase
  rw [hLoadW, hLoad0]; dsimp only; rw [map_bind, simulateQ_bind, simulateQ_bind]
  refine Eq.trans
    (b := (fun o => match o with | some pr => pr | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 16) c_w0))
    ?_ ?_
  · rw [simulateQ_map, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_; cases o <;> simp [simulateQ_pure, proj4_empty]
  · rw [simulateQ_map, hRunEq, ← simulateQ_map, hEq12', simulateQ_map, Functor.map_map,
      map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_; cases o <;> simp [simulateQ_pure]

/-- **Main Phase Theorem for `wrapHaltCapConst cap p`:** transfers `RAMPhaseHaltsStepAt` +
`ramMPrimCountAt` + `ramMPrimWordsAt` + `RAMPhaseCanonQueriesWhere` to `RAMPhaseHaltsFlat` +
`RAMPhaseCanonQueriesWhere` at budget `T + 16`, plus honest `evalRAMPhase` equality under
`restrictAnsPred P`. -/
theorem wrapHaltCapConst_phaseHaltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S cap qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap_w : RAMSnapshot (r + 4)} {bs : List Bool}
    (hw0 : 0 < w) (hCapFit : Fits w cap) (hQLe : Q ≤ T)
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) bs)
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ →
      ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ →
      ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) bs) :
    RAMPhaseHaltsFlat spec w (wrapHaltCapConst cap p) (T + 16) (T + 16) S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T + 16 ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
        (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
      snap_w bs ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (wrapHaltCapConst cap p) (T + 16) ansBudget snap_w bs ∧
    ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
      (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
          (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs)),
        pr.1.length ≤ cap) →
      simulateQ (restrictAnsPred (spec := spec) P)
        (Prod.map id proj4 <$>
          evalRAMPhase (spec := spec) w RAMMacros.none (wrapHaltCapConst cap p) (T + 16) snap_w bs) =
      simulateQ (restrictAnsPred (spec := spec) P)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs) := by
  obtain ⟨c₀, hLoad0, hRun0⟩ := hHalt
  obtain ⟨_, hL2, _⟩ := ramLoad_proj4 w snap_w bs
  obtain ⟨c_w0, hLoadW, hPCw, hPC0, hTw, hT0, hQw, hQ0, hTch, hData⟩ := hL2 c₀ hLoad0
  obtain ⟨hF12, hC12, hEq12⟩ := wrapBody_haltsFlat_and_honest hw0
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (wrapHaltCapConst_layout cap p) (checkConstStub_ok cap w T S p hCapFit memOK) hQLe
    T 0 0 0 qRem wRem c_w0 c₀
    (by omega) (by omega) (by omega) hTch hData trivial (fun _ => rfl)
    hRun0 (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  have hF16 := ramRunHaltsFlat_fuel_mono (f₁ := T + 12) (f₂ := T + 16) (by omega) hF12
  have hC16 := ramCanonQueriesWhere_fuel_mono_of_halts (f₁ := T + 12) (f₂ := T + 16) (by omega) hF12 hC12
  refine ⟨⟨c_w0, hLoadW, ramRunHaltsFlat_mono (fun o sn tU qP qG wP h =>
      ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hF16⟩,
    fun c_w' hLw' => by rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hC16,
    fun P hPSub hPLen =>
      wrap_evalRAMPhase_honest_finish hLoadW hLoad0
        (ramRunWithin_fuel_eq_of_halts (f₁ := T + 12) (f₂ := T + 16) P hPSub (by omega) hF12)
        (hEq12 P hPSub) hPLen⟩

set_option maxHeartbeats 800000 in
/-- **Main Phase Theorem for `wrapHaltCapByTag cap0 cap1 p`:** on any nonempty input `b :: tl`
with `4 ≤ w`, `Fits w cap0`, `Fits w cap1`, executes the 4-instruction tag prologue (0 new touched
cells!) and transfers `RAMPhaseHaltsStepAt` + `ramMPrimCountAt` + `ramMPrimWordsAt` +
`RAMPhaseCanonQueriesWhere` at `T + 16`, plus honest `evalRAMPhase` equality under
`restrictAnsPred P`. -/
theorem wrapHaltCapByTag_phaseHaltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} {w T Q S cap0 cap1 qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop}
    {snap_w : RAMSnapshot (r + 4)} {b : Bool} {tl : List Bool}
    (hw4 : 4 ≤ w) (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1) (hQLe : Q ≤ T)
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) (b :: tl))
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) (b :: tl) = some c₀ →
      ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) (b :: tl) = some c₀ →
      ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) (b :: tl)) :
    let cap := if b then cap1 else cap0
    RAMPhaseHaltsFlat spec w (wrapHaltCapByTag cap0 cap1 p) (T + 16) (T + 16) S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T + 16 ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
        (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
      snap_w (b :: tl) ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (wrapHaltCapByTag cap0 cap1 p) (T + 16) ansBudget
      snap_w (b :: tl) ∧
    ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
      (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
          (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) (b :: tl))),
        pr.1.length ≤ cap) →
      simulateQ (restrictAnsPred (spec := spec) P)
        (Prod.map id proj4 <$>
          evalRAMPhase (spec := spec) w RAMMacros.none (wrapHaltCapByTag cap0 cap1 p) (T + 16)
            snap_w (b :: tl)) =
      simulateQ (restrictAnsPred (spec := spec) P)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) (b :: tl)) := by
  intro cap
  have hw0 : 0 < w := by omega
  have h1Fit : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw4)
  have h2Fit : Fits w 2 := lt_of_lt_of_le (by decide : 2 < 2 ^ 4) (Nat.pow_le_pow_right (by decide) hw4)
  obtain ⟨c₀, hLoad0, hRun0⟩ := hHalt
  obtain ⟨_, hL2, _⟩ := ramLoad_proj4 w snap_w (b :: tl)
  obtain ⟨c_w0, hLoadW, hPCw, hPC0, hTw, hT0, hQw, hQ0, hTch, hData⟩ := hL2 c₀ hLoad0
  obtain ⟨hMem1, h1InTch⟩ := ramLoad_mem1_mod2 hw0 snap_w b tl hLoadW
  have hCard0 : c_w0.touched.card ≤ S := by
    cases T with
    | zero => exact False.elim hRun0
    | succ T' => rw [hTch]; exact hRun0.2.2.1
  have hMem0 : memOK c_w0.touched := by
    cases T with
    | zero => exact False.elim hRun0
    | succ T' => rw [hTch]; exact hRun0.2.2.2.1
  -- Prologue instruction lookups at PCs 0, 1, 2, 3
  have hProlAt : ∀ j < 4, (wrapHaltCapByTag cap0 cap1 p)[j]? = (tagPrologue (r := r))[j]? := by
    intro j hj
    unfold wrapHaltCapByTag
    rw [List.append_assoc, List.append_assoc]
    exact List.getElem?_append_left (by simp [tagPrologue]; exact hj)
  have hP0 := hProlAt 0 (by decide)
  have hP1 := hProlAt 1 (by decide)
  have hP2 := hProlAt 2 (by decide)
  have hP3 := hProlAt 3 (by decide)
  simp only [tagPrologue, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3
  -- Execute 4-instruction prologue from `c_w0` to `c_w4`
  let c1 : RAMCfg (r + 4) := { c_w0 with pc := 1, data := c_w0.data.set rTag4 1, time := 1 }
  let c2 : RAMCfg (r + 4) :=
    { c1 with pc := 2, data := c1.data.set rTag4 (c_w0.data.mem 1), time := 2 }
  let c3 : RAMCfg (r + 4) :=
    { c2 with pc := 3, data := c2.data.set rCap4 2, time := 3 }
  let c4 : RAMCfg (r + 4) :=
    { c3 with pc := 4, data := c3.data.set rTag4 (if b then 1 else 0), time := 4 }
  have hS0 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c_w0 =
      pure (.next c1) :=
    ramStepWithin_eq_pure (hPCw ▸ hP0) (by simp [ramInstrPreCost]; omega)
      (by unfold ramStep; rw [hPCw, hP0]; dsimp only; rw [ite_true_w h1Fit]; simp [c1, hTw])
      (by dsimp [c1]; omega)
  have hS1 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c1 =
      pure (.next c2) :=
    ramStepWithin_eq_pure hP1 (by dsimp [ramInstrPreCost, c1]; omega)
      (by
        unfold ramStep; rw [hP1]
        simp [c2, c1, RAMData.set, h1InTch])
      (by dsimp [c2]; omega)
  have hS2 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c2 =
      pure (.next c3) :=
    ramStepWithin_eq_pure hP2 (by dsimp [ramInstrPreCost, c2]; omega)
      (by unfold ramStep; rw [hP2]; dsimp only [c2]; rw [ite_true_w h2Fit])
      (by dsimp [c3]; omega)
  have hS3 : ramStepWithin (spec := spec) w RAMMacros.none (T + 16) (wrapHaltCapByTag cap0 cap1 p) c3 =
      pure (.next c4) :=
    ramStepWithin_eq_pure hP3 (by dsimp [ramInstrPreCost, c3]; omega)
      (by
        unfold ramStep; rw [hP3]
        have hTag3 : c3.data.regs rTag4 = c_w0.data.mem 1 := by
          dsimp [c3, c2, RAMData.set]
          rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rTag4, rCap4] at this; omega)]
          simp
        have hCap3 : c3.data.regs rCap4 = 2 := by simp [c3, RAMData.set]
        have hModFit : Fits w (if b then 1 else 0) := by
          cases b
          · exact Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos w))
          · exact h1Fit
        dsimp only [c3, MainSecurity.RAMBinOp.eval]
        rw [hTag3, hCap3, hMem1, ite_true_w hModFit])
      (by dsimp [c4]; omega)
  have hC4Proj : proj4Data c4.data = c₀.data := by
    dsimp [c4, c3, c2, c1]
    rw [proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega),
      proj4Data_set_hi _ rCap4 (by dsimp [rCap4]; omega),
      proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega),
      proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega), hData]
  have hC4Tag : c4.data.regs rTag4 = (if b then 1 else 0) := by simp [c4, RAMData.set]
  obtain ⟨hF12, hC12, hEq12⟩ := wrapBody_haltsFlat_and_honest hw0
    (fun d k v hne hd => by dsimp [RAMData.set]; rw [Function.update_of_ne hne.symm]; exact hd)
    (fun _ _ _ hd => hd)
    (wrapHaltCapByTag_layout cap0 cap1 p)
    (checkTagStub_ok cap0 cap1 w T S p b hCap0Fit hCap1Fit memOK) hQLe
    T 0 0 0 qRem wRem c4 c₀
    (by dsimp [c4]; omega) (by dsimp [c4]; omega) (by dsimp [c4, c3, c2, c1]; omega)
    (by dsimp [c4, c3, c2, c1]; exact hTch) hC4Proj hC4Tag (fun _ => rfl)
    hRun0 (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  have hM3 := step_det_flat (Q := T + 16) (c := c3) hP3 trivial (by dsimp [c3]; omega)
    (by dsimp [c3, c2, c1]; omega) hCard0 hMem0 hS3 ⟨hF12, hC12⟩
  have hM2 := step_det_flat (Q := T + 16) (c := c2) hP2 trivial (by dsimp [c2]; omega)
    (by dsimp [c2, c1]; omega) hCard0 hMem0 hS2 ⟨hM3.1, hM3.2.1⟩
  have hM1 := step_det_flat (Q := T + 16) (c := c1) hP1 trivial (by dsimp [c1]; omega)
    (by dsimp [c1]; omega) hCard0 hMem0 hS1 ⟨hM2.1, hM2.2.1⟩
  have hM0 := step_det_flat (Q := T + 16) (c := c_w0) (hPCw ▸ hP0) trivial (by omega)
    (by omega) hCard0 hMem0 hS0 ⟨hM1.1, hM1.2.1⟩
  refine ⟨⟨c_w0, hLoadW, ramRunHaltsFlat_mono (fun o sn tU qP qG wP h =>
      ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hM0.1⟩,
    fun c_w' hLw' => by rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hM0.2.1,
    fun P hPSub hPLen =>
      wrap_evalRAMPhase_honest_finish hLoadW hLoad0
        (congrArg (simulateQ (restrictAnsPred (spec := spec) P)) (by rw [hM0.2.2, hM1.2.2, hM2.2.2, hM3.2.2]))
        (hEq12 P hPSub) hPLen⟩

end ExecutionSemantics

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap

