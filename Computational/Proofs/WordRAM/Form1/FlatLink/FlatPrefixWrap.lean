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
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap

/-!
# Output-Length-Capping Wrapper for Compiled Two-Stage Prefix Transducers (`FlatPrefixWrap`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only).
Wraps any compiled 2-stage transducer `R : TwoStageRAMTransducer` (`R.r ≤ 252`) into
`wrapHaltCap2 ℓ R : TwoStageRAMTransducer` (`r := R.r + 4 ≤ 256`) using 4 fresh scratch registers
(`rTag4`, `rCap4`, `rPtr4`, `rLen4`), proved via a unified body-simulation theorem covering
`liftRegs4`, `wrapHaltCapConst`, and `wrapHaltCapByTag`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  ShortAnsAt TwoStageRAMTransducer bitsToNat evalRAMPhase natFieldBits packBits packBitsAux
  ramCanonQueriesWhere ramInstrBits ramInstrPreCost ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt supportAnsAt
  unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (ramMPrimWordsAt restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (PrefRelocLinearOK
  prefPhaseHaltSum prefPhaseLenSum prefPhaseQuerySum progHaltCount progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length supportAnsAt_subset_support
  unpackWords_length wordsFor_zero)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)

/-! ## §1. 4-Register Embedding, Snapshot Projection & `liftRegs4` -/

section LiftRegs4

@[expose] def emb4 {r : ℕ} (i : Fin r) : Fin (r + 4) := ⟨i.val, by omega⟩
@[expose] def rTag4 {r : ℕ} : Fin (r + 4) := ⟨r, by omega⟩
@[expose] def rCap4 {r : ℕ} : Fin (r + 4) := ⟨r + 1, by omega⟩
@[expose] def rPtr4 {r : ℕ} : Fin (r + 4) := ⟨r + 2, by omega⟩
@[expose] def rLen4 {r : ℕ} : Fin (r + 4) := ⟨r + 3, by omega⟩

theorem emb4_val {r : ℕ} (i : Fin r) : (emb4 i).val = i.val := rfl

theorem emb4_injective {r : ℕ} : Function.Injective (emb4 (r := r)) :=
  fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (r + 4) → ℕ) h)

private theorem emb4_ne_hi {r : ℕ} (i : Fin r) (k : Fin (r + 4)) (hk : r ≤ k.val) : emb4 i ≠ k := by
  intro h; have := congrArg Fin.val h; dsimp [emb4] at this; omega

theorem emb4_ne_rTag4 {r : ℕ} (i : Fin r) : emb4 i ≠ rTag4 := emb4_ne_hi i rTag4 (by dsimp [rTag4]; omega)

theorem emb4_ne_rPtr4 {r : ℕ} (i : Fin r) : emb4 i ≠ rPtr4 := emb4_ne_hi i rPtr4 (by dsimp [rPtr4]; omega)

@[expose] def proj4Data {r : ℕ} (d : RAMData (r + 4)) : RAMData r :=
  ⟨fun i => d.regs (emb4 i), d.mem⟩

@[expose] def proj4 {r : ℕ} (s : RAMSnapshot (r + 4)) : RAMSnapshot r :=
  ⟨proj4Data s.data, s.touched⟩

theorem proj4_empty (r : ℕ) : proj4 (RAMSnapshot.empty (r + 4)) = RAMSnapshot.empty r := rfl

theorem proj4Data_set_emb4 {r : ℕ} (d : RAMData (r + 4)) (i : Fin r) (v : ℕ) :
    proj4Data (d.set (emb4 i) v) = (proj4Data d).set i v := by
  cases d with | mk _ _ =>
    simp only [proj4Data, RAMData.set]; congr 1; funext j
    by_cases h : j = i
    · subst h; simp
    · have hne : emb4 j ≠ emb4 i := fun heq => h (emb4_injective heq)
      simp [Function.update, h, hne]

theorem proj4Data_set_hi {r : ℕ} (d : RAMData (r + 4)) (k : Fin (r + 4)) (hk : r ≤ k.val) (v : ℕ) :
    proj4Data (d.set k v) = proj4Data d := by
  cases d with | mk _ _ =>
    simp only [proj4Data, RAMData.set]; congr 1; funext j
    simp [Function.update, emb4_ne_hi j k hk]

@[expose] def mapMidSnap {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r₁ r₂ : ℕ}
    (f : RAMSnapshot r₁ → RAMSnapshot r₂) :
    RAMTransducerMid G aOut r₁ → RAMTransducerMid G aOut r₂
  | .done b snap => .done b (f snap)
  | .paused t snap cont => .paused t (f snap) cont

@[expose] def liftCond4 {r : ℕ} : RAMCond r → RAMCond (r + 4)
  | .eq i j => .eq (emb4 i) (emb4 j)
  | .lt i j => .lt (emb4 i) (emb4 j)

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

@[expose] def liftRegs4 {r : ℕ} (p : RAMProgram r) : RAMProgram (r + 4) := p.map liftInstr4

@[simp] theorem liftRegs4_length {r : ℕ} (p : RAMProgram r) :
    (liftRegs4 p).length = p.length := List.length_map _

theorem liftInstr4_bits {r : ℕ} (i : RAMInstr r) : ramInstrBits (liftInstr4 i) = ramInstrBits i := by
  cases i with | branch c _ => cases c <;> rfl | _ => rfl

theorem liftRegs4_instrSum {r : ℕ} (p : RAMProgram r) :
    ((liftRegs4 p).map ramInstrBits).sum = (p.map ramInstrBits).sum := by
  unfold liftRegs4; rw [List.map_map]; congr 1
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
  have hr4 : natFieldBits (r + 4) ≤ 20 := (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  unfold relocPhaseBitsTight ramProgramBits
  rw [liftRegs4_length, liftRegs4_instrSum, liftRegs4_querySites_len, liftRegs4_haltSites_len]; omega

end LiftRegs4

/-! ## §2. Output-Length-Capping Wrappers (`wrapHaltCapConst`, `wrapHaltCapByTag`, `wrapHaltCap2`) -/

section WrapDefs

@[expose] def haltCountAux {r : ℕ} : List (RAMInstr r) → ℕ
  | [] => 0
  | .halt _ _ :: rest => haltCountAux rest + 1
  | _ :: rest => haltCountAux rest

theorem haltCountAux_eq_progHaltCount {r : ℕ} :
    ∀ (xs : List (RAMInstr r)), haltCountAux xs = progHaltCount xs
  | [] => rfl
  | i :: rest => by
      have ih := haltCountAux_eq_progHaltCount rest; unfold progHaltCount at ih ⊢
      cases i <;> simp [haltCountAux, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr, ih]

theorem haltCountAux_eq_advHaltSites {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), haltCountAux xs = (advHaltSitesAux pc xs).length
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := haltCountAux_eq_advHaltSites (pc + 1) rest
      cases i <;> simp [haltCountAux, advHaltSitesAux, ih]

private theorem querySites_eq_progQueryCount {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length = progQueryCount xs
  | _, [] => rfl
  | pc, i :: rest => by
      have ih := querySites_eq_progQueryCount (pc + 1) rest; unfold progQueryCount at ih ⊢
      cases i <;> simp [advQuerySitesAux, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr, ih]

@[expose] def haltTramp {r : ℕ} (checkPC : ℕ) (ptr len : Fin r) : RAMProgram (r + 4) :=
  [ .copy rPtr4 (emb4 ptr), .copy rLen4 (emb4 len), .jump checkPC ]

@[expose] def haltTramps {r : ℕ} (checkPC : ℕ) : List (RAMInstr r) → RAMProgram (r + 4)
  | [] => []
  | .halt ptr len :: rest => haltTramp checkPC ptr len ++ haltTramps checkPC rest
  | _ :: rest => haltTramps checkPC rest

@[simp] theorem haltTramps_length {r : ℕ} (checkPC : ℕ) :
    ∀ (xs : List (RAMInstr r)), (haltTramps checkPC xs).length = 3 * haltCountAux xs
  | [] => rfl
  | i :: rest => by
      have ih := haltTramps_length checkPC rest
      cases i <;> simp [haltTramps, haltTramp, haltCountAux, ih]
      omega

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
      | i => liftInstr4 i :: wrapBodyAux shift pLen trampBase oobPC hIdx rest

@[simp] theorem wrapBodyAux_length {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)),
      (wrapBodyAux shift pLen trampBase oobPC hIdx xs).length = xs.length
  | _, [] => rfl
  | hIdx, i :: rest => by cases i <;> simp [wrapBodyAux, wrapBodyAux_length]

@[expose] def checkConstStub {r : ℕ} (cap checkPC : ℕ) : RAMProgram (r + 4) :=
  [ .const rCap4 cap, .branch (.lt rCap4 rLen4) (checkPC + 3),
    .halt rPtr4 rLen4, .const rCap4 0, .halt rCap4 rCap4 ]

@[expose] def wrapHaltCapConst {r : ℕ} (cap : ℕ) (p : RAMProgram r) : RAMProgram (r + 4) :=
  let checkPC := p.length
  let trampBase := p.length + 5
  let oobPC := trampBase + 3 * haltCountAux p
  wrapBodyAux 0 p.length trampBase oobPC 0 p ++ checkConstStub cap checkPC ++ haltTramps checkPC p

@[expose] def tagPrologue {r : ℕ} : RAMProgram (r + 4) :=
  [ .const rTag4 1, .load rTag4 rTag4, .const rCap4 2, .bin .mod rTag4 rTag4 rCap4 ]

@[expose] def checkTagStub {r : ℕ} (cap0 cap1 checkPC : ℕ) : RAMProgram (r + 4) :=
  [ .const rCap4 0, .branch (.eq rTag4 rCap4) (checkPC + 4),
    .const rCap4 cap1, .jump (checkPC + 5), .const rCap4 cap0,
    .branch (.lt rCap4 rLen4) (checkPC + 7), .halt rPtr4 rLen4,
    .const rCap4 0, .halt rCap4 rCap4 ]

@[expose] def wrapHaltCapByTag {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) : RAMProgram (r + 4) :=
  let checkPC := p.length + 4
  let trampBase := p.length + 13
  let oobPC := trampBase + 3 * haltCountAux p
  tagPrologue ++ wrapBodyAux 4 p.length trampBase oobPC 0 p ++
    checkTagStub cap0 cap1 checkPC ++ haltTramps checkPC p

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

private theorem wrapBodyAux_counts {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)),
      progQueryCount (wrapBodyAux shift pLen trampBase oobPC hIdx xs) = progQueryCount xs ∧
      progHaltCount (wrapBodyAux shift pLen trampBase oobPC hIdx xs) = 0
  | _, [] => ⟨rfl, rfl⟩
  | hIdx, i :: rest => by
      cases i with
      | halt _ _ =>
          have ⟨hq, hh⟩ := wrapBodyAux_counts shift pLen trampBase oobPC (hIdx + 1) rest
          simp only [progQueryCount, progHaltCount, wrapBodyAux, List.countP_cons,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr,
            Bool.false_eq_true, ↓reduceIte] at hq hh ⊢
          exact ⟨hq, hh⟩
      | _ =>
          have ⟨hq, hh⟩ := wrapBodyAux_counts shift pLen trampBase oobPC hIdx rest
          simp only [progQueryCount, progHaltCount, wrapBodyAux, liftInstr4, List.countP_cons,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr,
            Bool.false_eq_true, ↓reduceIte] at hq hh ⊢
          exact ⟨by rw [hq], hh⟩

private theorem haltTramps_counts {r : ℕ} (checkPC : ℕ) :
    ∀ (xs : List (RAMInstr r)),
      progQueryCount (haltTramps checkPC xs) = 0 ∧ progHaltCount (haltTramps checkPC xs) = 0
  | [] => ⟨rfl, rfl⟩
  | i :: rest => by
      have ⟨hq, hh⟩ := haltTramps_counts checkPC rest
      cases i with
      | halt _ _ =>
          simp only [progQueryCount, progHaltCount, haltTramps, haltTramp,
            List.countP_append, List.countP_cons, List.countP_nil,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr,
            Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr,
            Bool.false_eq_true, ↓reduceIte] at hq hh ⊢
          exact ⟨by omega, by omega⟩
      | _ => exact ⟨hq, hh⟩

private theorem wrapProg_counts {r : ℕ} (prol stub : RAMProgram (r + 4))
    (shift checkPC trampBase oobPC : ℕ) (p : RAMProgram r)
    (hPQ : progQueryCount prol = 0) (hPH : progHaltCount prol = 0)
    (hSQ : progQueryCount stub = 0) (hSH : progHaltCount stub = 2) :
    let prog := prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p
    (advQuerySitesAux 0 prog).length = (advQuerySitesAux 0 p).length ∧
    (advHaltSitesAux 0 prog).length = 2 := by
  intro prog
  have h1 := wrapBodyAux_counts shift p.length trampBase oobPC 0 p
  have h2 := haltTramps_counts checkPC p
  refine ⟨?_, ?_⟩
  · rw [querySites_eq_progQueryCount, querySites_eq_progQueryCount]
    dsimp only [prog]; unfold progQueryCount at h1 h2 hPQ hSQ ⊢; simp only [List.countP_append]; omega
  · rw [← haltCountAux_eq_advHaltSites, haltCountAux_eq_progHaltCount]
    dsimp only [prog]; unfold progHaltCount at h1 h2 hPH hSH ⊢; simp only [List.countP_append]; omega

theorem wrapHaltCapConst_length {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (wrapHaltCapConst cap p).length = p.length + 5 + 3 * haltCountAux p := by
  simp [wrapHaltCapConst, checkConstStub]; omega

theorem wrapHaltCapByTag_length {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (wrapHaltCapByTag cap0 cap1 p).length = p.length + 13 + 3 * haltCountAux p := by
  simp [wrapHaltCapByTag, tagPrologue, checkTagStub]; omega

private theorem wrapHaltCapConst_sites {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapConst cap p)).length = (advQuerySitesAux 0 p).length ∧
    (advHaltSitesAux 0 (wrapHaltCapConst cap p)).length = 2 :=
  wrapProg_counts [] (checkConstStub cap p.length) 0 p.length (p.length + 5)
    (p.length + 5 + 3 * haltCountAux p) p rfl rfl rfl rfl

theorem wrapHaltCapConst_querySites_len {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapConst cap p)).length = (advQuerySitesAux 0 p).length :=
  (wrapHaltCapConst_sites cap p).1

theorem wrapHaltCapConst_haltSites_len {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    (advHaltSitesAux 0 (wrapHaltCapConst cap p)).length = 2 :=
  (wrapHaltCapConst_sites cap p).2

private theorem wrapHaltCapByTag_sites {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = (advQuerySitesAux 0 p).length ∧
    (advHaltSitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = 2 :=
  wrapProg_counts tagPrologue (checkTagStub cap0 cap1 (p.length + 4)) 4 (p.length + 4) (p.length + 13)
    (p.length + 13 + 3 * haltCountAux p) p rfl rfl rfl rfl

theorem wrapHaltCapByTag_querySites_len {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (advQuerySitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = (advQuerySitesAux 0 p).length :=
  (wrapHaltCapByTag_sites cap0 cap1 p).1

theorem wrapHaltCapByTag_haltSites_len {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    (advHaltSitesAux 0 (wrapHaltCapByTag cap0 cap1 p)).length = 2 :=
  (wrapHaltCapByTag_sites cap0 cap1 p).2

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
            split_ifs <;> exact hNF _ (by omega)
          simp only [wrapBodyAux, List.map_cons, List.sum_cons, List.length_cons, ramInstrBits] at ih ⊢; omega
      | branch c t =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob hIdx rest
            (by simpa [haltCountAux] using hB)
          have ht : natFieldBits (if t < pLen then t + shift else oobPC) ≤ 48 := by
            split_ifs <;> exact hNF _ (by omega)
          cases c <;> (simp only [wrapBodyAux, liftCond4, emb4_val, List.map_cons, List.sum_cons,
            List.length_cons, ramInstrBits] at ih ⊢; omega)
      | halt _ _ =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob (hIdx + 1) rest
            (by simp only [haltCountAux] at hB; omega)
          have hTr := hNF (trampBase + 3 * hIdx) (by omega)
          simp only [wrapBodyAux, List.map_cons, List.sum_cons, List.length_cons, ramInstrBits] at ih ⊢; omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
          have ih := wrapBodyAux_instrSum_le shift pLen trampBase oobPC hShift hOob hIdx rest
            (by simpa [haltCountAux] using hB)
          simp only [wrapBodyAux, liftInstr4, emb4_val, List.map_cons, List.sum_cons,
            List.length_cons, ramInstrBits] at ih ⊢; omega

private theorem haltTramps_instrSum_le {r : ℕ} (hr : r ≤ 252) (checkPC : ℕ) (hChk : checkPC < 2 ^ 23) :
    ∀ (xs : List (RAMInstr r)), ((haltTramps checkPC xs).map ramInstrBits).sum ≤ 140 * haltCountAux xs
  | [] => by simp [haltTramps, haltCountAux]
  | i :: rest => by
      have ih := haltTramps_instrSum_le hr checkPC hChk rest
      have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
        (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
      have hC : natFieldBits checkPC ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) hChk).trans (by decide)
      cases i with
      | halt ptr len =>
          have := hR rPtr4; have := hR (emb4 ptr); have := hR rLen4; have := hR (emb4 len)
          simp only [haltTramps, haltTramp, haltCountAux, List.map_append, List.sum_append,
            List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits] at ih ⊢; omega
      | _ => exact ih

private theorem wrapProg_relocBits_le {r : ℕ} (hr : r ≤ 252)
    (prol stub : RAMProgram (r + 4)) (shift checkPC trampBase oobPC extraSum extraBits : ℕ)
    (p : RAMProgram r) (hShift : p.length + shift < 2 ^ 23) (hChk : checkPC < 2 ^ 23)
    (hOob : oobPC < 2 ^ 23) (hTrB : trampBase + 3 * haltCountAux p ≤ oobPC)
    (hLenEq : (prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p).length = oobPC)
    (hSites : (advQuerySitesAux 0 (prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p)).length =
        (advQuerySitesAux 0 p).length ∧
      (advHaltSitesAux 0 (prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p)).length = 2)
    (hPSSum : (prol.map ramInstrBits).sum + (stub.map ramInstrBits).sum ≤ extraSum)
    (hConst : 20 + 48 + extraSum + 443 * (oobPC - p.length - 3 * haltCountAux p) + 2818 ≤ extraBits) :
    relocPhaseBitsTight (prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p) ≤
      relocPhaseBitsTight p + 48 * p.length + 1469 * haltCountAux p + extraBits := by
  have hReg4 : natFieldBits (r + 4) ≤ 20 := (natFieldBits_le_of_lt_pow (k := 9) (by omega)).trans (by decide)
  have hLenB : natFieldBits oobPC ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) hOob).trans (by decide)
  have hBody := wrapBodyAux_instrSum_le shift p.length trampBase oobPC hShift hOob 0 p (by omega)
  have hTr := haltTramps_instrSum_le hr checkPC hChk p
  have hOobGe : p.length + 3 * haltCountAux p ≤ oobPC := by
    rw [← hLenEq]; simp only [List.length_append, wrapBodyAux_length, haltTramps_length]; omega
  unfold relocPhaseBitsTight ramProgramBits
  rw [hLenEq, hSites.1, hSites.2]; simp only [List.map_append, List.sum_append]; omega

theorem wrapHaltCapConst_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 252)
    (cap : ℕ) (hCap : cap < 2 ^ 27) (p : RAMProgram r)
    (hLen : p.length + 5 + 3 * haltCountAux p < 2 ^ 23) :
    relocPhaseBitsTight (wrapHaltCapConst cap p) ≤
      relocPhaseBitsTight p + 48 * p.length + 1469 * haltCountAux p + 6000 := by
  have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
  have hCapB : natFieldBits cap ≤ 56 := (natFieldBits_le_of_lt_pow (k := 27) hCap).trans (by decide)
  have hChk3 : natFieldBits (p.length + 3) ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have h0B : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) (by decide)
  refine wrapProg_relocBits_le hr [] (checkConstStub cap p.length) 0 p.length (p.length + 5)
    (p.length + 5 + 3 * haltCountAux p) 300 6000 p (by omega) (by omega) hLen le_rfl
    (wrapHaltCapConst_length cap p) (wrapHaltCapConst_sites cap p) ?_ (by omega)
  have := hR rCap4; have := hR rPtr4; have := hR rLen4
  simp only [checkConstStub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega

theorem wrapHaltCapByTag_relocPhaseBitsTight_le {r : ℕ} (hr : r ≤ 252)
    (cap0 cap1 : ℕ) (hCap0 : cap0 < 2 ^ 27) (hCap1 : cap1 < 2 ^ 27) (p : RAMProgram r)
    (hLen : p.length + 13 + 3 * haltCountAux p < 2 ^ 23) :
    relocPhaseBitsTight (wrapHaltCapByTag cap0 cap1 p) ≤
      relocPhaseBitsTight p + 48 * p.length + 1469 * haltCountAux p + 10000 := by
  have hR : ∀ j : Fin (r + 4), natFieldBits j.val ≤ 20 := fun j =>
    (natFieldBits_le_of_lt_pow (k := 9) (by have := j.isLt; omega)).trans (by decide)
  have hC0B : natFieldBits cap0 ≤ 56 := (natFieldBits_le_of_lt_pow (k := 27) hCap0).trans (by decide)
  have hC1B : natFieldBits cap1 ≤ 56 := (natFieldBits_le_of_lt_pow (k := 27) hCap1).trans (by decide)
  have hC4 : natFieldBits (p.length + 4 + 4) ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have hC5 : natFieldBits (p.length + 4 + 5) ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have hC7 : natFieldBits (p.length + 4 + 7) ≤ 48 := (natFieldBits_le_of_lt_pow (k := 23) (by omega)).trans (by decide)
  have h0B : natFieldBits 0 ≤ 2 := natFieldBits_le_of_lt_pow (k := 0) (by decide)
  have h1B : natFieldBits 1 ≤ 4 := natFieldBits_le_of_lt_pow (k := 1) (by decide)
  have h2B : natFieldBits 2 ≤ 6 := natFieldBits_le_of_lt_pow (k := 2) (by decide)
  refine wrapProg_relocBits_le hr tagPrologue (checkTagStub cap0 cap1 (p.length + 4)) 4 (p.length + 4)
    (p.length + 13) (p.length + 13 + 3 * haltCountAux p) 850 10000 p (by omega) (by omega) hLen le_rfl
    (wrapHaltCapByTag_length cap0 cap1 p) (wrapHaltCapByTag_sites cap0 cap1 p) ?_ (by omega)
  have := hR rTag4; have := hR rCap4; have := hR rPtr4; have := hR rLen4
  simp only [tagPrologue, checkTagStub, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ramInstrBits]; omega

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
  unfold prefPhaseLenSum at hLenSum; unfold prefPhaseQuerySum at hQSum; unfold prefPhaseHaltSum at hHSum
  unfold TwoStageRAMTransducer.descBits at hDesc
  have hSites : ∀ (p : RAMProgram R.r),
      (advQuerySitesAux 0 p).length = progQueryCount p ∧ (advHaltSitesAux 0 p).length = progHaltCount p :=
    fun p => ⟨querySites_eq_progQueryCount 0 p, (haltCountAux_eq_advHaltSites 0 p).symm.trans (haltCountAux_eq_progHaltCount p)⟩
  have hBase : relocTransducer2BitsTight R ≤ 1350000000 := by
    unfold relocTransducer2BitsTight relocPhaseBitsTight
    rw [(hSites R.initP).1, (hSites R.handlePreP).1, (hSites R.chDoneP).1,
      (hSites R.resumeP).1, (hSites R.handlePostP).1, (hSites R.finishP).1,
      (hSites R.initP).2, (hSites R.handlePreP).2, (hSites R.chDoneP).2,
      (hSites R.resumeP).2, (hSites R.handlePostP).2, (hSites R.finishP).2]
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
  have hH1 := haltCountAux_eq_progHaltCount R.handlePreP
  have hH3 := haltCountAux_eq_progHaltCount R.resumeP
  have hH4 := haltCountAux_eq_progHaltCount R.handlePostP
  have hI := liftRegs4_relocPhaseBitsTight_le hr R.initP
  have hC := liftRegs4_relocPhaseBitsTight_le hr R.chDoneP
  have hF := liftRegs4_relocPhaseBitsTight_le hr R.finishP
  have hP := wrapHaltCapByTag_relocPhaseBitsTight_le hr (2 ^ 17 + 1) (18 * ℓ + 2 ^ 26 + 1)
    (by omega) (by omega) R.handlePreP (by omega)
  have hR := wrapHaltCapConst_relocPhaseBitsTight_le hr (2 ^ 17) (by omega) R.resumeP (by omega)
  have hO := wrapHaltCapByTag_relocPhaseBitsTight_le hr (2 ^ 17) (18 * ℓ + 2 ^ 26)
    (by omega) (by omega) R.handlePostP (by omega)
  refine ⟨by dsimp [wrapHaltCap2]; omega, by dsimp only [wrapHaltCap2, relocTransducer2BitsTight] at hBase ⊢; omega,
    by dsimp only [wrapHaltCap2]
       rw [liftRegs4_length, wrapHaltCapByTag_length, liftRegs4_length, wrapHaltCapConst_length,
         wrapHaltCapByTag_length, liftRegs4_length]; omega,
    liftRegs4_querySites_len 0 _, wrapHaltCapByTag_querySites_len _ _ _,
    liftRegs4_querySites_len 0 _, wrapHaltCapConst_querySites_len _ _,
    wrapHaltCapByTag_querySites_len _ _ _, liftRegs4_querySites_len 0 _⟩

end StaticBounds

/-! ## §4. Phase Execution, Unified Body Simulation & Honest Equality -/

section ExecutionSemantics

theorem ramLoad_proj4 {r : ℕ} (w : ℕ) (snap_w : RAMSnapshot (r + 4)) (bs : List Bool) :
    (∀ c_w, ramLoad w snap_w bs = some c_w →
      ∃ c, ramLoad w (proj4 snap_w) bs = some c ∧
        c_w.pc = 0 ∧ c.pc = 0 ∧ c_w.time = 0 ∧ c.time = 0 ∧
        c_w.queries = 0 ∧ c.queries = 0 ∧ c_w.touched = c.touched ∧ proj4Data c_w.data = c.data) ∧
    (∀ c, ramLoad w (proj4 snap_w) bs = some c →
      ∃ c_w, ramLoad w snap_w bs = some c_w ∧
        c_w.pc = 0 ∧ c.pc = 0 ∧ c_w.time = 0 ∧ c.time = 0 ∧
        c_w.queries = 0 ∧ c.queries = 0 ∧ c_w.touched = c.touched ∧ proj4Data c_w.data = c.data) ∧
    (ramLoad w snap_w bs = none ↔ ramLoad w (proj4 snap_w) bs = none) := by
  unfold ramLoad proj4 proj4Data; dsimp only; split_ifs with h
  · exact ⟨fun _ hc => by injection hc with hc; subst hc; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ hc => by injection hc with hc; subst hc; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp⟩
  · exact ⟨fun _ hc => (by cases hc), fun _ hc => (by cases hc), by simp⟩

theorem ramLoad_mem1_mod2 {r : ℕ} {w : ℕ} (hw0 : 0 < w) (snap : RAMSnapshot r)
    (b : Bool) (tl : List Bool) {c₀ : RAMCfg r} (hLoad : ramLoad w snap (b :: tl) = some c₀) :
    c₀.data.mem 1 % 2 = (if b then 1 else 0) ∧ 1 ∈ c₀.touched := by
  unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad with hFit
  · injection hLoad with hEq; subst hEq
    have hwPos : 1 ≤ (packBits w (b :: tl)).length := by
      rw [packBits_length hw0]; unfold wordsFor
      simp only [Nat.ne_of_gt hw0, ↓reduceIte, List.length_cons]
      exact (Nat.le_div_iff_mul_le hw0).2 (by omega)
    have hPackCons : packBits w (b :: tl) =
        bitsToNat ((b :: tl).take w) :: packBitsAux w (wordsFor w (b :: tl).length - 1) ((b :: tl).drop w) := by
      unfold packBits; cases hW : wordsFor w (b :: tl).length with
      | zero => rw [packBits_length hw0] at hwPos; omega
      | succ _ => simp [packBitsAux]
    have hTake : (b :: tl).take w = b :: tl.take (w - 1) := by cases w with | zero => omega | succ _ => simp
    have hMem1 : writeWords snap.data.mem 0 ((b :: tl).length :: packBits w (b :: tl)) 1 =
        bitsToNat (b :: tl.take (w - 1)) := by rw [hPackCons, hTake]; simp [writeWords]
    exact ⟨by dsimp only; rw [hMem1, bitsToNat]; cases b <;> simp,
      Finset.mem_union_right _ (Finset.mem_range.2 (by omega))⟩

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
  intro α oa; induction oa using OracleComp.inductionOn with
  | pure _ => intro _ hx; simpa [supportAnsAt, simulateQ_pure] using hx
  | query_bind q _ ih =>
      intro x hx; rcases q with _ | sq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at hx
        obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hx
        unfold supportAnsAt; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt]
        exact (mem_support_bind_iff _ _ _).2 ⟨v, by simp, ih v x hv⟩
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hx
        obtain ⟨⟨a, ha⟩, _, hav⟩ := (mem_support_bind_iff _ _ _).1 hx
        unfold supportAnsAt; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
        exact (mem_support_bind_iff _ _ _).2 ⟨⟨a, hPSub sq a ha⟩, by simp, ih a x hav⟩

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
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i := fun i => congrFun (congrArg RAMData.regs hData) i
  have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
  have hPC1 : c_w.pc + 1 - shift = c.pc + 1 := by omega
  have hTm1 : c_w.time + 1 - shift = c.time + 1 := by omega
  unfold ramStep; rw [hp, hProg]
  cases instr with
  | const d v => dsimp [liftInstr4]; split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | copy d s => simp [projStep4, liftInstr4, hReg, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | bin f d i j => dsimp [liftInstr4]; rw [hReg i, hReg j]; split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | load d a => simp [projStep4, liftInstr4, hReg, hMem, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | store a s => simp [projStep4, liftInstr4, hReg, hMem, hPC1, hTm1, hQ, hTch, proj4Data]
  | jump _ =>
      rcases hShift0 with rfl | hF
      · simp [projStep4, liftInstr4, hTime, hQ, hTch, hData]
      · exact False.elim hF
  | branch cnd _ =>
      rcases hShift0 with rfl | hF
      · cases cnd <;> simp [projStep4, liftInstr4, liftCond4, hReg, hPC, hTime, hQ, hTch, hData]
      · exact False.elim hF
  | rand d s =>
      dsimp [liftInstr4]; rw [hReg s, map_bind]; refine bind_congr fun v => ?_
      split_ifs <;> simp [projStep4, hPC1, hTm1, hQ, hTch, proj4Data_set_emb4, hData]
  | query ptr len out outLen =>
      dsimp [liftInstr4]; rw [hReg ptr, hReg len, hReg out, hMem]
      split_ifs
      · cases hDec : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
        | none => simp [projStep4]
        | some qrem =>
            rcases qrem with ⟨q, rem⟩; rw [map_bind]; refine bind_congr fun ans => ?_
            split_ifs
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
  | «macro» _ ptr len _ _ =>
      dsimp [liftInstr4]; rw [hReg ptr, hReg len, hMem]; split_ifs <;> simp [RAMMacros.none, simulateQ_pure, projStep4]
  | halt ptr len =>
      dsimp [liftInstr4]; rw [hReg ptr, hReg len, hMem]
      split_ifs <;> simp [projStep4, hPC, hQ, hTch, hData,
        show c_w.time + 1 + wordsFor w (c.data.regs len) - shift = c.time + 1 + wordsFor w (c.data.regs len) by omega]

private def isBasicInstr {r : ℕ} : RAMInstr r → Prop
  | .jump _ | .branch _ _ | .halt _ _ => False
  | _ => True

private theorem ramStep_liftInstr4_support {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w shift : ℕ} {prog : RAMProgram (r + 4)} {c_w : RAMCfg (r + 4)} {instr : RAMInstr r}
    {tagInv : RAMData (r + 4) → Prop}
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hProg : prog[c_w.pc]? = some (liftInstr4 instr))
    (hPC : shift ≤ c_w.pc) (hTime : shift ≤ c_w.time) (hTag : tagInv c_w.data)
    (hKind : isBasicInstr instr) :
    ∀ st ∈ support (ramStep (spec := spec) w RAMMacros.none prog c_w),
      match st with
      | .fault => True
      | .halt _ _ => False
      | .next c_w' => shift ≤ c_w'.pc ∧ shift ≤ c_w'.time ∧ tagInv c_w'.data := by
  intro st hmem; unfold ramStep at hmem; rw [hProg] at hmem
  cases instr with
  | jump _ | branch _ _ | halt _ _ => exact False.elim hKind
  | const d v =>
      dsimp [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) v (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | copy d _ | load d _ =>
      dsimp [liftInstr4] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem
      exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) _ (emb4_ne_rTag4 d) hTag⟩
  | bin _ d _ _ =>
      dsimp [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) _ (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | store _ _ =>
      dsimp [liftInstr4] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem
      exact ⟨by dsimp; omega, by dsimp; omega, hTagMem _ c_w.data.mem _ hTag⟩
  | «macro» _ _ _ _ _ =>
      dsimp [liftInstr4] at hmem
      split_ifs at hmem <;> simp only [RAMMacros.none, simulateQ_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hmem <;> subst hmem <;> trivial
  | rand d _ =>
      dsimp [liftInstr4] at hmem; obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hmem
      split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
      · exact ⟨by dsimp; omega, by dsimp; omega, hTagPres _ (emb4 d) v.val (emb4_ne_rTag4 d) hTag⟩
      · trivial
  | query ptr len _ outLen =>
      dsimp [liftInstr4] at hmem; split_ifs at hmem
      · cases hDec : BitCodec.decode (α := spec.Domain)
            (unpackWords w c_w.data.mem (c_w.data.regs (emb4 ptr)) (c_w.data.regs (emb4 len))) with
        | none => rw [hDec] at hmem; simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; trivial
        | some _ =>
            rw [hDec] at hmem; obtain ⟨_, _, hv⟩ := (mem_support_bind_iff _ _ _).1 hmem
            split_ifs at hv <;> simp only [support_pure, Set.mem_singleton_iff] at hv <;> subst hv
            · exact ⟨by dsimp; omega, by dsimp; omega,
                hTagMem _ c_w.data.mem _ (hTagPres _ (emb4 outLen) _ (emb4_ne_rTag4 outLen) hTag)⟩
            · trivial
      · simp only [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; trivial

/-! ### Part 4A: Unconditional `evalRAMPhase_liftRegs4` -/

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
      have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i :=
        fun i => congrFun (congrArg RAMData.regs hData) i
      have hGet : (liftRegs4 p)[c_w.pc]? = Option.map liftInstr4 p[c.pc]? := by
        rw [hPC, liftRegs4, List.getElem?_map]
      have hStepW : projStep4 0 <$> ramStepWithin (spec := spec) w RAMMacros.none maxTime (liftRegs4 p) c_w =
          ramStepWithin (spec := spec) w RAMMacros.none maxTime p c := by
        unfold ramStepWithin; rw [hGet]
        cases hp : p[c.pc]? with
        | none => simp [projStep4]
        | some instr =>
            have hPre : ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs =
                ramInstrPreCost w RAMMacros.none instr c.data.regs := by
              cases instr <;> simp [liftInstr4, ramInstrPreCost, hReg]
            dsimp only [Option.map_some]; rw [hTime, hPre]; split_ifs
            · rw [← ramStep_liftInstr4_at w 0 hp (by rw [hGet, hp]; rfl) (by omega) (by omega) hQ hTch hData (Or.inl rfl),
                bind_map_left, map_bind]
              refine bind_congr fun st => ?_
              cases st with
              | fault => simp [projStep4]
              | next _ => dsimp only [projStep4]; simp only [Nat.sub_zero]; split_ifs <;> simp [projStep4]
              | halt _ _ => dsimp only [projStep4]; simp only [Nat.sub_zero]; split_ifs <;> simp [projStep4]
            · simp [projStep4]
      unfold ramRunWithin; rw [← hStepW, bind_map_left, map_bind, map_bind]
      refine bind_congr fun st => ?_
      cases st with
      | next c_w' =>
          exact ramRunWithin_liftRegs4 w maxTime p fuel c_w'
            ⟨c_w'.pc, proj4Data c_w'.data, c_w'.time, c_w'.queries, c_w'.touched⟩
            rfl rfl rfl rfl rfl
      | halt _ _ => simp [proj4, projStep4]
      | fault => simp [projStep4]

theorem evalRAMPhase_liftRegs4 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w T : ℕ) (p : RAMProgram r) (snap_w : RAMSnapshot (r + 4)) (bs : List Bool) :
    Prod.map id proj4 <$>
        evalRAMPhase (spec := spec) w RAMMacros.none (liftRegs4 p) T snap_w bs =
      evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs := by
  unfold evalRAMPhase ramRunPhase
  obtain ⟨hL1, _, hLNone⟩ := ramLoad_proj4 w snap_w bs
  cases hLw : ramLoad w snap_w bs with
  | none => rw [hLNone.1 hLw]; simp [proj4_empty]
  | some c_w0 =>
      obtain ⟨c₀, hL0, hPC, hPC0, hT, hT0, hQ, hQ0, hTch, hData⟩ := hL1 c_w0 hLw
      rw [hL0]; dsimp only; rw [map_bind]
      have hRun := ramRunWithin_liftRegs4 (spec := spec) w T p T c_w0 c₀
        (by omega) (by omega) (by omega) hTch hData
      refine Eq.trans (b := ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none (liftRegs4 p) T T c_w0) >>=
          fun o => match o with | some pr => pure pr | none => pure ([], RAMSnapshot.empty r)) ?_ ?_
      · rw [bind_map_left]; refine bind_congr fun o => ?_; cases o <;> simp [proj4_empty]
      · rw [hRun, bind_map_left]; refine bind_congr fun o => ?_; cases o <;> simp

/-! ### Part 4B: Deterministic Multi-Step Runner (`DetRunFlat`) & Check Stubs -/

private theorem wrapBodyAux_getElem? {r : ℕ} (shift pLen trampBase oobPC : ℕ) :
    ∀ (hIdx : ℕ) (xs : List (RAMInstr r)) (i : ℕ), i < xs.length →
      (wrapBodyAux shift pLen trampBase oobPC hIdx xs)[i]? =
        match xs[i]? with
        | some (.jump t) => some (.jump (if t < pLen then t + shift else oobPC))
        | some (.branch c t) => some (.branch (liftCond4 c) (if t < pLen then t + shift else oobPC))
        | some (.halt _ _) => some (.jump (trampBase + 3 * (hIdx + haltCountAux (xs.take i))))
        | some instr => some (liftInstr4 instr)
        | none => none
  | _, [], _, hi => by simp at hi
  | _, instr :: _, 0, _ => by cases instr <;> simp [wrapBodyAux, haltCountAux]
  | hIdx, instr :: rest, i + 1, hi => by
      have hi' : i < rest.length := by simp at hi; omega
      cases instr with
      | halt _ _ =>
          have ih := wrapBodyAux_getElem? shift pLen trampBase oobPC (hIdx + 1) rest i hi'
          simp only [wrapBodyAux, List.getElem?_cons_succ, List.take_succ_cons, haltCountAux] at ih ⊢
          rw [ih]; cases rest[i]? with
          | none => rfl
          | some j => cases j with | halt _ _ => simp; omega | _ => rfl
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
      | rand _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
          simp [wrapBodyAux, List.getElem?_cons_succ, List.take_succ_cons, haltCountAux,
            wrapBodyAux_getElem? shift pLen trampBase oobPC hIdx rest i hi']

private theorem haltTramps_getElem? {r : ℕ} (checkPC : ℕ) :
    ∀ (xs : List (RAMInstr r)) (i : ℕ) (ptr len : Fin r), xs[i]? = some (.halt ptr len) →
      let k := haltCountAux (xs.take i)
      (haltTramps checkPC xs)[3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      (haltTramps checkPC xs)[3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      (haltTramps checkPC xs)[3 * k + 2]? = some (.jump checkPC)
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by simp at h; subst h; simp [haltTramps, haltTramp, haltCountAux]
  | instr :: rest, i + 1, ptr, len, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := haltTramps_getElem? checkPC rest i ptr len h
      cases instr with
      | halt p0 l0 =>
          dsimp only at ih ⊢
          have hk : haltCountAux ((RAMInstr.halt p0 l0 :: rest).take (i + 1)) =
              haltCountAux (rest.take i) + 1 := rfl
          rw [hk, haltTramps]
          have hTL : (haltTramp checkPC p0 l0).length = 3 := rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [show 3 * (haltCountAux (rest.take i) + 1) = 3 + 3 * haltCountAux (rest.take i) by omega,
              List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.1
          · rw [show 3 * (haltCountAux (rest.take i) + 1) + 1 = 3 + (3 * haltCountAux (rest.take i) + 1) by omega,
              List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.2.1
          · rw [show 3 * (haltCountAux (rest.take i) + 1) + 2 = 3 + (3 * haltCountAux (rest.take i) + 2) by omega,
              List.getElem?_append_right (by omega), hTL, Nat.add_sub_cancel_left]; exact ih.2.2
      | _ => simpa [haltTramps, haltCountAux] using ih

private theorem ramStepWithin_eq_pure {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r} {st : RAMStep r}
    (hp : p[c.pc]? = some instr)
    (hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ maxTime)
    (hStep : ramStep (spec := spec) w RAMMacros.none p c = pure st)
    (hTime : match st with | .next c' | .halt _ c' => c'.time ≤ maxTime | .fault => True) :
    ramStepWithin (spec := spec) w RAMMacros.none maxTime p c = pure st := by
  unfold ramStepWithin; rw [hp]; dsimp only; simp only [hPre, ↓reduceIte, hStep, pure_bind]
  cases st <;> simp [hTime]

private inductive DetRunFlat {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w maxTime Q S : ℕ) (prog : RAMProgram r) (memOK : Finset ℕ → Prop) :
    RAMCfg r → RAMCfg r → ℕ → Prop where
  | refl (c : RAMCfg r) : DetRunFlat spec w maxTime Q S prog memOK c c 0
  | step {c c' c'' : RAMCfg r} {k : ℕ} {instr : RAMInstr r}
      (hp : prog[c.pc]? = some instr)
      (hNoQ : match instr with | .query _ _ _ _ => False | _ => True)
      (hcT : c.time ≤ maxTime) (hcQ : c.queries ≤ Q) (hcS : c.touched.card ≤ S) (hcM : memOK c.touched)
      (hStep : ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c = pure (.next c'))
      (rest : DetRunFlat spec w maxTime Q S prog memOK c' c'' k) :
      DetRunFlat spec w maxTime Q S prog memOK c c'' (k + 1)

private theorem DetRunFlat.trans {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S k₁ k₂ : ℕ} {prog : RAMProgram r} {memOK : Finset ℕ → Prop}
    {c₀ c₁ c₂ : RAMCfg r}
    (h₁ : DetRunFlat spec w maxTime Q S prog memOK c₀ c₁ k₁)
    (h₂ : DetRunFlat spec w maxTime Q S prog memOK c₁ c₂ k₂) :
    DetRunFlat spec w maxTime Q S prog memOK c₀ c₂ (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hp hNoQ hcT hcQ hcS hcM hStep _ ih =>
      rw [Nat.add_right_comm]; exact .step hp hNoQ hcT hcQ hcS hcM hStep (ih h₂)

private theorem det1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {prog : RAMProgram r} {memOK : Finset ℕ → Prop}
    {c : RAMCfg r} (c' : RAMCfg r) {instr : RAMInstr r}
    (hp : prog[c.pc]? = some instr)
    (hNoQ : match instr with | .query _ _ _ _ => False | _ => True)
    (hcT : c.time + 1 ≤ maxTime) (hcQ : c.queries ≤ Q) (hcS : c.touched.card ≤ S) (hcM : memOK c.touched)
    (hPre : ramInstrPreCost w RAMMacros.none instr c.data.regs = 1)
    (hStep : ramStep (spec := spec) w RAMMacros.none prog c = pure (.next c'))
    (hTm : c'.time = c.time + 1) :
    DetRunFlat spec w maxTime Q S prog memOK c c' 1 :=
  .step hp hNoQ (by omega) hcQ hcS hcM
    (ramStepWithin_eq_pure hp (by omega) hStep (by omega)) (.refl _)

private theorem DetRunFlat.lift {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {prog : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {c c' : RAMCfg r} {k fuel qP qG wP : ℕ}
    (hRun : DetRunFlat spec w maxTime Q S prog memOK c c' k)
    (hNext : ramRunHaltsFlat spec w prog maxTime Q S ansBudget memOK post fuel qP qG wP c' ∧
             ramCanonQueriesWhere spec w qBufOK prog maxTime ansBudget fuel c') :
    ramRunHaltsFlat spec w prog maxTime Q S ansBudget memOK post (fuel + k) qP qG wP c ∧
    ramCanonQueriesWhere spec w qBufOK prog maxTime ansBudget (fuel + k) c ∧
    ramRunWithin (spec := spec) w RAMMacros.none prog maxTime (fuel + k) c =
      ramRunWithin (spec := spec) w RAMMacros.none prog maxTime fuel c' := by
  induction hRun with
  | refl _ => exact ⟨hNext.1, hNext.2, rfl⟩
  | @step c c₁ _ _ instr hp hNoQ hcT hcQ hcS hcM hStep _ ih =>
      obtain ⟨hF, hC, hEq⟩ := ih hNext
      have hSupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c), st = .next c₁ := by
        intro st hm; unfold supportAnsAt at hm
        rwa [hStep, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm
      refine ⟨⟨hcT, hcQ, hcS, hcM, by unfold ramQueryPreOK; rw [hp]; cases instr <;> first | exact False.elim hNoQ | trivial,
        fun st hm => by
          have hE := hSupp st hm; subst hE; dsimp only; rw [hp]
          cases instr <;> first | exact False.elim hNoQ | exact hF⟩,
        ⟨by rw [hp]; cases instr <;> first | exact False.elim hNoQ | trivial,
         fun st hm => by have hE := hSupp st hm; subst hE; exact hC⟩,
        by conv_lhs => unfold ramRunWithin; rw [hStep, pure_bind]; exact hEq⟩

private theorem step_halt_flat {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {prog : RAMProgram r} {ansBudget : spec.Domain → ℕ}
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
    ramRunWithin (spec := spec) w RAMMacros.none prog maxTime (fuel + 1) c = pure (some (out, c')) := by
  have hSupp : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
      (ramStepWithin (spec := spec) w RAMMacros.none maxTime prog c), st = .halt out c' := by
    intro st hm; unfold supportAnsAt at hm
    rwa [hStep, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm
  exact ⟨⟨hcT, hcQ, hcS, hcM, by unfold ramQueryPreOK; rw [hp]; trivial,
      fun st hm => by have hE := hSupp st hm; subst hE; exact ⟨hEndT, hEndQ, hEndS, hEndM, hPost⟩⟩,
    ⟨by rw [hp]; trivial, fun st hm => by have hE := hSupp st hm; subst hE; trivial⟩,
    by unfold ramRunWithin; rw [hStep, pure_bind]⟩

private structure CheckStubOK {r : ℕ} (prog : RAMProgram (r + 4)) (checkPC cap w T S : ℕ)
    (memOK : Finset ℕ → Prop) (tagInv : RAMData (r + 4) → Prop) : Prop where
  hRun : ∀ {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
      {qBufOK : ℕ → List Bool → Prop}
      {post : List Bool → RAMSnapshot (r + 4) → ℕ → ℕ → ℕ → ℕ → Prop}
      (fuel qP qG wP : ℕ) (c : RAMCfg (r + 4)) (a n : ℕ),
      8 ≤ fuel → c.pc = checkPC → c.data.regs rPtr4 = a → c.data.regs rLen4 = n →
      tagInv c.data → Fits w (a + wordsFor w n) →
      c.time + 7 + wordsFor w n ≤ T + 16 → c.queries ≤ T + 16 →
      (c.touched ∪ Finset.Ico a (a + wordsFor w n)).card ≤ S →
      memOK c.touched → memOK (c.touched ∪ Finset.Ico a (a + wordsFor w n)) →
      (∀ (d' : RAMData (r + 4)), proj4Data d' = proj4Data c.data →
        (n ≤ cap → ∀ dt, dt ≤ 6 →
          post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
            (c.time + dt + wordsFor w n) qP qG wP) ∧
        (cap < n → ∀ dt, dt ≤ 7 → post [] ⟨d', c.touched⟩ (c.time + dt) qP qG wP)) →
      ∀ (ansBudget : spec.Domain → ℕ),
      ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK post fuel qP qG wP c ∧
      ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget fuel c ∧
      (n ≤ cap → ∃ c_end,
        ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) fuel c =
          pure (some (unpackWords w c.data.mem a n, c_end)) ∧
        proj4 ⟨c_end.data, c_end.touched⟩ =
          ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩)

private theorem checkStub_finish_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T S pc0 cap k : ℕ} {prog : RAMProgram (r + 4)}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot (r + 4) → ℕ → ℕ → ℕ → ℕ → Prop}
    {fuel qP qG wP : ℕ} {c cMid : RAMCfg (r + 4)} {a n : ℕ}
    (hP0 : prog[pc0]? = some (.branch (.lt rCap4 rLen4) (pc0 + 2)))
    (hP1 : prog[pc0 + 1]? = some (.halt rPtr4 rLen4))
    (hP2 : prog[pc0 + 2]? = some (.const rCap4 0))
    (hP3 : prog[pc0 + 3]? = some (.halt rCap4 rCap4))
    (hD : DetRunFlat spec w (T + 16) (T + 16) S prog memOK c cMid k)
    (hkLe : k ≤ 4) (hFuel : k + 3 ≤ fuel)
    (hPC : cMid.pc = pc0) (hPtr : cMid.data.regs rPtr4 = a) (hLen : cMid.data.regs rLen4 = n)
    (hCap : cMid.data.regs rCap4 = cap) (hMem : cMid.data.mem = c.data.mem)
    (hTch : cMid.touched = c.touched) (hQ : cMid.queries = c.queries)
    (hProj : proj4Data cMid.data = proj4Data c.data) (hTm : cMid.time = c.time + k)
    (hFitA : Fits w (a + wordsFor w n)) (hTime : c.time + 7 + wordsFor w n ≤ T + 16)
    (hQc : c.queries ≤ T + 16) (hCard : (c.touched ∪ Finset.Ico a (a + wordsFor w n)).card ≤ S)
    (hMem0 : memOK c.touched) (hMem1 : memOK (c.touched ∪ Finset.Ico a (a + wordsFor w n)))
    (hPost : ∀ (d' : RAMData (r + 4)), proj4Data d' = proj4Data c.data →
      (n ≤ cap → ∀ dt, dt ≤ 6 →
        post (unpackWords w c.data.mem a n) ⟨d', c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩
          (c.time + dt + wordsFor w n) qP qG wP) ∧
      (cap < n → ∀ dt, dt ≤ 7 → post [] ⟨d', c.touched⟩ (c.time + dt) qP qG wP))
    (ansBudget : spec.Domain → ℕ) :
    ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK post fuel qP qG wP c ∧
    ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget fuel c ∧
    (n ≤ cap → ∃ c_end,
      ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) fuel c =
        pure (some (unpackWords w c.data.mem a n, c_end)) ∧
      proj4 ⟨c_end.data, c_end.touched⟩ = ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩) := by
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 + k := ⟨fuel - 3 - k, by omega⟩
  have hSuff : ramRunHaltsFlat spec w prog (T + 16) (T + 16) S ansBudget memOK post (f + 3) qP qG wP cMid ∧
      ramCanonQueriesWhere spec w qBufOK prog (T + 16) ansBudget (f + 3) cMid ∧
      (n ≤ cap → ∃ c_end,
        ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (f + 3) cMid =
          pure (some (unpackWords w c.data.mem a n, c_end)) ∧
        proj4 ⟨c_end.data, c_end.touched⟩ = ⟨proj4Data c.data, c.touched ∪ Finset.Ico a (a + wordsFor w n)⟩) := by
    by_cases hLe : n ≤ cap
    · let c1 : RAMCfg (r + 4) := { cMid with pc := pc0 + 1, time := cMid.time + 1 }
      let cEnd : RAMCfg (r + 4) :=
        { c1 with time := cMid.time + 2 + wordsFor w n, touched := cMid.touched ∪ Finset.Ico a (a + wordsFor w n) }
      have hD1 := det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
        c1 (hPC ▸ hP0) trivial (by omega) (by omega) (by rw [hTch]; exact hCard0) (by rw [hTch]; exact hMem0) rfl
        (by unfold ramStep; rw [hPC, hP0]; simp [hCap, hLen, show ¬ cap < n by omega, c1]) rfl
      have hEnd := step_halt_flat (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S)
        (ansBudget := ansBudget) (memOK := memOK) (qBufOK := qBufOK) (post := post)
        (fuel := f + 1) (qP := qP) (qG := qG) (wP := wP) (c := c1) (c' := cEnd)
        hP1 (by dsimp [c1]; omega) (by dsimp [c1]; omega) (by dsimp [c1]; rw [hTch]; exact hCard0)
        (by dsimp [c1]; rw [hTch]; exact hMem0)
        (ramStepWithin_eq_pure hP1 (by simp [ramInstrPreCost, c1, hLen]; omega)
          (by unfold ramStep; rw [hP1]; dsimp only [c1]; rw [hPtr, hLen]; simp only [hFitA, ↓reduceIte]; rfl)
          (by dsimp [cEnd]; omega))
        (by dsimp [cEnd]; omega) (by dsimp [cEnd, c1]; omega) (by dsimp [cEnd, c1]; rw [hTch]; exact hCard)
        (by dsimp [cEnd, c1]; rw [hTch]; exact hMem1)
        (by dsimp [cEnd, c1]; rw [hMem, hTch, show cMid.time + 2 + wordsFor w n = c.time + (k + 2) + wordsFor w n by omega]
            exact (hPost cMid.data hProj).1 hLe (k + 2) (by omega))
      obtain ⟨h1, h2, h3⟩ := hD1.lift (fuel := f + 2) ⟨hEnd.1, hEnd.2.1⟩
      exact ⟨h1, h2, fun _ => ⟨cEnd, by rw [h3, hEnd.2.2, hMem], by simp [proj4, cEnd, c1, hProj, hTch]⟩⟩
    · have hLt : cap < n := by omega
      let c1 : RAMCfg (r + 4) := { cMid with pc := pc0 + 2, time := cMid.time + 1 }
      let c2 : RAMCfg (r + 4) := { c1 with pc := pc0 + 3, data := cMid.data.set rCap4 0, time := cMid.time + 2 }
      let cEnd : RAMCfg (r + 4) := { c2 with time := cMid.time + 3, touched := cMid.touched }
      have hD2 :=
        (det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
          c1 (hPC ▸ hP0) trivial (by omega) (by omega) (by rw [hTch]; exact hCard0) (by rw [hTch]; exact hMem0) rfl
          (by unfold ramStep; rw [hPC, hP0]; simp [hCap, hLen, hLt, c1]) rfl).trans
        (det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
          c2 hP2 trivial (by dsimp [c1]; omega) (by dsimp [c1]; omega) (by dsimp [c1]; rw [hTch]; exact hCard0)
          (by dsimp [c1]; rw [hTch]; exact hMem0) rfl
          (by unfold ramStep; rw [hP2]; dsimp only [c1]; simp only [h0Fit, ↓reduceIte]; rfl) rfl)
      have hEnd := step_halt_flat (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S)
        (ansBudget := ansBudget) (memOK := memOK) (qBufOK := qBufOK) (post := post)
        (fuel := f) (qP := qP) (qG := qG) (wP := wP) (c := c2) (c' := cEnd)
        hP3 (by dsimp [c2]; omega) (by dsimp [c2, c1]; omega) (by dsimp [c2, c1]; rw [hTch]; exact hCard0)
        (by dsimp [c2, c1]; rw [hTch]; exact hMem0)
        (ramStepWithin_eq_pure hP3 (by simp [ramInstrPreCost, c2, RAMData.set, wordsFor_zero]; omega)
          (by unfold ramStep; rw [hP3]; dsimp only [c2, RAMData.set]
              simp only [Function.update_self, wordsFor_zero, Nat.add_zero, h0Fit, ↓reduceIte]
              have hU : unpackWords w cMid.data.mem 0 0 = [] := by simp [unpackWords, wordsFor_zero]
              rw [hU]; congr 1; congr 1; dsimp [cEnd, c2, c1, RAMData.set]; rw [Finset.Ico_self, Finset.union_empty])
          (by dsimp [cEnd]; omega))
        (by dsimp [cEnd]; omega) (by dsimp [cEnd, c2, c1]; omega) (by dsimp [cEnd]; rw [hTch]; exact hCard0)
        (by dsimp [cEnd]; rw [hTch]; exact hMem0)
        (by dsimp [cEnd]; rw [hTch, show cMid.time + 3 = c.time + (k + 3) by omega]
            exact (hPost c2.data ((proj4Data_set_hi cMid.data rCap4 (by dsimp [rCap4]; omega) 0).trans hProj)).2 hLt (k + 3) (by omega))
      obtain ⟨h1, h2, _⟩ := hD2.lift (fuel := f + 1) ⟨hEnd.1, hEnd.2.1⟩
      exact ⟨h1, h2, fun h => absurd h hLe⟩
  obtain ⟨h1, h2, h3⟩ := hD.lift (fuel := f + 3) ⟨hSuff.1, hSuff.2.1⟩
  exact ⟨h1, h2, fun hLe => let ⟨c_end, hR, hP⟩ := hSuff.2.2 hLe; ⟨c_end, by rw [h3, hR], hP⟩⟩

private theorem checkConstStub_ok {r : ℕ} (cap w T S : ℕ) (p : RAMProgram r)
    (hCapFit : Fits w cap) (memOK : Finset ℕ → Prop) :
    CheckStubOK (wrapHaltCapConst cap p) p.length cap w T S memOK (fun _ => True) := by
  refine ⟨fun {ι spec _ _ qBufOK post} fuel qP qG wP c a n hFuel hPC hPtr hLen _ hFitA hTime hQ hCard hMem0 hMem1 hPost ansBudget => ?_⟩
  have hAt : ∀ j < 5, (wrapHaltCapConst cap p)[p.length + j]? = (checkConstStub (r := r) cap p.length)[j]? := fun j hj => by
    unfold wrapHaltCapConst; rw [List.append_assoc, List.getElem?_append_right (by simp),
      show p.length + j - (wrapBodyAux 0 p.length (p.length + 5) (p.length + 5 + 3 * haltCountAux p) 0 p).length = j by simp]
    exact List.getElem?_append_left (by simp [checkConstStub]; exact hj)
  have hP0 := hAt 0 (by decide); have hP1 := hAt 1 (by decide); have hP2 := hAt 2 (by decide)
  have hP3 := hAt 3 (by decide); have hP4 := hAt 4 (by decide)
  simp only [Nat.add_zero, checkConstStub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3 hP4
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  let c1 : RAMCfg (r + 4) := { c with pc := p.length + 1, data := c.data.set rCap4 cap, time := c.time + 1 }
  have hD := det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
    c1 (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 rfl
    (by unfold ramStep; rw [hPC, hP0]; simp only [hCapFit, ↓reduceIte]; rfl) rfl
  exact checkStub_finish_of_det hP1 (by simpa [Nat.add_assoc] using hP2)
    (by simpa [Nat.add_assoc] using hP3) (by simpa [Nat.add_assoc] using hP4) hD (by decide) (by omega)
    rfl (by dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega)]; exact hPtr)
    (by dsimp [c1, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega)]; exact hLen)
    (by simp [c1, RAMData.set]) rfl rfl rfl (proj4Data_set_hi c.data rCap4 (by dsimp [rCap4]; omega) cap) rfl
    hFitA hTime hQ hCard hMem0 hMem1 hPost ansBudget

private theorem checkTagStub_ok {r : ℕ} (cap0 cap1 w T S : ℕ) (p : RAMProgram r) (b : Bool)
    (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1) (memOK : Finset ℕ → Prop) :
    CheckStubOK (wrapHaltCapByTag cap0 cap1 p) (p.length + 4) (if b then cap1 else cap0) w T S memOK
      (fun d => d.regs rTag4 = (if b then 1 else 0)) := by
  refine ⟨fun {ι spec _ _ qBufOK post} fuel qP qG wP c a n hFuel hPC hPtr hLen hTag hFitA hTime hQ hCard hMem0 hMem1 hPost ansBudget => ?_⟩
  have h0Fit : Fits w 0 := Nat.two_pow_pos w
  have hAt : ∀ j < 9, (wrapHaltCapByTag cap0 cap1 p)[p.length + 4 + j]? =
      (checkTagStub (r := r) cap0 cap1 (p.length + 4))[j]? := fun j hj => by
    unfold wrapHaltCapByTag; rw [List.append_assoc, List.append_assoc]
    have hL : (tagPrologue (r := r) ++ wrapBodyAux 4 p.length (p.length + 13)
        (p.length + 13 + 3 * haltCountAux p) 0 p).length = p.length + 4 := by simp [tagPrologue]
    rw [← List.append_assoc (tagPrologue (r := r)), List.getElem?_append_right (by rw [hL]; omega),
      hL, Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simp [checkTagStub]; exact hj)
  have hP0 := hAt 0 (by decide); have hP1 := hAt 1 (by decide); have hP2 := hAt 2 (by decide)
  have hP3 := hAt 3 (by decide); have hP4 := hAt 4 (by decide); have hP5 := hAt 5 (by decide)
  have hP6 := hAt 6 (by decide); have hP7 := hAt 7 (by decide); have hP8 := hAt 8 (by decide)
  simp only [Nat.add_zero, checkTagStub, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hP8
  have hCard0 : c.touched.card ≤ S := le_trans (Finset.card_le_card Finset.subset_union_left) hCard
  have hNeTC : (rTag4 : Fin (r + 4)) ≠ rCap4 := by intro h; have := congrArg Fin.val h; dsimp [rTag4, rCap4] at this; omega
  have hNePC : (rPtr4 : Fin (r + 4)) ≠ rCap4 := by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rCap4] at this; omega
  have hNeLC : (rLen4 : Fin (r + 4)) ≠ rCap4 := by intro h; have := congrArg Fin.val h; dsimp [rLen4, rCap4] at this; omega
  let c1 : RAMCfg (r + 4) := { c with pc := p.length + 4 + 1, data := c.data.set rCap4 0, time := c.time + 1 }
  have hD0 := det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
    c1 (hPC ▸ hP0) trivial (by omega) hQ hCard0 hMem0 rfl
    (by unfold ramStep; rw [hPC, hP0]; simp only [h0Fit, ↓reduceIte]; rfl) rfl
  have hC1Cap : c1.data.regs rCap4 = 0 := by simp [c1, RAMData.set]
  have hC1Tag : c1.data.regs rTag4 = (if b then 1 else 0) := by dsimp [c1, RAMData.set]; rw [Function.update_of_ne hNeTC]; exact hTag
  have hP1Data : proj4Data c1.data = proj4Data c.data := proj4Data_set_hi c.data rCap4 (by dsimp [rCap4]; omega) 0
  cases b with
  | false =>
      let c2 : RAMCfg (r + 4) := { c1 with pc := p.length + 4 + 4, time := c.time + 2 }
      let c5 : RAMCfg (r + 4) := { c2 with pc := p.length + 4 + 5, data := c1.data.set rCap4 cap0, time := c.time + 3 }
      have hD := (hD0.trans
        (det1 c2 hP1 trivial (by dsimp [c1]; omega) hQ hCard0 hMem0 rfl (by unfold ramStep; rw [hP1]; simp only [hC1Tag, hC1Cap]; simp [c2, c1]) rfl)).trans
        (det1 c5 hP4 trivial (by dsimp [c2]; omega) hQ hCard0 hMem0 rfl (by unfold ramStep; rw [hP4]; dsimp only [c2]; simp only [hCap0Fit, ↓reduceIte]; rfl) rfl)
      exact checkStub_finish_of_det hP5 (by simpa [Nat.add_assoc] using hP6)
        (by simpa [Nat.add_assoc] using hP7) (by simpa [Nat.add_assoc] using hP8) hD (by decide) (by omega)
        rfl (by dsimp [c5, c1, RAMData.set]; simp [Function.update_of_ne hNePC, hPtr])
        (by dsimp [c5, c1, RAMData.set]; simp [Function.update_of_ne hNeLC, hLen])
        (by simp [c5, RAMData.set]) rfl rfl rfl (by rw [← hP1Data]; exact proj4Data_set_hi _ rCap4 (by dsimp [rCap4]; omega) cap0) rfl
        hFitA hTime hQ hCard hMem0 hMem1 hPost ansBudget
  | true =>
      let c2 : RAMCfg (r + 4) := { c1 with pc := p.length + 4 + 2, time := c.time + 2 }
      let c3 : RAMCfg (r + 4) := { c2 with pc := p.length + 4 + 3, data := c1.data.set rCap4 cap1, time := c.time + 3 }
      let c5 : RAMCfg (r + 4) := { c3 with pc := p.length + 4 + 5, time := c.time + 4 }
      have hD := ((hD0.trans
        (det1 c2 hP1 trivial (by dsimp [c1]; omega) hQ hCard0 hMem0 rfl (by unfold ramStep; rw [hP1]; simp only [hC1Tag, hC1Cap]; simp [c2, c1]) rfl)).trans
        (det1 c3 hP2 trivial (by dsimp [c2]; omega) hQ hCard0 hMem0 rfl (by unfold ramStep; rw [hP2]; dsimp only [c2]; simp only [hCap1Fit, ↓reduceIte]; rfl) rfl)).trans
        (det1 c5 hP3 trivial (by dsimp [c3]; omega) hQ hCard0 hMem0 rfl (by unfold ramStep; rw [hP3]) rfl)
      exact checkStub_finish_of_det hP5 (by simpa [Nat.add_assoc] using hP6)
        (by simpa [Nat.add_assoc] using hP7) (by simpa [Nat.add_assoc] using hP8) hD (by decide) (by omega)
        rfl (by dsimp [c5, c3, c1, RAMData.set]; simp [Function.update_of_ne hNePC, hPtr])
        (by dsimp [c5, c3, c1, RAMData.set]; simp [Function.update_of_ne hNeLC, hLen])
        (by simp [c5, c3, RAMData.set]) rfl rfl rfl (by rw [← hP1Data]; exact proj4Data_set_hi _ rCap4 (by dsimp [rCap4]; omega) cap1) rfl
        hFitA hTime hQ hCard hMem0 hMem1 hPost ansBudget

/-! ### Part 4C: Unified Body Layout & Body Simulation (`liftRegs4`, `wrapHaltCapConst`, `wrapHaltCapByTag`) -/

private def isNonHalt {r : ℕ} : RAMInstr r → Prop
  | .halt _ _ => False
  | _ => True

private structure BodyLayout {r : ℕ} (prog : RAMProgram (r + 4)) (p : RAMProgram r)
    (shift extraT : ℕ) : Prop where
  hShiftLe : shift ≤ extraT
  hNonHalt : ∀ i < p.length, ∀ instr, p[i]? = some instr → isNonHalt instr →
    match instr with
    | .jump t => ∃ t', prog[i + shift]? = some (.jump t') ∧ (t < p.length → t' = t + shift)
    | .branch c t => ∃ t', prog[i + shift]? = some (.branch (liftCond4 c) t') ∧ (t < p.length → t' = t + shift)
    | _ => prog[i + shift]? = some (liftInstr4 instr)

private theorem liftRegs4_bodyLayout {r : ℕ} (p : RAMProgram r) :
    BodyLayout (liftRegs4 p) p 0 0 :=
  ⟨le_rfl, fun _ _ instr hp _ => by
    cases instr with
    | jump t => exact ⟨t, by simp only [Nat.add_zero]; rw [liftRegs4, List.getElem?_map, hp]; rfl, fun _ => rfl⟩
    | branch c t => exact ⟨t, by simp only [Nat.add_zero]; rw [liftRegs4, List.getElem?_map, hp]; rfl, fun _ => rfl⟩
    | _ => simp only [Nat.add_zero]; rw [liftRegs4, List.getElem?_map, hp]; rfl⟩

private theorem wrapProg_layout {r : ℕ} (prol stub : RAMProgram (r + 4))
    (shift checkPC trampBase oobPC : ℕ) (p : RAMProgram r)
    (hProl : prol.length = shift) (hShiftLe : shift ≤ 16)
    (hTrBase : shift + p.length + stub.length = trampBase) :
    let prog := prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub ++ haltTramps checkPC p
    BodyLayout prog p shift 16 ∧
    (∀ i < p.length, ∀ ptr len, p[i]? = some (.halt ptr len) →
      let k := haltCountAux (p.take i)
      prog[i + shift]? = some (.jump (trampBase + 3 * k)) ∧
      prog[trampBase + 3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      prog[trampBase + 3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      prog[trampBase + 3 * k + 2]? = some (.jump checkPC)) := by
  intro prog
  have hBody : ∀ i < p.length, prog[i + shift]? =
      (wrapBodyAux shift p.length trampBase oobPC 0 p)[i]? := fun i hi => by
    unfold prog; rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by omega), hProl, Nat.add_sub_cancel_right,
      List.getElem?_append_left (by simp [hi])]
  refine ⟨⟨hShiftLe, fun i hi instr hp hNH => by
    have hW := wrapBodyAux_getElem? shift p.length trampBase oobPC 0 p i hi
    rw [hp, ← hBody i hi] at hW
    cases instr with
    | halt _ _ => exact False.elim hNH
    | jump t => exact ⟨_, hW, fun ht => by simp [ht]⟩
    | branch c t => exact ⟨_, hW, fun ht => by simp [ht]⟩
    | _ => exact hW⟩,
    fun i hi ptr len hpi => ?_⟩
  obtain ⟨h0, h1, h2⟩ := haltTramps_getElem? checkPC p i ptr len hpi
  have hPref : (prol ++ wrapBodyAux shift p.length trampBase oobPC 0 p ++ stub).length = trampBase := by
    simp [hProl]; omega
  have hAtT : ∀ d, prog[trampBase + d]? = (haltTramps checkPC p)[d]? := fun d => by
    unfold prog; rw [List.getElem?_append_right (by omega), hPref, Nat.add_sub_cancel_left]
  refine ⟨by rw [hBody i hi, wrapBodyAux_getElem? _ _ _ _ _ _ _ hi, hpi]; simp,
    by rw [hAtT]; exact h0,
    by rw [Nat.add_assoc, hAtT]; exact h1,
    by rw [Nat.add_assoc, hAtT]; exact h2⟩

private theorem wrapHaltCapConst_layout {r : ℕ} (cap : ℕ) (p : RAMProgram r) :
    BodyLayout (wrapHaltCapConst cap p) p 0 16 ∧
    (∀ i < p.length, ∀ ptr len, p[i]? = some (.halt ptr len) →
      let k := haltCountAux (p.take i)
      (wrapHaltCapConst cap p)[i]? = some (.jump (p.length + 5 + 3 * k)) ∧
      (wrapHaltCapConst cap p)[p.length + 5 + 3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      (wrapHaltCapConst cap p)[p.length + 5 + 3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      (wrapHaltCapConst cap p)[p.length + 5 + 3 * k + 2]? = some (.jump p.length)) := by
  simpa [wrapHaltCapConst] using wrapProg_layout [] (checkConstStub cap p.length) 0 p.length (p.length + 5)
    (p.length + 5 + 3 * haltCountAux p) p rfl (by decide) (by simp [checkConstStub])

private theorem wrapHaltCapByTag_layout {r : ℕ} (cap0 cap1 : ℕ) (p : RAMProgram r) :
    BodyLayout (wrapHaltCapByTag cap0 cap1 p) p 4 16 ∧
    (∀ i < p.length, ∀ ptr len, p[i]? = some (.halt ptr len) →
      let k := haltCountAux (p.take i)
      (wrapHaltCapByTag cap0 cap1 p)[i + 4]? = some (.jump (p.length + 13 + 3 * k)) ∧
      (wrapHaltCapByTag cap0 cap1 p)[p.length + 13 + 3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      (wrapHaltCapByTag cap0 cap1 p)[p.length + 13 + 3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      (wrapHaltCapByTag cap0 cap1 p)[p.length + 13 + 3 * k + 2]? = some (.jump (p.length + 4))) := by
  simpa [wrapHaltCapByTag] using wrapProg_layout tagPrologue (checkTagStub cap0 cap1 (p.length + 4)) 4 (p.length + 4)
    (p.length + 13) (p.length + 13 + 3 * haltCountAux p) p (by simp [tagPrologue]) (by decide)
    (by simp [checkTagStub]; omega)

private theorem pc_lt_length_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    (h : ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c) : c.pc < p.length := by
  cases fuel with
  | zero => exact False.elim h
  | succ _ =>
      by_contra hGe
      exact h.2.2.2.2.2 .fault (by unfold supportAnsAt ramStepWithin; rw [List.getElem?_eq_none (Nat.le_of_not_lt hGe)]; simp [simulateQ_pure])

private theorem preCost_le_of_halts {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S fuel : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {c : RAMCfg r}
    {instr : RAMInstr r} (hp : p[c.pc]? = some instr)
    (h : ramRunHaltsAt spec w p T Q S ansBudget memOK post (fuel + 1) c) :
    c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T := by
  by_contra hGt
  exact h.2.2.2.2.2 .fault (by unfold supportAnsAt ramStepWithin; rw [hp]; simp [hGt, simulateQ_pure])

private theorem ramStepWithin_body_nonHalt {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S shift extraT fuel : ℕ} {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {tagInv : RAMData (r + 4) → Prop}
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hLayout : BodyLayout prog p shift extraT)
    {c_w : RAMCfg (r + 4)} {c : RAMCfg r} {instr : RAMInstr r}
    (hPC : c_w.pc = c.pc + shift) (hTime : c_w.time = c.time + shift)
    (hQ : c_w.queries = c.queries) (hTch : c_w.touched = c.touched)
    (hData : proj4Data c_w.data = c.data) (hTag : tagInv c_w.data)
    (hp : p[c.pc]? = some instr)
    (hNotHalt : isNonHalt instr)
    (hHalt : ramRunHaltsAt spec w p T Q S ansBudget memOK post (fuel + 1) c) :
    (∀ st ∈ supportAnsAt (spec := spec) ansBudget
        (ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w),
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
      projStep4 shift <$> simulateQ (restrictAnsPred (spec := spec) P)
          (ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w) =
        simulateQ (restrictAnsPred (spec := spec) P)
          (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
  have hShiftLe := hLayout.hShiftLe
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i :=
    fun i => congrFun (congrArg RAMData.regs hData) i
  have hPcLt : c.pc < p.length := pc_lt_length_of_halts hHalt
  have hPreOk := preCost_le_of_halts hp hHalt
  have hProgAt := hLayout.hNonHalt c.pc hPcLt instr hp hNotHalt
  obtain ⟨_, _, _, _, _, hst⟩ := hHalt
  have hDet : ∀ (c_w' : RAMCfg (r + 4)) (c' : RAMCfg r),
      ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w = pure (.next c_w') →
      ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') →
      c_w'.pc = c'.pc + shift → c_w'.time = c'.time + shift →
      c_w'.queries = c'.queries → c_w'.touched = c'.touched →
      proj4Data c_w'.data = c'.data → tagInv c_w'.data →
      (∀ st ∈ supportAnsAt (spec := spec) ansBudget
          (ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w),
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
        projStep4 shift <$> simulateQ (restrictAnsPred (spec := spec) P)
            (ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w) =
          simulateQ (restrictAnsPred (spec := spec) P)
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
    intro c_w' c' hSw hSp h1 h2 h3 h4 h5 h6
    refine ⟨fun st hm => by
      unfold supportAnsAt at hm; rw [hSw, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm; subst hm
      exact ⟨c', by unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp, h1, h2, h3, h4, h5, h6⟩,
      fun P _ => by
        rw [hSw, hSp, simulateQ_pure, simulateQ_pure, map_pure]
        rcases c' with ⟨pc', d', t', q', tch'⟩; dsimp only [projStep4] at h1 h2 h3 h4 h5 ⊢
        simp [show c_w'.pc - shift = pc' by omega, show c_w'.time - shift = t' by omega, h3, h4, h5]⟩
  by_cases hJ : (∃ t, instr = .jump t) ∨ (∃ cnd t, instr = .branch cnd t)
  · rcases hJ with ⟨t, rfl⟩ | ⟨cnd, t, rfl⟩
    · have hTime1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreOk; omega
      let c' : RAMCfg r := { c with pc := t, time := c.time + 1 }
      have hSp : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') :=
        ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]) hTime1
      have htLt : t < p.length := pc_lt_length_of_halts (hst (.next c') (by unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp))
      obtain ⟨t', hPAt, ht'Eq⟩ := hProgAt
      have hProgJ : prog[c_w.pc]? = some (.jump (t + shift)) := by rw [hPC, hPAt, ht'Eq htLt]
      exact hDet { c_w with pc := t + shift, time := c_w.time + 1 } c'
        (ramStepWithin_eq_pure hProgJ (by simp [ramInstrPreCost]; omega) (by unfold ramStep; rw [hProgJ]) (by dsimp; omega))
        hSp rfl (by dsimp [c']; omega) hQ hTch hData hTag
    · have hTime1 : c.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPreOk; omega
      let holds : Bool := match cnd with
        | .eq i j => decide (c.data.regs i = c.data.regs j)
        | .lt i j => decide (c.data.regs i < c.data.regs j)
      let c' : RAMCfg r := { c with pc := if holds then t else c.pc + 1, time := c.time + 1 }
      have hSp : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c') :=
        ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]; cases cnd <;> simp [holds, c']) hTime1
      have hPC'Lt : c'.pc < p.length := pc_lt_length_of_halts (hst (.next c') (by unfold supportAnsAt; rw [hSp, simulateQ_pure]; simp))
      obtain ⟨t', hPAt, ht'Eq⟩ := hProgAt
      have hProgB : prog[c_w.pc]? = some (.branch (liftCond4 cnd) t') := hPC ▸ hPAt
      cases hh : holds with
      | true =>
          have htLt : t < p.length := by simpa [c', hh] using hPC'Lt
          rw [ht'Eq htLt] at hProgB
          exact hDet { c_w with pc := t + shift, time := c_w.time + 1 } c'
            (ramStepWithin_eq_pure hProgB (by simp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hProgB]; cases cnd <;> simp [liftCond4, holds, hReg] at hh ⊢ <;> simp [hh]) (by dsimp; omega))
            hSp (by dsimp [c']; rw [hh]; rfl) (by dsimp [c']; omega) hQ hTch hData hTag
      | false =>
          exact hDet { c_w with pc := c_w.pc + 1, time := c_w.time + 1 } c'
            (ramStepWithin_eq_pure hProgB (by simp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hProgB]; cases cnd <;> simp [liftCond4, holds, hReg] at hh ⊢ <;> simp [hh]) (by dsimp; omega))
            hSp (by dsimp [c']; rw [hh]; dsimp; omega) (by dsimp [c']; omega) hQ hTch hData hTag
  · have hKind : isBasicInstr instr := by
      cases instr with
      | jump t => exact hJ (Or.inl ⟨t, rfl⟩)
      | branch cnd t => exact hJ (Or.inr ⟨cnd, t, rfl⟩)
      | halt _ _ => exact hNotHalt
      | _ => trivial
    have hProgLift : prog[c_w.pc]? = some (liftInstr4 instr) := by
      rw [hPC]; cases instr with | jump _ | branch _ _ | halt _ _ => exact False.elim hKind | _ => exact hProgAt
    have hPreW : c_w.time + ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs ≤ T + extraT := by
      have hPreEq : ramInstrPreCost w RAMMacros.none (liftInstr4 instr) c_w.data.regs =
          ramInstrPreCost w RAMMacros.none instr c.data.regs := by cases instr <;> simp [liftInstr4, ramInstrPreCost, hReg]
      rw [hPreEq]; omega
    let trim : ∀ {k : ℕ}, ℕ → RAMStep k → OracleComp (unifSpec + spec) (RAMStep k) := fun maxT st =>
      match st with
      | .next c' => if c'.time ≤ maxT then pure (.next c') else pure .fault
      | .halt out c' => if c'.time ≤ maxT then pure (.halt out c') else pure .fault
      | .fault => pure .fault
    have hStepW_eq : ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w =
        ramStep (spec := spec) w RAMMacros.none prog c_w >>= trim (T + extraT) := by
      unfold ramStepWithin; rw [hProgLift]; dsimp only; simp only [hPreW, ↓reduceIte]; rfl
    have hStepP_eq : ramStepWithin (spec := spec) w RAMMacros.none T p c =
        ramStep (spec := spec) w RAMMacros.none p c >>= trim T := by
      unfold ramStepWithin; rw [hp]; dsimp only; simp only [hPreOk, ↓reduceIte]; rfl
    have hBaseEq : projStep4 shift <$> ramStep (spec := spec) w RAMMacros.none prog c_w =
        ramStep (spec := spec) w RAMMacros.none p c :=
      ramStep_liftInstr4_at w shift hp hProgLift hPC hTime hQ hTch hData
        (Or.inr (by cases instr with | jump _ | branch _ _ => exact False.elim hKind | _ => trivial))
    have hSuppInfo : ∀ st_w ∈ supportAnsAt (spec := spec) ansBudget
        (ramStep (spec := spec) w RAMMacros.none prog c_w),
        ∃ c_w', st_w = .next c_w' ∧
          let c' : RAMCfg r := ⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩
          c_w'.pc = c'.pc + shift ∧ c_w'.time = c'.time + shift ∧
          c'.time ≤ T ∧ c_w'.time ≤ T + extraT ∧ tagInv c_w'.data ∧
          RAMStep.next c' ∈ supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none T p c) := by
      intro st_w hm
      have hSup := ramStep_liftInstr4_support (shift := shift) hTagPres hTagMem hProgLift
        (by omega) (by omega) hTag hKind st_w (supportAnsAt_subset_support ansBudget _ hm)
      have hProjMem : projStep4 shift st_w ∈ supportAnsAt (spec := spec) ansBudget
          (ramStep (spec := spec) w RAMMacros.none p c) := by
        unfold supportAnsAt at hm ⊢; rw [← hBaseEq, simulateQ_map, support_map]
        exact Set.mem_image_of_mem _ hm
      cases st_w with
      | fault =>
          exfalso; apply hst .fault; unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
          exact (mem_support_bind_iff _ _ _).2 ⟨.fault, hProjMem, by simp [trim, simulateQ_pure]⟩
      | halt _ _ => exact False.elim hSup
      | next c_w' =>
          obtain ⟨hPcGe, hTmGe, hTag'⟩ := hSup
          let c' : RAMCfg r := ⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩
          have hTmLe : c'.time ≤ T := by
            by_contra hGt; apply hst .fault; unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
            exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hProjMem, by simp [trim, hGt, simulateQ_pure]⟩
          exact ⟨c_w', rfl, by dsimp [c']; omega, by dsimp [c']; omega, hTmLe,
            by dsimp [c'] at hTmLe; omega, hTag', by
              unfold supportAnsAt; rw [hStepP_eq, simulateQ_bind]
              exact (mem_support_bind_iff _ _ _).2 ⟨.next c', hProjMem, by simp [trim, hTmLe, simulateQ_pure, c']⟩⟩
    refine ⟨fun st hm => ?_, fun P hPSub => ?_⟩
    · unfold supportAnsAt at hm; rw [hStepW_eq, simulateQ_bind] at hm
      obtain ⟨st_w, hst_w, htr⟩ := (mem_support_bind_iff _ _ _).1 hm
      obtain ⟨c_w', rfl, hPC', hTm', _, hTmW, hTag', hInP⟩ := hSuppInfo st_w hst_w
      simp only [trim, hTmW, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htr; subst htr
      exact ⟨_, hInP, hPC', hTm', rfl, rfl, rfl, hTag'⟩
    · rw [hStepW_eq, hStepP_eq, simulateQ_bind, simulateQ_bind, map_bind, ← hBaseEq, simulateQ_map, bind_map_left]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st_w hst_w => ?_
      obtain ⟨c_w', rfl, _, _, hTm', hTmW, _, _⟩ := hSuppInfo st_w (support_restrictAnsPred_subset_ansAt P hPSub _ st_w hst_w)
      simp [trim, hTm', hTmW, simulateQ_pure, projStep4]

/-- Combined 3-way target property for `bodySim_haltsFlat_and_honest`. -/
private abbrev BodySimProp {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : ℕ} (w T Q_w S extraT extraF : ℕ) (prog : RAMProgram (r + 4)) (p : RAMProgram r)
    (ansBudget : spec.Domain → ℕ) (memOK : Finset ℕ → Prop) (qBufOK : ℕ → List Bool → Prop)
    (outOK : List Bool → RAMSnapshot r → Prop) (honestOK : List Bool → Prop)
    (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r) : Prop :=
  ramRunHaltsFlat spec w prog (T + extraT) Q_w S ansBudget memOK
    (fun out snap_w' tU qP' qG' wP' =>
      tU ≤ T + extraT ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧ outOK out (proj4 snap_w'))
    (fuel + extraF) qP qG wP c_w ∧
  ramCanonQueriesWhere spec w qBufOK prog (T + extraT) ansBudget (fuel + extraF) c_w ∧
  ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
    (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
    (∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
        (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)),
      match res with | some (out, _) => honestOK out | none => True) →
    simulateQ (restrictAnsPred (spec := spec) P)
      ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
        ramRunWithin (spec := spec) w RAMMacros.none prog (T + extraT) (fuel + extraF) c_w) =
    simulateQ (restrictAnsPred (spec := spec) P)
      ((Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
        ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)

/-- **Unified body simulation theorem** covering `liftRegs4`, `wrapHaltCapConst`, and
`wrapHaltCapByTag` in a single induction on `fuel`. -/
private theorem bodySim_haltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Q_w S shift extraT extraF : ℕ}
    {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post outOK : List Bool → RAMSnapshot r → Prop} {honestOK : List Bool → Prop}
    {tagInv : RAMData (r + 4) → Prop}
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hTagMem : ∀ regs mem₁ mem₂, tagInv ⟨regs, mem₁⟩ → tagInv ⟨regs, mem₂⟩)
    (hLayout : BodyLayout prog p shift extraT) (hQLe : Q ≤ Q_w)
    (hHaltCase : ∀ (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r) (ptr len : Fin r),
      c_w.pc = c.pc + shift → c_w.time = c.time + shift → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data → tagInv c_w.data →
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) →
      p[c.pc]? = some (.halt ptr len) →
      ramRunHaltsAt spec w p T Q S ansBudget memOK post (fuel + 1) c →
      BodySimProp spec w T Q_w S extraT extraF prog p ansBudget memOK qBufOK outOK honestOK
        (fuel + 1) qP qG wP qRem wRem c_w c) :
    ∀ (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r),
      c_w.pc = c.pc + shift → c_w.time = c.time + shift → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data → tagInv c_w.data →
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) →
      ramRunHaltsAt spec w p T Q S ansBudget memOK post fuel c →
      ramMPrimCountAt spec w p T ansBudget fuel qRem c →
      ramMPrimWordsAt spec w p T ansBudget fuel wRem c →
      ramCanonQueriesWhere spec w qBufOK p T ansBudget fuel c →
      BodySimProp spec w T Q_w S extraT extraF prog p ansBudget memOK qBufOK outOK honestOK
        fuel qP qG wP qRem wRem c_w c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hH, _, _, _ => False.elim hH
  | fuel + 1, qP, qG, wP, qRem, wRem, c_w, c, hPC, hTime, hQ, hTch, hData, hTag, hQG0,
      hH, hCnt, hWds, hCan => by
      have hPcLt := pc_lt_length_of_halts hH
      obtain ⟨instr, hp⟩ : ∃ instr, p[c.pc]? = some instr := ⟨p[c.pc], List.getElem?_eq_getElem hPcLt⟩
      by_cases hIsHalt : ∃ ptr len, instr = .halt ptr len
      · rcases hIsHalt with ⟨ptr, len, rfl⟩
        exact hHaltCase fuel qP qG wP qRem wRem c_w c ptr len hPC hTime hQ hTch hData hTag hQG0 hp hH
      · have hNotHalt : isNonHalt instr := by
          cases instr with | halt ptr len => exact hIsHalt ⟨ptr, len, rfl⟩ | _ => trivial
        have hShiftLe := hLayout.hShiftLe
        have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i :=
          fun i => congrFun (congrArg RAMData.regs hData) i
        have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
        have hPreOk := preCost_le_of_halts hp hH
        have hProgAt := hLayout.hNonHalt c.pc hPcLt instr hp hNotHalt
        obtain ⟨hStepSupp, hStepEq⟩ := ramStepWithin_body_nonHalt hTagPres hTagMem hLayout
          hPC hTime hQ hTch hData hTag hp hNotHalt hH
        obtain ⟨ht, hq, htc, hm, hpre, hst⟩ := hH
        obtain ⟨hCanHead, hCanStep⟩ := hCan
        have hProgNotQ : (∀ ptr len o ol, instr ≠ .query ptr len o ol) →
            ∀ ptr len o ol, prog[c_w.pc]? ≠ some (.query ptr len o ol) := fun hNQ ptr len o ol hQeq => by
          rw [hPC] at hQeq
          cases instr with
          | halt _ _ => exact False.elim hNotHalt
          | query p0 l0 o0 ol0 => exact hNQ p0 l0 o0 ol0 rfl
          | jump _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hP] at hQeq; cases hQeq
          | branch _ _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hP] at hQeq; cases hQeq
          | _ => rw [hProgAt] at hQeq; cases hQeq
        have hPreW : ramQueryPreOK w prog Q_w S memOK c_w := by
          unfold ramQueryPreOK at hpre ⊢; rw [hp] at hpre
          cases instr with
          | halt _ _ => exact False.elim hNotHalt
          | query ptr len _ _ =>
              have hPw : prog[c_w.pc]? = some (.query (emb4 ptr) (emb4 len) _ _) := hPC ▸ hProgAt
              rw [hPw]; dsimp only; rw [hReg ptr, hReg len, hQ, hTch]; exact ⟨by omega, hpre.2.1, hpre.2.2⟩
          | jump _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hPC, hP]; trivial
          | branch _ _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hPC, hP]; trivial
          | _ => rw [hPC, hProgAt]; trivial
        have hCanHeadW : match prog[c_w.pc]? with
            | some (.query ptr len _ _) =>
                c_w.time + 1 + wordsFor w (c_w.data.regs len) ≤ T + extraT →
                qBufOK (c_w.data.regs len) (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len))
            | _ => True := by
          cases instr with
          | halt _ _ => exact False.elim hNotHalt
          | query ptr len _ _ =>
              have hPw : prog[c_w.pc]? = some (.query (emb4 ptr) (emb4 len) _ _) := hPC ▸ hProgAt
              rw [hPw]; intro _; rw [hReg ptr, hReg len, hMem]; rw [hp] at hCanHead
              exact hCanHead (by dsimp [ramInstrPreCost] at hPreOk; omega)
          | jump _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hPC, hP]; trivial
          | branch _ _ => obtain ⟨_, hP, _⟩ := hProgAt; rw [hPC, hP]; trivial
          | _ => rw [hPC, hProgAt]; trivial
        have hStepInd : ∀ st ∈ supportAnsAt (spec := spec) ansBudget
            (ramStepWithin (spec := spec) w RAMMacros.none (T + extraT) prog c_w),
            match st with
            | .fault | .halt _ _ => False
            | .next c_w' =>
                let isP : Bool :=
                  match prog[c_w.pc]? with
                  | some (.query ptr len _ _) =>
                      (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len)).head? == some false
                  | _ => false
                let isQ : Bool := match prog[c_w.pc]? with | some (.query _ _ _ _) => true | _ => false
                let qP' := if isP then qP + 1 else qP
                let qG' := if isQ && !isP then qG + 1 else qG
                let wP' := if isP then wP + (c_w'.time - c_w.time - 1) else wP
                let c' : RAMCfg r := ⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩
                ramRunHaltsFlat spec w prog (T + extraT) Q_w S ansBudget memOK
                  (fun out snap_w' tU qP'' qG'' wP'' =>
                    tU ≤ T + extraT ∧ qP'' ≤ qP + qRem ∧ wP'' ≤ wP + wRem ∧
                    ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG'' = 0) ∧ outOK out (proj4 snap_w'))
                  (fuel + extraF) qP' qG' wP' c_w' ∧
                ramCanonQueriesWhere spec w qBufOK prog (T + extraT) ansBudget (fuel + extraF) c_w' ∧
                ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
                  (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
                  (∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
                      (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c')),
                    match res with | some (out, _) => honestOK out | none => True) →
                  simulateQ (restrictAnsPred (spec := spec) P)
                    ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
                      ramRunWithin (spec := spec) w RAMMacros.none prog (T + extraT) (fuel + extraF) c_w') =
                  simulateQ (restrictAnsPred (spec := spec) P)
                    ((Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
                      ramRunWithin (spec := spec) w RAMMacros.none p T fuel c') := by
          intro st hm; have hInfo := hStepSupp st hm
          cases st with
          | fault | halt _ _ => exact hInfo
          | next c_w' =>
              obtain ⟨c', hc'Mem, hPC', hTime', hQ', hTch', hData', hTag'⟩ := hInfo
              have hProjEq : (⟨c_w'.pc - shift, proj4Data c_w'.data, c_w'.time - shift, c_w'.queries, c_w'.touched⟩ : RAMCfg r) = c' := by
                rcases c' with ⟨pc', d', t', q', tch'⟩; dsimp only at hPC' hTime' hQ' hTch' hData'
                simp [show c_w'.pc - shift = pc' by omega, show c_w'.time - shift = t' by omega, hQ', hTch', hData']
              have hH' := hst (.next c') hc'Mem; have hCnt' := hCnt (.next c') hc'Mem
              have hWds' := hWds (.next c') hc'Mem; have hCan' := hCanStep (.next c') hc'Mem
              dsimp only at hH' hCnt' hWds' hCan' ⊢; rw [hp] at hCnt' hWds' hCanHead
              by_cases hIsQ : ∃ ptr len outR outLen, instr = .query ptr len outR outLen
              · rcases hIsQ with ⟨ptr, len, outR, outLen, rfl⟩
                have hPw : prog[c_w.pc]? = some (.query (emb4 ptr) (emb4 len) (emb4 outR) (emb4 outLen)) := hPC ▸ hProgAt
                rw [hPw]; simp only [hReg ptr, hReg len, hMem]
                by_cases hHead : (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? = some false
                · simp only [hHead, beq_self_eq_true, Bool.not_true, Bool.and_false, ↓reduceIte] at hCnt' hWds' ⊢
                  rw [show c_w'.time - c_w.time - 1 = c'.time - c.time - 1 by omega]
                  obtain ⟨hSubF, hSubC, hSubE⟩ := bodySim_haltsFlat_and_honest hTagPres hTagMem hLayout hQLe hHaltCase
                    fuel (qP + 1) qG (wP + (c'.time - c.time - 1)) (qRem - 1) (wRem - (c'.time - c.time - 1))
                    c_w' c' hPC' hTime' hQ' hTch' hData' hTag' hQG0 hH' hCnt'.2 hWds'.2 hCan'
                  exact ⟨ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hSubF,
                    hSubC, by rw [hProjEq]; exact hSubE⟩
                · have hBeqF : ((unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)).head? == some false) = false := by
                    simpa [beq_iff_eq] using hHead
                  simp only [hHead, hBeqF, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true] at hCnt' hWds' ⊢
                  have hQG0' : (∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG + 1 = 0 :=
                    fun hNoS => absurd (hNoS _ _ (hCanHead (by dsimp [ramInstrPreCost] at hPreOk; omega))) hHead
                  obtain ⟨hSubF, hSubC, hSubE⟩ := bodySim_haltsFlat_and_honest hTagPres hTagMem hLayout hQLe hHaltCase
                    fuel qP (qG + 1) wP qRem wRem c_w' c' hPC' hTime' hQ' hTch' hData' hTag' hQG0' hH' hCnt' hWds' hCan'
                  exact ⟨hSubF, hSubC, by rw [hProjEq]; exact hSubE⟩
              · have hNQw := hProgNotQ (fun p0 l0 o0 ol0 hE => hIsQ ⟨p0, l0, o0, ol0, hE⟩)
                have hNotQ_w : (match prog[c_w.pc]? with | some (.query _ _ _ _) => true | _ => false) = false := by
                  cases hAt : prog[c_w.pc]? with
                  | none => rfl
                  | some ins => cases ins with | query p0 l0 o0 ol0 => exact False.elim (hNQw p0 l0 o0 ol0 hAt) | _ => rfl
                have hNotP_w : (match prog[c_w.pc]? with
                    | some (.query ptr len _ _) =>
                        (unpackWords w c_w.data.mem (c_w.data.regs ptr) (c_w.data.regs len)).head? == some false
                    | _ => false) = false := by
                  cases hAt : prog[c_w.pc]? with
                  | none => rfl
                  | some ins => cases ins with | query p0 l0 o0 ol0 => exact False.elim (hNQw p0 l0 o0 ol0 hAt) | _ => rfl
                have hCnt'' : ramMPrimCountAt spec w p T ansBudget fuel qRem c' := by
                  cases instr with
                  | query ptr len outR outLen => exact False.elim (hIsQ ⟨ptr, len, outR, outLen, rfl⟩)
                  | _ => exact hCnt'
                have hWds'' : ramMPrimWordsAt spec w p T ansBudget fuel wRem c' := by
                  cases instr with
                  | query ptr len outR outLen => exact False.elim (hIsQ ⟨ptr, len, outR, outLen, rfl⟩)
                  | _ => exact hWds'
                rw [hNotP_w, hNotQ_w]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
                obtain ⟨hSubF, hSubC, hSubE⟩ := bodySim_haltsFlat_and_honest hTagPres hTagMem hLayout hQLe hHaltCase
                  fuel qP qG wP qRem wRem c_w' c' hPC' hTime' hQ' hTch' hData' hTag' hQG0 hH' hCnt'' hWds'' hCan'
                exact ⟨hSubF, hSubC, by rw [hProjEq]; exact hSubE⟩
        dsimp only [BodySimProp]; rw [Nat.add_right_comm fuel 1 extraF]
        refine ⟨⟨by omega, by omega, by rw [hTch]; omega, by rwa [hTch], hPreW, fun st hm => ?_⟩,
          ⟨by cases hQat : prog[c_w.pc]? with | none => trivial | some ins => cases ins <;> first | trivial | simpa [hQat] using hCanHeadW,
           fun st hm => by have h := hStepInd st hm; cases st <;> first | trivial | exact h.2.1⟩,
          fun P hPSub hPLen => ?_⟩
        · have h := hStepInd st hm; cases st with
          | fault | halt _ _ => exact False.elim h
          | next _ =>
              dsimp only at h ⊢
              cases hQat : prog[c_w.pc]? with
              | none => simpa [hQat] using h.1
              | some ins => cases ins <;> simpa [hQat] using h.1
        · have hStepP := hStepEq P hPSub
          unfold ramRunWithin
          rw [map_bind, map_bind, simulateQ_bind, simulateQ_bind, ← hStepP, bind_map_left]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun st hstP => ?_
          have hInd := hStepInd st (support_restrictAnsPred_subset_ansAt P hPSub _ st hstP)
          cases st with
          | fault | halt _ _ => exact False.elim hInd
          | next c_w' =>
              refine hInd.2.2 P hPSub fun res hres => hPLen res ?_
              unfold ramRunWithin; rw [simulateQ_bind, ← hStepP, bind_map_left]
              exact (mem_support_bind_iff _ _ _).2 ⟨.next c_w', hstP, hres⟩

private theorem wrapHaltCase_ok {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S shift checkPC trampBase cap : ℕ}
    {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {tagInv : RAMData (r + 4) → Prop}
    (hw0 : 0 < w)
    (hTagPres : ∀ d (k : Fin (r + 4)) v, k ≠ rTag4 → tagInv d → tagInv (d.set k v))
    (hShiftLe : shift ≤ 4) (hQLe : Q ≤ T)
    (hTramp : ∀ i < p.length, ∀ ptr len, p[i]? = some (.halt ptr len) →
      let k := haltCountAux (p.take i)
      prog[i + shift]? = some (.jump (trampBase + 3 * k)) ∧
      prog[trampBase + 3 * k]? = some (.copy rPtr4 (emb4 ptr)) ∧
      prog[trampBase + 3 * k + 1]? = some (.copy rLen4 (emb4 len)) ∧
      prog[trampBase + 3 * k + 2]? = some (.jump checkPC))
    (hStub : CheckStubOK prog checkPC cap w T S memOK tagInv) :
    ∀ (fuel qP qG wP qRem wRem : ℕ) (c_w : RAMCfg (r + 4)) (c : RAMCfg r) (ptr len : Fin r),
      c_w.pc = c.pc + shift → c_w.time = c.time + shift → c_w.queries = c.queries →
      c_w.touched = c.touched → proj4Data c_w.data = c.data → tagInv c_w.data →
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) →
      p[c.pc]? = some (.halt ptr len) →
      ramRunHaltsAt spec w p T Q S ansBudget memOK post (fuel + 1) c →
      BodySimProp spec w T (T + 16) S 16 12 prog p ansBudget memOK qBufOK
        (fun out sn => out = [] ∨ (out.length ≤ cap ∧ post out sn)) (fun out => out.length ≤ cap)
        (fuel + 1) qP qG wP qRem wRem c_w c := by
  intro fuel qP qG wP qRem wRem c_w c ptr len hPC hTime hQ hTch hData hTag hQG0 hp hH
  have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i :=
    fun i => congrFun (congrArg RAMData.regs hData) i
  have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
  have hPcLt := pc_lt_length_of_halts hH
  have hPreOk := preCost_le_of_halts hp hH
  obtain ⟨ht, hq, htc, hm, _, hst⟩ := hH
  let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n
  have hFitA : Fits w (a + nw) := by
    by_contra hNF
    exact hst .fault (by unfold supportAnsAt ramStepWithin; rw [hp]; dsimp only
                         simp only [hPreOk, ↓reduceIte]; unfold ramStep; rw [hp]; simp [a, n, nw, hNF, simulateQ_pure])
  let cH : RAMCfg r := { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
  have hOrigStep : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.halt (unpackWords w c.data.mem a n) cH) :=
    ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]; simp [a, n, nw, hFitA, cH])
      (by dsimp [cH, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega)
  obtain ⟨_, _, hCHs, hCHm, hCHp⟩ := hst (.halt (unpackWords w c.data.mem a n) cH)
    (by unfold supportAnsAt; rw [hOrigStep, simulateQ_pure]; simp)
  let k := haltCountAux (p.take c.pc)
  obtain ⟨hJmp, hTr0, hTr1, hTr2⟩ := hTramp c.pc hPcLt ptr len hp
  let c1 : RAMCfg (r + 4) := { c_w with pc := trampBase + 3 * k, time := c_w.time + 1 }
  let c2 : RAMCfg (r + 4) := { c1 with pc := trampBase + 3 * k + 1, data := c_w.data.set rPtr4 a, time := c_w.time + 2 }
  let c3 : RAMCfg (r + 4) := { c2 with pc := trampBase + 3 * k + 2, data := c2.data.set rLen4 n, time := c_w.time + 3 }
  let c4 : RAMCfg (r + 4) := { c3 with pc := checkPC, time := c_w.time + 4 }
  have hD :=
    (((det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
      c1 (hPC ▸ hJmp) trivial (by omega) (by omega) (by rw [hTch]; omega) (by rwa [hTch]) rfl
      (by unfold ramStep; rw [hPC, hJmp]) rfl).trans
    (det1 c2 hTr0 trivial (by dsimp [c1]; omega) (by dsimp [c1]; omega) (by dsimp [c1]; rw [hTch]; omega) (by dsimp [c1]; rwa [hTch]) rfl
      (by unfold ramStep; rw [hTr0]; simp [c1, c2, hReg, a]) rfl)).trans
    (det1 c3 hTr1 trivial (by dsimp [c2]; omega) (by dsimp [c2, c1]; omega) (by dsimp [c2, c1]; rw [hTch]; omega) (by dsimp [c2, c1]; rwa [hTch]) rfl
      (by unfold ramStep; rw [hTr1]; dsimp only [c2, c3, RAMData.set]; rw [Function.update_of_ne (emb4_ne_rPtr4 len), hReg len]) rfl)).trans
    (det1 c4 hTr2 trivial (by dsimp [c3]; omega) (by dsimp [c3, c2, c1]; omega) (by dsimp [c3, c2, c1]; rw [hTch]; omega) (by dsimp [c3, c2, c1]; rwa [hTch]) rfl
      (by unfold ramStep; rw [hTr2]) rfl)
  have hC4Proj : proj4Data c4.data = c.data := by
    dsimp [c4, c3, c2]; rw [proj4Data_set_hi _ rLen4 (by dsimp [rLen4]; omega), proj4Data_set_hi _ rPtr4 (by dsimp [rPtr4]; omega), hData]
  have hC4Tag : tagInv c4.data :=
    hTagPres _ rLen4 n (by intro h; have := congrArg Fin.val h; dsimp [rLen4, rTag4] at this; omega)
      (hTagPres _ rPtr4 a (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rTag4] at this; omega) hTag)
  have hStubRes := hStub.hRun (spec := spec) (qBufOK := qBufOK)
    (post := fun out snap_w' tU qP' qG' wP' =>
      tU ≤ T + 16 ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
      ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧
      (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w'))))
    (fuel + 9) qP qG wP c4 a n (by omega) rfl
    (by dsimp [c4, c3, c2, RAMData.set]; rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rPtr4, rLen4] at this; omega)]; simp)
    (by simp [c4, c3, RAMData.set]) hC4Tag hFitA (by dsimp [c4, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega)
    (by dsimp [c4, c3, c2, c1]; omega) (by dsimp [c4, c3, c2, c1]; rwa [hTch])
    (by dsimp [c4, c3, c2, c1]; rwa [hTch]) (by dsimp [c4, c3, c2, c1]; rwa [hTch])
    (fun d' hd' => ⟨fun hLe dt hdt => ⟨by dsimp [c4, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega,
        Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0,
        Or.inr ⟨by rw [unpackWords_length hw0]; exact hLe,
          by dsimp only [c4, c3, c2, c1, RAMData.set]; rw [hMem]
             simpa [proj4, hd'.trans hC4Proj, hTch, cH] using hCHp⟩⟩,
      fun _ dt hdt => ⟨by dsimp [c4]; omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0, Or.inl rfl⟩⟩) ansBudget
  obtain ⟨h1, h2, h3⟩ := hD.lift (fuel := fuel + 9) ⟨hStubRes.1, hStubRes.2.1⟩
  refine ⟨h1, h2, fun P _ hPLen => ?_⟩
  have hRunP : ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c =
      pure (some (unpackWords w c.data.mem a n, cH)) := by unfold ramRunWithin; rw [hOrigStep, pure_bind]
  have hnLe : n ≤ cap := by
    have hLen := hPLen (some (unpackWords w c.data.mem a n, cH)) (by rw [hRunP, simulateQ_pure]; simp)
    dsimp only at hLen; rwa [unpackWords_length hw0] at hLen
  obtain ⟨c_end, hRunEnd, hEndProj⟩ := hStubRes.2.2 hnLe
  have hC4Mem : c4.data.mem = c.data.mem := hMem
  rw [h3, hRunEnd, hC4Mem, hRunP, map_pure, map_pure, simulateQ_pure, simulateQ_pure]
  simp [hEndProj, hC4Proj, cH, nw, c4, c3, c2, c1, hTch]

/-! ### Part 4D: Fuel Monotonicity & Top-Level Phase Theorems -/

private theorem fuel_mono_all {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ {f₁ f₂ qP qG wP : ℕ} {c : RAMCfg r}, f₁ ≤ f₂ →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₁ qP qG wP c →
      ramRunHaltsFlat spec w p maxTime Q S ansBudget memOK post f₂ qP qG wP c ∧
      (ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget f₁ c →
        ramCanonQueriesWhere spec w qBufOK p maxTime ansBudget f₂ c) ∧
      ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
        (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
        simulateQ (restrictAnsPred (spec := spec) P) (ramRunWithin (spec := spec) w RAMMacros.none p maxTime f₂ c) =
        simulateQ (restrictAnsPred (spec := spec) P) (ramRunWithin (spec := spec) w RAMMacros.none p maxTime f₁ c)
  | 0, _, _, _, _, _, _, h => False.elim h
  | _ + 1, 0, _, _, _, _, hLe, _ => absurd hLe (by omega)
  | f₁ + 1, f₂ + 1, _, _, _, _, hLe, ⟨ht, hq, htc, hm, hpre, hst⟩ =>
      ⟨⟨ht, hq, htc, hm, hpre, fun st hm' => by
          have h := hst st hm'; cases st with
          | next _ => exact (fuel_mono_all (qBufOK := qBufOK) (by omega) h).1
          | _ => exact h⟩,
       fun ⟨hHead, hStep⟩ => ⟨hHead, fun st hm' => by
          have h1 := hst st hm'; have h2 := hStep st hm'; cases st with
          | next _ => exact (fuel_mono_all (qBufOK := qBufOK) (by omega) h1).2.1 h2
          | _ => trivial⟩,
       fun P hPSub => by
          unfold ramRunWithin; rw [simulateQ_bind, simulateQ_bind]
          refine OracleComp.bind_congr_of_forall_mem_support _ fun st hm' => ?_
          have h := hst st (support_restrictAnsPred_subset_ansAt P hPSub _ st hm')
          cases st with
          | fault => exact False.elim h
          | halt _ _ => rfl
          | next _ => exact (fuel_mono_all (qBufOK := qBufOK) (by omega) h).2.2 P hPSub⟩

private theorem wrap_evalRAMPhase_honest_finish {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T cap : ℕ} {prog : RAMProgram (r + 4)} {p : RAMProgram r}
    {snap_w : RAMSnapshot (r + 4)} {bs : List Bool} {c_w0 c_wMid : RAMCfg (r + 4)} {c₀ : RAMCfg r}
    {P : (q : spec.Domain) → spec.Range q → Prop}
    (hLoadW : ramLoad w snap_w bs = some c_w0) (hLoad0 : ramLoad w (proj4 snap_w) bs = some c₀)
    (hRunEq : simulateQ (restrictAnsPred (spec := spec) P) (ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 16) c_w0) =
      simulateQ (restrictAnsPred (spec := spec) P) (ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 12) c_wMid))
    (hEq12 : (∀ res ∈ support (simulateQ (restrictAnsPred (spec := spec) P) (ramRunWithin (spec := spec) w RAMMacros.none p T T c₀)),
        match res with | some (out, _) => out.length ≤ cap | none => True) →
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 12) c_wMid) =
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, (⟨pr.2.data, pr.2.touched⟩ : RAMSnapshot r)))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none p T T c₀))
    (hPLen : ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs)), pr.1.length ≤ cap) :
    simulateQ (restrictAnsPred (spec := spec) P)
      (Prod.map id proj4 <$> evalRAMPhase (spec := spec) w RAMMacros.none prog (T + 16) snap_w bs) =
    simulateQ (restrictAnsPred (spec := spec) P)
      (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs) := by
  have hEq12' := hEq12 fun res hres => by
    cases res with | none => trivial | some pr =>
      exact hPLen (pr.1, ⟨pr.2.data, pr.2.touched⟩) (by
        unfold evalRAMPhase ramRunPhase; rw [hLoad0]; dsimp only; rw [simulateQ_bind]
        exact (mem_support_bind_iff _ _ _).2 ⟨some pr, hres, by simp [simulateQ_pure]⟩)
  unfold evalRAMPhase ramRunPhase; rw [hLoadW, hLoad0]; dsimp only; rw [map_bind, simulateQ_bind, simulateQ_bind]
  refine Eq.trans (b := (fun o => match o with | some pr => pr | none => ([], RAMSnapshot.empty r)) <$>
      simulateQ (restrictAnsPred (spec := spec) P)
        ((Option.map (fun pr => (pr.1, proj4 ⟨pr.2.data, pr.2.touched⟩))) <$>
          ramRunWithin (spec := spec) w RAMMacros.none prog (T + 16) (T + 16) c_w0)) ?_ ?_
  · rw [simulateQ_map, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_; cases o <;> simp [simulateQ_pure, proj4_empty]
  · rw [simulateQ_map, hRunEq, ← simulateQ_map, hEq12', simulateQ_map, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_; cases o <;> simp [simulateQ_pure]

theorem liftRegs4_phaseHaltsFlat_and_canon {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap_w : RAMSnapshot (r + 4)} {bs : List Bool}
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) bs)
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ → ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ → ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) bs) :
    RAMPhaseHaltsFlat spec w (liftRegs4 p) T Q S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧ post out (proj4 snap_w'))
      snap_w bs ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (liftRegs4 p) T ansBudget snap_w bs := by
  obtain ⟨c₀, hLoad0, hRun0⟩ := hHalt
  obtain ⟨_, hL2, _⟩ := ramLoad_proj4 w snap_w bs
  obtain ⟨c_w0, hLoadW, hPCw, hPC0, hTw, hT0, hQw, hQ0, hTch, hData⟩ := hL2 c₀ hLoad0
  have hMain := bodySim_haltsFlat_and_honest (extraT := 0) (extraF := 0) (shift := 0) (Q_w := Q)
    (outOK := post) (honestOK := fun _ => True) (tagInv := fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (liftRegs4_bodyLayout p) le_rfl
    (fun fuel qP qG wP qRem wRem c_w c ptr len hPC hTime hQ hTch hData _ hQG0 hp hH => by
      have hReg : ∀ i : Fin r, c_w.data.regs (emb4 i) = c.data.regs i :=
        fun i => congrFun (congrArg RAMData.regs hData) i
      have hMem : c_w.data.mem = c.data.mem := congrArg RAMData.mem hData
      have hPreOk := preCost_le_of_halts hp hH
      obtain ⟨ht, hq, htc, hm, _, hst⟩ := hH
      let a := c.data.regs ptr; let n := c.data.regs len; let nw := wordsFor w n
      have hFitA : Fits w (a + nw) := by
        by_contra hNF
        exact hst .fault (by unfold supportAnsAt ramStepWithin; rw [hp]; dsimp only
                             simp only [hPreOk, ↓reduceIte]; unfold ramStep; rw [hp]; simp [a, n, nw, hNF, simulateQ_pure])
      let cH : RAMCfg r := { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) }
      have hOrigStep : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.halt (unpackWords w c.data.mem a n) cH) :=
        ramStepWithin_eq_pure hp hPreOk (by unfold ramStep; rw [hp]; simp [a, n, nw, hFitA, cH])
          (by dsimp [cH, nw, n]; dsimp [ramInstrPreCost] at hPreOk; omega)
      obtain ⟨hCHt, hCHq, hCHs, hCHm, hCHp⟩ := hst (.halt (unpackWords w c.data.mem a n) cH)
        (by unfold supportAnsAt; rw [hOrigStep, simulateQ_pure]; simp)
      have hPL : (liftRegs4 p)[c_w.pc]? = some (.halt (emb4 ptr) (emb4 len)) := by
        rw [hPC]; simp only [Nat.add_zero]; rw [liftRegs4, List.getElem?_map, hp]; rfl
      let cH_w : RAMCfg (r + 4) := { c_w with time := c_w.time + 1 + nw, touched := c_w.touched ∪ Finset.Ico a (a + nw) }
      have hWStep : ramStepWithin (spec := spec) w RAMMacros.none T (liftRegs4 p) c_w =
          pure (.halt (unpackWords w c_w.data.mem a n) cH_w) :=
        ramStepWithin_eq_pure hPL (by simp [ramInstrPreCost, hReg]; dsimp [ramInstrPreCost] at hPreOk; omega)
          (by unfold ramStep; rw [hPL]; simp [hReg, a, n, nw, hFitA, cH_w]) (by dsimp [cH_w, cH] at hCHt ⊢; omega)
      have hStep := step_halt_flat (spec := spec) (w := w) (maxTime := T) (Q := Q) (S := S)
        (ansBudget := ansBudget) (memOK := memOK) (qBufOK := qBufOK)
        (post := fun out snap_w' tU qP' qG' wP' =>
          tU ≤ T + 0 ∧ qP' ≤ qP + qRem ∧ wP' ≤ wP + wRem ∧
          ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG' = 0) ∧ post out (proj4 snap_w'))
        (fuel := fuel) (qP := qP) (qG := qG) (wP := wP) (c := c_w) (c' := cH_w) hPL
        (by omega) (by omega) (by rw [hTch]; omega) (by rwa [hTch]) hWStep
        (by dsimp [cH_w, cH] at hCHt ⊢; omega) (by dsimp [cH_w]; omega)
        (by dsimp [cH_w]; rw [hTch]; exact hCHs) (by dsimp [cH_w]; rw [hTch]; exact hCHm)
        ⟨by dsimp [cH_w, cH] at hCHt ⊢; omega, Nat.le_add_right _ _, Nat.le_add_right _ _, hQG0,
          by rw [hMem]; simpa [proj4, cH_w, cH, hData, hTch] using hCHp⟩
      exact ⟨hStep.1, hStep.2.1, fun _ _ _ => by
        simp only [Nat.add_zero]
        rw [hStep.2.2, show ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c =
            pure (some (unpackWords w c.data.mem a n, cH)) by unfold ramRunWithin; rw [hOrigStep, pure_bind]]
        simp [proj4, cH_w, cH, hData, hTch, hMem]⟩)
    T 0 0 0 qRem wRem c_w0 c₀ (by omega) (by omega) (by omega) hTch hData trivial (fun _ => rfl)
    hRun0 (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  exact ⟨⟨c_w0, hLoadW, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hMain.1⟩,
    fun _ hLw' => by rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hMain.2.1⟩

theorem wrapHaltCapConst_phaseHaltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S cap qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap_w : RAMSnapshot (r + 4)} {bs : List Bool}
    (hw0 : 0 < w) (hCapFit : Fits w cap) (hQLe : Q ≤ T)
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) bs)
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ → ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) bs = some c₀ → ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) bs) :
    RAMPhaseHaltsFlat spec w (wrapHaltCapConst cap p) (T + 16) (T + 16) S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T + 16 ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
        (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w')))) snap_w bs ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (wrapHaltCapConst cap p) (T + 16) ansBudget snap_w bs ∧
    ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
      (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
          (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs)), pr.1.length ≤ cap) →
      simulateQ (restrictAnsPred (spec := spec) P)
        (Prod.map id proj4 <$> evalRAMPhase (spec := spec) w RAMMacros.none (wrapHaltCapConst cap p) (T + 16) snap_w bs) =
      simulateQ (restrictAnsPred (spec := spec) P)
        (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) bs) := by
  obtain ⟨c₀, hLoad0, hRun0⟩ := hHalt
  obtain ⟨_, hL2, _⟩ := ramLoad_proj4 w snap_w bs
  obtain ⟨c_w0, hLoadW, hPCw, hPC0, hTw, hT0, hQw, hQ0, hTch, hData⟩ := hL2 c₀ hLoad0
  obtain ⟨hLay, hTramp⟩ := wrapHaltCapConst_layout cap p
  obtain ⟨hF12, hC12, hEq12⟩ := bodySim_haltsFlat_and_honest (extraT := 16) (extraF := 12) (shift := 0) (Q_w := T + 16)
    (outOK := fun out sn => out = [] ∨ (out.length ≤ cap ∧ post out sn)) (honestOK := fun out => out.length ≤ cap)
    (tagInv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial) hLay (by omega)
    (wrapHaltCase_ok hw0 (fun _ _ _ _ _ => trivial) (by decide) hQLe (by simpa using hTramp)
      (checkConstStub_ok cap w T S p hCapFit memOK))
    T 0 0 0 qRem wRem c_w0 c₀ (by omega) (by omega) (by omega) hTch hData trivial (fun _ => rfl)
    hRun0 (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  obtain ⟨hF16, hC16, hR16⟩ := fuel_mono_all (qBufOK := qBufOK) (f₁ := T + 12) (f₂ := T + 16) (by omega) hF12
  exact ⟨⟨c_w0, hLoadW, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hF16⟩,
    fun _ hLw' => by rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hC16 hC12,
    fun P hPSub hPLen => wrap_evalRAMPhase_honest_finish hLoadW hLoad0 (hR16 P hPSub) (hEq12 P hPSub) hPLen⟩

theorem wrapHaltCapByTag_phaseHaltsFlat_and_honest {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S cap0 cap1 qRem wRem : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {snap_w : RAMSnapshot (r + 4)} {b : Bool} {tl : List Bool}
    (hw4 : 4 ≤ w) (hCap0Fit : Fits w cap0) (hCap1Fit : Fits w cap1) (hQLe : Q ≤ T)
    (hHalt : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post (proj4 snap_w) (b :: tl))
    (hCnt : ∀ c₀, ramLoad w (proj4 snap_w) (b :: tl) = some c₀ → ramMPrimCountAt spec w p T ansBudget T qRem c₀)
    (hWds : ∀ c₀, ramLoad w (proj4 snap_w) (b :: tl) = some c₀ → ramMPrimWordsAt spec w p T ansBudget T wRem c₀)
    (hCan : RAMPhaseCanonQueriesWhere spec w qBufOK p T ansBudget (proj4 snap_w) (b :: tl)) :
    let cap := if b then cap1 else cap0
    RAMPhaseHaltsFlat spec w (wrapHaltCapByTag cap0 cap1 p) (T + 16) (T + 16) S ansBudget memOK
      (fun out snap_w' tU qP qG wP =>
        tU ≤ T + 16 ∧ qP ≤ qRem ∧ wP ≤ wRem ∧
        ((∀ rl bs, qBufOK rl bs → bs.head? = some false) → qG = 0) ∧
        (out = [] ∨ (out.length ≤ cap ∧ post out (proj4 snap_w')))) snap_w (b :: tl) ∧
    RAMPhaseCanonQueriesWhere spec w qBufOK (wrapHaltCapByTag cap0 cap1 p) (T + 16) ansBudget snap_w (b :: tl) ∧
    ∀ (P : (q : spec.Domain) → spec.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt spec ansBudget q a) →
      (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := spec) P)
          (evalRAMPhase (spec := spec) w RAMMacros.none p T (proj4 snap_w) (b :: tl))), pr.1.length ≤ cap) →
      simulateQ (restrictAnsPred (spec := spec) P)
        (Prod.map id proj4 <$> evalRAMPhase (spec := spec) w RAMMacros.none (wrapHaltCapByTag cap0 cap1 p) (T + 16) snap_w (b :: tl)) =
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
  have hCard0 : c_w0.touched.card ≤ S := by cases T with | zero => exact False.elim hRun0 | succ _ => rw [hTch]; exact hRun0.2.2.1
  have hMem0 : memOK c_w0.touched := by cases T with | zero => exact False.elim hRun0 | succ _ => rw [hTch]; exact hRun0.2.2.2.1
  have hProlAt : ∀ j < 4, (wrapHaltCapByTag cap0 cap1 p)[j]? = (tagPrologue (r := r))[j]? := fun j hj => by
    unfold wrapHaltCapByTag; rw [List.append_assoc, List.append_assoc]
    exact List.getElem?_append_left (by simp [tagPrologue]; exact hj)
  have hP0 := hProlAt 0 (by decide); have hP1 := hProlAt 1 (by decide)
  have hP2 := hProlAt 2 (by decide); have hP3 := hProlAt 3 (by decide)
  simp only [tagPrologue, List.getElem?_cons_zero, List.getElem?_cons_succ] at hP0 hP1 hP2 hP3
  let c1 : RAMCfg (r + 4) := { c_w0 with pc := 1, data := c_w0.data.set rTag4 1, time := 1 }
  let c2 : RAMCfg (r + 4) := { c1 with pc := 2, data := c1.data.set rTag4 (c_w0.data.mem 1), time := 2 }
  let c3 : RAMCfg (r + 4) := { c2 with pc := 3, data := c2.data.set rCap4 2, time := 3 }
  let c4 : RAMCfg (r + 4) := { c3 with pc := 4, data := c3.data.set rTag4 (if b then 1 else 0), time := 4 }
  have hD :=
    (((det1 (spec := spec) (w := w) (maxTime := T + 16) (Q := T + 16) (S := S) (memOK := memOK)
      c1 (hPCw ▸ hP0) trivial (by omega) (by omega) hCard0 hMem0 rfl
      (by unfold ramStep; rw [hPCw, hP0]; simp only [h1Fit, ↓reduceIte, c1, hTw]) (by dsimp [c1]; omega)).trans
    (det1 c2 hP1 trivial (by dsimp [c1]; omega) (by dsimp [c1]; omega) hCard0 hMem0 rfl
      (by unfold ramStep; rw [hP1]; simp [c2, c1, RAMData.set, h1InTch]) rfl)).trans
    (det1 c3 hP2 trivial (by dsimp [c2]; omega) (by dsimp [c2, c1]; omega) hCard0 hMem0 rfl
      (by unfold ramStep; rw [hP2]; dsimp only [c2]; simp only [h2Fit, ↓reduceIte]; rfl) rfl)).trans
    (det1 c4 hP3 trivial (by dsimp [c3]; omega) (by dsimp [c3, c2, c1]; omega) hCard0 hMem0 rfl
      (by unfold ramStep; rw [hP3]
          have hTag3 : c3.data.regs rTag4 = c_w0.data.mem 1 := by
            dsimp [c3, c2, RAMData.set]
            rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [rTag4, rCap4] at this; omega)]; simp
          have hModFit : Fits w (if b then 1 else 0) := by cases b; exact Nat.two_pow_pos w; exact h1Fit
          dsimp only [MainSecurity.RAMBinOp.eval]; rw [hTag3, show c3.data.regs rCap4 = 2 by simp [c3, RAMData.set], hMem1]
          simp only [hModFit, ↓reduceIte]; rfl) rfl)
  have hC4Proj : proj4Data c4.data = c₀.data := by
    dsimp [c4, c3, c2, c1]
    rw [proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega), proj4Data_set_hi _ rCap4 (by dsimp [rCap4]; omega),
      proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega), proj4Data_set_hi _ rTag4 (by dsimp [rTag4]; omega), hData]
  obtain ⟨hLay, hTramp⟩ := wrapHaltCapByTag_layout cap0 cap1 p
  obtain ⟨hF12, hC12, hEq12⟩ := bodySim_haltsFlat_and_honest (extraT := 16) (extraF := 12) (shift := 4) (Q_w := T + 16)
    (outOK := fun out sn => out = [] ∨ (out.length ≤ cap ∧ post out sn)) (honestOK := fun out => out.length ≤ cap)
    (tagInv := fun d => d.regs rTag4 = (if b then 1 else 0))
    (fun d k v hne hd => by dsimp [RAMData.set]; rw [Function.update_of_ne hne.symm]; exact hd)
    (fun _ _ _ hd => hd) hLay (by omega)
    (wrapHaltCase_ok hw0 (fun d k v hne hd => by dsimp [RAMData.set]; rw [Function.update_of_ne hne.symm]; exact hd)
      le_rfl hQLe hTramp (checkTagStub_ok cap0 cap1 w T S p b hCap0Fit hCap1Fit memOK))
    T 0 0 0 qRem wRem c4 c₀ (by dsimp [c4]; omega) (by dsimp [c4]; omega) (by dsimp [c4, c3, c2, c1]; omega)
    (by dsimp [c4, c3, c2, c1]; exact hTch) hC4Proj (by simp [c4, RAMData.set]) (fun _ => rfl)
    hRun0 (hCnt c₀ hLoad0) (hWds c₀ hLoad0) (hCan c₀ hLoad0)
  obtain ⟨hF16, hC16, hR16⟩ := hD.lift (fuel := T + 12) ⟨hF12, hC12⟩
  exact ⟨⟨c_w0, hLoadW, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, by omega, by omega, h.2.2.2.1, h.2.2.2.2⟩) hF16⟩,
    fun _ hLw' => by rw [hLoadW] at hLw'; injection hLw' with hEq; subst hEq; exact hC16,
    fun P hPSub hPLen => wrap_evalRAMPhase_honest_finish hLoadW hLoad0
      (congrArg (simulateQ (restrictAnsPred (spec := spec) P)) hR16) (hEq12 P hPSub) hPLen⟩

end ExecutionSemantics

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap
