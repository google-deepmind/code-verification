/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Nav -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTable -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc

/-!
# Response-Clamped Two-Stage `KemShCr` Transducer Core & `SnapAgree` Lockstep Simulation (`ClampRespBase`)

Untrusted, proof-side only (`std3` axioms only, `0 sorry`). Core §§1–3 backing `ClampResp.lean`:
1. **§1. Deterministic Response-Clamp Transformation:** `clampPrefix`, `clampBody`, `clampEpilogue`,
   `clampPhase`, and `clampShcrTransducer`, modifying only `{regC, regT, rZ}` (overwritten by
   `desPrologueN` on instructions 0–3 of every subsequent non-init phase) and `mem[capAddr]`.
2. **§2. Tight `2 ^ 27` `RawStats2`, Program Bits, and Shifted Time Bounds.**
3. **§3. Shadow-Snapshot `SnapAgree` Lockstep `CoupPure` Simulation** (`plainPhase_agree_coup`,
   `clampPhase_agree_coup_query`, `clampPhase_agree_coup_resume`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow TwoStageRAMTransducer GameWireCodec
  natFieldBits packBits ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramRunPhase
  ramRunWithin ramStep ramStepWithin ramWireMax stepFuel unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (KeyIndQuery KeyIndResponse QueryBudget Setup primQueryBudget)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhDescH pqxdhTimeH)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (hybridShcrAnsBudget
  hybridShcrAnsBudget_ge_1024 keyIndQuery_hybridMasks)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideBits_le wideSum wideSum_cons)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rZ)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawKeyInd (keyInd_shcr_rawStats)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats2 countHalt countHalt_append
  countMacro countMacro_append countQuery countQuery_append linkProg12_ramProgramBits_le_tight)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_hw0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTSplit_2stage_le_ramTimeSplit pqCanonTUnif pqCanonTUnif_2stage_le_ramTime)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedSide)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (unpackWords_getElem unpackWords_length
  wordsFor_le_self writeWords_cons writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (mkPrimLink2Params)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure Link2Params linkProg1 linkProg2)

/-! ## §1. Deterministic Response-Clamp Phase Transformation -/

/-- The 3 scratch registers used by `clampPrefix` / `clampBody` / `clampEpilogue`, chosen to match
`desPrologueN` (`regC = 4`, `regT = 5`, `rZ = 8`), so every subsequent non-init phase overwrites
all 3 before reading them! -/
@[expose] def rT1 : Fin numRegs := regC
@[expose] def rT2 : Fin numRegs := regT
@[expose] def rT3 : Fin numRegs := rZ

/-- Deterministic 15-instruction prefix (empty for `resumeP`) inspecting `mem[1]` via the
prefix-free 8-bit masks (`w0 &&& 63 = 13` for `.genSPK`, `w0 &&& 253 = 53` for `.initiate*`) and
storing the per-query output-bit cap into `mem[capAddr]`. Modifies only `{rT1, rT2, rT3}` and
`mem[capAddr]`. -/
@[expose] def clampPrefix (capAddr : ℕ) (isPre isResume : Bool) : RAMProgram numRegs :=
  if isResume then []
  else
    let cSmall := if isPre then 2 ^ 10 + 1 else 2 ^ 10
    let cLarge := if isPre then 2 ^ 15 + 1 else 2 ^ 15
    [ .const rT2 1
    , .load rT1 rT2
    , .const rT2 63
    , .bin .and rT3 rT1 rT2
    , .const rT2 13
    , .branch (.eq rT3 rT2) 12
    , .const rT2 253
    , .bin .and rT3 rT1 rT2
    , .const rT2 53
    , .branch (.eq rT3 rT2) 12
    , .const rT1 cSmall
    , .jump 13
    , .const rT1 cLarge
    , .const rT2 capAddr
    , .store rT2 rT1 ]

/-- Expanded instruction length under `clampBody` (`4` for `.halt`, `1` otherwise). -/
@[expose] def clampInstrLen : RAMInstr numRegs → ℕ
  | .halt _ _ => 4
  | _ => 1

/-- Relocated PC inside `clampPhase` corresponding to PC `t` of `p`. -/
@[expose] def clampOffAux (pfxLen : ℕ) (p : RAMProgram numRegs) (t : ℕ) : ℕ :=
  pfxLen + ((p.take t).map clampInstrLen).sum

/-- Relocated jump/branch target: in-bounds PCs map to `clampOffAux`, out-of-bounds PCs map past
the end of `clampPhase` (`clampPC + 100`). -/
@[expose] def clampTarget (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) (t : ℕ) : ℕ :=
  if t < p.length then clampOffAux pfxLen p t else clampPC + 100

/-- Per-instruction expansion for `clampBody`: replaces `.halt ptr len` with a 4-instruction
register-safe move into `(rT1, rT2)` modifying ONLY `{rT1, rT2, rT3}`, followed by `.jump clampPC`. -/
@[expose] def clampInstr (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) :
    RAMInstr numRegs → RAMProgram numRegs
  | .halt ptr len =>
      if len == rT3 then
        [.copy rT1 ptr, .copy rT2 len, .copy rT1 rT1, .jump clampPC]
      else
        [.copy rT3 ptr, .copy rT2 len, .copy rT1 rT3, .jump clampPC]
  | .jump t => [.jump (clampTarget pfxLen clampPC p t)]
  | .branch c t => [.branch c (clampTarget pfxLen clampPC p t)]
  | i => [i]

/-- Relocated body of `p` redirecting every `.halt` to `clampPC`. -/
@[expose] def clampBody (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) : RAMProgram numRegs :=
  (p.map (clampInstr pfxLen clampPC p)).flatten

/-- Deterministic epilogue at PC `clampPC`: receives `(ptr, len)` in `(rT1, rT2)`, modifies ONLY
`{rT1, rT2, rT3}` and `mem[capAddr]`, halts unchanged whenever `rT2 ≤ capVal` (or on a `handlePreP`
pause output whose bit 0 is `1`), and otherwise stores `0` at `mem[capAddr]` and halts with
`(capAddr, 2)` (`[false, false]`) or `(capAddr, 3)` (`[false, false, false]`). -/
@[expose] def clampEpilogue (capAddr clampPC : ℕ) (isPre isResume : Bool) : RAMProgram numRegs :=
  if isResume then
    [ .const rT3 (2 ^ 15)
    , .branch (.lt rT3 rT2) (clampPC + 3)
    , .halt rT1 rT2
    , .const rT1 capAddr
    , .const rT3 0
    , .store rT1 rT3
    , .const rT2 2
    , .halt rT1 rT2 ]
  else if isPre then
    [ .const rT3 capAddr
    , .load rT3 rT3
    , .branch (.lt rT3 rT2) (clampPC + 4)
    , .halt rT1 rT2
    , .const rT3 capAddr
    , .store rT3 rT2
    , .load rT3 rT1
    , .const rT2 1
    , .bin .and rT3 rT3 rT2
    , .branch (.eq rT3 rT2) (clampPC + 15)
    , .const rT1 capAddr
    , .const rT3 0
    , .store rT1 rT3
    , .const rT2 3
    , .halt rT1 rT2
    , .const rT3 capAddr
    , .load rT2 rT3
    , .halt rT1 rT2 ]
  else
    [ .const rT3 capAddr
    , .load rT3 rT3
    , .branch (.lt rT3 rT2) (clampPC + 4)
    , .halt rT1 rT2
    , .const rT1 capAddr
    , .const rT3 0
    , .store rT1 rT3
    , .const rT2 2
    , .halt rT1 rT2 ]

/-- Full clamped phase program `clampPrefix ++ clampBody ++ clampEpilogue`. -/
@[expose] def clampPhase (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    RAMProgram numRegs :=
  let pfx := clampPrefix capAddr isPre isResume
  let clampPC := clampOffAux pfx.length p p.length
  pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume

/-- Clamped 2-stage `KemShCr` transducer wrapping `handlePreP`, `resumeP`, and `handlePostP` of
`R` (assumed to have `R.r = numRegs` via `hR`) and adding `+ 40` phase fuel to each wrapped phase. -/
@[expose] def clampShcrTransducer (capAddr : ℕ) (R : TwoStageRAMTransducer) (hR : R.r = numRegs) :
    TwoStageRAMTransducer where
  r := numRegs
  initP := hR ▸ R.initP
  handlePreP := clampPhase capAddr true false (hR ▸ R.handlePreP)
  chDoneP := hR ▸ R.chDoneP
  resumeP := clampPhase capAddr false true (hR ▸ R.resumeP)
  handlePostP := clampPhase capAddr false false (hR ▸ R.handlePostP)
  finishP := hR ▸ R.finishP
  tInit := R.tInit
  tPre := R.tPre + 40
  tCD := R.tCD
  tRes := R.tRes + 40
  tPost := R.tPost + 40
  tFin := R.tFin
  tPreK := R.tPreK.map (· + 40)
  tPostK := R.tPostK.map (· + 40)

theorem castProg_field_eq {R₁ R₂ : TwoStageRAMTransducer} (h : R₁ = R₂)
    (h1 : R₁.r = numRegs) (h2 : R₂.r = numRegs)
    (f : (T : TwoStageRAMTransducer) → RAMProgram T.r) :
    (h1 ▸ f R₁ : RAMProgram numRegs) = (h2 ▸ f R₂ : RAMProgram numRegs) := by
  subst h; rfl

/-! ### Structural & Size Lemmas for `clampPhase` -/

private theorem sum_map_clampInstrLen (q : RAMProgram numRegs) :
    (q.map clampInstrLen).sum = q.length + 3 * countHalt q := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      cases hd <;> simp only [List.map_cons, List.sum_cons, clampInstrLen, List.length_cons,
        countHalt, ih] <;> omega

private theorem clampInstr_length (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) (i : RAMInstr numRegs) :
    (clampInstr pfxLen clampPC p i).length = clampInstrLen i := by
  cases i with
  | halt ptr len => dsimp only [clampInstr, clampInstrLen]; split_ifs <;> rfl
  | _ => rfl

private theorem clampBody_length_gen (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    ((q.map (clampInstr pfxLen clampPC p)).flatten).length = q.length + 3 * countHalt q := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, clampInstr_length, ih]
      cases hd <;> simp only [clampInstrLen, List.length_cons, countHalt] <;> omega

private theorem clampBody_length (pfxLen clampPC : ℕ) (p : RAMProgram numRegs) :
    (clampBody pfxLen clampPC p).length = p.length + 3 * countHalt p :=
  clampBody_length_gen pfxLen clampPC p p

private theorem clampOffAux_end (pfxLen : ℕ) (p : RAMProgram numRegs) :
    clampOffAux pfxLen p p.length = pfxLen + p.length + 3 * countHalt p := by
  unfold clampOffAux
  rw [List.take_length, sum_map_clampInstrLen]
  omega

private theorem clampOffAux_le_end (pfxLen : ℕ) (p : RAMProgram numRegs) (t : ℕ) :
    clampOffAux pfxLen p t ≤ clampOffAux pfxLen p p.length := by
  unfold clampOffAux
  have h2 : ∀ (q : RAMProgram numRegs) (k : ℕ),
      ((q.take k).map clampInstrLen).sum ≤ (q.map clampInstrLen).sum := by
    intro q; induction q with
    | nil => intro _; simp
    | cons hd tl ih =>
        intro k; cases k with
        | zero => simp
        | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih k; omega
  rw [List.take_length]; have := h2 p t; omega

private theorem clampOffAux_succ (pfxLen : ℕ) (p : RAMProgram numRegs) {t : ℕ} (ht : t < p.length) :
    clampOffAux pfxLen p (t + 1) = clampOffAux pfxLen p t + clampInstrLen p[t] := by
  unfold clampOffAux
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

private theorem clampPhase_length (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    (clampPhase capAddr isPre isResume p).length =
      (clampPrefix capAddr isPre isResume).length + p.length + 3 * countHalt p +
        (clampEpilogue capAddr (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length)
          isPre isResume).length := by
  unfold clampPhase
  simp only [List.length_append, clampBody_length]
  omega

private theorem clampBody_countQuery (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    countQuery ((q.map (clampInstr pfxLen clampPC p)).flatten) = countQuery q := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons, countQuery_append, ih]
      cases hd with
      | halt ptr len => dsimp only [clampInstr]; split_ifs <;> simp [countQuery]
      | _ => simp [clampInstr, countQuery]; try omega

private theorem clampBody_countHalt (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    countHalt ((q.map (clampInstr pfxLen clampPC p)).flatten) = 0 := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons, countHalt_append, ih]
      cases hd with
      | halt ptr len => dsimp only [clampInstr]; split_ifs <;> simp [countHalt]
      | _ => simp [clampInstr, countHalt]

private theorem clampBody_countMacro (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs) :
    countMacro ((q.map (clampInstr pfxLen clampPC p)).flatten) = countMacro q := by
  induction q with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons, countMacro_append, ih]
      cases hd with
      | halt ptr len => dsimp only [clampInstr]; split_ifs <;> simp [countMacro]
      | _ => simp [clampInstr, countMacro]; try omega

private theorem wideSum_append {r : ℕ} (N : ℕ) (p q : RAMProgram r) :
    wideSum N (p ++ q) = wideSum N p + wideSum N q := by
  induction p with
  | nil => simp [wideSum]
  | cons hd tl ih => simp only [List.cons_append, wideSum_cons, ih]; omega

private theorem wideBits_of_fmax_le {r N : ℕ} {i : RAMInstr r} (h : fmax i ≤ N) :
    wideBits N i = 0 := by
  unfold wideBits; simp [Nat.not_lt.2 h]

private theorem wideSum_clampBody_le (pfxLen clampPC : ℕ) (p q : RAMProgram numRegs)
    (hPC : clampPC + 100 ≤ 2 ^ 20)
    (hEnd : clampOffAux pfxLen p p.length ≤ clampPC) :
    wideSum (2 ^ 20) ((q.map (clampInstr pfxLen clampPC p)).flatten) ≤ wideSum (2 ^ 20) q := by
  have hTgt : ∀ t, clampTarget pfxLen clampPC p t ≤ 2 ^ 20 := fun t => by
    unfold clampTarget; split_ifs
    · exact le_trans (clampOffAux_le_end pfxLen p t) (by omega)
    · omega
  have hCopy : ∀ a b : Fin numRegs, wideBits (2 ^ 20) (.copy a b : RAMInstr numRegs) = 0 :=
    fun a b => wideBits_of_fmax_le (by dsimp [fmax]; have := a.isLt; have := b.isLt; unfold numRegs at *; omega)
  have hJmpPC : wideBits (2 ^ 20) (.jump clampPC : RAMInstr numRegs) = 0 :=
    wideBits_of_fmax_le (by dsimp [fmax]; omega)
  induction q with
  | nil => simp [wideSum]
  | cons hd tl ih =>
      simp only [List.map_cons, List.flatten_cons, wideSum_append, wideSum_cons]
      cases hd with
      | halt ptr len =>
          have h0 : wideSum (2 ^ 20) (clampInstr pfxLen clampPC p (.halt ptr len)) = 0 := by
            dsimp only [clampInstr]; split_ifs <;> (simp only [wideSum_cons, hCopy, hJmpPC]; rfl)
          omega
      | jump t =>
          have h0 : wideBits (2 ^ 20) (.jump (clampTarget pfxLen clampPC p t) : RAMInstr numRegs) = 0 :=
            wideBits_of_fmax_le (by dsimp [fmax]; exact hTgt t)
          have h1 : wideSum (2 ^ 20) (clampInstr pfxLen clampPC p (.jump t)) = 0 := by
            simp only [clampInstr, wideSum_cons, h0]; rfl
          omega
      | branch c t =>
          have h0 : wideBits (2 ^ 20) (.branch c (clampTarget pfxLen clampPC p t) : RAMInstr numRegs) = 0 := by
            refine wideBits_of_fmax_le ?_
            cases c with
            | eq i j | lt i j =>
                dsimp [fmax]; have := i.isLt; have := j.isLt; have := hTgt t; unfold numRegs at *; omega
          have h1 : wideSum (2 ^ 20) (clampInstr pfxLen clampPC p (.branch c t)) = 0 := by
            simp only [clampInstr, wideSum_cons, h0]; rfl
          omega
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ =>
          have h1 : ∀ i : RAMInstr numRegs, wideSum (2 ^ 20) [i] = wideBits (2 ^ 20) i := fun i => by
            simp [wideSum]
          dsimp only [clampInstr]; rw [h1]; omega

private theorem wideBits_const_capAddr_le {capAddr : ℕ} (hCap : capAddr < 2 ^ 192) (r : Fin numRegs) :
    wideBits (2 ^ 20) (.const r capAddr : RAMInstr numRegs) ≤ 386 := by
  refine le_trans (wideBits_le _ _) ?_
  have hlt : fmax (.const r capAddr : RAMInstr numRegs) < 2 ^ 192 := by
    dsimp [fmax]; have := r.isLt; unfold numRegs at *; omega
  exact le_trans (natFieldBits_le_of_lt_pow hlt) (by decide)

private theorem wideSum_clampPrefix_le {capAddr : ℕ} (hCap : capAddr < 2 ^ 192)
    (isPre : Bool) :
    wideSum (2 ^ 20) (clampPrefix capAddr isPre false) ≤ 386 := by
  have hCapBits := wideBits_const_capAddr_le hCap rT2
  cases isPre <;>
    (dsimp only [clampPrefix]
     simp only [Bool.false_eq_true, ↓reduceIte, wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
     generalize wideBits (2 ^ 20) (.const rT2 capAddr) = capB at hCapBits ⊢
     repeat rw [wideBits_of_fmax_le (by decide)]
     omega)

private theorem wideSum_clampEpilogue_le {capAddr clampPC : ℕ} (hCap : capAddr < 2 ^ 192)
    (hPC : clampPC + 100 ≤ 2 ^ 20) (isPre isResume : Bool) :
    wideSum (2 ^ 20) (clampEpilogue capAddr clampPC isPre isResume) ≤
      if isResume then 386 else if isPre then 1544 else 772 := by
  have hCap1 := wideBits_const_capAddr_le hCap rT1
  have hCap3 := wideBits_const_capAddr_le hCap rT3
  cases isResume
  · cases isPre
    · dsimp only [clampEpilogue]
      simp only [Bool.false_eq_true, ↓reduceIte, wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      generalize wideBits (2 ^ 20) (.const rT1 capAddr) = c1 at hCap1 ⊢
      generalize wideBits (2 ^ 20) (.const rT3 capAddr) = c3 at hCap3 ⊢
      repeat rw [wideBits_of_fmax_le (by dsimp [fmax, rT1, rT2, rT3, regC, regT, rZ]; omega)]
      omega
    · dsimp only [clampEpilogue]
      simp only [Bool.false_eq_true, ↓reduceIte, wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      generalize wideBits (2 ^ 20) (.const rT1 capAddr) = c1 at hCap1 ⊢
      generalize wideBits (2 ^ 20) (.const rT3 capAddr) = c3 at hCap3 ⊢
      repeat rw [wideBits_of_fmax_le (by dsimp [fmax, rT1, rT2, rT3, regC, regT, rZ]; omega)]
      omega
  · dsimp only [clampEpilogue]
    simp only [↓reduceIte, wideSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    generalize wideBits (2 ^ 20) (.const rT1 capAddr) = c1 at hCap1 ⊢
    repeat rw [wideBits_of_fmax_le (by dsimp [fmax, rT1, rT2, rT3, regC, regT, rZ]; omega)]
    omega

private theorem clampPhase_counts (capAddr : ℕ) (isPre isResume : Bool) (p : RAMProgram numRegs) :
    countQuery (clampPhase capAddr isPre isResume p) = countQuery p ∧
    countHalt (clampPhase capAddr isPre isResume p) = (if isResume then 2 else if isPre then 3 else 2) ∧
    countMacro (clampPhase capAddr isPre isResume p) = countMacro p := by
  unfold clampPhase clampBody; dsimp only
  rw [countQuery_append, countQuery_append, countHalt_append, countHalt_append,
    countMacro_append, countMacro_append,
    clampBody_countQuery, clampBody_countHalt, clampBody_countMacro]
  cases isResume <;> cases isPre <;>
    simp [clampPrefix, clampEpilogue, countQuery, countHalt, countMacro]

/-! ## §2. Tight `2 ^ 27` `RawStats2`, Program Bits, and Shifted Time Bounds -/

theorem clampShcr_rawStats2_gen {capAddr : ℕ} (hCap : capAddr < 2 ^ 192)
    (R : TwoStageRAMTransducer) (hR : R.r = numRegs)
    (hRaw0 : RawStats2 (2 ^ 20) 14501 457001 12101 64001 408001 16001 42200000 172 168 175 171 0 R) :
    RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0
      (clampShcrTransducer capAddr R hR) := by
  cases R with
  | mk r initP handlePreP chDoneP resumeP handlePostP finishP tInit tPre tCD tRes tPost tFin tPreK tPostK =>
      dsimp only at hR hRaw0 ⊢
      subst hR
      obtain ⟨-, hL1, hL2, hL3, hL4, hL5, hL6, hW, hQ1, hQ2, hH1, hH2, hM⟩ := hRaw0
      dsimp only at hL1 hL2 hL3 hL4 hL5 hL6 hW hQ1 hQ2 hH1 hH2 hM
      have hPCPre : clampOffAux (clampPrefix capAddr true false).length handlePreP handlePreP.length + 100 ≤ 2 ^ 20 := by
        rw [clampOffAux_end]; dsimp [clampPrefix]; omega
      have hPCRes : clampOffAux (clampPrefix capAddr false true).length resumeP resumeP.length + 100 ≤ 2 ^ 20 := by
        rw [clampOffAux_end]; dsimp [clampPrefix]; omega
      have hPCPost : clampOffAux (clampPrefix capAddr false false).length handlePostP handlePostP.length + 100 ≤ 2 ^ 20 := by
        rw [clampOffAux_end]; dsimp [clampPrefix]; omega
      obtain ⟨hQPre, hHPre, hMPre⟩ := clampPhase_counts capAddr true false handlePreP
      obtain ⟨hQRes, hHRes, hMRes⟩ := clampPhase_counts capAddr false true resumeP
      obtain ⟨hQPost, hHPost, hMPost⟩ := clampPhase_counts capAddr false false handlePostP
      have hWPre : wideSum (2 ^ 20) (clampPhase capAddr true false handlePreP) ≤ wideSum (2 ^ 20) handlePreP + 1930 := by
        unfold clampPhase clampBody; dsimp only; simp only [wideSum_append]
        have h1 := wideSum_clampPrefix_le hCap true
        have h2 := wideSum_clampBody_le _ _ handlePreP handlePreP hPCPre le_rfl
        have h3 := wideSum_clampEpilogue_le hCap hPCPre true false
        simp only [Bool.false_eq_true, ↓reduceIte] at h3
        omega
      have hWRes : wideSum (2 ^ 20) (clampPhase capAddr false true resumeP) ≤ wideSum (2 ^ 20) resumeP + 386 := by
        unfold clampPhase clampBody; dsimp only; simp only [wideSum_append]
        have hP0 : wideSum (2 ^ 20) (clampPrefix capAddr false true) = 0 := by simp [clampPrefix, wideSum]
        have h2 := wideSum_clampBody_le _ _ resumeP resumeP hPCRes le_rfl
        have h3 := wideSum_clampEpilogue_le hCap hPCRes false true
        simp only [↓reduceIte] at h3
        omega
      have hWPost : wideSum (2 ^ 20) (clampPhase capAddr false false handlePostP) ≤ wideSum (2 ^ 20) handlePostP + 1158 := by
        unfold clampPhase clampBody; dsimp only; simp only [wideSum_append]
        have h1 := wideSum_clampPrefix_le hCap false
        have h2 := wideSum_clampBody_le _ _ handlePostP handlePostP hPCPost le_rfl
        have h3 := wideSum_clampEpilogue_le hCap hPCPost false false
        simp only [Bool.false_eq_true, ↓reduceIte] at h3
        omega
      refine ⟨rfl, hL1, ?_, hL3, ?_, ?_, hL6, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [clampShcrTransducer]; rw [clampPhase_length]; dsimp [clampPrefix, clampEpilogue]; omega
      · dsimp only [clampShcrTransducer]; rw [clampPhase_length]; dsimp [clampPrefix, clampEpilogue]; omega
      · dsimp only [clampShcrTransducer]; rw [clampPhase_length]; dsimp [clampPrefix, clampEpilogue]; omega
      · dsimp only [clampShcrTransducer]; omega
      · dsimp only [clampShcrTransducer]; rw [hQPre]; exact hQ1
      · dsimp only [clampShcrTransducer]; rw [hQRes, hQPost]; exact hQ2
      · dsimp only [clampShcrTransducer]; rw [hHPre]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · dsimp only [clampShcrTransducer]; rw [hHRes, hHPost]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · dsimp only [clampShcrTransducer]; rw [hMPre, hMRes, hMPost]; exact hM

theorem clampShcr_rawStats2 {S : Setup} {b : QueryBudget} {w n capAddr : ℕ}
    (hs : UnboundedSide S b w n) (hCap : capAddr < 2 ^ 192) :
    let R := (canonKeyIndHeadlineRedsT S b w n).shcr
    have hR : R.r = numRegs := by
      dsimp only [R]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]; rfl
    RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0
      (clampShcrTransducer capAddr R hR) := by
  intro R hR
  have hRaw0 := keyInd_shcr_rawStats hs (canonKeyIndHeadlineFuels S b n)
  have hReq : R = (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT.keyIndPqMFRedsTOf
      S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).shcr := by
    dsimp only [R]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  rw [← hReq] at hRaw0
  exact clampShcr_rawStats2_gen hCap R hR hRaw0

theorem ramWidthOK_mul_lt_local {w T nIO : ℕ} (hOK : RAMWidthOK w T nIO) :
    (T + nIO + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at hOK
  exact Nat.lt_pow_of_log_lt (by decide) (by omega)

private theorem max_cInstr_mono_loc {a b c : ℕ} (h : a ≤ b) :
    max (max 76 (18 + a)) c ≤ max (max 76 (18 + b)) c := by omega

/-- Tight 2-stage program-description bound directly from `RawStats2`. -/
theorem mkPrimLink2Params_desc_le_tight_local
    {S : Setup} {D_tight D_A w n nIO T_A : ℕ} {b : QueryBudget} {r_A : ℕ} {p_A : RAMProgram r_A}
    {dAOut : Bool} {dAnsBits dChBits dOutBits : List Bool} {R : TwoStageRAMTransducer}
    {N₀ nfbN₀ K_pc1 K_pc2 L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 : ℕ}
    (hRaw : RawStats2 N₀ L1 L2 L3 L4 L5 L6 W_sum Q1 Q2 H1 H2 0 R)
    (hN₀ : 15 ≤ N₀) (hnfb : natFieldBits N₀ ≤ nfbN₀) (hK1 : K_pc1 ≤ 47) (hK2 : K_pc2 ≤ 47)
    (hS1 : 2 * (L1 + L2 + L3) + 32 * Q1 + 3 * H1 + 400 < 2 ^ K_pc1)
    (hS2 : 2 * (L4 + L5 + L6) + 32 * Q2 + 3 * H2 + 400 < 2 ^ K_pc2)
    (hDTight : max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc1 + 2)) * (L1 + L2 + L3) +
        max (max 76 (18 + nfbN₀)) (33 + (2 * K_pc2 + 2)) * (L4 + L5 + L6) + W_sum +
        (1500 + 2 * 192 + 15 * (2 * K_pc1 + 2)) * Q1 +
        (1500 + 2 * 192 + 15 * (2 * K_pc2 + 2)) * Q2 +
        (140 + 2 * (2 * K_pc1 + 2)) * H1 + (140 + 2 * (2 * K_pc2 + 2)) * H2 ≤ D_tight)
    (hw : RAMWordWindow w) (hnMax : n ≤ ramWireMax)
    (hnIO : nIO ≤ max (n + 2 ^ 18) (2 ^ 20))
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A nIO) nIO) (hDA : Fits w D_A)
    (hBitsA : ramProgramBits p_A + (BitCodec.encode dAOut).length ≤ D_A)
    (hDef : dChBits.length ≤ 64 ∧ dOutBits.length ≤ 64 ∧ dAnsBits.length ≤ 64) :
    let P_lk := mkPrimLink2Params w n nIO b.q_total (primQueryBudget S b)
      dAOut dAnsBits dChBits dOutBits
    ramProgramBits (linkProg1 P_lk R p_A) + ramProgramBits (linkProg2 P_lk R p_A) +
      dChBits.length + dOutBits.length ≤ pqxdhDescH D_tight D_A := by
  intro P_lk
  obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hABits : ramProgramBits p_A < 2 ^ 192 := by unfold Fits at hDA; omega
  have hW_lt := ramWidthOK_mul_lt_local hOK
  have hQ_lt : b.q_total < 2 ^ 192 := by
    have hLO : b.q_total ≤ pqxdhAddrBudget S b T_A nIO := by
      unfold pqxdhAddrBudget pqxdhTimeH _root_.MainSecurity.linkOverhead; dsimp only
      have : b.q_total ≤ (b.q_total + 1) * (nIO + 1) := by nlinarith
      clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits; omega
    have : 16 * pqxdhAddrBudget S b T_A nIO < 2 ^ w := by nlinarith
    exact lt_of_lt_of_le (by clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits; omega) hPowW
  have hnIO32 : nIO ≤ 2 ^ 21 := le_trans hnIO (Nat.max_le.2
    ⟨Nat.le_trans (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) _) (by decide), by decide⟩)
  have hBS2 : 2 ≤ P_lk.bankSize :=
    le_trans (by decide : 2 ≤ 2 ^ 60) (Nat.pow_le_pow_right (by decide) (by omega))
  have hBankLt : 2 ^ (w - 4) ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSaveLe : P_lk.saveWords ≤ nIO + 3 := by
    have := wordsFor_le_self w nIO; dsimp [P_lk, mkPrimLink2Params, Link2Params.saveWords]; omega
  have hMem192 : P_lk.memTop < 2 ^ 192 := by
    dsimp [P_lk, mkPrimLink2Params, Link2Params.memTop, Link2Params.abortOutBase,
      Link2Params.saveBase, Link2Params.x2SaveBase, Link2Params.bSaveBase,
      Link2Params.qSaveBase, Link2Params.ioOutBase, Link2Params.bankBase] at hSaveLe ⊢
    clear hRaw hDTight hS1 hS2 hK1 hK2 hN₀ hnfb hPowW hW_lt hABits hQ_lt; omega
  have hL1 := hRaw.len1_le; have hL2 := hRaw.len2_le; have hL3 := hRaw.len3_le
  have hL4 := hRaw.len4_le; have hL5 := hRaw.len5_le; have hL6 := hRaw.len6_le
  have hW := hRaw.wide_le; have hQ1 := hRaw.qrys1_le; have hQ2 := hRaw.qrys2_le
  have hH1 := hRaw.hlts1_le; have hH2 := hRaw.hlts2_le; have hM := hRaw.macs_le
  have hCore := linkProg12_ramProgramBits_le_tight P_lk R p_A N₀ K_pc1 K_pc2 hN₀ hK1 hK2
    hRaw.r_eq hw64 hw192 hBS2 hMem192 (lt_of_le_of_lt hnIO32 (by decide))
    (lt_of_le_of_lt (Nat.add_le_add_right (show n ≤ 2 ^ 20 from hnMax) 1) (by decide))
    hQ_lt hQ_lt hDef hABits
    (by clear hDTight hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
    (by clear hDTight hPowW hW_lt hMem192 hQ_lt hBankLt hABits; omega)
  dsimp only [P_lk, mkPrimLink2Params] at hCore
  have hM1 := Nat.mul_le_mul (max_cInstr_mono_loc hnfb (c := 33 + (2 * K_pc1 + 2)))
    (show R.initP.length + R.handlePreP.length + R.chDoneP.length ≤ L1 + L2 + L3 by omega)
  have hM2 := Nat.mul_le_mul (max_cInstr_mono_loc hnfb (c := 33 + (2 * K_pc2 + 2)))
    (show R.resumeP.length + R.handlePostP.length + R.finishP.length ≤ L4 + L5 + L6 by omega)
  have hMQ1 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * K_pc1 + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc1 + 2) by omega) hQ1
  have hMQ2 := Nat.mul_le_mul (show 1500 + 2 * w + 15 * (2 * K_pc2 + 2) ≤ 1500 + 2 * 192 + 15 * (2 * K_pc2 + 2) by omega) hQ2
  have hMH1 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc1 + 2)) hH1
  have hMH2 := Nat.mul_le_mul_left (140 + 2 * (2 * K_pc2 + 2)) hH2
  have hMac0 : (60 + natFieldBits N₀) *
      (countMacro R.initP + countMacro R.handlePreP +
        countMacro R.chDoneP + countMacro R.resumeP +
        countMacro R.handlePostP + countMacro R.finishP) = 0 := by
    rw [Nat.eq_zero_of_le_zero hM, Nat.mul_zero]
  have hBA : 1024 * ramProgramBits p_A ≤ ramLinkFactor * D_A := by
    unfold ramLinkFactor; exact Nat.mul_le_mul_left 1024 (le_trans (Nat.le_add_right _ _) hBitsA)
  unfold pqxdhDescH _root_.MainSecurity.ramComposeD; dsimp only [P_lk, mkPrimLink2Params]
  clear hPowW hW_lt hQ_lt hBankLt hMem192 hABits hS1 hS2 hK1 hK2 hN₀ hnfb hBS2 hSaveLe hDef; omega

theorem pqCanonTUnif_shift_le_ramTime (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 + 10 ≤ nIO) :
    2 * (pqCanonTUnif S b nIO + 80 * (b.q_total + 1)) +
        16 * (pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTime S b nIO := by
  have h0 := pqCanonTUnif_2stage_le_ramTime S b q_off (nIO := nIO - 10) (by omega)
  have hTU : pqCanonTUnif S b nIO = pqCanonTUnif S b (nIO - 10) + 5000 * (b.q_total + 1) := by
    unfold pqCanonTUnif
    have h1 : (b.q_total + 1) * (nIO + 1) = (b.q_total + 1) * (nIO - 10 + 1) + 10 * (b.q_total + 1) := by
      have : nIO + 1 = (nIO - 10 + 1) + 10 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (b.q_total + 1) 10]
    omega
  have hRT : pqxdhRAMTime S b nIO = pqxdhRAMTime S b (nIO - 10) + 10240 * (b.q_total + 1) := by
    unfold pqxdhRAMTime _root_.MainSecurity.RAMBound.ramTime
      _root_.MainSecurity.RAMBound.ramQueryIOK
    have h1 : (b.q_total + 1) * (nIO + 1) = (b.q_total + 1) * (nIO - 10 + 1) + 10 * (b.q_total + 1) := by
      have : nIO + 1 = (nIO - 10 + 1) + 10 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (b.q_total + 1) 10]
    omega
  omega

theorem pqCanonTSplit_shift_le_ramTimeSplit (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 + 10 ≤ nIO) {counts : Fin 2 → ℕ}
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total) :
    2 * (pqCanonTSplit S b q_off nIO + 80 * (b.q_total + 1)) +
        16 * (pqCanonQFix S b q_off +
          counts 0 * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 0) +
          counts 1 * max (pqCanonQKind S b q_off 1) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off + pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO := by
  have h0 := pqCanonTSplit_2stage_le_ramTimeSplit S b q_off (nIO := nIO - 10) (by omega) hc0 hc1
  have hTS : pqCanonTSplit S b q_off nIO = pqCanonTSplit S b q_off (nIO - 10) + 5000 * (b.q_total + 1) := by
    unfold pqCanonTSplit
    have h1 : (b.q_total + 1) * (nIO + 1) = (b.q_total + 1) * (nIO - 10 + 1) + 10 * (b.q_total + 1) := by
      have : nIO + 1 = (nIO - 10 + 1) + 10 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (b.q_total + 1) 10]
    omega
  have hRT : pqxdhRAMTimeSplit S b q_off nIO =
      pqxdhRAMTimeSplit S b q_off (nIO - 10) + 10240 * (b.q_total + 1) := by
    unfold pqxdhRAMTimeSplit _root_.MainSecurity.RAMBound.ramTime
      _root_.MainSecurity.RAMBound.ramQueryIOK
    have h1 : (b.q_total + 1) * (nIO + 1) = (b.q_total + 1) * (nIO - 10 + 1) + 10 * (b.q_total + 1) := by
      have : nIO + 1 = (nIO - 10 + 1) + 10 := by omega
      rw [this, Nat.mul_add, Nat.mul_comm (b.q_total + 1) 10]
    omega
  omega

theorem stepFuel_add_40 {ιG : Type} {G : OracleSpec ιG}
    (w tStep : ℕ) (tStepK : List ℕ) (game : GameWireCodec G) (t : G.Domain) :
    stepFuel w (tStep + 40) (tStepK.map (· + 40)) game t =
      stepFuel w tStep tStepK game t + 40 := by
  unfold stepFuel
  cases tStepK with
  | nil => rfl
  | cons a tl =>
      simp only [List.map_cons]
      have hGet : ((a + 40) :: tl.map (· + 40)).getD (game.kind t) (tStep + 40) =
          (a :: tl).getD (game.kind t) tStep + 40 := by
        have : ∀ (l : List ℕ) (k : ℕ), (l.map (· + 40)).getD k (tStep + 40) = l.getD k tStep + 40 := by
          intro l; induction l with
          | nil => intro _; simp
          | cons x xs _ => intro k; cases k <;> simp
        exact this (a :: tl) (game.kind t)
      rw [hGet]; omega

/-! ## §3. Shadow-Snapshot `SnapAgree` Lockstep `CoupPure` Simulation -/

/-- Snapshot agreement invariant between the clamped machine (`s_c`) and the unmodified shadow
machine (`s_o`): identical on all registers outside `{rT1, rT2, rT3}`, identical on all memory
below `capAddr`, and `s_c.touched ⊆ [0, capAddr + 1)`. -/
@[expose] def SnapAgree (capAddr : ℕ) (s_c s_o : RAMSnapshot numRegs) : Prop :=
  (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → s_c.data.regs r = s_o.data.regs r) ∧
  (∀ a < capAddr, s_c.data.mem a = s_o.data.mem a) ∧
  (∀ a ∈ s_c.touched, a < capAddr + 1)

theorem snapAgree_refl {capAddr : ℕ} {s : RAMSnapshot numRegs}
    (hT : ∀ a ∈ s.touched, a < capAddr) : SnapAgree capAddr s s :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun a ha => Nat.lt_succ_of_lt (hT a ha)⟩

/-- Every non-init compiled phase of `arm2T` starts with `desPrologueN`
(`[.const rT1 1, .const rT2 0, .load rT2 rT2, .const rT3 0]`), which overwrites all three
clamping scratch registers `{rT1, rT2, rT3}` before reading them. -/
@[expose] def HasDesPrologue (p : RAMProgram numRegs) : Prop :=
  p[0]? = some (.const rT1 1) ∧
  p[1]? = some (.const rT2 0) ∧
  p[2]? = some (.load rT2 rT2) ∧
  p[3]? = some (.const rT3 0)

theorem kiShcr_arm2T_hasDesPrologue (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) :
    let hw0 := kiShcr_hw0 hw
    let F := canonKeyIndHeadlineFuels S b n
    let T := arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
      (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost
    HasDesPrologue T.chDoneP ∧
    HasDesPrologue T.finishP ∧
    HasDesPrologue T.resumeP ∧
    HasDesPrologue T.handlePreP ∧
    HasDesPrologue T.handlePostP :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

private theorem clampBody_getElem {pfxLen clampPC : ℕ} (p : RAMProgram numRegs)
    {t : ℕ} (ht : t < p.length) :
    ∀ {k : ℕ} (hk : k < (clampInstr pfxLen clampPC p p[t]).length),
      (clampBody pfxLen clampPC p)[((p.take t).map clampInstrLen).sum + k]? =
        some (clampInstr pfxLen clampPC p p[t])[k] := by
  unfold clampBody
  have hSplit : p = p.take t ++ p[t] :: p.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  intro k hk
  have hLen : ((p.take t).map (clampInstr pfxLen clampPC p)).flatten.length =
      ((p.take t).map clampInstrLen).sum := by
    rw [clampBody_length_gen, ← sum_map_clampInstrLen]
  have hMap : (p.map (clampInstr pfxLen clampPC p)).flatten =
      ((p.take t).map (clampInstr pfxLen clampPC p)).flatten ++
        (clampInstr pfxLen clampPC p p[t] ++
          ((p.drop (t + 1)).map (clampInstr pfxLen clampPC p)).flatten) := by
    have h0 := congrArg (fun l => (l.map (clampInstr pfxLen clampPC p)).flatten) hSplit
    simpa only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] using h0
  rw [hMap, List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

private theorem clampPhase_getElem_pfx {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {k : ℕ} (hk : k < (clampPrefix capAddr isPre isResume).length) :
    (clampPhase capAddr isPre isResume p)[k]? =
      some (clampPrefix capAddr isPre isResume)[k] := by
  unfold clampPhase; dsimp only
  rw [List.append_assoc, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

private theorem clampPhase_getElem_body {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {t : ℕ} (ht : t < p.length) {k : ℕ}
    (hk : k < (clampInstr (clampPrefix capAddr isPre isResume).length
      (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) p p[t]).length) :
    (clampPhase capAddr isPre isResume p)[
        clampOffAux (clampPrefix capAddr isPre isResume).length p t + k]? =
      some (clampInstr (clampPrefix capAddr isPre isResume).length
        (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) p p[t])[k] := by
  unfold clampPhase; dsimp only
  set pfx := clampPrefix capAddr isPre isResume
  set clampPC := clampOffAux pfx.length p p.length
  have hIdx : pfx.length + ((p.take t).map clampInstrLen).sum + k <
      (pfx ++ clampBody pfx.length clampPC p).length := by
    rw [List.length_append, clampBody_length]
    have hTake : ((p.take t).map clampInstrLen).sum + clampInstrLen p[t] ≤ p.length + 3 * countHalt p := by
      have h1 := clampOffAux_succ pfx.length p ht
      have h2 := clampOffAux_le_end pfx.length p (t + 1)
      rw [clampOffAux_end] at h2
      have h1' : clampOffAux pfx.length p t = pfx.length + ((p.take t).map clampInstrLen).sum := rfl
      omega
    have hk' : k < clampInstrLen p[t] := by rwa [clampInstr_length] at hk
    omega
  change (pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume)[
      pfx.length + ((p.take t).map clampInstrLen).sum + k]? =
    some (clampInstr pfx.length clampPC p p[t])[k]
  rw [List.getElem?_append_left hIdx, List.getElem?_append_right (by omega),
    show pfx.length + ((p.take t).map clampInstrLen).sum + k - pfx.length =
      ((p.take t).map clampInstrLen).sum + k by omega]
  exact clampBody_getElem p ht hk

private theorem clampPhase_getElem_epi {capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {k : ℕ}
    (hk : k < (clampEpilogue capAddr
      (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) isPre isResume).length) :
    (clampPhase capAddr isPre isResume p)[
        clampOffAux (clampPrefix capAddr isPre isResume).length p p.length + k]? =
      some (clampEpilogue capAddr
        (clampOffAux (clampPrefix capAddr isPre isResume).length p p.length) isPre isResume)[k] := by
  unfold clampPhase; dsimp only
  set pfx := clampPrefix capAddr isPre isResume
  set clampPC := clampOffAux pfx.length p p.length
  have hLen : (pfx ++ clampBody pfx.length clampPC p).length = clampPC := by
    dsimp only [clampPC]; rw [List.length_append, clampBody_length, clampOffAux_end]; omega
  change (pfx ++ clampBody pfx.length clampPC p ++ clampEpilogue capAddr clampPC isPre isResume)[
      clampPC + k]? = _
  rw [List.getElem?_append_right (by rw [hLen]; omega), hLen, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hk]

private def StepTouchedOK {r : ℕ} (c : RAMCfg r) : RAMStep r → Prop
  | .fault => True
  | .next c' | .halt _ c' => c.touched ⊆ c'.touched

private theorem ramStep_touched_subset {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {c : RAMCfg r} {st : RAMStep r}
    (hst : st ∈ support (ramStep (spec := spec) w RAMMacros.none p c)) :
    StepTouchedOK c st := by
  unfold ramStep at hst
  cases hp : p[c.pc]? with
  | none => simp [hp] at hst; subst hst; trivial
  | some instr =>
      simp only [hp] at hst
      cases instr with
      | const d v | bin _ d _ _ =>
          simp only [support_pure, Set.mem_singleton_iff] at hst
          subst hst; split_ifs <;> first | exact Finset.Subset.refl _ | trivial
      | copy d s | jump t | branch _ t =>
          simp only [support_pure, Set.mem_singleton_iff] at hst
          subst hst; exact Finset.Subset.refl _
      | load d a | store a s =>
          simp only [support_pure, Set.mem_singleton_iff] at hst
          subst hst; exact Finset.subset_insert _ _
      | rand d s =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hst
          obtain ⟨v, _, rfl⟩ := hst
          split_ifs <;> first | exact Finset.Subset.refl _ | trivial
      | query ptr len out outLen =>
          dsimp only at hst
          split_ifs at hst with hF
          · cases hD : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [hD] at hst; subst hst; trivial
            | some qa =>
                simp only [hD, mem_support_bind_iff] at hst
                obtain ⟨ans, _, hst⟩ := hst
                split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
                · exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
                · trivial
          · simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial
      | «macro» _ _ _ _ _ =>
          dsimp only [RAMMacros.none] at hst
          split_ifs at hst <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; trivial)
      | halt ptr len =>
          dsimp only at hst
          split_ifs at hst <;> (simp only [support_pure, Set.mem_singleton_iff] at hst; subst hst)
          · exact Finset.subset_union_left
          · trivial

theorem mem_support_of_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) {α : Type} (oa : OracleComp spec α) {x : α}
    (hx : x ∈ support (simulateQ impl oa)) : x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hx
  | query_bind q k ih =>
      rw [simulateQ_bind, mem_support_bind_iff] at hx
      obtain ⟨u, _, hxu⟩ := hx
      rw [mem_support_bind_iff]; exact ⟨u, by simp, ih u hxu⟩

theorem support_simulateQ_nonempty {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty) {α : Type} (oa : OracleComp spec α) :
    (support (simulateQ impl oa)).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind q k ih =>
      obtain ⟨u, hu⟩ := hNE q
      obtain ⟨y, hy⟩ := ih u
      exact ⟨y, by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨u, by simpa using hu, hy⟩⟩

private theorem ramRunWithin_touched_subset {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T : ℕ} {p : RAMProgram r} :
    ∀ (fuel : ℕ) (c : RAMCfg r) {out : List Bool} {c_h : RAMCfg r},
      some (out, c_h) ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c)) →
      c.touched ⊆ c_h.touched
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, out, c_h, h => by
      dsimp only [ramRunWithin] at h
      rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h
      have hst' := mem_support_of_simulateQ impl _ hst
      have hSub : StepTouchedOK c st := by
        unfold ramStepWithin at hst'
        cases hp : p[c.pc]? with
        | none => simp [hp] at hst'; subst hst'; trivial
        | some instr =>
            simp only [hp] at hst'
            split_ifs at hst' with hPre
            · rw [mem_support_bind_iff] at hst'
              obtain ⟨s0, hs0, hs1⟩ := hst'
              have htm := ramStep_touched_subset hs0
              cases s0 with
              | fault => simp at hs1; subst hs1; trivial
              | next c' =>
                  dsimp only at hs1
                  split_ifs at hs1 <;> (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
                  · exact htm
                  · trivial
              | halt out' c' =>
                  dsimp only at hs1
                  split_ifs at hs1 <;> (simp only [support_pure, Set.mem_singleton_iff] at hs1; subst hs1)
                  · exact htm
                  · trivial
            · simp at hst'; subst hst'; trivial
      cases st with
      | fault => simp at hcont
      | halt out' c' =>
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq,
            Prod.mk.injEq] at hcont
          obtain ⟨_, rfl⟩ := hcont; exact hSub
      | next c' => exact Finset.Subset.trans hSub (ramRunWithin_touched_subset impl fuel c' hcont)

private theorem ramStepWithin_det {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T : ℕ} {p : RAMProgram r} {c : RAMCfg r} {instr : RAMInstr r} {st : RAMStep r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure st) :
    simulateQ impl (ramStepWithin (spec := spec) w RAMMacros.none T p c) =
      pure (match st with
        | .next c' => if c'.time ≤ T then .next c' else .fault
        | .halt out c' => if c'.time ≤ T then .halt out c' else .fault
        | .fault => .fault) := by
  unfold ramStepWithin
  rw [hp]; simp only [hpre, ↓reduceIte, hstep, pure_bind]
  cases st with
  | fault => simp
  | next c' => dsimp only; split_ifs <;> simp
  | halt out c' => dsimp only; split_ifs <;> simp

theorem ramRunWithin_det_step {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T fuel : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.next c'))
    (htime : c'.time ≤ T) :
    simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) =
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c') := by
  dsimp only [ramRunWithin]
  rw [simulateQ_bind, ramStepWithin_det impl hp hpre hstep]
  simp only [htime, ↓reduceIte, pure_bind]

theorem ramRunWithin_det_halt {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {r w T fuel : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r} {out : List Bool}
    (hp : p[c.pc]? = some instr)
    (hpre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T)
    (hstep : ramStep (spec := spec) w RAMMacros.none p c = pure (.halt out c'))
    (htime : c'.time ≤ T) :
    simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c) =
      pure (some (out, c')) := by
  dsimp only [ramRunWithin]
  rw [simulateQ_bind, ramStepWithin_det impl hp hpre hstep]
  simp only [htime, ↓reduceIte, pure_bind, simulateQ_pure]

private theorem reg_set_eq {r : ℕ} (d : RAMData r) (i : Fin r) (v : ℕ) :
    (d.set i v).regs i = v := by
  simp [RAMData.set]

private theorem reg_set_ne {r : ℕ} (d : RAMData r) {i j : Fin r} (h : i ≠ j) (v : ℕ) :
    (d.set i v).regs j = d.regs j := by
  simp [RAMData.set, Function.update_of_ne h.symm]

private theorem fits_and_le_right {w a b : ℕ} (hb : Fits w b) : Fits w (a &&& b) :=
  lt_of_le_of_lt Nat.and_le_right hb

private theorem unpackWords_congr_mem {w : ℕ} {mem₁ mem₂ : ℕ → ℕ} {ptr len : ℕ}
    (h : ∀ a, ptr ≤ a → a < ptr + wordsFor w len → mem₁ a = mem₂ a) :
    unpackWords w mem₁ ptr len = unpackWords w mem₂ ptr len := by
  by_cases hw : 0 < w
  · refine List.ext_getElem (by rw [unpackWords_length hw, unpackWords_length hw]) fun i hi1 hi2 => ?_
    rw [unpackWords_length hw] at hi1
    rw [unpackWords_getElem hw mem₁ ptr len i hi1, unpackWords_getElem hw mem₂ ptr len i hi1]
    have hlt : i / w < wordsFor w len := by
      unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
      rw [Nat.div_lt_iff_lt_mul hw]
      have hdm := Nat.div_add_mod (len + w - 1) w
      have hmod := Nat.mod_lt (len + w - 1) hw
      rw [Nat.mul_comm] at hdm; omega
    rw [h (ptr + i / w) (Nat.le_add_right _ _) (Nat.add_lt_add_left hlt ptr)]
  · have hw0 : w = 0 := by omega
    subst hw0; simp [unpackWords, wordsFor]

private theorem unpackWords_zero_two {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ) (addr : ℕ)
    (h0 : mem addr = 0) : unpackWords w mem addr 2 = [false, false] := by
  have hw0 : 0 < w := by omega
  refine List.ext_getElem (by rw [unpackWords_length hw0]; rfl) fun i hi1 _ => ?_
  rw [unpackWords_length hw0] at hi1
  rw [unpackWords_getElem hw0 mem addr 2 i hi1]
  have hiw : i / w = 0 := Nat.div_eq_of_lt (by omega)
  rw [hiw, Nat.add_zero, h0]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [Nat.zero_testBit]

private theorem unpackWords_zero_three {w : ℕ} (hw : 64 ≤ w) (mem : ℕ → ℕ) (addr : ℕ)
    (h0 : mem addr = 0) : unpackWords w mem addr 3 = [false, false, false] := by
  have hw0 : 0 < w := by omega
  refine List.ext_getElem (by rw [unpackWords_length hw0]; rfl) fun i hi1 _ => ?_
  rw [unpackWords_length hw0] at hi1
  rw [unpackWords_getElem hw0 mem addr 3 i hi1]
  have hiw : i / w = 0 := Nat.div_eq_of_lt (by omega)
  rw [hiw, Nat.add_zero, h0]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [Nat.zero_testBit]

private theorem unpackWords_head_bit {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (ptr len : ℕ)
    (hlen : 0 < len) :
    (unpackWords w mem ptr len)[0]'(by rw [unpackWords_length hw]; exact hlen) =
      decide (mem ptr &&& 1 = 1) := by
  rw [unpackWords_getElem hw mem ptr len 0 hlen, Nat.zero_div, Nat.add_zero, Nat.zero_mod,
    Nat.testBit_zero, Nat.and_one_is_mod]

theorem encode_keyIndNoneResp :
    BitCodec.encode KeyIndResponse.noneResp = [false, false] := by
  simp [BitCodec.encode, SignalPqxdh.NativeCodecs.enc, MainSecurity.natToBits]

private theorem unpackWords_writeWords_zero_cons {w : ℕ} (hw : 0 < w) (mem : ℕ → ℕ) (bs : List Bool) :
    unpackWords w (writeWords mem 0 (bs.length :: packBits w bs)) 1 bs.length = bs := by
  rw [writeWords_cons]
  exact Computational.Proofs.WordRAM.Compile.QueryG.unpackWords_writeWords_packBits
    hw (Function.update mem 0 bs.length) 1 bs

theorem coupPure_refl_mem {ι : Type} {S : OracleSpec ι} {α : Type} (c : OracleComp S α) :
    CoupPure (fun x y => x = y ∧ x ∈ support c) c c :=
  ⟨(fun x => (x, x)) <$> c,
   by simp [Functor.map_map],
   by simp [Functor.map_map], fun p hp => by
     rw [support_map, Set.mem_image] at hp
     obtain ⟨a, ha, rfl⟩ := hp; exact ⟨rfl, ha⟩⟩

/-- Postcondition relating a clamped phase's halting result `(out', c_end')` to the unmodified
shadow phase's halting result `(out, c_h)`. -/
@[expose] def ClampPostRel (T capAddr : ℕ) (isPre isResume : Bool) (capVal : ℕ)
    (out' : List Bool) (c_end' : RAMCfg numRegs) (out : List Bool) (c_h : RAMCfg numRegs) : Prop :=
  c_end'.time ≤ T + 40 ∧
  c_end'.queries = c_h.queries ∧
  SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩ ∧
  (out.length ≤ capVal → out' = out) ∧
  if isResume then
    out'.length ≤ capVal ∧ (capVal < out.length → out' = [false, false])
  else if isPre then
    match out with
    | true :: _ => out' = out
    | false :: _ => (out.length ≤ capVal → out' = out) ∧ (capVal < out.length → out' = [false, false, false])
    | [] => out' = []
  else
    out'.length ≤ capVal ∧ (capVal < out.length → out' = [false, false])

set_option maxHeartbeats 600000 in
/-- Deterministic execution of the 4-instruction `.halt` stub + `clampEpilogue` from any
synchronized state `(c_b, c_p)` at a `.halt ptr len` instruction of `p`. -/
private theorem clampEpilogue_exec {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {w T capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {capVal : ℕ}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapGe : 2 ^ 10 ≤ capVal)
    (hCapRes : isResume = true → capVal = 2 ^ 15)
    {c_p : RAMCfg numRegs} {ptr len : Fin numRegs}
    (hPcLt : c_p.pc < p.length) (hInst : p[c_p.pc] = .halt ptr len)
    (hFitH : Fits w (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)))
    (hTimeH : c_p.time + 1 + wordsFor w (c_p.data.regs len) ≤ T)
    {fb pTime : ℕ} (hfb : 26 ≤ fb) (hPTime : pTime ≤ 14)
    {mem_b : ℕ → ℕ} {tch_b : Finset ℕ}
    (hMemAg : ∀ a < capAddr, mem_b a = c_p.data.mem a)
    (hMemCap : isResume = false → mem_b capAddr = capVal)
    (hTchB : ∀ a ∈ tch_b, a < capAddr + 1)
    (hTchOut : ∀ a ∈ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)),
      a < capAddr) :
    let pfx := clampPrefix capAddr isPre isResume
    let c_b : RAMCfg numRegs :=
      { pc := clampOffAux pfx.length p c_p.pc
        data := ⟨c_p.data.regs, mem_b⟩
        time := c_p.time + pTime
        queries := c_p.queries
        touched := tch_b }
    let out := unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len)
    let c_h : RAMCfg numRegs :=
      { pc := c_p.pc, data := c_p.data,
        time := c_p.time + 1 + wordsFor w (c_p.data.regs len),
        queries := c_p.queries,
        touched := c_p.touched ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }
    ∃ out' c_end',
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre isResume p) (T + 40) fb c_b) = pure (some (out', c_end')) ∧
      ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h := by
  intro pfx c_b out c_h
  let clampPC := clampOffAux pfx.length p p.length
  have hw0 : 0 < w := by omega
  have hFitSmall : ∀ k ≤ 2 ^ 15, Fits w k := fun k hk =>
    lt_of_le_of_lt hk (lt_of_lt_of_le (by decide : 2 ^ 15 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
  have hOutLen : out.length = c_p.data.regs len := unpackWords_length hw0 _ _ _
  have hOutAg : unpackWords w mem_b (c_p.data.regs ptr) (c_p.data.regs len) = out :=
    unpackWords_congr_mem fun a h1 h2 => hMemAg a (hTchOut a (Finset.mem_Ico.2 ⟨h1, h2⟩))
  have hOutAgUpd : ∀ v, unpackWords w (Function.update mem_b capAddr v) (c_p.data.regs ptr) (c_p.data.regs len) = out :=
    fun v => unpackWords_congr_mem fun a h1 h2 => by
      have haLt := hTchOut a (Finset.mem_Ico.2 ⟨h1, h2⟩)
      rw [Function.update_of_ne (by omega), hMemAg a haLt]
  have hTchUnion : ∀ (S : Finset ℕ), (∀ a ∈ S, a < capAddr + 1) →
      ∀ a ∈ S ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)),
        a < capAddr + 1 := fun S hS a ha => by
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hS a h1
    · exact Nat.lt_succ_of_lt (hTchOut a h2)
  have hStub := fun (k : ℕ) (hk : k < 4) =>
    clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre) (isResume := isResume) p hPcLt
      (k := k) (by rw [clampInstr_length, hInst]; exact hk)
  -- Execute the 4-instruction halt stub into `(rT1, rT2)` modifying ONLY `{rT1, rT2, rT3}`
  obtain ⟨d1, hd1Ptr, hd1Len, hd1Other, hd1Mem, hStubStep⟩ :
      ∃ d1 : RAMData numRegs,
        d1.regs rT1 = c_p.data.regs ptr ∧
        d1.regs rT2 = c_p.data.regs len ∧
        (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → d1.regs r = c_p.data.regs r) ∧
        d1.mem = mem_b ∧
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre isResume p) (T + 40) fb c_b) =
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre isResume p) (T + 40) (fb - 4)
          { pc := clampPC, data := d1, time := c_p.time + pTime + 4,
            queries := c_p.queries, touched := tch_b }) := by
    have hfb4 : fb = (fb - 4) + 1 + 1 + 1 + 1 := by omega
    by_cases hEq3 : len = rT3
    · have hS0 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc]? =
          some (.copy rT1 ptr) := by simpa [hInst, clampInstr, hEq3] using hStub 0 (by decide)
      have hS1 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 1]? =
          some (.copy rT2 len) := by simpa [hInst, clampInstr, hEq3] using hStub 1 (by decide)
      have hS2 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 2]? =
          some (.copy rT1 rT1) := by simpa [hInst, clampInstr, hEq3] using hStub 2 (by decide)
      have hS3 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 3]? =
          some (.jump clampPC) := by simpa [hInst, clampInstr, hEq3] using hStub 3 (by decide)
      set d1 := ((c_b.data.set rT1 (c_b.data.regs ptr)).set rT2
        ((c_b.data.set rT1 (c_b.data.regs ptr)).regs len)).set rT1
        (((c_b.data.set rT1 (c_b.data.regs ptr)).set rT2
          ((c_b.data.set rT1 (c_b.data.regs ptr)).regs len)).regs rT1)
      have hA : (c_b.data.set rT1 (c_b.data.regs ptr)).regs len = c_p.data.regs len := by
        rw [hEq3, reg_set_ne _ (by decide : rT1 ≠ rT3)]
      refine ⟨d1, ?_, ?_, ?_, rfl, ?_⟩
      · dsimp only [d1]; rw [reg_set_eq, reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
      · dsimp only [d1]; rw [reg_set_ne _ (by decide : rT1 ≠ rT2), reg_set_eq, hA]
      · intro r h1 h2 h3; dsimp only [d1]
        rw [reg_set_ne _ h1.symm, reg_set_ne _ h2.symm, reg_set_ne _ h1.symm]
      · conv_lhs => rw [hfb4]
        rw [ramRunWithin_det_step impl hS0 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS0]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS1 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS1]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS2 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS2]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS3 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS3]) (by dsimp [c_b]; omega)]
    · have hS0 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc]? =
          some (.copy rT3 ptr) := by simpa [hInst, clampInstr, hEq3] using hStub 0 (by decide)
      have hS1 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 1]? =
          some (.copy rT2 len) := by simpa [hInst, clampInstr, hEq3] using hStub 1 (by decide)
      have hS2 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 2]? =
          some (.copy rT1 rT3) := by simpa [hInst, clampInstr, hEq3] using hStub 2 (by decide)
      have hS3 : (clampPhase capAddr isPre isResume p)[clampOffAux pfx.length p c_p.pc + 3]? =
          some (.jump clampPC) := by simpa [hInst, clampInstr, hEq3] using hStub 3 (by decide)
      set d1 := ((c_b.data.set rT3 (c_b.data.regs ptr)).set rT2
        ((c_b.data.set rT3 (c_b.data.regs ptr)).regs len)).set rT1
        (((c_b.data.set rT3 (c_b.data.regs ptr)).set rT2
          ((c_b.data.set rT3 (c_b.data.regs ptr)).regs len)).regs rT3)
      have hA : (c_b.data.set rT3 (c_b.data.regs ptr)).regs len = c_p.data.regs len := by
        rw [reg_set_ne _ (Ne.symm hEq3)]
      refine ⟨d1, ?_, ?_, ?_, rfl, ?_⟩
      · dsimp only [d1]; rw [reg_set_eq, reg_set_ne _ (by decide : rT2 ≠ rT3), reg_set_eq]
      · dsimp only [d1]; rw [reg_set_ne _ (by decide : rT1 ≠ rT2), reg_set_eq, hA]
      · intro r h1 h2 h3; dsimp only [d1]
        rw [reg_set_ne _ h1.symm, reg_set_ne _ h2.symm, reg_set_ne _ h3.symm]
      · conv_lhs => rw [hfb4]
        rw [ramRunWithin_det_step impl hS0 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS0]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS1 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS1]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS2 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS2]) (by dsimp [c_b]; omega)]
        rw [ramRunWithin_det_step impl hS3 (by dsimp [ramInstrPreCost, c_b]; omega)
          (by unfold ramStep; dsimp only [c_b]; rw [hS3]) (by dsimp [c_b]; omega)]
  rw [hStubStep]
  set fb1 := fb - 4
  have hfb1 : 22 ≤ fb1 := by omega
  have hEpi := fun (k : ℕ) (hk : k < (clampEpilogue capAddr clampPC isPre isResume).length) =>
    clampPhase_getElem_epi (capAddr := capAddr) (isPre := isPre) (isResume := isResume) p hk
  have hWords2 : wordsFor w 2 = 1 := by
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (show 1 * w ≤ 2 + w - 1 by omega) (show 2 + w - 1 < (1 + 1) * w by omega)
  have hWords3 : wordsFor w 3 = 1 := by
    unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
    exact Nat.div_eq_of_lt_le (show 1 * w ≤ 3 + w - 1 by omega) (show 3 + w - 1 < (1 + 1) * w by omega)
  have hCapFit0 : Fits w capAddr := lt_trans (Nat.lt_succ_self _) hCapFit
  have hTchInsCap : ∀ (S : Finset ℕ), (∀ a ∈ S, a < capAddr + 1) →
      ∀ a ∈ insert capAddr S, a < capAddr + 1 := fun S hS a ha => by
    rcases Finset.mem_insert.1 ha with rfl | h1
    · omega
    · exact hS a h1
  have hTchIcoCap : ∀ (S : Finset ℕ), (∀ a ∈ S, a < capAddr + 1) →
      ∀ a ∈ S ∪ Finset.Ico capAddr (capAddr + 1), a < capAddr + 1 := fun S hS a ha => by
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hS a h1
    · simp only [Finset.mem_Ico] at h2; omega
  have hMemUpdAg : ∀ (v : ℕ), ∀ a < capAddr, Function.update mem_b capAddr v a = c_p.data.mem a :=
    fun v a ha => by rw [Function.update_of_ne (by omega), hMemAg a ha]
  cases isResume with
  | true =>
      have hCapEq : capVal = 2 ^ 15 := hCapRes rfl
      have hE0 : (clampPhase capAddr isPre true p)[clampPC]? = some (.const rT3 (2 ^ 15)) := by
        simpa [clampEpilogue] using hEpi 0 (by simp [clampEpilogue])
      have hE1 : (clampPhase capAddr isPre true p)[clampPC + 1]? = some (.branch (.lt rT3 rT2) (clampPC + 3)) := by
        simpa [clampEpilogue] using hEpi 1 (by simp [clampEpilogue])
      have hE2 : (clampPhase capAddr isPre true p)[clampPC + 2]? = some (.halt rT1 rT2) := by
        simpa [clampEpilogue] using hEpi 2 (by simp [clampEpilogue])
      have hE3 : (clampPhase capAddr isPre true p)[clampPC + 3]? = some (.const rT1 capAddr) := by
        simpa [clampEpilogue] using hEpi 3 (by simp [clampEpilogue])
      have hE4 : (clampPhase capAddr isPre true p)[clampPC + 4]? = some (.const rT3 0) := by
        simpa [clampEpilogue] using hEpi 4 (by simp [clampEpilogue])
      have hE5 : (clampPhase capAddr isPre true p)[clampPC + 5]? = some (.store rT1 rT3) := by
        simpa [clampEpilogue] using hEpi 5 (by simp [clampEpilogue])
      have hE6 : (clampPhase capAddr isPre true p)[clampPC + 6]? = some (.const rT2 2) := by
        simpa [clampEpilogue] using hEpi 6 (by simp [clampEpilogue])
      have hE7 : (clampPhase capAddr isPre true p)[clampPC + 7]? = some (.halt rT1 rT2) := by
        simpa [clampEpilogue] using hEpi 7 (by simp [clampEpilogue])
      have hF0 : fb1 = (fb1 - 2) + 1 + 1 := by omega
      rw [hF0]
      rw [ramRunWithin_det_step impl hE0 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hE0]; dsimp only; rw [ite_eq_left (hFitSmall _ le_rfl)]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hE1 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hE1]) (by dsimp; omega)]
      have hR3 : (d1.set rT3 (2 ^ 15)).regs rT3 = 2 ^ 15 := reg_set_eq _ _ _
      have hR2 : (d1.set rT3 (2 ^ 15)).regs rT2 = c_p.data.regs len := by
        rw [reg_set_ne _ (by decide : rT3 ≠ rT2), hd1Len]
      have hR1 : (d1.set rT3 (2 ^ 15)).regs rT1 = c_p.data.regs ptr := by
        rw [reg_set_ne _ (by decide : rT3 ≠ rT1), hd1Ptr]
      simp only [hR3, hR2, decide_eq_true_eq]
      by_cases hGt : 2 ^ 15 < c_p.data.regs len
      · simp only [hGt, ↓reduceIte]
        have hF1 : fb1 - 2 = (fb1 - 7) + 1 + 1 + 1 + 1 + 1 := by omega
        rw [hF1]
        rw [ramRunWithin_det_step impl hE3 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hE3]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hE4 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hE4]; dsimp only; rw [ite_eq_left (hFitSmall 0 (by decide))]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hE5 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hE5]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hE6 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hE6]; dsimp only; rw [ite_eq_left (hFitSmall 2 (by decide))]) (by dsimp; omega)]
        have hS1 : (((d1.set rT3 (2 ^ 15)).set rT1 capAddr).set rT3 0).regs rT1 = capAddr := by
          rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_eq]
        have hS3 : (((d1.set rT3 (2 ^ 15)).set rT1 capAddr).set rT3 0).regs rT3 = 0 := reg_set_eq _ _ _
        have hSMem : (((d1.set rT3 (2 ^ 15)).set rT1 capAddr).set rT3 0).mem = mem_b := by
          dsimp only [RAMData.set]; exact hd1Mem
        simp only [hS1, hS3, hSMem]
        set dEnd : RAMData numRegs :=
          { regs := Function.update (((d1.set rT3 (2 ^ 15)).set rT1 capAddr).set rT3 0).regs rT2 2
            mem := Function.update mem_b capAddr 0 }
        have hDR1 : dEnd.regs rT1 = capAddr := by
          dsimp only [dEnd]; rw [Function.update_of_ne (by decide : rT1 ≠ rT2), hS1]
        have hDR2 : dEnd.regs rT2 = 2 := by dsimp only [dEnd]; exact Function.update_self ..
        have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre true p)
            { pc := clampPC + 7, data := dEnd, time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1,
              queries := c_p.queries, touched := insert capAddr tch_b } =
            pure (.halt [false, false]
              { pc := clampPC + 7, data := dEnd,
                time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                queries := c_p.queries,
                touched := insert capAddr tch_b ∪ Finset.Ico capAddr (capAddr + 1) }) := by
          unfold ramStep; rw [hE7]; dsimp only
          rw [hDR1, hDR2, hWords2, ite_eq_left hCapFit]
          rw [unpackWords_zero_two hw64 _ capAddr (Function.update_self ..)]
        have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 +
            ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) dEnd.regs ≤ T + 40 := by
          unfold ramInstrPreCost; dsimp only; rw [hDR2, hWords2]; omega
        have hDataEq : (RAMData.mk (((d1.set rT3 (2 ^ 15)).set rT1 capAddr).set rT3 0).regs
            (Function.update mem_b capAddr 0)).set rT2 2 = dEnd := rfl
        rw [hDataEq]
        refine ⟨[false, false],
          { pc := clampPC + 7, data := dEnd,
            time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
            queries := c_p.queries,
            touched := insert capAddr tch_b ∪ Finset.Ico capAddr (capAddr + 1) }, ?_, ?_⟩
        · exact ramRunWithin_det_halt impl hE7 hPreH hHaltStep (by dsimp; omega)
        · refine ⟨by dsimp; omega, rfl, ⟨fun r h1 h2 h3 => ?_, hMemUpdAg 0, hTchIcoCap _ (hTchInsCap _ hTchB)⟩,
            fun hLe => by omega, ?_⟩
          · dsimp only [dEnd]
            rw [Function.update_of_ne h2, reg_set_ne _ h3.symm, reg_set_ne _ h1.symm,
              reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
          · change [false, false].length ≤ capVal ∧ (capVal < out.length → [false, false] = [false, false])
            exact ⟨by simp; omega, fun _ => rfl⟩
      · simp only [hGt, ↓reduceIte]
        have hF1 : fb1 - 2 = (fb1 - 3) + 1 := by omega
        rw [hF1]
        have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre true p)
            { pc := clampPC + 2, data := d1.set rT3 (2 ^ 15), time := c_p.time + pTime + 4 + 1 + 1,
              queries := c_p.queries, touched := tch_b } =
            pure (.halt out
              { pc := clampPC + 2, data := d1.set rT3 (2 ^ 15),
                time := c_p.time + pTime + 4 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                queries := c_p.queries,
                touched := tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }) := by
          unfold ramStep; rw [hE2]; dsimp only
          rw [hR1, hR2]; dsimp only [RAMData.set]; rw [hd1Mem, ite_eq_left hFitH, hOutAg]
        have hPreH : c_p.time + pTime + 4 + 1 + 1 +
            ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) (d1.set rT3 (2 ^ 15)).regs ≤ T + 40 := by
          unfold ramInstrPreCost; dsimp only; rw [hR2]; omega
        refine ⟨out,
          { pc := clampPC + 2, data := d1.set rT3 (2 ^ 15),
            time := c_p.time + pTime + 4 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
            queries := c_p.queries,
            touched := tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }, ?_, ?_⟩
        · exact ramRunWithin_det_halt impl hE2 hPreH hHaltStep (by dsimp; omega)
        · refine ⟨by dsimp; omega, rfl, ⟨fun r h1 h2 h3 => ?_, fun a ha => by dsimp only [RAMData.set]; rw [hd1Mem]; exact hMemAg a ha, hTchUnion _ hTchB⟩,
            fun _ => rfl, ?_⟩
          · rw [reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
          · change out.length ≤ capVal ∧ _; exact ⟨by omega, fun h => by omega⟩
  | false =>
      have hCapM : mem_b capAddr = capVal := hMemCap rfl
      cases isPre with
      | false =>
          have hE0 : (clampPhase capAddr false false p)[clampPC]? = some (.const rT3 capAddr) := by
            simpa [clampEpilogue] using hEpi 0 (by simp [clampEpilogue])
          have hE1 : (clampPhase capAddr false false p)[clampPC + 1]? = some (.load rT3 rT3) := by
            simpa [clampEpilogue] using hEpi 1 (by simp [clampEpilogue])
          have hE2 : (clampPhase capAddr false false p)[clampPC + 2]? = some (.branch (.lt rT3 rT2) (clampPC + 4)) := by
            simpa [clampEpilogue] using hEpi 2 (by simp [clampEpilogue])
          have hE3 : (clampPhase capAddr false false p)[clampPC + 3]? = some (.halt rT1 rT2) := by
            simpa [clampEpilogue] using hEpi 3 (by simp [clampEpilogue])
          have hE4 : (clampPhase capAddr false false p)[clampPC + 4]? = some (.const rT1 capAddr) := by
            simpa [clampEpilogue] using hEpi 4 (by simp [clampEpilogue])
          have hE5 : (clampPhase capAddr false false p)[clampPC + 5]? = some (.const rT3 0) := by
            simpa [clampEpilogue] using hEpi 5 (by simp [clampEpilogue])
          have hE6 : (clampPhase capAddr false false p)[clampPC + 6]? = some (.store rT1 rT3) := by
            simpa [clampEpilogue] using hEpi 6 (by simp [clampEpilogue])
          have hE7 : (clampPhase capAddr false false p)[clampPC + 7]? = some (.const rT2 2) := by
            simpa [clampEpilogue] using hEpi 7 (by simp [clampEpilogue])
          have hE8 : (clampPhase capAddr false false p)[clampPC + 8]? = some (.halt rT1 rT2) := by
            simpa [clampEpilogue] using hEpi 8 (by simp [clampEpilogue])
          have hF0 : fb1 = (fb1 - 3) + 1 + 1 + 1 := by omega
          rw [hF0]
          rw [ramRunWithin_det_step impl hE0 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE0]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
          rw [ramRunWithin_det_step impl hE1 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE1]) (by dsimp; omega)]
          have hA0 : (d1.set rT3 capAddr).regs rT3 = capAddr := reg_set_eq _ _ _
          have hAMem : (d1.set rT3 capAddr).mem capAddr = capVal := by
            dsimp only [RAMData.set]; rw [hd1Mem, hCapM]
          simp only [hA0, hAMem]
          rw [ramRunWithin_det_step impl hE2 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE2]) (by dsimp; omega)]
          set d2 := (d1.set rT3 capAddr).set rT3 capVal
          have hR3 : d2.regs rT3 = capVal := reg_set_eq _ _ _
          have hR2 : d2.regs rT2 = c_p.data.regs len := by
            dsimp only [d2]; rw [reg_set_ne _ (by decide : rT3 ≠ rT2), reg_set_ne _ (by decide : rT3 ≠ rT2), hd1Len]
          have hR1 : d2.regs rT1 = c_p.data.regs ptr := by
            dsimp only [d2]; rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_ne _ (by decide : rT3 ≠ rT1), hd1Ptr]
          simp only [hR3, hR2, decide_eq_true_eq]
          by_cases hGt : capVal < c_p.data.regs len
          · simp only [hGt, ↓reduceIte]
            have hF1 : fb1 - 3 = (fb1 - 8) + 1 + 1 + 1 + 1 + 1 := by omega
            rw [hF1]
            rw [ramRunWithin_det_step impl hE4 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE4]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
            rw [ramRunWithin_det_step impl hE5 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE5]; dsimp only; rw [ite_eq_left (hFitSmall 0 (by decide))]) (by dsimp; omega)]
            rw [ramRunWithin_det_step impl hE6 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE6]) (by dsimp; omega)]
            rw [ramRunWithin_det_step impl hE7 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE7]; dsimp only; rw [ite_eq_left (hFitSmall 2 (by decide))]) (by dsimp; omega)]
            have hS1 : ((d2.set rT1 capAddr).set rT3 0).regs rT1 = capAddr := by
              rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_eq]
            have hS3 : ((d2.set rT1 capAddr).set rT3 0).regs rT3 = 0 := reg_set_eq _ _ _
            have hSMem : ((d2.set rT1 capAddr).set rT3 0).mem = mem_b := by
              dsimp only [d2, RAMData.set]; exact hd1Mem
            simp only [hS1, hS3, hSMem]
            set dEnd : RAMData numRegs :=
              { regs := Function.update ((d2.set rT1 capAddr).set rT3 0).regs rT2 2
                mem := Function.update mem_b capAddr 0 }
            have hDR1 : dEnd.regs rT1 = capAddr := by
              dsimp only [dEnd]; rw [Function.update_of_ne (by decide : rT1 ≠ rT2), hS1]
            have hDR2 : dEnd.regs rT2 = 2 := by dsimp only [dEnd]; exact Function.update_self ..
            have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr false false p)
                { pc := clampPC + 8, data := dEnd, time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                  queries := c_p.queries, touched := insert capAddr (insert capAddr tch_b) } =
                pure (.halt [false, false]
                  { pc := clampPC + 8, data := dEnd,
                    time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                    queries := c_p.queries,
                    touched := insert capAddr (insert capAddr tch_b) ∪ Finset.Ico capAddr (capAddr + 1) }) := by
              unfold ramStep; rw [hE8]; dsimp only
              rw [hDR1, hDR2, hWords2, ite_eq_left hCapFit]
              rw [unpackWords_zero_two hw64 _ capAddr (Function.update_self ..)]
            have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) dEnd.regs ≤ T + 40 := by
              dsimp [ramInstrPreCost]; rw [hDR2, hWords2]; omega
            have hDataEq : (RAMData.mk ((d2.set rT1 capAddr).set rT3 0).regs
                (Function.update mem_b capAddr 0)).set rT2 2 = dEnd := rfl
            rw [hDataEq]
            refine ⟨[false, false],
              { pc := clampPC + 8, data := dEnd,
                time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                queries := c_p.queries,
                touched := insert capAddr (insert capAddr tch_b) ∪ Finset.Ico capAddr (capAddr + 1) }, ?_, ?_⟩
            · exact ramRunWithin_det_halt impl hE8 hPreH hHaltStep (by dsimp; omega)
            · refine ⟨by dsimp; omega, rfl,
                ⟨fun r h1 h2 h3 => ?_, hMemUpdAg 0, hTchIcoCap _ (hTchInsCap _ (hTchInsCap _ hTchB))⟩,
                fun hLe => by omega, ?_⟩
              · dsimp only [dEnd, d2]
                rw [Function.update_of_ne h2, reg_set_ne _ h3.symm, reg_set_ne _ h1.symm,
                  reg_set_ne _ h3.symm, reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
              · change [false, false].length ≤ capVal ∧ _; exact ⟨by simp; omega, fun _ => rfl⟩
          · simp only [hGt, ↓reduceIte]
            have hF1 : fb1 - 3 = (fb1 - 4) + 1 := by omega
            rw [hF1]
            have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr false false p)
                { pc := clampPC + 3, data := d2, time := c_p.time + pTime + 4 + 1 + 1 + 1,
                  queries := c_p.queries, touched := insert capAddr tch_b } =
                pure (.halt out
                  { pc := clampPC + 3, data := d2,
                    time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                    queries := c_p.queries,
                    touched := insert capAddr tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }) := by
              unfold ramStep; rw [hE3]; dsimp only
              rw [hR1, hR2]; dsimp only [d2, RAMData.set]; rw [hd1Mem, ite_eq_left hFitH, hOutAg]
            have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 +
                ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) d2.regs ≤ T + 40 := by
              dsimp [ramInstrPreCost]; rw [hR2]; omega
            refine ⟨out,
              { pc := clampPC + 3, data := d2,
                time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                queries := c_p.queries,
                touched := insert capAddr tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }, ?_, ?_⟩
            · exact ramRunWithin_det_halt impl hE3 hPreH hHaltStep (by dsimp; omega)
            · refine ⟨by dsimp; omega, rfl,
                ⟨fun r h1 h2 h3 => ?_, fun a ha => by dsimp only [d2, RAMData.set]; rw [hd1Mem]; exact hMemAg a ha,
                 hTchUnion _ (hTchInsCap _ hTchB)⟩,
                fun _ => rfl, ?_⟩
              · dsimp only [d2]
                rw [reg_set_ne _ h3.symm, reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
              · change out.length ≤ capVal ∧ _; exact ⟨by omega, fun h => by omega⟩
      | true =>
          have hE0 : (clampPhase capAddr true false p)[clampPC]? = some (.const rT3 capAddr) := by
            simpa [clampEpilogue] using hEpi 0 (by simp [clampEpilogue])
          have hE1 : (clampPhase capAddr true false p)[clampPC + 1]? = some (.load rT3 rT3) := by
            simpa [clampEpilogue] using hEpi 1 (by simp [clampEpilogue])
          have hE2 : (clampPhase capAddr true false p)[clampPC + 2]? = some (.branch (.lt rT3 rT2) (clampPC + 4)) := by
            simpa [clampEpilogue] using hEpi 2 (by simp [clampEpilogue])
          have hE3 : (clampPhase capAddr true false p)[clampPC + 3]? = some (.halt rT1 rT2) := by
            simpa [clampEpilogue] using hEpi 3 (by simp [clampEpilogue])
          have hE4 : (clampPhase capAddr true false p)[clampPC + 4]? = some (.const rT3 capAddr) := by
            simpa [clampEpilogue] using hEpi 4 (by simp [clampEpilogue])
          have hE5 : (clampPhase capAddr true false p)[clampPC + 5]? = some (.store rT3 rT2) := by
            simpa [clampEpilogue] using hEpi 5 (by simp [clampEpilogue])
          have hE6 : (clampPhase capAddr true false p)[clampPC + 6]? = some (.load rT3 rT1) := by
            simpa [clampEpilogue] using hEpi 6 (by simp [clampEpilogue])
          have hE7 : (clampPhase capAddr true false p)[clampPC + 7]? = some (.const rT2 1) := by
            simpa [clampEpilogue] using hEpi 7 (by simp [clampEpilogue])
          have hE8 : (clampPhase capAddr true false p)[clampPC + 8]? = some (.bin .and rT3 rT3 rT2) := by
            simpa [clampEpilogue] using hEpi 8 (by simp [clampEpilogue])
          have hE9 : (clampPhase capAddr true false p)[clampPC + 9]? = some (.branch (.eq rT3 rT2) (clampPC + 15)) := by
            simpa [clampEpilogue] using hEpi 9 (by simp [clampEpilogue])
          have hE10 : (clampPhase capAddr true false p)[clampPC + 10]? = some (.const rT1 capAddr) := by
            simpa [clampEpilogue] using hEpi 10 (by simp [clampEpilogue])
          have hE11 : (clampPhase capAddr true false p)[clampPC + 11]? = some (.const rT3 0) := by
            simpa [clampEpilogue] using hEpi 11 (by simp [clampEpilogue])
          have hE12 : (clampPhase capAddr true false p)[clampPC + 12]? = some (.store rT1 rT3) := by
            simpa [clampEpilogue] using hEpi 12 (by simp [clampEpilogue])
          have hE13 : (clampPhase capAddr true false p)[clampPC + 13]? = some (.const rT2 3) := by
            simpa [clampEpilogue] using hEpi 13 (by simp [clampEpilogue])
          have hE14 : (clampPhase capAddr true false p)[clampPC + 14]? = some (.halt rT1 rT2) := by
            simpa [clampEpilogue] using hEpi 14 (by simp [clampEpilogue])
          have hE15 : (clampPhase capAddr true false p)[clampPC + 15]? = some (.const rT3 capAddr) := by
            simpa [clampEpilogue] using hEpi 15 (by simp [clampEpilogue])
          have hE16 : (clampPhase capAddr true false p)[clampPC + 16]? = some (.load rT2 rT3) := by
            simpa [clampEpilogue] using hEpi 16 (by simp [clampEpilogue])
          have hE17 : (clampPhase capAddr true false p)[clampPC + 17]? = some (.halt rT1 rT2) := by
            simpa [clampEpilogue] using hEpi 17 (by simp [clampEpilogue])
          have hF0 : fb1 = (fb1 - 3) + 1 + 1 + 1 := by omega
          rw [hF0]
          rw [ramRunWithin_det_step impl hE0 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE0]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
          rw [ramRunWithin_det_step impl hE1 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE1]) (by dsimp; omega)]
          have hA0 : (d1.set rT3 capAddr).regs rT3 = capAddr := reg_set_eq _ _ _
          have hAMem : (d1.set rT3 capAddr).mem capAddr = capVal := by
            dsimp only [RAMData.set]; rw [hd1Mem, hCapM]
          simp only [hA0, hAMem]
          rw [ramRunWithin_det_step impl hE2 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hE2]) (by dsimp; omega)]
          set d2 := (d1.set rT3 capAddr).set rT3 capVal
          have hR3 : d2.regs rT3 = capVal := reg_set_eq _ _ _
          have hR2 : d2.regs rT2 = c_p.data.regs len := by
            dsimp only [d2]; rw [reg_set_ne _ (by decide : rT3 ≠ rT2), reg_set_ne _ (by decide : rT3 ≠ rT2), hd1Len]
          have hR1 : d2.regs rT1 = c_p.data.regs ptr := by
            dsimp only [d2]; rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_ne _ (by decide : rT3 ≠ rT1), hd1Ptr]
          simp only [hR3, hR2, decide_eq_true_eq]
          by_cases hGt : capVal < c_p.data.regs len
          · simp only [hGt, ↓reduceIte]
            have hLenPos : 0 < c_p.data.regs len := by omega
            have hWPos : 1 ≤ wordsFor w (c_p.data.regs len) := by
              unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
            have hPtrLtCap : c_p.data.regs ptr < capAddr :=
              hTchOut (c_p.data.regs ptr) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
            have hF1 : fb1 - 3 = (fb1 - 9) + 1 + 1 + 1 + 1 + 1 + 1 := by omega
            rw [hF1]
            rw [ramRunWithin_det_step impl hE4 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE4]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
            rw [ramRunWithin_det_step impl hE5 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE5]) (by dsimp; omega)]
            have hC5a : (d2.set rT3 capAddr).regs rT3 = capAddr := reg_set_eq _ _ _
            have hC5b : (d2.set rT3 capAddr).regs rT2 = c_p.data.regs len := by
              rw [reg_set_ne _ (by decide : rT3 ≠ rT2), hR2]
            have hC5c : (d2.set rT3 capAddr).regs rT1 = c_p.data.regs ptr := by
              rw [reg_set_ne _ (by decide : rT3 ≠ rT1), hR1]
            simp only [hC5a, hC5b]
            set memL := Function.update mem_b capAddr (c_p.data.regs len)
            have hMemLPtr : memL (c_p.data.regs ptr) = c_p.data.mem (c_p.data.regs ptr) :=
              hMemUpdAg (c_p.data.regs len) (c_p.data.regs ptr) hPtrLtCap
            set d5 : RAMData numRegs := { regs := (d2.set rT3 capAddr).regs, mem := memL }
            have hD5Eq : ({ regs := (d2.set rT3 capAddr).regs, mem := Function.update (d2.set rT3 capAddr).mem capAddr (c_p.data.regs len) } : RAMData numRegs) = d5 := by
              dsimp only [d5, memL, d2, RAMData.set]; rw [hd1Mem]
            rw [hD5Eq]
            rw [ramRunWithin_det_step impl hE6 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE6]) (by dsimp; omega)]
            have hD5R1 : d5.regs rT1 = c_p.data.regs ptr := hC5c
            have hD5MemPtr : d5.mem (c_p.data.regs ptr) = c_p.data.mem (c_p.data.regs ptr) := hMemLPtr
            simp only [hD5R1, hD5MemPtr]
            rw [ramRunWithin_det_step impl hE7 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE7]; dsimp only; rw [ite_eq_left (hFitSmall 1 (by decide))]) (by dsimp; omega)]
            set d7 := (d5.set rT3 (c_p.data.mem (c_p.data.regs ptr))).set rT2 1
            have hD7R3 : d7.regs rT3 = c_p.data.mem (c_p.data.regs ptr) := by
              dsimp only [d7]; rw [reg_set_ne _ (by decide : rT2 ≠ rT3), reg_set_eq]
            have hD7R2 : d7.regs rT2 = 1 := reg_set_eq _ _ _
            have hFitBit : Fits w (RAMBinOp.eval .and (d7.regs rT3) (d7.regs rT2)) := by
              rw [hD7R3, hD7R2]; exact fits_and_le_right (hFitSmall 1 (by decide))
            rw [ramRunWithin_det_step impl hE8 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE8]; dsimp only; rw [ite_eq_left hFitBit]) (by dsimp; omega)]
            dsimp only [RAMBinOp.eval]; rw [hD7R3, hD7R2]
            rw [ramRunWithin_det_step impl hE9 (by dsimp [ramInstrPreCost]; omega)
              (by unfold ramStep; rw [hE9]) (by dsimp; omega)]
            set d8 := d7.set rT3 (c_p.data.mem (c_p.data.regs ptr) &&& 1)
            have hD8R3 : d8.regs rT3 = c_p.data.mem (c_p.data.regs ptr) &&& 1 := reg_set_eq _ _ _
            have hD8R2 : d8.regs rT2 = 1 := by
              dsimp only [d8]; rw [reg_set_ne _ (by decide : rT3 ≠ rT2), hD7R2]
            have hD8R1 : d8.regs rT1 = c_p.data.regs ptr := by
              dsimp only [d8, d7]
              rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_ne _ (by decide : rT2 ≠ rT1),
                reg_set_ne _ (by decide : rT3 ≠ rT1), hD5R1]
            have hD8Other : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → d8.regs r = c_p.data.regs r := by
              intro r h1 h2 h3; dsimp only [d8, d7, d5, d2]
              rw [reg_set_ne _ h3.symm, reg_set_ne _ h2.symm, reg_set_ne _ h3.symm,
                reg_set_ne _ h3.symm, reg_set_ne _ h3.symm, reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
            have hTchMid : ∀ a ∈ insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b)), a < capAddr + 1 := by
              intro a ha; rcases Finset.mem_insert.1 ha with rfl | hrest
              · omega
              · exact hTchInsCap _ (hTchInsCap _ hTchB) a hrest
            simp only [hD8R3, hD8R2, decide_eq_true_eq]
            have hHead := unpackWords_head_bit hw0 c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len) hLenPos
            by_cases hBit : c_p.data.mem (c_p.data.regs ptr) &&& 1 = 1
            · -- Pause output (`true :: _`)! Reload `len` from `mem[capAddr]` and halt unchanged.
              simp only [hBit, ↓reduceIte]
              have hF2 : fb1 - 9 = (fb1 - 12) + 1 + 1 + 1 := by omega
              rw [hF2]
              rw [ramRunWithin_det_step impl hE15 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE15]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
              rw [ramRunWithin_det_step impl hE16 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE16]) (by dsimp; omega)]
              have hP1 : (d8.set rT3 capAddr).regs rT3 = capAddr := reg_set_eq _ _ _
              have hPmem : (d8.set rT3 capAddr).mem capAddr = c_p.data.regs len := by
                dsimp only [d8, d7, d5, memL, RAMData.set]; exact Function.update_self ..
              simp only [hP1, hPmem]
              set dP := (d8.set rT3 capAddr).set rT2 (c_p.data.regs len)
              have hDPR1 : dP.regs rT1 = c_p.data.regs ptr := by
                dsimp only [dP]; rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_ne _ (by decide : rT3 ≠ rT1), hD8R1]
              have hDPR2 : dP.regs rT2 = c_p.data.regs len := reg_set_eq _ _ _
              have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr true false p)
                  { pc := clampPC + 17, data := dP,
                    time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                    queries := c_p.queries,
                    touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) } =
                  pure (.halt out
                    { pc := clampPC + 17, data := dP,
                      time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                      queries := c_p.queries,
                      touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) ∪
                        Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }) := by
                unfold ramStep; rw [hE17]; dsimp only
                rw [hDPR1, hDPR2, ite_eq_left hFitH]
                dsimp only [dP, d8, d7, d5, memL, RAMData.set]
                rw [hOutAgUpd]
              have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                  ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) dP.regs ≤ T + 40 := by
                dsimp [ramInstrPreCost]; rw [hDPR2]; omega
              refine ⟨out,
                { pc := clampPC + 17, data := dP,
                  time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                  queries := c_p.queries,
                  touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) ∪
                    Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }, ?_, ?_⟩
              · exact ramRunWithin_det_halt impl hE17 hPreH hHaltStep (by dsimp; omega)
              · refine ⟨by dsimp; omega, rfl,
                  ⟨fun r h1 h2 h3 => ?_, fun a ha => by dsimp only [dP, d8, d7, d5, memL, RAMData.set]; exact hMemUpdAg _ a ha,
                   hTchUnion _ (hTchInsCap _ hTchMid)⟩,
                  fun _ => rfl, ?_⟩
                · dsimp only [dP]; rw [reg_set_ne _ h2.symm, reg_set_ne _ h3.symm, hD8Other r h1 h2 h3]
                · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
                  cases hOut : out with
                  | nil => rfl
                  | cons b0 tl =>
                      have hb0 : b0 = true := by
                        have := hHead; simp only [hBit, decide_true] at this
                        simpa [out, hOut] using this
                      subst hb0; rfl
            · -- Oversized response (`false :: _`): store 0 at `mem[capAddr]` and return `[false, false, false]`!
              simp only [hBit, ↓reduceIte]
              have hF2 : fb1 - 9 = (fb1 - 14) + 1 + 1 + 1 + 1 + 1 := by omega
              rw [hF2]
              rw [ramRunWithin_det_step impl hE10 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE10]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
              rw [ramRunWithin_det_step impl hE11 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE11]; dsimp only; rw [ite_eq_left (hFitSmall 0 (by decide))]) (by dsimp; omega)]
              rw [ramRunWithin_det_step impl hE12 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE12]) (by dsimp; omega)]
              rw [ramRunWithin_det_step impl hE13 (by dsimp [ramInstrPreCost]; omega)
                (by unfold ramStep; rw [hE13]; dsimp only; rw [ite_eq_left (hFitSmall 3 (by decide))]) (by dsimp; omega)]
              have hS1 : ((d8.set rT1 capAddr).set rT3 0).regs rT1 = capAddr := by
                rw [reg_set_ne _ (by decide : rT3 ≠ rT1), reg_set_eq]
              have hS3 : ((d8.set rT1 capAddr).set rT3 0).regs rT3 = 0 := reg_set_eq _ _ _
              have hSMem : ((d8.set rT1 capAddr).set rT3 0).mem = d8.mem := rfl
              simp only [hS1, hS3, hSMem]
              set dEnd : RAMData numRegs :=
                { regs := Function.update ((d8.set rT1 capAddr).set rT3 0).regs rT2 3
                  mem := Function.update d8.mem capAddr 0 }
              have hDR1 : dEnd.regs rT1 = capAddr := by
                dsimp only [dEnd]; rw [Function.update_of_ne (by decide : rT1 ≠ rT2), hS1]
              have hDR2 : dEnd.regs rT2 = 3 := by dsimp only [dEnd]; exact Function.update_self ..
              have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr true false p)
                  { pc := clampPC + 14, data := dEnd,
                    time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                    queries := c_p.queries,
                    touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) } =
                  pure (.halt [false, false, false]
                    { pc := clampPC + 14, data := dEnd,
                      time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                      queries := c_p.queries,
                      touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) ∪
                        Finset.Ico capAddr (capAddr + 1) }) := by
                unfold ramStep; rw [hE14]; dsimp only
                rw [hDR1, hDR2, hWords3, ite_eq_left hCapFit]
                rw [unpackWords_zero_three hw64 _ capAddr (Function.update_self ..)]
              have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
                  ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) dEnd.regs ≤ T + 40 := by
                dsimp [ramInstrPreCost]; rw [hDR2, hWords3]; omega
              have hDataEq : (RAMData.mk ((d8.set rT1 capAddr).set rT3 0).regs
                  (Function.update d8.mem capAddr 0)).set rT2 3 = dEnd := rfl
              rw [hDataEq]
              refine ⟨[false, false, false],
                { pc := clampPC + 14, data := dEnd,
                  time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
                  queries := c_p.queries,
                  touched := insert capAddr (insert (c_p.data.regs ptr) (insert capAddr (insert capAddr tch_b))) ∪
                    Finset.Ico capAddr (capAddr + 1) }, ?_, ?_⟩
              · exact ramRunWithin_det_halt impl hE14 hPreH hHaltStep (by dsimp; omega)
              · refine ⟨by dsimp; omega, rfl,
                  ⟨fun r h1 h2 h3 => ?_, fun a ha => ?_, hTchIcoCap _ (hTchInsCap _ hTchMid)⟩,
                  fun hLe => by omega, ?_⟩
                · dsimp only [dEnd]
                  rw [Function.update_of_ne h2, reg_set_ne _ h3.symm, reg_set_ne _ h1.symm, hD8Other r h1 h2 h3]
                · dsimp only [dEnd, d8, d7, d5, memL, RAMData.set]
                  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hMemAg a ha]
                · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
                  cases hOut : out with
                  | nil => exfalso; rw [hOut] at hOutLen; simp at hOutLen; omega
                  | cons b0 tl =>
                      have hb0 : b0 = false := by
                        have := hHead; simp only [hBit, decide_false] at this
                        simpa [out, hOut] using this
                      subst hb0; rw [hOut] at hOutLen
                      exact ⟨fun hLe => by omega, fun _ => rfl⟩
          · simp only [hGt, ↓reduceIte]
            have hF1 : fb1 - 3 = (fb1 - 4) + 1 := by omega
            rw [hF1]
            have hHaltStep : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr true false p)
                { pc := clampPC + 3, data := d2, time := c_p.time + pTime + 4 + 1 + 1 + 1,
                  queries := c_p.queries, touched := insert capAddr tch_b } =
                pure (.halt out
                  { pc := clampPC + 3, data := d2,
                    time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                    queries := c_p.queries,
                    touched := insert capAddr tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }) := by
              unfold ramStep; rw [hE3]; dsimp only
              rw [hR1, hR2]; dsimp only [d2, RAMData.set]; rw [hd1Mem, ite_eq_left hFitH, hOutAg]
            have hPreH : c_p.time + pTime + 4 + 1 + 1 + 1 +
                ramInstrPreCost w RAMMacros.none (.halt rT1 rT2) d2.regs ≤ T + 40 := by
              dsimp [ramInstrPreCost]; rw [hR2]; omega
            refine ⟨out,
              { pc := clampPC + 3, data := d2,
                time := c_p.time + pTime + 4 + 1 + 1 + 1 + 1 + wordsFor w (c_p.data.regs len),
                queries := c_p.queries,
                touched := insert capAddr tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }, ?_, ?_⟩
            · exact ramRunWithin_det_halt impl hE3 hPreH hHaltStep (by dsimp; omega)
            · refine ⟨by dsimp; omega, rfl,
                ⟨fun r h1 h2 h3 => ?_, fun a ha => by dsimp only [d2, RAMData.set]; rw [hd1Mem]; exact hMemAg a ha,
                 hTchUnion _ (hTchInsCap _ hTchB)⟩,
                fun _ => rfl, ?_⟩
              · dsimp only [d2]
                rw [reg_set_ne _ h3.symm, reg_set_ne _ h3.symm, hd1Other r h1 h2 h3]
              · rw [ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
                cases hOut : out with
                | nil => rfl
                | cons b0 tl =>
                    rw [hOut] at hOutLen
                    cases b0 <;> [exact ⟨fun _ => rfl, fun h => by omega⟩; rfl]

/-- Deterministic execution of the 15-instruction `clampPrefix` (`isResume = false`), leaving
`mem[capAddr] = capVal`, modifying ONLY `{rT1, rT2, rT3}` and `mem[capAddr]`, and reaching PC `15`
in `pTime ≤ 14` steps. -/
private theorem clampPrefix_exec {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    {S : Setup} {w T capAddr : ℕ} {isPre : Bool}
    (p : RAMProgram numRegs) (t : KeyIndQuery S) (c₀ : RAMCfg numRegs)
    (hw64 : 64 ≤ w) (hCapFit0 : Fits w capAddr)
    (hPc0 : c₀.pc = 0) (hTime0 : c₀.time = 0) (hQ0 : c₀.queries = 0)
    (hUnp : unpackWords w c₀.data.mem 1 (BitCodec.encode t).length = BitCodec.encode t) :
    let capVal := if isPre then hybridShcrAnsBudget S t + 1 else hybridShcrAnsBudget S t
    ∃ (pTime : ℕ) (regs₁ : Fin numRegs → ℕ),
      pTime ≤ 14 ∧
      (∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → regs₁ r = c₀.data.regs r) ∧
      ∀ f : ℕ,
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre false p) (T + 40) (f + pTime) c₀) =
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre false p) (T + 40) f
          { pc := 15
            data := ⟨regs₁, Function.update c₀.data.mem capAddr capVal⟩
            time := pTime
            queries := 0
            touched := insert capAddr (insert 1 c₀.touched) }) := by
  intro capVal
  have hFit : ∀ k ≤ 2 ^ 15 + 1, Fits w k := fun k hk =>
    lt_of_le_of_lt hk (lt_of_lt_of_le (by decide : 2 ^ 15 + 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
  have hP := fun (k : ℕ) (hk : k < 15) =>
    clampPhase_getElem_pfx (capAddr := capAddr) (isPre := isPre) (isResume := false) p hk
  have hP0 : (clampPhase capAddr isPre false p)[0]? = some (.const rT2 1) := by simpa [clampPrefix] using hP 0 (by decide)
  have hP1 : (clampPhase capAddr isPre false p)[1]? = some (.load rT1 rT2) := by simpa [clampPrefix] using hP 1 (by decide)
  have hP2 : (clampPhase capAddr isPre false p)[2]? = some (.const rT2 63) := by simpa [clampPrefix] using hP 2 (by decide)
  have hP3 : (clampPhase capAddr isPre false p)[3]? = some (.bin .and rT3 rT1 rT2) := by simpa [clampPrefix] using hP 3 (by decide)
  have hP4 : (clampPhase capAddr isPre false p)[4]? = some (.const rT2 13) := by simpa [clampPrefix] using hP 4 (by decide)
  have hP5 : (clampPhase capAddr isPre false p)[5]? = some (.branch (.eq rT3 rT2) 12) := by simpa [clampPrefix] using hP 5 (by decide)
  have hP6 : (clampPhase capAddr isPre false p)[6]? = some (.const rT2 253) := by simpa [clampPrefix] using hP 6 (by decide)
  have hP7 : (clampPhase capAddr isPre false p)[7]? = some (.bin .and rT3 rT1 rT2) := by simpa [clampPrefix] using hP 7 (by decide)
  have hP8 : (clampPhase capAddr isPre false p)[8]? = some (.const rT2 53) := by simpa [clampPrefix] using hP 8 (by decide)
  have hP9 : (clampPhase capAddr isPre false p)[9]? = some (.branch (.eq rT3 rT2) 12) := by simpa [clampPrefix] using hP 9 (by decide)
  have hP10 : (clampPhase capAddr isPre false p)[10]? = some (.const rT1 (if isPre then 2 ^ 10 + 1 else 2 ^ 10)) := by
    simpa [clampPrefix] using hP 10 (by decide)
  have hP11 : (clampPhase capAddr isPre false p)[11]? = some (.jump 13) := by simpa [clampPrefix] using hP 11 (by decide)
  have hP12 : (clampPhase capAddr isPre false p)[12]? = some (.const rT1 (if isPre then 2 ^ 15 + 1 else 2 ^ 15)) := by
    simpa [clampPrefix] using hP 12 (by decide)
  have hP13 : (clampPhase capAddr isPre false p)[13]? = some (.const rT2 capAddr) := by simpa [clampPrefix] using hP 13 (by decide)
  have hP14 : (clampPhase capAddr isPre false p)[14]? = some (.store rT2 rT1) := by simpa [clampPrefix] using hP 14 (by decide)
  set w0 := c₀.data.mem 1
  have hMask := keyIndQuery_hybridMasks (by omega) t hUnp
  have hFirst6 : ∀ f : ℕ,
      let d5 := ((((c₀.data.set rT2 1).set rT1 w0).set rT2 63).set rT3 (w0 &&& 63)).set rT2 13
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre false p) (T + 40) (f + 6) c₀) =
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre false p) (T + 40) f
        { pc := if w0 &&& 63 = 13 then 12 else 6
          data := d5, time := 6, queries := 0, touched := insert 1 c₀.touched }) := by
    intro f d5
    cases c₀ with
    | mk pc data time queries touched =>
      dsimp only at hPc0 hTime0 hQ0; subst hPc0 hTime0 hQ0
      rw [ramRunWithin_det_step impl hP0 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP0]; dsimp only; rw [ite_eq_left (hFit 1 (by decide))]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hP1 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP1]) (by dsimp; omega)]
      have hL1 : (data.set rT2 1).regs rT2 = 1 := reg_set_eq _ _ _
      have hL1m : (data.set rT2 1).mem = data.mem := rfl
      simp only [hL1, hL1m]
      rw [ramRunWithin_det_step impl hP2 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP2]; dsimp only; rw [ite_eq_left (hFit 63 (by decide))]) (by dsimp; omega)]
      set d2 := ((data.set rT2 1).set rT1 (data.mem 1)).set rT2 63
      have hA1 : d2.regs rT1 = data.mem 1 := by
        dsimp only [d2]; rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
      have hA2 : d2.regs rT2 = 63 := reg_set_eq _ _ _
      have hFitA : Fits w (RAMBinOp.eval .and (d2.regs rT1) (d2.regs rT2)) := by
        rw [hA1, hA2]; exact fits_and_le_right (hFit 63 (by decide))
      rw [ramRunWithin_det_step impl hP3 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP3]; dsimp only; rw [ite_eq_left hFitA]) (by dsimp; omega)]
      dsimp only [RAMBinOp.eval]; rw [hA1, hA2]
      rw [ramRunWithin_det_step impl hP4 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP4]; dsimp only; rw [ite_eq_left (hFit 13 (by decide))]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hP5 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP5]) (by dsimp; omega)]
      simp only [decide_eq_true_eq]
      rfl
  set d5 := ((((c₀.data.set rT2 1).set rT1 w0).set rT2 63).set rT3 (w0 &&& 63)).set rT2 13
  have hd5Other : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → d5.regs r = c₀.data.regs r := by
    intro r h1 h2 h3; dsimp only [d5]
    rw [reg_set_ne _ h2.symm, reg_set_ne _ h3.symm, reg_set_ne _ h2.symm, reg_set_ne _ h1.symm, reg_set_ne _ h2.symm]
  have hd5T1 : d5.regs rT1 = w0 := by
    dsimp only [d5]
    rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_ne _ (by decide : rT3 ≠ rT1),
      reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
  by_cases hM1 : w0 &&& 63 = 13
  · have hVal : capVal = if isPre then 2 ^ 15 + 1 else 2 ^ 15 := by
      cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢
      all_goals first | rfl | exact absurd hM1 hMask.1
    set regs₁ := ((d5.set rT1 capVal).set rT2 capAddr).regs
    refine ⟨9, regs₁, by decide, ?_, fun f => ?_⟩
    · intro r h1 h2 h3; dsimp only [regs₁]
      rw [reg_set_ne _ h2.symm, reg_set_ne _ h1.symm, hd5Other r h1 h2 h3]
    · have h9 : f + 9 = (f + 3) + 6 := by omega
      have hFitV15 : Fits w (if isPre = true then 2 ^ 15 + 1 else 2 ^ 15) :=
        hFit _ (by cases isPre <;> decide)
      rw [h9, hFirst6 (f + 3)]; simp only [hM1, ↓reduceIte]
      rw [ramRunWithin_det_step impl hP12 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP12]; dsimp only; rw [ite_eq_left hFitV15]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hP13 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP13]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hP14 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP14]) (by dsimp; omega)]
      rw [← hVal]
      have hS1 : ((d5.set rT1 capVal).set rT2 capAddr).regs rT2 = capAddr := reg_set_eq _ _ _
      have hS2 : ((d5.set rT1 capVal).set rT2 capAddr).regs rT1 = capVal := by
        rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
      simp only [hS1, hS2]; rfl
  · set d9 := (((d5.set rT2 253).set rT3 (w0 &&& 253)).set rT2 53)
    have hd9Other : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → d9.regs r = c₀.data.regs r := by
      intro r h1 h2 h3; dsimp only [d9]
      rw [reg_set_ne _ h2.symm, reg_set_ne _ h3.symm, reg_set_ne _ h2.symm, hd5Other r h1 h2 h3]
    have hNext4 : ∀ f : ℕ,
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre false p) (T + 40) (f + 10) c₀) =
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre false p) (T + 40) f
          { pc := if w0 &&& 253 = 53 then 12 else 10
            data := d9, time := 10, queries := 0, touched := insert 1 c₀.touched }) := by
      intro f
      have h10 : f + 10 = (f + 4) + 6 := by omega
      rw [h10, hFirst6 (f + 4)]; simp only [hM1, ↓reduceIte]
      rw [ramRunWithin_det_step impl hP6 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP6]; dsimp only; rw [ite_eq_left (hFit 253 (by decide))]) (by dsimp; omega)]
      have hA1 : (d5.set rT2 253).regs rT1 = w0 := by rw [reg_set_ne _ (by decide : rT2 ≠ rT1), hd5T1]
      have hA2 : (d5.set rT2 253).regs rT2 = 253 := reg_set_eq _ _ _
      have hFitA : Fits w (RAMBinOp.eval .and ((d5.set rT2 253).regs rT1) ((d5.set rT2 253).regs rT2)) := by
        rw [hA1, hA2]; exact fits_and_le_right (hFit 253 (by decide))
      rw [ramRunWithin_det_step impl hP7 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP7]; dsimp only; rw [ite_eq_left hFitA]) (by dsimp; omega)]
      dsimp only [RAMBinOp.eval]; rw [hA1, hA2]
      rw [ramRunWithin_det_step impl hP8 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP8]; dsimp only; rw [ite_eq_left (hFit 53 (by decide))]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hP9 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hP9]) (by dsimp; omega)]
      have hB1 : d9.regs rT3 = w0 &&& 253 := by
        dsimp only [d9]; rw [reg_set_ne _ (by decide : rT2 ≠ rT3), reg_set_eq]
      have hB2 : d9.regs rT2 = 53 := reg_set_eq _ _ _
      change simulateQ impl (ramRunWithin w RAMMacros.none _ _ _
        { pc := if decide (d9.regs rT3 = d9.regs rT2) = true then 12 else 10,
          data := d9, time := _, queries := _, touched := _ }) = _
      simp only [hB1, hB2, decide_eq_true_eq]
    by_cases hM2 : w0 &&& 253 = 53
    · have hVal : capVal = if isPre then 2 ^ 15 + 1 else 2 ^ 15 := by
        cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢
        all_goals first | rfl | exact absurd hM2 hMask.2
      set regs₁ := ((d9.set rT1 capVal).set rT2 capAddr).regs
      refine ⟨13, regs₁, by decide, ?_, fun f => ?_⟩
      · intro r h1 h2 h3; dsimp only [regs₁]
        rw [reg_set_ne _ h2.symm, reg_set_ne _ h1.symm, hd9Other r h1 h2 h3]
      · have h13 : f + 13 = (f + 3) + 10 := by omega
        have hFitV15 : Fits w (if isPre = true then 2 ^ 15 + 1 else 2 ^ 15) :=
          hFit _ (by cases isPre <;> decide)
        rw [h13, hNext4 (f + 3)]; simp only [hM2, ↓reduceIte]
        rw [ramRunWithin_det_step impl hP12 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP12]; dsimp only; rw [ite_eq_left hFitV15]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hP13 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP13]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hP14 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP14]) (by dsimp; omega)]
        rw [← hVal]
        have hS1 : ((d9.set rT1 capVal).set rT2 capAddr).regs rT2 = capAddr := reg_set_eq _ _ _
        have hS2 : ((d9.set rT1 capVal).set rT2 capAddr).regs rT1 = capVal := by
          rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
        simp only [hS1, hS2]; rfl
    · have hVal : capVal = if isPre then 2 ^ 10 + 1 else 2 ^ 10 := by
        cases t <;> simp only [hybridShcrAnsBudget, capVal] at hMask ⊢
        all_goals first | rfl | exact absurd hMask hM1 | exact absurd hMask.2 hM2
      set regs₁ := ((d9.set rT1 capVal).set rT2 capAddr).regs
      refine ⟨14, regs₁, by decide, ?_, fun f => ?_⟩
      · intro r h1 h2 h3; dsimp only [regs₁]
        rw [reg_set_ne _ h2.symm, reg_set_ne _ h1.symm, hd9Other r h1 h2 h3]
      · have h14 : f + 14 = (f + 4) + 10 := by omega
        have hFitV10 : Fits w (if isPre = true then 2 ^ 10 + 1 else 2 ^ 10) :=
          hFit _ (by cases isPre <;> decide)
        rw [h14, hNext4 (f + 4)]; simp only [hM2, ↓reduceIte]
        rw [ramRunWithin_det_step impl hP10 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP10]; dsimp only; rw [ite_eq_left hFitV10]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hP11 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP11]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hP13 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP13]; dsimp only; rw [ite_eq_left hCapFit0]) (by dsimp; omega)]
        rw [ramRunWithin_det_step impl hP14 (by dsimp [ramInstrPreCost]; omega)
          (by unfold ramStep; rw [hP14]) (by dsimp; omega)]
        rw [← hVal]
        have hS1 : ((d9.set rT1 capVal).set rT2 capAddr).regs rT2 = capAddr := reg_set_eq _ _ _
        have hS2 : ((d9.set rT1 capVal).set rT2 capAddr).regs rT1 = capVal := by
          rw [reg_set_ne _ (by decide : rT2 ≠ rT1), reg_set_eq]
        simp only [hS1, hS2]; rfl

/-- Executing the 4 `desPrologueN` instructions synchronizes ALL 16 registers between two
configs that agree outside `{rT1, rT2, rT3}` and on memory `< capAddr`. -/
private theorem desPrologue_regs_eq {r1 r2 : Fin numRegs → ℕ} {m1 m2 : ℕ → ℕ} {capAddr : ℕ}
    (h0 : 0 < capAddr)
    (hReg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → r1 r = r2 r)
    (hMem : ∀ a < capAddr, m1 a = m2 a) :
    ((({ regs := r1, mem := m1 } : RAMData numRegs).set rT1 1).set rT2 0 |>.set rT2 (m1 0) |>.set rT3 0).regs =
    ((({ regs := r2, mem := m2 } : RAMData numRegs).set rT1 1).set rT2 0 |>.set rT2 (m2 0) |>.set rT3 0).regs := by
  funext r
  by_cases h3 : r = rT3
  · subst h3; rw [reg_set_eq, reg_set_eq]
  · rw [reg_set_ne _ (Ne.symm h3), reg_set_ne _ (Ne.symm h3)]
    by_cases h2 : r = rT2
    · subst h2; rw [reg_set_eq, reg_set_eq, hMem 0 h0]
    · rw [reg_set_ne _ (Ne.symm h2), reg_set_ne _ (Ne.symm h2),
        reg_set_ne _ (Ne.symm h2), reg_set_ne _ (Ne.symm h2)]
      by_cases h1 : r = rT1
      · subst h1; rw [reg_set_eq, reg_set_eq]
      · rw [reg_set_ne _ (Ne.symm h1), reg_set_ne _ (Ne.symm h1)]; exact hReg r h1 h2 h3

set_option maxHeartbeats 800000 in
/-- Lockstep `CoupPure` for an **unwrapped** program `p` starting from synchronized registers and
`< capAddr`-agreeing memory whenever `p` halts on `c_o` with `touched < capAddr`. -/
private theorem ramRunWithin_memAgree_coup {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) :
    ∀ (fuel : ℕ) (c_o : RAMCfg numRegs) (mem_c : ℕ → ℕ) (tch_c : Finset ℕ),
      (∀ a < capAddr, mem_c a = c_o.data.mem a) →
      (∀ a ∈ tch_c, a < capAddr + 1) →
      (∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_o)),
        ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) →
      CoupPure
        (fun o' o => ∃ out c_end' c_h,
          o' = some (out, c_end') ∧ o = some (out, c_h) ∧
          c_end'.time = c_h.time ∧ c_end'.queries = c_h.queries ∧
          SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩)
        (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel
          { c_o with data := ⟨c_o.data.regs, mem_c⟩, touched := tch_c }))
        (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_o))
  | 0, c_o, _, _, _, _, hH => by
      exfalso; obtain ⟨_, _, hEq, _⟩ := hH none (by simp [ramRunWithin]); cases hEq
  | fuel + 1, c_o, mem_c, tch_c, hMemAg, hTchC, hH => by
      set c_c : RAMCfg numRegs := { c_o with data := ⟨c_o.data.regs, mem_c⟩, touched := tch_c }
      have hNoNone : none ∉ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c_o)) :=
        fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
      have hPcLt : c_o.pc < p.length := by
        by_contra hGe; apply hNoNone
        have hNone : p[c_o.pc]? = none := List.getElem?_eq_none (by omega)
        simp [ramRunWithin, ramStepWithin, hNone]
      have hp : p[c_o.pc]? = some p[c_o.pc] := List.getElem?_eq_getElem hPcLt
      have hPre : c_o.time + ramInstrPreCost w RAMMacros.none p[c_o.pc] c_o.data.regs ≤ T := by
        by_contra hGt; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hGt]
      have hTchStep : ∀ {c_next : RAMCfg numRegs} {instr : RAMInstr numRegs},
          p[c_o.pc]? = some instr →
          c_o.time + ramInstrPreCost w RAMMacros.none instr c_o.data.regs ≤ T →
          ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_next) →
          c_next.time ≤ T →
          (∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)),
            ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) ∧
          (∀ a ∈ c_next.touched, a < capAddr) := by
        intro c_next instr hpi hprei hsi hti
        have hEq := ramRunWithin_det_step impl (fuel := fuel) hpi hprei hsi hti
        have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)),
            ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
          hH o (by rwa [hEq])
        refine ⟨hH', fun a ha => ?_⟩
        obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)
        obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
        exact hTh a (ramRunWithin_touched_subset impl fuel c_next ho ha)
      cases hI : p[c_o.pc] with
      | const d v =>
          rw [hI] at hp hPre
          have hFit : Fits w v := by by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := c_o.data.set d v, time := c_o.time + 1 }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]; simp [c_o', hFit]
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]; simp [hFit, RAMData.set]
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC (hTchStep hp hPre hSo hT1).1
      | copy d s =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := c_o.data.set d (c_o.data.regs s), time := c_o.time + 1 }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]; rfl
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC (hTchStep hp hPre hSo hT1).1
      | bin f d i j =>
          rw [hI] at hp hPre
          have hFit : Fits w (f.eval (c_o.data.regs i) (c_o.data.regs j)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := c_o.data.set d (f.eval (c_o.data.regs i) (c_o.data.regs j)), time := c_o.time + 1 }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]; simp [c_o', hFit]
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]; simp [hFit, RAMData.set]
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC (hTchStep hp hPre hSo hT1).1
      | load d a =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := c_o.data.set d (c_o.data.mem (c_o.data.regs a)), time := c_o.time + 1, touched := insert (c_o.data.regs a) c_o.touched }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSo hT1
          have haLt : c_o.data.regs a < capAddr := hTchNext (c_o.data.regs a) (Finset.mem_insert_self _ _)
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := insert (c_o.data.regs a) tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]; dsimp only; rw [hMemAg _ haLt]; rfl
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c (insert (c_o.data.regs a) tch_c) hMemAg
            (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | h1; omega; exact hTchC x h1) hH'
      | store a s =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := ⟨c_o.data.regs, Function.update c_o.data.mem (c_o.data.regs a) (c_o.data.regs s)⟩, time := c_o.time + 1, touched := insert (c_o.data.regs a) c_o.touched }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSo hT1
          have haLt : c_o.data.regs a < capAddr := hTchNext (c_o.data.regs a) (Finset.mem_insert_self _ _)
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, Function.update mem_c (c_o.data.regs a) (c_o.data.regs s)⟩, touched := insert (c_o.data.regs a) tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          refine ramRunWithin_memAgree_coup impl hNE p fuel c_o'
            (Function.update mem_c (c_o.data.regs a) (c_o.data.regs s)) (insert (c_o.data.regs a) tch_c)
            (fun x hx => by by_cases hxa : x = c_o.data.regs a; subst hxa; simp [c_o']; simp [c_o', Function.update_of_ne hxa, hMemAg x hx])
            (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | h1; omega; exact hTchC x h1) hH'
      | jump t =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_o' : RAMCfg numRegs := { c_o with pc := t, time := c_o.time + 1 }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o']; rw [hp]
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC (hTchStep hp hPre hSo hT1).1
      | branch cnd t =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set holds := match cnd with | .eq i j => decide (c_o.data.regs i = c_o.data.regs j) | .lt i j => decide (c_o.data.regs i < c_o.data.regs j)
          set c_o' : RAMCfg numRegs := { c_o with pc := if holds = true then t else c_o.pc + 1, time := c_o.time + 1 }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.next c_o') := by
            unfold ramStep; rw [hp]; dsimp only [c_o', holds]
            cases cnd with
            | eq i j => by_cases hC : c_o.data.regs i = c_o.data.regs j <;> simp [hC]
            | lt i j => by_cases hC : c_o.data.regs i < c_o.data.regs j <;> simp [hC]
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.next { c_o' with data := ⟨c_o'.data.regs, mem_c⟩, touched := tch_c }) := by
            unfold ramStep; dsimp only [c_c, c_o', holds]; rw [hp]; dsimp only
            cases cnd with
            | eq i j => by_cases hC : c_o.data.regs i = c_o.data.regs j <;> simp [hC]
            | lt i j => by_cases hC : c_o.data.regs i < c_o.data.regs j <;> simp [hC]
          rw [ramRunWithin_det_step impl hp hPre hSo hT1,
            ramRunWithin_det_step impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hT1]
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC (hTchStep hp hPre hSo hT1).1
      | halt ptr len =>
          rw [hI] at hp hPre
          have hFitH : Fits w (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hTimeH : c_o.time + 1 + wordsFor w (c_o.data.regs len) ≤ T := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFitH, h]
          set out0 := unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len)
          set c_h0 : RAMCfg numRegs :=
            { c_o with
              time := c_o.time + 1 + wordsFor w (c_o.data.regs len)
              touched := c_o.touched ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) }
          have hSo : ramStep (spec := spec) w RAMMacros.none p c_o = pure (.halt out0 c_h0) := by
            unfold ramStep; rw [hp]; simp [out0, c_h0, hFitH]
          have hEqO := ramRunWithin_det_halt impl (fuel := fuel) hp hPre hSo hTimeH
          obtain ⟨out₂, c_h₂, hEqS, hTh⟩ := hH (some (out0, c_h0)) (by rw [hEqO]; simp)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEqS)
          have hOutAg : unpackWords w mem_c (c_o.data.regs ptr) (c_o.data.regs len) = out0 :=
            unpackWords_congr_mem fun a h1 h2 => hMemAg a (hTh a (Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨h1, h2⟩)))
          have hSc : ramStep (spec := spec) w RAMMacros.none p c_c =
              pure (.halt out0
                { c_c with
                  time := c_o.time + 1 + wordsFor w (c_o.data.regs len)
                  touched := tch_c ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) }) := by
            unfold ramStep; dsimp only [c_c]; rw [hp]; simp [hFitH, hOutAg]
          rw [hEqO, ramRunWithin_det_halt impl (c := c_c) (by simpa [c_c] using hp) (by simpa [c_c] using hPre) hSc hTimeH]
          refine CoupPure.pure ⟨_, _, _, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, hMemAg, fun a ha => ?_⟩
          rcases Finset.mem_union.1 ha with h1 | h2
          · exact hTchC a h1
          · exact Nat.lt_succ_of_lt (hTh a (Finset.mem_union_right _ h2))
      | rand d s =>
          rw [hI] at hp hPre
          have hT1 : c_o.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          dsimp only [ramRunWithin]
          rw [simulateQ_bind, simulateQ_bind]
          unfold ramStepWithin; dsimp only [c_c]; rw [hp]; simp only [hPre, ↓reduceIte]
          unfold ramStep; rw [hp]; simp only [bind_assoc, simulateQ_bind]
          refine CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, hv⟩ => ?_
          have hFitV : Fits w v.val := by
            by_contra hNF; apply hNoNone
            simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, hv, by simp [hNF]⟩
          simp only [hFitV, ↓reduceIte, hT1, pure_bind, simulateQ_pure]
          set c_o' : RAMCfg numRegs := { c_o with pc := c_o.pc + 1, data := c_o.data.set d v.val, time := c_o.time + 1 }
          have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_o')),
              ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
            hH o (by
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
                simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, hv, by simpa [c_o', hFitV, hT1] using ho⟩)
          exact ramRunWithin_memAgree_coup impl hNE p fuel c_o' mem_c tch_c hMemAg hTchC hH'
      | query ptr len out outLen =>
          rw [hI] at hp hPre
          have hFQ : Fits w (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) := by
            by_contra hNF; apply hNoNone
            simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hNF]
          rcases hDec : BitCodec.decode (α := spec.Domain)
              (unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len)) with _ | ⟨q, tail⟩
          · exfalso; apply hNoNone
            simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFQ, hDec]
          · -- First show `Ico ptr (ptr + nw)` lies `< capAddr` by picking any `ans` from `hNE`
            have hPtrIco : ∀ a ∈ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)),
                a < capAddr := by
              obtain ⟨ans₀, hans₀⟩ := hNE (.inr q)
              set bits₀ := BitCodec.encode (⟨q, ans₀⟩ : Σ q' : spec.Domain, spec.Range q')
              set ws₀ := packBits w bits₀
              have hFO₀ : Fits w bits₀.length ∧ Fits w (c_o.data.regs out + ws₀.length) := by
                by_contra hNF; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simp [bits₀, ws₀, hNF]⟩
              have hTO₀ : c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws₀.length ≤ T := by
                by_contra hGt; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simp [bits₀, ws₀, hFO₀, hGt]⟩
              set c_q0 : RAMCfg numRegs :=
                { pc := c_o.pc + 1
                  data := ⟨Function.update c_o.data.regs outLen bits₀.length, writeWords c_o.data.mem (c_o.data.regs out) ws₀⟩
                  time := c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws₀.length
                  queries := c_o.queries + 1
                  touched := c_o.touched ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) ∪
                    Finset.Ico (c_o.data.regs out) (c_o.data.regs out + ws₀.length) }
              obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_q0)
              obtain ⟨_, c_h, rfl, hTh⟩ := hH o (by
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simpa [bits₀, ws₀, hFO₀, hTO₀, c_q0] using ho⟩)
              intro a ha
              exact hTh a (ramRunWithin_touched_subset impl fuel c_q0 ho (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
            have hQMemAg : unpackWords w mem_c (c_o.data.regs ptr) (c_o.data.regs len) =
                unpackWords w c_o.data.mem (c_o.data.regs ptr) (c_o.data.regs len) :=
              unpackWords_congr_mem fun a h1 h2 => hMemAg a (hPtrIco a (Finset.mem_Ico.2 ⟨h1, h2⟩))
            dsimp only [ramRunWithin]
            rw [simulateQ_bind, simulateQ_bind]
            unfold ramStepWithin; dsimp only [c_c]; rw [hp]; simp only [hPre, ↓reduceIte]
            unfold ramStep; rw [hp]; simp only [hFQ, hQMemAg, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
            refine CoupPure.bind (coupPure_refl_mem _) fun ans _ ⟨rfl, hans⟩ => ?_
            set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
            set ws := packBits w bits
            have hFO : Fits w bits.length ∧ Fits w (c_o.data.regs out + ws.length) := by
              by_contra hNF; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hNF]⟩
            have hTO : c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws.length ≤ T := by
              by_contra hGt; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hFO, hGt]⟩
            simp only [hFO, hTO, and_self, ↓reduceIte, pure_bind, simulateQ_pure]
            set c_o' : RAMCfg numRegs :=
              { pc := c_o.pc + 1
                data := ⟨Function.update c_o.data.regs outLen bits.length, writeWords c_o.data.mem (c_o.data.regs out) ws⟩
                time := c_o.time + 1 + wordsFor w (c_o.data.regs len) + ws.length
                queries := c_o.queries + 1
                touched := c_o.touched ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) ∪
                  Finset.Ico (c_o.data.regs out) (c_o.data.regs out + ws.length) }
            have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_o')),
                ∃ out' c_h, o = some (out', c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
              hH o (by
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans, hans, by simpa [bits, ws, hFO, hTO, c_o'] using ho⟩)
            have hOutIco : ∀ a ∈ Finset.Ico (c_o.data.regs out) (c_o.data.regs out + ws.length), a < capAddr := by
              obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_o')
              obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
              intro a ha
              exact hTh a (ramRunWithin_touched_subset impl fuel c_o' ho (Finset.mem_union_right _ ha))
            refine ramRunWithin_memAgree_coup impl hNE p fuel c_o'
              (writeWords mem_c (c_o.data.regs out) ws)
              (tch_c ∪ Finset.Ico (c_o.data.regs ptr) (c_o.data.regs ptr + wordsFor w (c_o.data.regs len)) ∪
                Finset.Ico (c_o.data.regs out) (c_o.data.regs out + ws.length))
              (fun a ha => by
                dsimp only [c_o']
                by_cases hin : c_o.data.regs out ≤ a ∧ a < c_o.data.regs out + ws.length
                · obtain ⟨j, rfl⟩ : ∃ j, a = c_o.data.regs out + j := ⟨a - c_o.data.regs out, by omega⟩
                  rw [writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
                · have hout : a < c_o.data.regs out ∨ c_o.data.regs out + ws.length ≤ a := by omega
                  rw [writeWords_out _ _ _ _ hout, writeWords_out _ _ _ _ hout, hMemAg a ha])
              (fun a ha => by
                rcases Finset.mem_union.1 ha with h12 | h3
                · rcases Finset.mem_union.1 h12 with h1 | h2
                  · exact hTchC a h1
                  · exact Nat.lt_succ_of_lt (hPtrIco a h2)
                · exact Nat.lt_succ_of_lt (hOutIco a h3)) hH'
      | «macro» _ _ _ _ _ =>
          rw [hI] at hp; exfalso; apply hNoNone
          simp [ramRunWithin, ramStepWithin, hp, ramStep, RAMMacros.none]

/-- End-to-end `CoupPure` simulation for any **unwrapped** phase `p` with `HasDesPrologue p`
(`chDoneP`, `finishP`) running on `snap_c` vs unmodified shadow `snap_o`. -/
theorem plainPhase_agree_coup {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) (bs : List Bool)
    {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapPos : 1 < capAddr) (hDes : HasDesPrologue p)
    (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    CoupPure
      (fun o' o => ∃ out c_end' c_h,
        o' = some (out, c_end') ∧ o = some (out, c_h) ∧
        c_end'.time = c_h.time ∧ c_end'.queries = c_h.queries ∧
        SnapAgree capAddr ⟨c_end'.data, c_end'.touched⟩ ⟨c_h.data, c_h.touched⟩)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_c bs))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) := by
  have hNoNoneP : none ∉ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) :=
    fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
  have hFitLoad : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1) := by
    by_contra hNF; apply hNoNoneP; simp [ramRunPhase, ramLoad, hNF]
  set ws := packBits w bs
  set c_c0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_c.data.regs, writeWords snap_c.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_c.touched ∪ Finset.range (ws.length + 1) }
  set c_o0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_o.data.regs, writeWords snap_o.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_o.touched ∪ Finset.range (ws.length + 1) }
  have hLoadC : ramLoad w snap_c bs = some c_c0 := by simp [ramLoad, c_c0, ws, hFitLoad]
  have hLoadO : ramLoad w snap_o bs = some c_o0 := by simp [ramLoad, c_o0, ws, hFitLoad]
  simp only [ramRunPhase, hLoadC, hLoadO]
  have hHO : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := by
    simpa [ramRunPhase, hLoadO] using hH
  have hRangeLt : ∀ a ∈ Finset.range (ws.length + 1), a < capAddr := by
    obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)
    obtain ⟨_, c_h, rfl, hTh⟩ := hHO o ho
    intro a ha; exact hTh a (ramRunWithin_touched_subset impl T c_o0 ho (Finset.mem_union_right _ ha))
  have hTchC0 : ∀ a ∈ c_c0.touched, a < capAddr + 1 := fun a ha => by
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hAg.2.2 a h1
    · exact Nat.lt_succ_of_lt (hRangeLt a h2)
  have hMemAg0 : ∀ a < capAddr, c_c0.data.mem a = c_o0.data.mem a := fun a ha => by
    dsimp only [c_c0, c_o0]
    by_cases hin : a < (bs.length :: ws).length
    · rw [show a = 0 + a by omega, writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
    · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), writeWords_out _ _ _ _ (Or.inr (by omega)), hAg.2.1 a ha]
  have hFit0 : Fits w 0 := lt_of_lt_of_le (by decide : 0 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  obtain ⟨hD0, hD1, hD2, hD3⟩ := hDes
  have hTge4 : 4 ≤ T := by
    by_contra hLt
    have hNone : none ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)) := by
      rcases (by omega : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3) with rfl | rfl | rfl | rfl
      · simp [ramRunWithin]
      · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp [c_o0]; omega)]
        simp [ramRunWithin]
      · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp [c_o0]; omega)]
        rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp [c_o0]; omega)]
        simp [ramRunWithin]
      · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp [c_o0]; omega)]
        rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp [c_o0]; omega)]
        rw [ramRunWithin_det_step impl hD2 (by dsimp [ramInstrPreCost, c_o0]; omega)
          (by unfold ramStep; dsimp only [c_o0]; rw [hD2]) (by dsimp [c_o0]; omega)]
        simp [ramRunWithin]
    obtain ⟨_, _, hEq, _⟩ := hHO none hNone; cases hEq
  have hStep4 : ∀ (c : RAMCfg numRegs), c.pc = 0 → c.time = 0 → c.queries = 0 →
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c) =
      simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (T - 4)
        { pc := 4
          data := (((c.data.set rT1 1).set rT2 0).set rT2 (c.data.mem 0)).set rT3 0
          time := 4, queries := 0, touched := insert 0 c.touched }) := by
    intro c hpc ht hq
    cases c with | mk pc d tm qr tch =>
      dsimp only at hpc ht hq; subst hpc ht hq
      have hTs : T = (T - 4) + 1 + 1 + 1 + 1 := by omega
      rw [congrArg (fun f => simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T f
        { pc := 0, data := d, time := 0, queries := 0, touched := tch })) hTs]
      rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hD2 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD2]) (by dsimp; omega)]
      have h0r : ((d.set rT1 1).set rT2 0).regs rT2 = 0 := reg_set_eq _ _ _
      simp only [h0r]; dsimp only [RAMData.set]
      rw [ramRunWithin_det_step impl hD3 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD3]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rfl
  rw [hStep4 c_c0 rfl rfl rfl, hStep4 c_o0 rfl rfl rfl]
  rw [hStep4 c_o0 rfl rfl rfl] at hHO
  have hRegsEq := desPrologue_regs_eq (by omega) hAg.1 hMemAg0
  set c_o4 : RAMCfg numRegs :=
    { pc := 4, data := (((c_o0.data.set rT1 1).set rT2 0).set rT2 (c_o0.data.mem 0)).set rT3 0,
      time := 4, queries := 0, touched := insert 0 c_o0.touched }
  have hC4Eq :
      ({ pc := 4, data := (((c_c0.data.set rT1 1).set rT2 0).set rT2 (c_c0.data.mem 0)).set rT3 0,
         time := 4, queries := 0, touched := insert 0 c_c0.touched } : RAMCfg numRegs) =
      { c_o4 with data := ⟨c_o4.data.regs, c_c0.data.mem⟩, touched := insert 0 c_c0.touched } := by
    dsimp only [c_o4]; congr 1; dsimp only [RAMData.set] at hRegsEq ⊢; congr 1
  rw [hC4Eq]
  exact ramRunWithin_memAgree_coup impl hNE p (T - 4) c_o4 c_c0.data.mem (insert 0 c_c0.touched)
    hMemAg0 (fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h1; omega; exact hTchC0 a h1) hHO

set_option maxHeartbeats 900000 in
/-- Lockstep `CoupPure` simulation of `clampBody` + `clampEpilogue` against `p` from synchronized
registers and `< capAddr`-agreeing memory. -/
private theorem ramRunWithin_clampBody_coup {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {capVal pTime : ℕ}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hPTime : pTime ≤ 14)
    (hCapGe : 2 ^ 10 ≤ capVal) (hCapRes : isResume = true → capVal = 2 ^ 15) :
    ∀ (fuel fuel_b : ℕ), fuel + 26 ≤ fuel_b →
      ∀ (c_p : RAMCfg numRegs) (mem_b : ℕ → ℕ) (tch_b : Finset ℕ),
        (∀ a < capAddr, mem_b a = c_p.data.mem a) →
        (isResume = false → mem_b capAddr = capVal) →
        (∀ a ∈ tch_b, a < capAddr + 1) →
        (∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_p)),
          ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) →
        CoupPure
          (fun o' o => ∃ out' c_end' out c_h,
            o' = some (out', c_end') ∧ o = some (out, c_h) ∧
            ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h)
          (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
            (clampPhase capAddr isPre isResume p) (T + 40) fuel_b
            { pc := clampOffAux (clampPrefix capAddr isPre isResume).length p c_p.pc
              data := ⟨c_p.data.regs, mem_b⟩
              time := c_p.time + pTime
              queries := c_p.queries
              touched := tch_b }))
          (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_p))
  | 0, _, _, c_p, _, _, _, _, _, hH => by
      exfalso; obtain ⟨_, _, hEq, _⟩ := hH none (by simp [ramRunWithin]); cases hEq
  | fuel + 1, fuel_b, hFuelB, c_p, mem_b, tch_b, hMemAg, hMemCap, hTchB, hH => by
      set pfxLen := (clampPrefix capAddr isPre isResume).length
      set clampPC := clampOffAux pfxLen p p.length
      set c_b : RAMCfg numRegs :=
        { pc := clampOffAux pfxLen p c_p.pc, data := ⟨c_p.data.regs, mem_b⟩,
          time := c_p.time + pTime, queries := c_p.queries, touched := tch_b }
      have hNoNone : none ∉ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (fuel + 1) c_p)) :=
        fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
      have hPcLt : c_p.pc < p.length := by
        by_contra hGe; apply hNoNone
        have hNone : p[c_p.pc]? = none := List.getElem?_eq_none (by omega)
        simp [ramRunWithin, ramStepWithin, hNone]
      have hp : p[c_p.pc]? = some p[c_p.pc] := List.getElem?_eq_getElem hPcLt
      have hPre : c_p.time + ramInstrPreCost w RAMMacros.none p[c_p.pc] c_p.data.regs ≤ T := by
        by_contra hGt; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hGt]
      obtain ⟨fb', rfl⟩ : ∃ fb', fuel_b = fb' + 1 := ⟨fuel_b - 1, by omega⟩
      have hFuelB' : fuel + 26 ≤ fb' := by omega
      have hTchStep : ∀ {c_next : RAMCfg numRegs} {instr : RAMInstr numRegs},
          p[c_p.pc]? = some instr →
          c_p.time + ramInstrPreCost w RAMMacros.none instr c_p.data.regs ≤ T →
          ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_next) →
          c_next.time ≤ T →
          (∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)),
            ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) ∧
          (∀ a ∈ c_next.touched, a < capAddr) := by
        intro c_next instr hpi hprei hsi hti
        have hEq := ramRunWithin_det_step impl (fuel := fuel) hpi hprei hsi hti
        have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)),
            ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
          hH o (by rwa [hEq])
        refine ⟨hH', fun a ha => ?_⟩
        obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_next)
        obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
        exact hTh a (ramRunWithin_touched_subset impl fuel c_next ho ha)
      have hTm1 : c_p.time + pTime + 1 = c_p.time + 1 + pTime := by omega
      cases hI : p[c_p.pc] with
      | halt ptr len =>
          rw [hI] at hp hPre
          have hFitH : Fits w (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hTimeH : c_p.time + 1 + wordsFor w (c_p.data.regs len) ≤ T := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFitH, h]
          set out0 := unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len)
          set c_h0 : RAMCfg numRegs :=
            { c_p with
              time := c_p.time + 1 + wordsFor w (c_p.data.regs len)
              touched := c_p.touched ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) }
          have hStepP : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.halt out0 c_h0) := by
            unfold ramStep; rw [hp]; simp [out0, c_h0, hFitH]
          have hEqP := ramRunWithin_det_halt impl (fuel := fuel) hp hPre hStepP hTimeH
          obtain ⟨out₂, c_h₂, hEqS, hTh⟩ := hH (some (out0, c_h0)) (by rw [hEqP]; simp)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEqS)
          have hTchOut : ∀ a ∈ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)),
              a < capAddr := fun a ha => hTh a (Finset.mem_union_right _ ha)
          obtain ⟨out', c_end', hExecEpi, hPost⟩ :=
            clampEpilogue_exec impl p hw64 hCapFit hCapGe hCapRes hPcLt hI hFitH hTimeH
              (fb := fb' + 1) (by omega) hPTime hMemAg hMemCap hTchB hTchOut
          rw [hExecEpi, hEqP]
          exact CoupPure.pure ⟨out', c_end', _, _, rfl, rfl, hPost⟩
      | const d v =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.const d v) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hFit : Fits w v := by by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := c_p.pc + 1, data := c_p.data.set d v, time := c_p.time + 1 }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]; simp [c_p', hFit]
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; simp only [hFit, ↓reduceIte, hPc', hTm1, RAMData.set]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b tch_b hMemAg hMemCap hTchB (hTchStep hp hPre hSp hT1).1
      | copy d s =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.copy d s) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := c_p.pc + 1, data := c_p.data.set d (c_p.data.regs s), time := c_p.time + 1 }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; simp only [hPc', hTm1, RAMData.set]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b tch_b hMemAg hMemCap hTchB (hTchStep hp hPre hSp hT1).1
      | bin f d i j =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.bin f d i j) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hFit : Fits w (f.eval (c_p.data.regs i) (c_p.data.regs j)) := by
            by_contra h; apply hNoNone; simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, h]
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := c_p.pc + 1, data := c_p.data.set d (f.eval (c_p.data.regs i) (c_p.data.regs j)), time := c_p.time + 1 }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]; simp [c_p', hFit]
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; simp only [hFit, ↓reduceIte, hPc', hTm1, RAMData.set]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b tch_b hMemAg hMemCap hTchB (hTchStep hp hPre hSp hT1).1
      | load d a =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.load d a) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := c_p.pc + 1, data := c_p.data.set d (c_p.data.mem (c_p.data.regs a)), time := c_p.time + 1, touched := insert (c_p.data.regs a) c_p.touched }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSp hT1
          have haLt : c_p.data.regs a < capAddr := hTchNext (c_p.data.regs a) (Finset.mem_insert_self _ _)
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := insert (c_p.data.regs a) tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; dsimp only; rw [hMemAg _ haLt, hPc', hTm1]; rfl
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b (insert (c_p.data.regs a) tch_b) hMemAg hMemCap
            (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | h1; omega; exact hTchB x h1) hH'
      | store a s =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.store a s) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := c_p.pc + 1, data := ⟨c_p.data.regs, Function.update c_p.data.mem (c_p.data.regs a) (c_p.data.regs s)⟩, time := c_p.time + 1, touched := insert (c_p.data.regs a) c_p.touched }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]
          obtain ⟨hH', hTchNext⟩ := hTchStep hp hPre hSp hT1
          have haLt : c_p.data.regs a < capAddr := hTchNext (c_p.data.regs a) (Finset.mem_insert_self _ _)
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, Function.update mem_b (c_p.data.regs a) (c_p.data.regs s)⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := insert (c_p.data.regs a) tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; simp only [hPc', hTm1]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          refine ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' (Function.update mem_b (c_p.data.regs a) (c_p.data.regs s))
            (insert (c_p.data.regs a) tch_b)
            (fun x hx => by by_cases hxa : x = c_p.data.regs a; subst hxa; simp [c_p']; simp [c_p', Function.update_of_ne hxa, hMemAg x hx])
            (fun hRes => by rw [Function.update_of_ne (by omega)]; exact hMemCap hRes)
            (fun x hx => by rcases Finset.mem_insert.1 hx with rfl | h1; omega; exact hTchB x h1) hH'
      | jump t =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? =
              some (.jump (clampTarget pfxLen clampPC p t)) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set c_p' : RAMCfg numRegs := { c_p with pc := t, time := c_p.time + 1 }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]
          have hH' := (hTchStep hp hPre hSp hT1).1
          have htLt : t < p.length := by
            by_contra hGe
            rcases fuel with _ | fuel'
            · obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [ramRunWithin]); cases hEq
            · have hNone : p[t]? = none := List.getElem?_eq_none (by omega)
              obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [ramRunWithin, ramStepWithin, c_p', hNone]); cases hEq
          have hTgt : clampTarget pfxLen clampPC p t = clampOffAux pfxLen p t := by simp [clampTarget, htLt]
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; dsimp only; rw [hTgt, hTm1]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b tch_b hMemAg hMemCap hTchB hH'
      | branch cnd t =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? =
              some (.branch cnd (clampTarget pfxLen clampPC p t)) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          set holds := match cnd with | .eq i j => decide (c_p.data.regs i = c_p.data.regs j) | .lt i j => decide (c_p.data.regs i < c_p.data.regs j)
          set pcNext := if holds = true then t else c_p.pc + 1
          set c_p' : RAMCfg numRegs := { c_p with pc := pcNext, time := c_p.time + 1 }
          have hSp : ramStep (spec := spec) w RAMMacros.none p c_p = pure (.next c_p') := by
            unfold ramStep; rw [hp]; dsimp only [c_p', pcNext, holds]
            cases cnd with
            | eq i j => by_cases hC : c_p.data.regs i = c_p.data.regs j <;> simp [hC]
            | lt i j => by_cases hC : c_p.data.regs i < c_p.data.regs j <;> simp [hC]
          have hH' := (hTchStep hp hPre hSp hT1).1
          have hPcNextEq : (if holds = true then clampTarget pfxLen clampPC p t else clampOffAux pfxLen p c_p.pc + 1) =
              clampOffAux pfxLen p pcNext := by
            by_cases hh : holds = true
            · simp only [hh, ↓reduceIte, pcNext]
              have htLt : t < p.length := by
                by_contra hGe
                rcases fuel with _ | fuel'
                · obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [ramRunWithin]); cases hEq
                · have hNone : p[t]? = none := List.getElem?_eq_none (by omega)
                  obtain ⟨_, _, hEq, _⟩ := hH' none (by simp [ramRunWithin, ramStepWithin, c_p', pcNext, hh, hNone]); cases hEq
              simp [clampTarget, htLt]
            · have hh' : holds = false := Bool.eq_false_iff.mpr hh
              simp only [hh', Bool.false_eq_true, ↓reduceIte, pcNext]
              rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hSb : ramStep (spec := spec) w RAMMacros.none (clampPhase capAddr isPre isResume p) c_b =
              pure (.next { pc := clampOffAux pfxLen p c_p'.pc, data := ⟨c_p'.data.regs, mem_b⟩, time := c_p'.time + pTime, queries := c_p'.queries, touched := tch_b }) := by
            unfold ramStep; dsimp only [c_b, c_p']; rw [hp']; dsimp only
            rw [← hPcNextEq, hTm1]
            cases cnd with
            | eq i j => by_cases hC : c_p.data.regs i = c_p.data.regs j <;> simp [holds, hC]
            | lt i j => by_cases hC : c_p.data.regs i < c_p.data.regs j <;> simp [holds, hC]
          rw [ramRunWithin_det_step impl hp hPre hSp hT1,
            ramRunWithin_det_step impl (c := c_b) hp' (by dsimp [ramInstrPreCost, c_b]; omega) hSb (by dsimp [c_p']; omega)]
          exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
            fuel fb' hFuelB' c_p' mem_b tch_b hMemAg hMemCap hTchB hH'
      | rand d s =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? = some (.rand d s) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hT1 : c_p.time + 1 ≤ T := by dsimp [ramInstrPreCost] at hPre; omega
          have hT1b : c_b.time + 1 ≤ T + 40 := by dsimp [c_b]; omega
          have hPreB : c_b.time + ramInstrPreCost w RAMMacros.none (.rand d s) c_b.data.regs ≤ T + 40 := by
            dsimp [ramInstrPreCost, c_b]; omega
          dsimp only [ramRunWithin]
          rw [simulateQ_bind, simulateQ_bind]
          unfold ramStepWithin; rw [hp, hp']; simp only [hPre, hPreB, ↓reduceIte]
          unfold ramStep; rw [hp, hp']; simp only [bind_assoc, simulateQ_bind]
          refine CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, hv⟩ => ?_
          have hFitV : Fits w v.val := by
            by_contra hNF; apply hNoNone
            simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
              simulateQ_bind, mem_support_bind_iff]
            exact ⟨v, hv, by simp [hNF]⟩
          simp only [hFitV, ↓reduceIte, hT1, hT1b, pure_bind, simulateQ_pure]
          have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel
              { c_p with pc := c_p.pc + 1, data := c_p.data.set d v.val, time := c_p.time + 1 })),
              ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
            hH o (by
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, bind_assoc,
                simulateQ_bind, mem_support_bind_iff]
              exact ⟨v, hv, by simpa [hFitV, hT1] using ho⟩)
          simpa [c_b, hPc', RAMData.set, Nat.add_right_comm] using
            ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
              fuel fb' hFuelB' { c_p with pc := c_p.pc + 1, data := c_p.data.set d v.val, time := c_p.time + 1 }
              mem_b tch_b hMemAg hMemCap hTchB hH'
      | query ptr len out outLen =>
          rw [hI] at hp hPre
          have hp' : (clampPhase capAddr isPre isResume p)[clampOffAux pfxLen p c_p.pc]? =
              some (.query ptr len out outLen) := by
            simpa [hI, clampInstr] using clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
              (isResume := isResume) p hPcLt (k := 0) (by rw [hI]; simp [clampInstr])
          have hPc' : clampOffAux pfxLen p c_p.pc + 1 = clampOffAux pfxLen p (c_p.pc + 1) := by
            rw [clampOffAux_succ pfxLen p hPcLt, hI]; rfl
          have hFQ : Fits w (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) := by
            by_contra hNF; apply hNoNone
            simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hNF]
          rcases hDec : BitCodec.decode (α := spec.Domain)
              (unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len)) with _ | ⟨q, tail⟩
          · exfalso; apply hNoNone
            simp [ramRunWithin, ramStepWithin, hp, hPre, ramStep, hFQ, hDec]
          · have hPtrIco : ∀ a ∈ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)),
                a < capAddr := by
              obtain ⟨ans₀, hans₀⟩ := hNE (.inr q)
              set bits₀ := BitCodec.encode (⟨q, ans₀⟩ : Σ q' : spec.Domain, spec.Range q')
              set ws₀ := packBits w bits₀
              have hFO₀ : Fits w bits₀.length ∧ Fits w (c_p.data.regs out + ws₀.length) := by
                by_contra hNF; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simp [bits₀, ws₀, hNF]⟩
              have hTO₀ : c_p.time + 1 + wordsFor w (c_p.data.regs len) + ws₀.length ≤ T := by
                by_contra hGt; apply hNoNone
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simp [bits₀, ws₀, hFO₀, hGt]⟩
              set c_q0 : RAMCfg numRegs :=
                { pc := c_p.pc + 1
                  data := ⟨Function.update c_p.data.regs outLen bits₀.length, writeWords c_p.data.mem (c_p.data.regs out) ws₀⟩
                  time := c_p.time + 1 + wordsFor w (c_p.data.regs len) + ws₀.length
                  queries := c_p.queries + 1
                  touched := c_p.touched ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                    Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws₀.length) }
              obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_q0)
              obtain ⟨_, c_h, rfl, hTh⟩ := hH o (by
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans₀, by simpa using hans₀, by simpa [bits₀, ws₀, hFO₀, hTO₀, c_q0] using ho⟩)
              intro a ha
              exact hTh a (ramRunWithin_touched_subset impl fuel c_q0 ho (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
            have hQMemAg : unpackWords w mem_b (c_p.data.regs ptr) (c_p.data.regs len) =
                unpackWords w c_p.data.mem (c_p.data.regs ptr) (c_p.data.regs len) :=
              unpackWords_congr_mem fun a h1 h2 => hMemAg a (hPtrIco a (Finset.mem_Ico.2 ⟨h1, h2⟩))
            have hPreB : c_b.time + ramInstrPreCost w RAMMacros.none (.query ptr len out outLen) c_b.data.regs ≤ T + 40 := by
              simp only [ramInstrPreCost, c_b] at hPre ⊢; omega
            dsimp only [ramRunWithin]
            rw [simulateQ_bind, simulateQ_bind]
            unfold ramStepWithin; rw [hp, hp']; simp only [hPre, hPreB, ↓reduceIte]
            unfold ramStep; rw [hp, hp']; simp only [c_b, hFQ, hQMemAg, hDec, ↓reduceIte, bind_assoc, simulateQ_bind]
            refine CoupPure.bind (coupPure_refl_mem _) fun ans _ ⟨rfl, hans⟩ => ?_
            set bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
            set ws := packBits w bits
            have hFO : Fits w bits.length ∧ Fits w (c_p.data.regs out + ws.length) := by
              by_contra hNF; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hNF]⟩
            have hTO : c_p.time + 1 + wordsFor w (c_p.data.regs len) + ws.length ≤ T := by
              by_contra hGt; apply hNoNone
              simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                bind_assoc, simulateQ_bind, mem_support_bind_iff]
              exact ⟨ans, hans, by simp [bits, ws, hFO, hGt]⟩
            have hTOb : c_p.time + pTime + 1 + wordsFor w (c_p.data.regs len) + ws.length ≤ T + 40 := by omega
            simp only [hFO, hTO, hTOb, and_self, ↓reduceIte, pure_bind, simulateQ_pure]
            set c_p' : RAMCfg numRegs :=
              { pc := c_p.pc + 1
                data := ⟨Function.update c_p.data.regs outLen bits.length, writeWords c_p.data.mem (c_p.data.regs out) ws⟩
                time := c_p.time + 1 + wordsFor w (c_p.data.regs len) + ws.length
                queries := c_p.queries + 1
                touched := c_p.touched ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                  Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length) }
            have hH' : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_p')),
                ∃ out' c_h, o = some (out', c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := fun o ho =>
              hH o (by
                simp only [ramRunWithin, ramStepWithin, hp, hPre, ↓reduceIte, ramStep, hFQ, hDec,
                  bind_assoc, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans, hans, by simpa [bits, ws, hFO, hTO, c_p'] using ho⟩)
            have hOutIco : ∀ a ∈ Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length), a < capAddr := by
              obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T fuel c_p')
              obtain ⟨_, c_h, rfl, hTh⟩ := hH' o ho
              intro a ha
              exact hTh a (ramRunWithin_touched_subset impl fuel c_p' ho (Finset.mem_union_right _ ha))
            have hMemCap' : isResume = false → writeWords mem_b (c_p.data.regs out) ws capAddr = capVal := by
              intro hRes
              have hOut : capAddr < c_p.data.regs out ∨ c_p.data.regs out + ws.length ≤ capAddr := by
                by_cases hIn : c_p.data.regs out ≤ capAddr ∧ capAddr < c_p.data.regs out + ws.length
                · exfalso; have := hOutIco capAddr (Finset.mem_Ico.2 hIn); omega
                · omega
              exact (writeWords_out _ _ _ _ hOut).trans (hMemCap hRes)
            have hMemAg' : ∀ a < capAddr, writeWords mem_b (c_p.data.regs out) ws a = c_p'.data.mem a := by
              intro a ha; dsimp only [c_p']
              by_cases hin : c_p.data.regs out ≤ a ∧ a < c_p.data.regs out + ws.length
              · obtain ⟨j, rfl⟩ : ∃ j, a = c_p.data.regs out + j := ⟨a - c_p.data.regs out, by omega⟩
                rw [writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
              · have hout : a < c_p.data.regs out ∨ c_p.data.regs out + ws.length ≤ a := by omega
                rw [writeWords_out _ _ _ _ hout, writeWords_out _ _ _ _ hout, hMemAg a ha]
            have hTchB' : ∀ a ∈ tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length), a < capAddr + 1 := by
              intro a ha
              rcases Finset.mem_union.1 ha with h12 | h3
              · rcases Finset.mem_union.1 h12 with h1 | h2
                · exact hTchB a h1
                · exact Nat.lt_succ_of_lt (hPtrIco a h2)
              · exact Nat.lt_succ_of_lt (hOutIco a h3)
            have hCfgEq :
                ({ pc := clampOffAux pfxLen p c_p.pc + 1
                   data := { regs := Function.update c_p.data.regs outLen bits.length
                             mem := writeWords mem_b (c_p.data.regs out) ws }
                   time := c_p.time + pTime + 1 + wordsFor w (c_p.data.regs len) + ws.length
                   queries := c_p.queries + 1
                   touched := tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                     Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length) } : RAMCfg numRegs) =
                { pc := clampOffAux pfxLen p c_p'.pc
                  data := ⟨c_p'.data.regs, writeWords mem_b (c_p.data.regs out) ws⟩
                  time := c_p'.time + pTime
                  queries := c_p'.queries
                  touched := tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                    Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length) } := by
              dsimp only [c_p']; rw [hPc']; congr 1; omega
            rw [hCfgEq]
            exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
              fuel fb' hFuelB' c_p' (writeWords mem_b (c_p.data.regs out) ws)
              (tch_b ∪ Finset.Ico (c_p.data.regs ptr) (c_p.data.regs ptr + wordsFor w (c_p.data.regs len)) ∪
                Finset.Ico (c_p.data.regs out) (c_p.data.regs out + ws.length))
              hMemAg' hMemCap' hTchB' hH'
      | «macro» _ _ _ _ _ =>
          rw [hI] at hp; exfalso; apply hNoNone
          simp [ramRunWithin, ramStepWithin, hp, ramStep, RAMMacros.none]

/-- Helper executing the 4 `desPrologueN` instructions inside `clampBody` (at `pfxLen .. pfxLen + 3`)
in lockstep with `p` (at `0 .. 3`) to synchronize all 16 registers before handing off to
`ramRunWithin_clampBody_coup`. -/
private theorem clampPhase_desSync_coup {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} {isPre isResume : Bool}
    (p : RAMProgram numRegs) {capVal pTime : ℕ}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hPTime : pTime ≤ 14) (hCapGe : 2 ^ 10 ≤ capVal) (hCapRes : isResume = true → capVal = 2 ^ 15)
    (hDes : HasDesPrologue p)
    {c_o0 : RAMCfg numRegs} {regs_b : Fin numRegs → ℕ} {mem_b : ℕ → ℕ} {tch_b : Finset ℕ}
    (hPcO : c_o0.pc = 0) (hTimeO : c_o0.time = 0) (hQO : c_o0.queries = 0)
    (hRegAg : ∀ r, r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → regs_b r = c_o0.data.regs r)
    (hMemAg : ∀ a < capAddr, mem_b a = c_o0.data.mem a)
    (hMemCap : isResume = false → mem_b capAddr = capVal)
    (hTchB : ∀ a ∈ tch_b, a < capAddr + 1)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    CoupPure
      (fun o' o => ∃ out' c_end' out c_h,
        o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h)
      (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre isResume p) (T + 40) (T + 40 - pTime)
        { pc := (clampPrefix capAddr isPre isResume).length
          data := ⟨regs_b, mem_b⟩
          time := pTime
          queries := 0
          touched := tch_b }))
      (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)) := by
  have hFit0 : Fits w 0 := lt_of_lt_of_le (by decide : 0 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  obtain ⟨hD0, hD1, hD2, hD3⟩ := hDes
  have hLen4 : 4 ≤ p.length := by
    by_contra hLt; have := List.getElem?_eq_none (l := p) (i := 3) (by omega); rw [hD3] at this; cases this
  set pfxLen := (clampPrefix capAddr isPre isResume).length
  have hP0 : p[0] = .const rT1 1 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hD0)
  have hP1 : p[1] = .const rT2 0 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hD1)
  have hP2 : p[2] = .load rT2 rT2 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hD2)
  have hP3 : p[3] = .const rT3 0 := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hD3)
  have hOff0 : clampOffAux pfxLen p 0 = pfxLen := by simp [clampOffAux]
  have hOff1 : clampOffAux pfxLen p 1 = pfxLen + 1 := by
    rw [clampOffAux_succ pfxLen p (by omega), hOff0, hP0]; rfl
  have hOff2 : clampOffAux pfxLen p 2 = pfxLen + 2 := by
    rw [clampOffAux_succ pfxLen p (by omega), hOff1, hP1]; rfl
  have hOff3 : clampOffAux pfxLen p 3 = pfxLen + 3 := by
    rw [clampOffAux_succ pfxLen p (by omega), hOff2, hP2]; rfl
  have hOff4 : clampOffAux pfxLen p 4 = pfxLen + 4 := by
    rw [clampOffAux_succ pfxLen p (by omega), hOff3, hP3]; rfl
  have hB0 : (clampPhase capAddr isPre isResume p)[pfxLen]? = some (.const rT1 1) := by
    have h0 := clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
      (isResume := isResume) p (t := 0) (by omega) (k := 0) (by rw [hP0]; simp [clampInstr])
    simpa [pfxLen, hOff0, hP0, clampInstr] using h0
  have hB1 : (clampPhase capAddr isPre isResume p)[pfxLen + 1]? = some (.const rT2 0) := by
    have h1 := clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
      (isResume := isResume) p (t := 1) (by omega) (k := 0) (by rw [hP1]; simp [clampInstr])
    simpa [pfxLen, hOff1, hP1, clampInstr] using h1
  have hB2 : (clampPhase capAddr isPre isResume p)[pfxLen + 2]? = some (.load rT2 rT2) := by
    have h2 := clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
      (isResume := isResume) p (t := 2) (by omega) (k := 0) (by rw [hP2]; simp [clampInstr])
    simpa [pfxLen, hOff2, hP2, clampInstr] using h2
  have hB3 : (clampPhase capAddr isPre isResume p)[pfxLen + 3]? = some (.const rT3 0) := by
    have h3 := clampPhase_getElem_body (capAddr := capAddr) (isPre := isPre)
      (isResume := isResume) p (t := 3) (by omega) (k := 0) (by rw [hP3]; simp [clampInstr])
    simpa [pfxLen, hOff3, hP3, clampInstr] using h3
  cases c_o0 with | mk pc d tm qr tch =>
    dsimp only at hPcO hTimeO hQO; subst hPcO hTimeO hQO
    have hTge4 : 4 ≤ T := by
      by_contra hLt
      have hNone : none ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T
          { pc := 0, data := d, time := 0, queries := 0, touched := tch })) := by
        rcases (by omega : T = 0 ∨ T = 1 ∨ T = 2 ∨ T = 3) with rfl | rfl | rfl | rfl
        · simp [ramRunWithin]
        · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
          simp [ramRunWithin]
        · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
          rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
          simp [ramRunWithin]
        · rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
          rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
          rw [ramRunWithin_det_step impl hD2 (by dsimp [ramInstrPreCost]; omega)
            (by unfold ramStep; rw [hD2]) (by dsimp; omega)]
          simp [ramRunWithin]
      obtain ⟨_, _, hEq, _⟩ := hH none hNone; cases hEq
    have hStepO :
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T
          { pc := 0, data := d, time := 0, queries := 0, touched := tch }) =
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T (T - 4)
          { pc := 4
            data := (((d.set rT1 1).set rT2 0).set rT2 (d.mem 0)).set rT3 0
            time := 4, queries := 0, touched := insert 0 tch }) := by
      have hTs : T = (T - 4) + 1 + 1 + 1 + 1 := by omega
      rw [congrArg (fun f => simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T f
        { pc := 0, data := d, time := 0, queries := 0, touched := tch })) hTs]
      rw [ramRunWithin_det_step impl hD0 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hD1 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hD2 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD2]) (by dsimp; omega)]
      have h0r : ((d.set rT1 1).set rT2 0).regs rT2 = 0 := reg_set_eq _ _ _
      simp only [h0r]; dsimp only [RAMData.set]
      rw [ramRunWithin_det_step impl hD3 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hD3]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rfl
    have hStepB :
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre isResume p) (T + 40) (T + 40 - pTime)
          { pc := pfxLen, data := ⟨regs_b, mem_b⟩, time := pTime, queries := 0, touched := tch_b }) =
        simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
          (clampPhase capAddr isPre isResume p) (T + 40) (T + 40 - pTime - 4)
          { pc := pfxLen + 4
            data := (((({ regs := regs_b, mem := mem_b } : RAMData numRegs).set rT1 1).set rT2 0).set rT2 (mem_b 0)).set rT3 0
            time := pTime + 4, queries := 0, touched := insert 0 tch_b }) := by
      have hTs : T + 40 - pTime = (T + 40 - pTime - 4) + 1 + 1 + 1 + 1 := by omega
      rw [congrArg (fun f => simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre isResume p) (T + 40) f
        { pc := pfxLen, data := ⟨regs_b, mem_b⟩, time := pTime, queries := 0, touched := tch_b })) hTs]
      rw [ramRunWithin_det_step impl hB0 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hB0]; dsimp only; rw [ite_eq_left hFit1]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hB1 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hB1]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rw [ramRunWithin_det_step impl hB2 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hB2]) (by dsimp; omega)]
      have h0r : ((({ regs := regs_b, mem := mem_b } : RAMData numRegs).set rT1 1).set rT2 0).regs rT2 = 0 := reg_set_eq _ _ _
      simp only [h0r]; dsimp only [RAMData.set]
      rw [ramRunWithin_det_step impl hB3 (by dsimp [ramInstrPreCost]; omega)
        (by unfold ramStep; rw [hB3]; dsimp only; rw [ite_eq_left hFit0]) (by dsimp; omega)]
      rfl
    rw [hStepO, hStepB]; rw [hStepO] at hH
    have hRegsEq := desPrologue_regs_eq (by omega) hRegAg hMemAg
    set c_p4 : RAMCfg numRegs :=
      { pc := 4, data := (((d.set rT1 1).set rT2 0).set rT2 (d.mem 0)).set rT3 0,
        time := 4, queries := 0, touched := insert 0 tch }
    have hB4Eq :
        ({ pc := pfxLen + 4,
           data := (((({ regs := regs_b, mem := mem_b } : RAMData numRegs).set rT1 1).set rT2 0).set rT2 (mem_b 0)).set rT3 0,
           time := pTime + 4, queries := 0, touched := insert 0 tch_b } : RAMCfg numRegs) =
        { pc := clampOffAux pfxLen p c_p4.pc, data := ⟨c_p4.data.regs, mem_b⟩,
          time := c_p4.time + pTime, queries := c_p4.queries, touched := insert 0 tch_b } := by
      dsimp only [c_p4]; rw [hOff4, Nat.add_comm pTime 4]
      congr 1; dsimp only [RAMData.set] at hRegsEq ⊢; congr 1
    rw [hB4Eq]
    exact ramRunWithin_clampBody_coup impl hNE p hw64 hCapFit hPTime hCapGe hCapRes
      (T - 4) (T + 40 - pTime - 4) (by omega) c_p4 mem_b (insert 0 tch_b)
      hMemAg hMemCap (fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h1; omega; exact hTchB a h1) hH

/-- End-to-end `CoupPure` simulation of `clampPhase capAddr isPre false p` (`handlePreP` /
`handlePostP`) on `snap_c` against unmodified `p` on shadow `snap_o`. -/
theorem clampPhase_agree_coup_query {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {S : Setup} {w T capAddr : ℕ} {isPre : Bool}
    (p : RAMProgram numRegs) (t : KeyIndQuery S) {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hDes : HasDesPrologue p) (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o (BitCodec.encode t))),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    let capVal := if isPre then hybridShcrAnsBudget S t + 1 else hybridShcrAnsBudget S t
    CoupPure
      (fun o' o => ∃ out' c_end' out c_h,
        o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr isPre false capVal out' c_end' out c_h)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none
        (clampPhase capAddr isPre false p) (T + 40) snap_c (BitCodec.encode t)))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o (BitCodec.encode t))) := by
  intro capVal
  set bs := BitCodec.encode t
  set ws := packBits w bs
  have hNoNoneP : none ∉ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) :=
    fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
  have hFitLoad : Fits w bs.length ∧ Fits w (ws.length + 1) := by
    by_contra hNF; apply hNoNoneP; simp [ramRunPhase, ramLoad, ws, hNF]
  set c_c0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_c.data.regs, writeWords snap_c.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_c.touched ∪ Finset.range (ws.length + 1) }
  set c_o0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_o.data.regs, writeWords snap_o.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_o.touched ∪ Finset.range (ws.length + 1) }
  have hLoadC : ramLoad w snap_c bs = some c_c0 := by simp [ramLoad, c_c0, ws, hFitLoad]
  have hLoadO : ramLoad w snap_o bs = some c_o0 := by simp [ramLoad, c_o0, ws, hFitLoad]
  simp only [ramRunPhase, hLoadC, hLoadO]
  have hHO : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := by
    simpa [ramRunPhase, hLoadO] using hH
  have hRangeLt : ∀ a ∈ Finset.range (ws.length + 1), a < capAddr := by
    obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)
    obtain ⟨_, c_h, rfl, hTh⟩ := hHO o ho
    intro a ha; exact hTh a (ramRunWithin_touched_subset impl T c_o0 ho (Finset.mem_union_right _ ha))
  have hTchC0 : ∀ a ∈ c_c0.touched, a < capAddr + 1 := fun a ha => by
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hAg.2.2 a h1
    · exact Nat.lt_succ_of_lt (hRangeLt a h2)
  have hMemAg0 : ∀ a < capAddr, c_c0.data.mem a = c_o0.data.mem a := fun a ha => by
    dsimp only [c_c0, c_o0]
    by_cases hin : a < (bs.length :: ws).length
    · rw [show a = 0 + a by omega, writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
    · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), writeWords_out _ _ _ _ (Or.inr (by omega)), hAg.2.1 a ha]
  have hUnp : unpackWords w c_c0.data.mem 1 bs.length = bs :=
    unpackWords_writeWords_zero_cons (by omega) snap_c.data.mem bs
  obtain ⟨pTime, regs₁, hpTime, hReg₁, hExecPfx⟩ :=
    clampPrefix_exec impl (isPre := isPre) (T := T) p t c_c0 hw64
      (lt_trans (Nat.lt_succ_self _) hCapFit) rfl rfl rfl hUnp
  have hFuelSplit : T + 40 = (T + 40 - pTime) + pTime := by omega
  rw [congrArg (fun f => simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none
    (clampPhase capAddr isPre false p) (T + 40) f c_c0)) hFuelSplit]
  rw [hExecPfx (T + 40 - pTime)]
  have hPfxLen : (clampPrefix capAddr isPre false).length = 15 := by cases isPre <;> rfl
  have hCapGe : 2 ^ 10 ≤ capVal := by
    have := hybridShcrAnsBudget_ge_1024 S t; dsimp only [capVal]; split_ifs <;> omega
  have hTch1 : ∀ a ∈ insert capAddr (insert 1 c_c0.touched), a < capAddr + 1 := fun a ha => by
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl | rfl | hs
    · omega
    · omega
    · exact hTchC0 a hs
  simpa only [hPfxLen] using clampPhase_desSync_coup impl hNE (isPre := isPre) (isResume := false)
    p hw64 hCapFit hCapPos hpTime hCapGe (fun h => by cases h) hDes
    rfl rfl rfl (fun r h1 h2 h3 => (hReg₁ r h1 h2 h3).trans (hAg.1 r h1 h2 h3))
    (fun a ha => by rw [Function.update_of_ne (by omega)]; exact hMemAg0 a ha)
    (fun _ => Function.update_self ..) hTch1 hHO

/-- End-to-end `CoupPure` simulation of `clampPhase capAddr false true p` (`resumeP`) on `snap_c`
against unmodified `p` on shadow `snap_o`. -/
theorem clampPhase_agree_coup_resume {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (hNE : ∀ q, (support (impl q)).Nonempty)
    {w T capAddr : ℕ} (p : RAMProgram numRegs) (bs : List Bool)
    {snap_c snap_o : RAMSnapshot numRegs}
    (hw64 : 64 ≤ w) (hCapFit : Fits w (capAddr + 1)) (hCapPos : 1 < capAddr)
    (hDes : HasDesPrologue p) (hAg : SnapAgree capAddr snap_c snap_o)
    (hH : ∀ o ∈ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr) :
    CoupPure
      (fun o' o => ∃ out' c_end' out c_h,
        o' = some (out', c_end') ∧ o = some (out, c_h) ∧
        ClampPostRel T capAddr false true (2 ^ 15) out' c_end' out c_h)
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none
        (clampPhase capAddr false true p) (T + 40) snap_c bs))
      (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) := by
  set ws := packBits w bs
  have hNoNoneP : none ∉ support (simulateQ impl (ramRunPhase (spec := spec) w RAMMacros.none p T snap_o bs)) :=
    fun h => by obtain ⟨_, _, hEq, _⟩ := hH none h; cases hEq
  have hFitLoad : Fits w bs.length ∧ Fits w (ws.length + 1) := by
    by_contra hNF; apply hNoNoneP; simp [ramRunPhase, ramLoad, ws, hNF]
  set c_c0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_c.data.regs, writeWords snap_c.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_c.touched ∪ Finset.range (ws.length + 1) }
  set c_o0 : RAMCfg numRegs :=
    { pc := 0, data := ⟨snap_o.data.regs, writeWords snap_o.data.mem 0 (bs.length :: ws)⟩,
      time := 0, queries := 0, touched := snap_o.touched ∪ Finset.range (ws.length + 1) }
  have hLoadC : ramLoad w snap_c bs = some c_c0 := by simp [ramLoad, c_c0, ws, hFitLoad]
  have hLoadO : ramLoad w snap_o bs = some c_o0 := by simp [ramLoad, c_o0, ws, hFitLoad]
  simp only [ramRunPhase, hLoadC, hLoadO]
  have hHO : ∀ o ∈ support (simulateQ impl (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)),
      ∃ out c_h, o = some (out, c_h) ∧ ∀ a ∈ c_h.touched, a < capAddr := by
    simpa [ramRunPhase, hLoadO] using hH
  have hRangeLt : ∀ a ∈ Finset.range (ws.length + 1), a < capAddr := by
    obtain ⟨o, ho⟩ := support_simulateQ_nonempty impl hNE (ramRunWithin (spec := spec) w RAMMacros.none p T T c_o0)
    obtain ⟨_, c_h, rfl, hTh⟩ := hHO o ho
    intro a ha; exact hTh a (ramRunWithin_touched_subset impl T c_o0 ho (Finset.mem_union_right _ ha))
  have hTchC0 : ∀ a ∈ c_c0.touched, a < capAddr + 1 := fun a ha => by
    rcases Finset.mem_union.1 ha with h1 | h2
    · exact hAg.2.2 a h1
    · exact Nat.lt_succ_of_lt (hRangeLt a h2)
  have hMemAg0 : ∀ a < capAddr, c_c0.data.mem a = c_o0.data.mem a := fun a ha => by
    dsimp only [c_c0, c_o0]
    by_cases hin : a < (bs.length :: ws).length
    · rw [show a = 0 + a by omega, writeWords_in _ _ _ _ (by omega), writeWords_in _ _ _ _ (by omega)]
    · rw [writeWords_out _ _ _ _ (Or.inr (by omega)), writeWords_out _ _ _ _ (Or.inr (by omega)), hAg.2.1 a ha]
  have hPfxLen : (clampPrefix capAddr false true).length = 0 := rfl
  simpa only [hPfxLen, Nat.sub_zero] using clampPhase_desSync_coup impl hNE (isPre := false)
    (isResume := true) (capVal := 2 ^ 15) (pTime := 0) p hw64 hCapFit hCapPos (by decide)
    (by decide) (fun _ => rfl) hDes rfl rfl rfl hAg.1 hMemAg0 (fun h => by cases h) hTchC0 hHO



end Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase
