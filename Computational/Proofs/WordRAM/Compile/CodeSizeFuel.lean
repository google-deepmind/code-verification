/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import

/-!
# Per-`n` fuel charges, two-stage (`red2`) code size, and `< 2 ^ 64` advice closure (`CodeSizeFuel`)

Untrusted. Closes the
description-plus-defaults-plus-fuels budget `< adviceBudget` (`2 ^ 64`) for both 1-stage
(`compileRed` / `compileCodec`) and 2-stage (`compileRed2` / `compileCodec2`) transducers across
`RAMWordWindow w` (`35 ≤ w ≤ 192`):

* §1 **Per-`n` fuel records & embedded wire/fuel constants:**
  - `RAMFuels1` (`tInit`, `tStep`, `tFin`) and `RAMFuels2` (`tInit`, `tPre`, `tCD`, `tRes`,
    `tPost`, `tFin`) with self-delimiting bit costs `RAMFuels1.bits` and `RAMFuels2.bits` via
    `MainSecurity.natFieldBits`, plus `compiledFuels1` and `compiledFuels2` (zeroing loop fuels at
    `q = 0` so every field is bounded by the total run time `T`).
  - Under `RAMWidthOK w T n` (`T = ramTime costBudget q n`), `T + n + 1 < 2 ^ w`, so
    `RAMFuels1.bits ≤ 6 * w + 6` (`≤ 1158` at `w ≤ 192`) and `RAMFuels2.bits ≤ 12 * w + 12`
    (`≤ 2316` at `w ≤ 192`).
  - Direct ledger bounds at `n ≤ wireEvalLedgerBits` (`2 ^ 38` reductions) and
    `n ≤ wireQueryLedgerBits` (`2 ^ 36` adversary fit) for embedded `.const`, `lenGuardBlk`, and
    `HB` instructions (`≤ 80` / `≤ 76` wide bits per constant even when `B > N` at `w = 35..38`),
    and for `ramTime` without `RAMWidthOK`.
* §2 **Two-stage (`red2`) code-size & `descBits` assembly (`compileRed2` & `compileCodec2`):**
  - Reuses `CompileCodec2`'s `cdPC_caps`, `resPC_caps`, `fin2PC_caps`, and `prePC_caps` (including
    `shift1Code`), proving `cP ≤ 28 (τ + 1)²` under `boundaryTySize ≤ τ` and `cP ≤ 41 (τ + 1)²`
    under componentwise `tyNodes ≤ τ`.
  - Summing the six phase `compSize`s against `2 * dslRed2Size R` (with `6 ≤ dslRed2Size R`
    automatic for every `TwoStageCostedReduction`) proves `(compileCodec2 ...).descBits + dBits ≤
    ramDescH s τ w` (`1 * ramDescH`, matching `GRed2RAMBounded`) with `3307 (s+1)(τ+1)²(b+w)` bits
    of headroom, plus `≤ 2 * ramDescH s τ w` under crude per-phase `K ≤ 2 * s` for all `s`.
* §3 **End-to-end `< 2 ^ 64` (`adviceBudget`) and `< 2 ^ 63` closures at `w ≤ wTop = 192`:**
  - Discharges `descBits + defaults + fuels < 2 ^ 64` (and `< 2 ^ 63`) for both 1-stage and
    2-stage compiled reductions at `dslRedSize R ≤ 2 ^ 24` / `dslRed2Size R ≤ 2 ^ 24`, `τ ≤ 533`,
    `35 ≤ w ≤ 192` (or `w ≤ 192` with `15 ≤ N < 2 ^ w`), including `.op`-literal charges.
  - Trimmed port: the `w ≤ 154` (`B = 28`) closures are dropped.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeFuel

open _root_.MainSecurity (natFieldBits RAMInstr ramProgramBits OracleRAMTransducer
  TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface GameCodec CostedReduction TwoStageCostedReduction bits)
open Computational.Proofs.WordRAM.Compile.DescBits (natToBits_length_le_iff bits_mono
  natFieldBits_le_bits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp compSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideBits wideSum wideSum_append wideSum_cons)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP
  wideBits_const ExtW ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC)
open Computational.Proofs.WordRAM.Compile.Phase (stStoreCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseProg
  ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC compileCodec)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.TwoStage (mkTwoStage)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (store3Code splitCode resGlue finGlue cdPC
  resPC fin2PC prePC cdPC_caps resPC_caps fin2PC_caps prePC_caps codecRC2 compileCodec2)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall initPC_caps handlePC_caps
  CodecLayoutOK compilePhase_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow lt_two_pow_bits'
  bits_mul_le ramDescH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslRedSize dslRed2Size dslCompSize_pos
  compSize_le_two_dslCompSize ExtWOp extW_to_extWOp exprOpW compOpW CompOps compOpW_le_of_ops
  redOpW compilePhase_caps_op compileCodec_descBits_le_ramDesc_dsl
  compileCodec_descBits_le_ramDesc_add_op ramDescH_mono ramDescH_ledger_192
  ramDescH_lt_two_pow_63_192 ramDescH_add_lt_two_pow_63_192 ramDescH_add_lt_two_pow_64_192)
open Computational.Proofs.WordRAM.Compile.LenGuard (lenGuardBlk)

/-! ## 1. Per-`n` fuel records, `RAMWidthOK`, and embedded wire/fuel constant bounds -/

/-- Headline advice budget (`RAMReductionBound.adviceBudget`). -/
@[expose] def adviceBudget : Nat := 2 ^ 64

/-- Extended word-width ceiling (`192`, approved for `RAMWordWindow`). -/
@[expose] def wTop : Nat := 192

/-- Trusted word-width window (`35 ≤ w ≤ 192`), definitionally identical (`rfl`) to
`WordRAM.Phase4.RAMWordWindow` and trusted `Wire.RAMWordWindow`. -/
@[expose] def RAMWordWindow (w : Nat) : Prop := 35 ≤ w ∧ w ≤ 192

/-- Extended trusted word-width window (`35 ≤ w ≤ wTop`, i.e. `35 ≤ w ≤ 192`), definitionally
identical (`rfl`) to `RAMWordWindow`. -/
@[expose] def RAMWordWindow' (w : Nat) : Prop := 35 ≤ w ∧ w ≤ wTop

/-- Trusted RAM time formula (`RAMReductionBound.ramTime`, `ramTimeK = ramTime0 = 1024`). -/
@[expose] def ramTime (costBudget q n : Nat) : Nat :=
  1024 * (costBudget + (q + 1) * (n + 1)) + 1024

/-- Transdichotomous word-width condition (`RAMReductionBound.RAMWidthOK`). -/
@[expose] def RAMWidthOK (w T n : Nat) : Prop :=
  Nat.log 2 ((T + n + 1) * (w + 1)) + 1 ≤ w

/-- Per-`n` fuel triple of a 1-stage transducer (`RAMReductionBound.RAMFuels1`). -/
structure RAMFuels1 where
  tInit : Nat
  tStep : Nat
  tFin : Nat

/-- Self-delimiting bit cost of `RAMFuels1` (`RAMReductionBound.RAMFuels1.bits`). -/
@[expose] def RAMFuels1.bits (f : RAMFuels1) : Nat :=
  natFieldBits f.tInit + natFieldBits f.tStep + natFieldBits f.tFin

/-- Per-`n` 6-phase fuel record of a 2-stage transducer (`RAMReductionBound.RAMFuels2`). -/
structure RAMFuels2 where
  tInit : Nat
  tPre : Nat
  tCD : Nat
  tRes : Nat
  tPost : Nat
  tFin : Nat

/-- Self-delimiting bit cost of `RAMFuels2` (`RAMReductionBound.RAMFuels2.bits`). -/
@[expose] def RAMFuels2.bits (f : RAMFuels2) : Nat :=
  natFieldBits f.tInit + natFieldBits f.tPre + natFieldBits f.tCD +
    natFieldBits f.tRes + natFieldBits f.tPost + natFieldBits f.tFin

/-- Overwrite the fuels of a 2-stage `TwoStageRAMTransducer` (`RAMRed2.atN`). -/
@[expose] def withFuels2 (P : TwoStageRAMTransducer) (f : RAMFuels2) : TwoStageRAMTransducer :=
  { P with
      tInit := f.tInit, tPre := f.tPre, tCD := f.tCD,
      tRes := f.tRes, tPost := f.tPost, tFin := f.tFin, tPreK := [], tPostK := [] }

/-- Canonical 2-stage `RAMFuels2` extracted from `P` at query budget `q` (`tPre = tPost = 0` at
`q = 0` so all six fuels are bounded by `P.tInit + q * max P.tPre P.tPost + max P.tCD P.tRes +
P.tFin`). -/
@[expose] def compiledFuels2 (P : TwoStageRAMTransducer) (q : Nat) : RAMFuels2 where
  tInit := P.tInit
  tPre := if q = 0 then 0 else P.tPre
  tCD := P.tCD
  tRes := P.tRes
  tPost := if q = 0 then 0 else P.tPost
  tFin := P.tFin

/-- `RAMWidthOK w T n` implies `T + n + 1 < 2 ^ w`. -/
theorem lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) :
    T + n + 1 < 2 ^ w := by
  unfold RAMWidthOK at hw
  have h1 : (T + n + 1) * (w + 1) < 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ (Nat.log 2 ((T + n + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by norm_num) hw
  have h3 : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem time_lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) : T < 2 ^ w := by
  have := lt_two_pow_of_ramWidthOK hw; omega

theorem wire_lt_two_pow_of_ramWidthOK {w T n : Nat} (hw : RAMWidthOK w T n) : n < 2 ^ w := by
  have := lt_two_pow_of_ramWidthOK hw; omega

/-- Any `t < 2 ^ m` encodes in at most `2 * m + 2` self-delimiting bits. -/
theorem natFieldBits_le_of_lt_two_pow {t m : Nat} (ht : t < 2 ^ m) :
    natFieldBits t ≤ 2 * m + 2 := by
  unfold natFieldBits
  have := (natToBits_length_le_iff t m).2 ht
  omega

/-- 1-stage fuel-bit bound when `T < 2 ^ w`: `f.bits ≤ 6 * w + 6` (`≤ 1158` for `w ≤ 192`). -/
theorem RAMFuels1.bits_le_of_lt_two_pow {f : RAMFuels1} {T w : Nat}
    (hI : f.tInit ≤ T) (hS : f.tStep ≤ T) (hF : f.tFin ≤ T) (hTw : T < 2 ^ w) :
    f.bits ≤ 6 * w + 6 := by
  have b1 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hI hTw)
  have b2 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hS hTw)
  have b3 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hF hTw)
  unfold RAMFuels1.bits; omega

/-- 2-stage fuel-bit bound when `T < 2 ^ w`: `f.bits ≤ 12 * w + 12` (`≤ 2316` for `w ≤ 192`). -/
theorem RAMFuels2.bits_le_of_lt_two_pow {f : RAMFuels2} {T w : Nat}
    (hI : f.tInit ≤ T) (hP : f.tPre ≤ T) (hC : f.tCD ≤ T)
    (hR : f.tRes ≤ T) (hO : f.tPost ≤ T) (hF : f.tFin ≤ T) (hTw : T < 2 ^ w) :
    f.bits ≤ 12 * w + 12 := by
  have b1 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hI hTw)
  have b2 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hP hTw)
  have b3 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hC hTw)
  have b4 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hR hTw)
  have b5 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hO hTw)
  have b6 := natFieldBits_le_of_lt_two_pow (Nat.lt_of_le_of_lt hF hTw)
  unfold RAMFuels2.bits; omega

/-! ## 2. Two-stage (`red2`) code-size and `descBits` assembly -/

section TwoStageCodeSize

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Same compiled instruction list for two `PhaseCode` records (differing only in ghost room and
time caps). -/
structure PhaseCodeSameProg (pc₀ pc : PhaseCode) : Prop where
  pre : pc₀.pre = pc.pre
  suf : pc₀.suf = pc.suf
  ptr : pc₀.ptr = pc.ptr
  len : pc₀.len = pc.len
  offs : pc₀.offs = pc.offs
  dst : pc₀.dst = pc.dst

theorem compilePhase_eq_of_sameProg (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    {pc₀ pc : PhaseCode} (h : PhaseCodeSameProg pc₀ pc) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) :
    compilePhase w E EC pc₀ cm = compilePhase w E EC pc cm := by
  simp only [compilePhase, phaseProg, h.pre, h.suf, h.ptr, h.len, h.offs, h.dst]

/-- Two `RedCode2` records generate the exact same six phase programs. -/
structure RedCode2SameProg (rc₀ rc : RedCode2) : Prop where
  init : PhaseCodeSameProg rc₀.init rc.init
  pre : PhaseCodeSameProg rc₀.pre rc.pre
  cd : PhaseCodeSameProg rc₀.cd rc.cd
  res : PhaseCodeSameProg rc₀.res rc.res
  post : PhaseCodeSameProg rc₀.post rc.post
  fin : PhaseCodeSameProg rc₀.fin rc.fin

/-- Overwriting fuels of `compileRed2 w E EC R rc₀` with those of `compileRed2 w E EC R rc`
recovers `compileRed2 w E EC R rc` whenever `RedCode2SameProg rc₀ rc`. -/
theorem compileRed2_with_fuels (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {rc₀ rc : RedCode2}
    (hsame : RedCode2SameProg rc₀ rc) :
    let P := compileRed2 w E EC R rc
    withFuels2 (compileRed2 w E EC R rc₀)
      ⟨P.tInit, P.tPre, P.tCD, P.tRes, P.tPost, P.tFin⟩ = P := by
  simp only [withFuels2, compileRed2, mkTwoStage,
    compilePhase_eq_of_sameProg w E EC hsame.init,
    compilePhase_eq_of_sameProg w E EC hsame.pre,
    compilePhase_eq_of_sameProg w E EC hsame.cd,
    compilePhase_eq_of_sameProg w E EC hsame.res,
    compilePhase_eq_of_sameProg w E EC hsame.post,
    compilePhase_eq_of_sameProg w E EC hsame.fin]

/-- `descBits` of `compileRed2` is invariant under `RedCode2SameProg`. -/
theorem compileRed2_descBits_eq (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {rc₀ rc : RedCode2}
    (hsame : RedCode2SameProg rc₀ rc) :
    (compileRed2 w E EC R rc₀).descBits = (compileRed2 w E EC R rc).descBits := by
  rw [← compileRed2_with_fuels w E EC R hsame]; rfl

/-- Every `TwoStageCostedReduction` has `6 ≤ dslRed2Size R` (since each of the six `Comp` phases
has `1 ≤ dslCompSize`). -/
theorem six_le_dslRed2Size (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    6 ≤ dslRed2Size R := by
  have h1 := dslCompSize_pos R.init
  have h2 := dslCompSize_pos R.handlePre
  have h3 := dslCompSize_pos R.chDone
  have h4 := dslCompSize_pos R.resume
  have h5 := dslCompSize_pos R.handlePost
  have h6 := dslCompSize_pos R.finish
  unfold dslRed2Size; omega

/-- The sum of the six phase `compSize`s is at most `2 * dslRed2Size R`. -/
theorem red2_compSize_sum_le_two_dslRed2Size
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    compSize R.init + compSize R.handlePre + compSize R.chDone + compSize R.resume +
        compSize R.handlePost + compSize R.finish ≤
      2 * dslRed2Size R := by
  have h1 := compSize_le_two_dslCompSize R.init
  have h2 := compSize_le_two_dslCompSize R.handlePre
  have h3 := compSize_le_two_dslCompSize R.chDone
  have h4 := compSize_le_two_dslCompSize R.resume
  have h5 := compSize_le_two_dslCompSize R.handlePost
  have h6 := compSize_le_two_dslCompSize R.finish
  unfold dslRed2Size; omega

/-- Total `.op` wide-field budget across all six phases of a 2-stage reduction `R`. -/
@[expose] def red2OpW (opW : O.Op → Nat)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  compOpW opW R.init + compOpW opW R.handlePre + compOpW opW R.chDone +
    compOpW opW R.resume + compOpW opW R.handlePost + compOpW opW R.finish

/-- Every `.op o _` in all six phases of `R` satisfies `P o`. -/
@[expose] def Red2Ops (P : O.Op → Prop)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Prop :=
  CompOps P R.init ∧ CompOps P R.handlePre ∧ CompOps P R.chDone ∧
    CompOps P R.resume ∧ CompOps P R.handlePost ∧ CompOps P R.finish

theorem red2OpW_le_of_ops {opW : O.Op → Nat} {Wop : Nat}
    {R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out}
    (h : Red2Ops (fun o => opW o ≤ Wop) R) :
    red2OpW opW R ≤ Wop * dslRed2Size R := by
  have h1 := compOpW_le_of_ops h.1
  have h2 := compOpW_le_of_ops h.2.1
  have h3 := compOpW_le_of_ops h.2.2.1
  have h4 := compOpW_le_of_ops h.2.2.2.1
  have h5 := compOpW_le_of_ops h.2.2.2.2.1
  have h6 := compOpW_le_of_ops h.2.2.2.2.2
  simp only [red2OpW, dslRed2Size, Nat.mul_add]; omega

/-! ### Codec-and-glue (`cP`) and layout side conditions (`CodecLayoutOK2`) -/

/-- Wrapped flat codec-and-glue size (`+ 10` `des`, `+ 5` `ser`, `+ 46` max 2-stage glue from
`prePC`'s `shift1Code` = `+ 61`) when `nd + nd' ≤ τ + 1` (as holds for `.sum C.R ch` in `prePC` and
`.prod aOut rIn2` in `fin2PC` whenever `boundaryTySize C [rIn, aIn, aOut, ch, rIn2, out] ≤ τ`):
bounded by `28 (τ + 1)²`. -/
theorem flat_cP2_sum_le {nd nd' τ : Nat} (h : nd + nd' ≤ τ + 1) (hτ : 1 ≤ τ) :
    nd * (2 * nd + 20) + nd' * (2 * nd' + 20) + 61 ≤ 28 * (τ + 1) ^ 2 := by
  nlinarith

/-- **Layout side conditions of `compileCodec2` at cap `N`** with codec-and-glue size `cP`,
matching `CompileCodec2.{cdPC_caps, resPC_caps, fin2PC_caps, prePC_caps}`. -/
structure CodecLayoutOK2 (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (N FB HB dst cP : Nat) : Prop where
  fb : FB ≤ N
  hb : HB ≤ N
  dstN : dst ≤ N
  cpI : cc.desLen rIn + cc.serLen aIn + 18 ≤ cP
  cpP : cc.desLen Cd.Q + cc.serLen (.sum Cd.R ch) + 46 ≤ cP
  cpC : cc.desLen aOut + cc.serLen ch + 14 ≤ cP
  cpR : cc.desLen rIn2 + cc.serLen Cd.R + 23 ≤ cP
  cpO : cc.desLen Cd.Q + cc.serLen Cd.R + 18 ≤ cP
  cpF : cc.desLen (.prod aOut rIn2) + cc.serLen out + 19 ≤ cP
  endI : 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2 + cc.serLen aIn ≤ N
  endP : cc.desLen Cd.Q + 5 + compLen E EC R.handlePre + 15 + 2 + cc.serLen (.sum Cd.R ch) + 21 ≤ N
  endC : cc.desLen aOut + 5 + compLen E EC R.chDone + 4 + 2 + cc.serLen ch ≤ N
  endR : cc.desLen rIn2 + 11 + compLen E EC R.resume + 7 + 2 + cc.serLen Cd.R ≤ N
  endO : cc.desLen Cd.Q + 5 + compLen E EC R.handlePost + 7 + 2 + cc.serLen Cd.R ≤ N
  endF : cc.desLen (.prod aOut rIn2) + 11 + compLen E EC R.finish + 3 + 2 + cc.serLen out ≤ N
  reqI : dst + compReq E EC R.init ≤ N
  reqP : dst + compReq E EC R.handlePre ≤ N
  reqC : dst + compReq E EC R.chDone ≤ N
  reqR : dst + compReq E EC R.resume ≤ N
  reqO : dst + compReq E EC R.handlePost ≤ N
  reqF : dst + compReq E EC R.finish ≤ N

/-- Single-phase `ramProgramBits` upper-bound expression at `numRegs = 16`. -/
@[expose] def phaseDescCap (N cP C Wp k opk : Nat) : Nat :=
  28 * (cP + C * k + 1 + 2) * bits (cP + C * k + 1 + 16 + N) + 5 * (Wp + 2 * k + opk)

/-- **Per-phase `descBits` bound for `compileRed2` keeping each phase's `compSize` separate**
(under `ExtWOp N opW E` and per-phase `Wp`). -/
theorem compileRed2_descBits_le_phases_op {N w C cP Wp : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpre : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hfr : (rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N) ∧
      (rc.pre.dst + compReq E EC R.handlePre ≤ N ∧
        rc.pre.pre.length + compLen E EC R.handlePre ≤ N) ∧
      (rc.cd.dst + compReq E EC R.chDone ≤ N ∧ rc.cd.pre.length + compLen E EC R.chDone ≤ N) ∧
      (rc.res.dst + compReq E EC R.resume ≤ N ∧ rc.res.pre.length + compLen E EC R.resume ≤ N) ∧
      (rc.post.dst + compReq E EC R.handlePost ≤ N ∧
        rc.post.pre.length + compLen E EC R.handlePost ≤ N) ∧
      (rc.fin.dst + compReq E EC R.finish ≤ N ∧ rc.fin.pre.length + compLen E EC R.finish ≤ N)) :
    (compileRed2 w E EC R rc).descBits ≤
      phaseDescCap N cP C Wp (compSize R.init) (compOpW opW R.init) +
      phaseDescCap N cP C Wp (compSize R.handlePre) (compOpW opW R.handlePre) +
      phaseDescCap N cP C Wp (compSize R.chDone) (compOpW opW R.chDone) +
      phaseDescCap N cP C Wp (compSize R.resume) (compOpW opW R.resume) +
      phaseDescCap N cP C Wp (compSize R.handlePost) (compOpW opW R.handlePost) +
      phaseDescCap N cP C Wp (compSize R.finish) (compOpW opW R.finish) := by
  obtain ⟨⟨d1, l1⟩, ⟨d2, l2⟩, ⟨d3, l3⟩, ⟨d4, l4⟩, ⟨d5, l5⟩, ⟨d6, l6⟩⟩ := hfr
  have hP : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin] →
      pc.dst + compReq E EC cm ≤ N → pc.pre.length + compLen E EC cm ≤ N →
      ramProgramBits (compilePhase w E EC pc cm) ≤
        phaseDescCap N cP C Wp (compSize cm) (compOpW opW cm) := by
    intro pc Γ t cm hm hd hl
    obtain ⟨hp1, hp2, hp3⟩ := hpre pc hm
    obtain ⟨c1, c2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL pc cm hp3 hd hl
    have hr : ramProgramBits (compilePhase w E EC pc cm) ≤
        28 * (cP + C * compSize cm + 1 + 2) * bits (cP + C * compSize cm + 1 + numRegs + N) +
          5 * (Wp + 2 * compSize cm + compOpW opW cm) :=
      ramProgramBits_le_caps (by omega) (by omega)
    simpa only [phaseDescCap, numRegs] using hr
  have p1 := hP rc.init R.init (by simp) d1 l1
  have p2 := hP rc.pre R.handlePre (by simp) d2 l2
  have p3 := hP rc.cd R.chDone (by simp) d3 l3
  have p4 := hP rc.res R.resume (by simp) d4 l4
  have p5 := hP rc.post R.handlePost (by simp) d5 l5
  have p6 := hP rc.fin R.finish (by simp) d6 l6
  simp only [TwoStageRAMTransducer.descBits, compileRed2, mkTwoStage]
  omega

/-- Helper discharging the `hpre` and `hfr` hypotheses of `compileRed2` at `codecRC2`. -/
theorem codecRC2_pre_and_frames {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF cP : Nat) (hN : 15 ≤ N) (hw : w ≤ N) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP) :
    let rc := codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF
    (∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N) ∧
    ((rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N) ∧
      (rc.pre.dst + compReq E EC R.handlePre ≤ N ∧
        rc.pre.pre.length + compLen E EC R.handlePre ≤ N) ∧
      (rc.cd.dst + compReq E EC R.chDone ≤ N ∧ rc.cd.pre.length + compLen E EC R.chDone ≤ N) ∧
      (rc.res.dst + compReq E EC R.resume ≤ N ∧ rc.res.pre.length + compLen E EC R.resume ≤ N) ∧
      (rc.post.dst + compReq E EC R.handlePost ≤ N ∧
        rc.post.pre.length + compLen E EC R.handlePost ≤ N) ∧
      (rc.fin.dst + compReq E EC R.finish ≤ N ∧
        rc.fin.pre.length + compLen E EC R.finish ≤ N)) := by
  have cI := (initPC_caps hN hc hw hL.fb hL.hb hL.dstN hL.endI (room := compReq E EC R.init)
    (xMax := xI)).mono hL.cpI
  have cP' := (prePC_caps hN hc hw hL.fb hL.dstN hL.endP (room := compReq E EC R.handlePre)
    (xMax := xP)).mono hL.cpP
  have cC := (cdPC_caps hN hc hw hL.fb hL.dstN hL.endC (room := compReq E EC R.chDone)
    (xMax := xC)).mono hL.cpC
  have cR := (resPC_caps hN hc hw hL.fb hL.dstN hL.endR (room := compReq E EC R.resume)
    (xMax := xR)).mono hL.cpR
  have cO := (handlePC_caps hN hc hw hL.fb hL.dstN hL.endO (room := compReq E EC R.handlePost)
    (xMax := xO)).mono hL.cpO
  have cF := (fin2PC_caps hN hc hw hL.fb hL.dstN hL.endF (room := compReq E EC R.finish)
    (xMax := xF)).mono hL.cpF
  refine ⟨?_, ?_⟩
  · intro pc hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact cI
    · exact cP'
    · exact cC
    · exact cR
    · exact cO
    · exact cF
  · have eI := hL.endI; have eP := hL.endP; have eC := hL.endC
    have eR := hL.endR; have eO := hL.endO; have eF := hL.endF
    have rI := hL.reqI; have rP := hL.reqP; have rC := hL.reqC
    have rR := hL.reqR; have rO := hL.reqO; have rF := hL.reqF
    simp only [codecRC2, initPC, prePC, cdPC, resPC, handlePC, fin2PC, List.length_append,
      cc.des_length, stStoreCode, resGlue, finGlue, splitCode, store3Code, List.length_cons,
      List.length_nil]
    omega

/-- Single-phase linear upper bound on `phaseDescCap` when `k ≤ 2 * s`. -/
theorem phaseDescCap_le_linear {N w C cP Wp k opk s τ : Nat}
    (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hk : k ≤ 2 * s) (hτ : 1 ≤ τ) :
    phaseDescCap N cP C Wp k opk ≤
      84 * (cP + C * k + 3) * (bits (s + τ + 1) + w) + (5 * Wp + 10 * k + 5 * opk) := by
  set Q := (τ + 1) ^ 2 with hQ
  set P := (s + 1) * Q with hP
  set b := bits (s + τ + 1) with hb
  have hQ4 : 4 ≤ Q := by rw [hQ]; nlinarith
  have hw4 : 4 ≤ w := by
    by_contra hc'
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hNw <;> omega
  have hPQ : s * Q + Q = P := by rw [hP]; ring
  have hCk : C * k ≤ 26 * (s * Q) := by
    calc C * k ≤ (13 * Q) * (2 * s) := Nat.mul_le_mul hCQ hk
      _ = 26 * (s * Q) := by ring
  have hA' : cP + C * k + 1 + 17 ≤ 46 * P := by omega
  have hB1 : bits (cP + C * k + 1 + 16 + N) ≤ bits (cP + C * k + 1 + 17) + w := by
    have h1 := lt_two_pow_bits' (cP + C * k + 1 + 17)
    have h2 : cP + C * k + 1 + 16 + N < 2 ^ (bits (cP + C * k + 1 + 17) + w) := by
      rw [Nat.pow_add]
      have hm1 : (cP + C * k + 1 + 16) * 1 ≤ (cP + C * k + 1 + 16) * 2 ^ w :=
        Nat.mul_le_mul_left _ (by omega)
      have hm2 : (cP + C * k + 1 + 17) * 2 ^ w < 2 ^ bits (cP + C * k + 1 + 17) * 2 ^ w :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      have hm3 : (cP + C * k + 1 + 16) * 2 ^ w + 2 ^ w =
          (cP + C * k + 1 + 17) * 2 ^ w := by ring
      omega
    exact bits_le_of_lt_two_pow (by omega) h2
  have hB2 : bits (cP + C * k + 1 + 17) ≤ 6 + 3 * b := by
    have m := bits_mono hA'
    have m1 := bits_mul_le 46 P
    have m2 : bits P ≤ bits (s + 1) + bits Q := by rw [hP]; exact bits_mul_le _ _
    have m3 : bits Q ≤ 2 * bits (τ + 1) := by
      have := bits_mul_le (τ + 1) (τ + 1); rw [hQ, sq]; omega
    have m4 : bits (s + 1) ≤ b := bits_mono (by omega)
    have m5 : bits (τ + 1) ≤ b := bits_mono (by omega)
    have e : bits 46 = 6 := by decide
    omega
  have hBits : bits (cP + C * k + 1 + 16 + N) ≤ 3 * (b + w) := by omega
  have hMul : 28 * (cP + C * k + 1 + 2) * bits (cP + C * k + 1 + 16 + N) ≤
      84 * (cP + C * k + 3) * (b + w) := by
    calc 28 * (cP + C * k + 1 + 2) * bits (cP + C * k + 1 + 16 + N)
        ≤ 28 * (cP + C * k + 1 + 2) * (3 * (b + w)) := Nat.mul_le_mul_left _ hBits
      _ = 84 * (cP + C * k + 3) * (b + w) := by ring
  unfold phaseDescCap
  omega

/-- **Six-phase additive arithmetic closure into `1 * ramDescH s τ w` (`6 ≤ s`):**
when `K₁ + … + K₆ ≤ 2 * s`, `6 ≤ s` (automatic from `dslRed2Size R ≤ s`), `cP ≤ 41 * (τ + 1) ^ 2`
(covering both `flat_cP2_sum_le` and componentwise `flat_cP2_wrap_le_*`), `C ≤ 13 * (τ + 1) ^ 2`,
`1 ≤ τ`, and `15 ≤ N < 2 ^ w`, the 6-phase sum is `≤ (21084 + 2185 * s) * Q * (b + w)`, leaving
`3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)` bits of headroom inside `ramDescH s τ w`. -/
theorem base2_desc_sum_add_le_ramDescH {N w C cP Wp K₁ K₂ K₃ K₄ K₅ K₆ O₁ O₂ O₃ O₄ O₅ O₆ s τ
    dBits : Nat}
    (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hKsum : K₁ + K₂ + K₃ + K₄ + K₅ + K₆ ≤ 2 * s) (hs6 : 6 ≤ s) (hτ : 1 ≤ τ)
    (hd : 30 * Wp + 5 * (O₁ + O₂ + O₃ + O₄ + O₅ + O₆) + dBits ≤
      3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    phaseDescCap N cP C Wp K₁ O₁ + phaseDescCap N cP C Wp K₂ O₂ +
      phaseDescCap N cP C Wp K₃ O₃ + phaseDescCap N cP C Wp K₄ O₄ +
      phaseDescCap N cP C Wp K₅ O₅ + phaseDescCap N cP C Wp K₆ O₆ + dBits ≤
      ramDescH s τ w := by
  have m1 := phaseDescCap_le_linear (Wp := Wp) (opk := O₁) hN hNw hCQ hcP (by omega : K₁ ≤ 2 * s) hτ
  have m2 := phaseDescCap_le_linear (Wp := Wp) (opk := O₂) hN hNw hCQ hcP (by omega : K₂ ≤ 2 * s) hτ
  have m3 := phaseDescCap_le_linear (Wp := Wp) (opk := O₃) hN hNw hCQ hcP (by omega : K₃ ≤ 2 * s) hτ
  have m4 := phaseDescCap_le_linear (Wp := Wp) (opk := O₄) hN hNw hCQ hcP (by omega : K₄ ≤ 2 * s) hτ
  have m5 := phaseDescCap_le_linear (Wp := Wp) (opk := O₅) hN hNw hCQ hcP (by omega : K₅ ≤ 2 * s) hτ
  have m6 := phaseDescCap_le_linear (Wp := Wp) (opk := O₆) hN hNw hCQ hcP (by omega : K₆ ≤ 2 * s) hτ
  set Q := (τ + 1) ^ 2 with hQ
  set bw := bits (s + τ + 1) + w with hbw
  set Ksum := K₁ + K₂ + K₃ + K₄ + K₅ + K₆ with hKsumDef
  have hQ4 : 4 ≤ Q := by rw [hQ]; nlinarith
  have hbw6 : 6 ≤ bw := by
    have hb2 : 2 ≤ bits (s + τ + 1) := by
      have : bits 2 ≤ bits (s + τ + 1) := bits_mono (by omega)
      have e : bits 2 = 2 := by decide
      omega
    have hw4 : 4 ≤ w := by
      by_contra hc'
      have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num at hNw <;> omega
    omega
  have hCKsum : C * Ksum ≤ 26 * (s * Q) := by
    calc C * Ksum ≤ (13 * Q) * (2 * s) := Nat.mul_le_mul hCQ hKsum
      _ = 26 * (s * Q) := by ring
  have h6cP : 6 * cP ≤ 246 * Q := by omega
  have hSumL : 6 * cP + C * Ksum + 18 ≤ (251 + 26 * s) * Q := by
    have h18 : 18 ≤ 5 * Q := by omega
    have e : 246 * Q + 26 * (s * Q) + 5 * Q = (251 + 26 * s) * Q := by ring
    omega
  have hSumL' : 84 * (6 * cP + C * Ksum + 18) * bw ≤ 84 * ((251 + 26 * s) * Q) * bw :=
    Nat.mul_le_mul_right bw (Nat.mul_le_mul_left 84 hSumL)
  have h10K : 10 * Ksum ≤ s * (Q * bw) := by
    have h24 : 24 ≤ Q * bw := by
      have := Nat.mul_le_mul hQ4 hbw6; omega
    have := Nat.mul_le_mul_left s h24
    omega
  have hd' : 30 * Wp + 5 * (O₁ + O₂ + O₃ + O₄ + O₅ + O₆) + dBits ≤ 3307 * (s + 1) * (Q * bw) := by
    have e : 3307 * (s + 1) * Q * bw = 3307 * (s + 1) * (Q * bw) := by ring
    omega
  have hMain : 84 * ((251 + 26 * s) * Q) * bw + s * (Q * bw) +
      3307 * (s + 1) * (Q * bw) ≤ 8192 * (s + 1) * (Q * bw) := by
    have hlin : 84 * (251 + 26 * s) + s + 3307 * (s + 1) ≤ 8192 * (s + 1) := by omega
    calc 84 * ((251 + 26 * s) * Q) * bw + s * (Q * bw) + 3307 * (s + 1) * (Q * bw)
        = (84 * (251 + 26 * s) + s + 3307 * (s + 1)) * (Q * bw) := by ring
      _ ≤ (8192 * (s + 1)) * (Q * bw) := Nat.mul_le_mul_right (Q * bw) hlin
      _ = 8192 * (s + 1) * (Q * bw) := by ring
  have hSumPh : 84 * (cP + C * K₁ + 3) * bw + 84 * (cP + C * K₂ + 3) * bw +
      84 * (cP + C * K₃ + 3) * bw + 84 * (cP + C * K₄ + 3) * bw +
      84 * (cP + C * K₅ + 3) * bw + 84 * (cP + C * K₆ + 3) * bw =
      84 * (6 * cP + C * Ksum + 18) * bw := by
    rw [hKsumDef]; ring
  have hWsum : (5 * Wp + 10 * K₁ + 5 * O₁) + (5 * Wp + 10 * K₂ + 5 * O₂) +
      (5 * Wp + 10 * K₃ + 5 * O₃) + (5 * Wp + 10 * K₄ + 5 * O₄) +
      (5 * Wp + 10 * K₅ + 5 * O₅) + (5 * Wp + 10 * K₆ + 5 * O₆) =
      30 * Wp + 10 * Ksum + 5 * (O₁ + O₂ + O₃ + O₄ + O₅ + O₆) := by
    rw [hKsumDef]; ring
  have eR : ramDescH s τ w = 8192 * (s + 1) * (Q * bw) := by
    simp only [ramDescH, hQ, hbw]; ring
  rw [eR]
  omega

/-- Lower bound on the `3307` two-stage headroom: `79368 * (s + 1) ≤ 3307 * (s + 1) * (τ + 1)² *
(b + w)` whenever `1 ≤ τ` and `15 ≤ N < 2 ^ w`. -/
theorem headroom2_ge_linear {N s τ w : Nat} (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hτ : 1 ≤ τ) :
    79368 * (s + 1) ≤ 3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) := by
  have hQ4 : 4 ≤ (τ + 1) ^ 2 := by nlinarith
  have hb2 : 2 ≤ bits (s + τ + 1) := by
    have : bits 2 ≤ bits (s + τ + 1) := bits_mono (by omega)
    have e : bits 2 = 2 := by decide
    omega
  have hw4 : 4 ≤ w := by
    by_contra hc'
    have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> norm_num at hNw <;> omega
  have h1 : 4 * (s + 1) ≤ (s + 1) * (τ + 1) ^ 2 := by
    have := Nat.mul_le_mul_left (s + 1) hQ4; omega
  have h2 : 6 * ((s + 1) * (τ + 1) ^ 2) ≤
      (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) := by
    have := Nat.mul_le_mul_left ((s + 1) * (τ + 1) ^ 2) (by omega : 6 ≤ bits (s + τ + 1) + w)
    omega
  have e : 3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w) =
      3307 * ((s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) := by ring
  rw [e]; omega

/-- **`compileRed2.descBits + dBits ≤ ramDescH s τ w`** under `ExtWOp N opW E` and
`dslRed2Size R ≤ s` (`1 * ramDescH`, absorbing `Wp`, `.op` literals, defaults, and fuels). -/
theorem compileRed2_descBits_add_le_ramDesc_op {N w C cP Wp s τ dBits : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hpre : ∀ pc ∈ [rc.init, rc.pre, rc.cd, rc.res, rc.post, rc.fin],
      pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ Wp ∧
        ∀ k ∈ pc.offs, k ≤ N)
    (hfr : (rc.init.dst + compReq E EC R.init ≤ N ∧ rc.init.pre.length + compLen E EC R.init ≤ N) ∧
      (rc.pre.dst + compReq E EC R.handlePre ≤ N ∧
        rc.pre.pre.length + compLen E EC R.handlePre ≤ N) ∧
      (rc.cd.dst + compReq E EC R.chDone ≤ N ∧ rc.cd.pre.length + compLen E EC R.chDone ≤ N) ∧
      (rc.res.dst + compReq E EC R.resume ≤ N ∧ rc.res.pre.length + compLen E EC R.resume ≤ N) ∧
      (rc.post.dst + compReq E EC R.handlePost ≤ N ∧
        rc.post.pre.length + compLen E EC R.handlePost ≤ N) ∧
      (rc.fin.dst + compReq E EC R.finish ≤ N ∧ rc.fin.pre.length + compLen E EC R.finish ≤ N))
    (hcP : cP ≤ 41 * (τ + 1) ^ 2) (hs : dslRed2Size R ≤ s) (hτ : 1 ≤ τ)
    (hd : 30 * Wp + 5 * red2OpW opW R + dBits ≤
      3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    (compileRed2 w E EC R rc).descBits + dBits ≤ ramDescH s τ w := by
  have hD := compileRed2_descBits_le_phases_op E EC R rc hN hw hC52 hEW hECW hEL hECL hpre hfr
  have hs6 : 6 ≤ s := (six_le_dslRed2Size R).trans hs
  have hKsum : compSize R.init + compSize R.handlePre + compSize R.chDone + compSize R.resume +
      compSize R.handlePost + compSize R.finish ≤ 2 * s :=
    (red2_compSize_sum_le_two_dslRed2Size R).trans (Nat.mul_le_mul_left 2 hs)
  have hB := base2_desc_sum_add_le_ramDescH (Wp := Wp)
    (K₁ := compSize R.init) (K₂ := compSize R.handlePre) (K₃ := compSize R.chDone)
    (K₄ := compSize R.resume) (K₅ := compSize R.handlePost) (K₆ := compSize R.finish)
    (O₁ := compOpW opW R.init) (O₂ := compOpW opW R.handlePre) (O₃ := compOpW opW R.chDone)
    (O₄ := compOpW opW R.resume) (O₅ := compOpW opW R.handlePost) (O₆ := compOpW opW R.finish)
    (dBits := dBits)
    hN hNw hCQ hcP hKsum hs6 hτ (by unfold red2OpW at hd; exact hd)
  omega

/-- **`compileCodec2.descBits + dBits ≤ ramDescH s τ w + 5 * red2OpW opW R`** under
`ExtWOp N opW E` (`52 ≤ C ≤ 13 * (τ + 1)²`, `cP ≤ 41 * (τ + 1)²`). -/
theorem compileCodec2_descBits_add_le_ramDesc_add_op {N w C : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP s τ dBits : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hs : dslRed2Size R ≤ s) (hτ : 1 ≤ τ)
    (hd : dBits ≤ 3307 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits + dBits ≤
      ramDescH s τ w + 5 * red2OpW opW R := by
  obtain ⟨hpre, hfr⟩ := codecRC2_pre_and_frames E EC R cc FB HB dst xI xP xC xR xO xF cP hN hw hc
    hL
  have hD := compileRed2_descBits_le_phases_op E EC R
    (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF) hN hw hC52 hEW hECW hEL hECL hpre hfr
  have hs6 : 6 ≤ s := (six_le_dslRed2Size R).trans hs
  have hKsum : compSize R.init + compSize R.handlePre + compSize R.chDone + compSize R.resume +
      compSize R.handlePost + compSize R.finish ≤ 2 * s :=
    (red2_compSize_sum_le_two_dslRed2Size R).trans (Nat.mul_le_mul_left 2 hs)
  have hB := base2_desc_sum_add_le_ramDescH (Wp := 0)
    (K₁ := compSize R.init) (K₂ := compSize R.handlePre) (K₃ := compSize R.chDone)
    (K₄ := compSize R.resume) (K₅ := compSize R.handlePost) (K₆ := compSize R.finish)
    (O₁ := 0) (O₂ := 0) (O₃ := 0) (O₄ := 0) (O₅ := 0) (O₆ := 0)
    (dBits := dBits) hN hNw hCQ hcP hKsum hs6 hτ (by omega)
  have hO : ∀ k o, phaseDescCap N cP C 0 k o = phaseDescCap N cP C 0 k 0 + 5 * o := by
    intro k o; unfold phaseDescCap; omega
  have e1 := hO (compSize R.init) (compOpW opW R.init)
  have e2 := hO (compSize R.handlePre) (compOpW opW R.handlePre)
  have e3 := hO (compSize R.chDone) (compOpW opW R.chDone)
  have e4 := hO (compSize R.resume) (compOpW opW R.resume)
  have e5 := hO (compSize R.handlePost) (compOpW opW R.handlePost)
  have e6 := hO (compSize R.finish) (compOpW opW R.finish)
  unfold compileCodec2 red2OpW
  omega

/-- **`compileCodec2.descBits ≤ ramDescH s τ w`** (`ExtW N E`, `C = 52`). -/
theorem compileCodec2_descBits_le_ramDesc_dsl {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL 52 E) (hECL : ExtLC 52 EC)
    (hc : CodecSmall cc N) (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 41 * (τ + 1) ^ 2) (hs : dslRed2Size R ≤ s) (hτ : 1 ≤ τ) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits ≤ ramDescH s τ w := by
  have h52 : 52 ≤ 13 * (τ + 1) ^ 2 := by nlinarith
  have hD := compileCodec2_descBits_add_le_ramDesc_add_op (dBits := 0) E EC R cc FB HB dst xI xP
    xC xR xO xF hN hw hNw (le_refl 52) h52 (extW_to_extWOp hEW (fun _ => 0)) hECW hEL hECL hc hL
    hcP hs hτ (Nat.zero_le _)
  have hZero : ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compOpW (fun _ => 0) cm = 0 := by
    have hex : ∀ {Γ : List (Ty S)} {t : Ty S} (e : ReductionDsl.Expr O Γ t),
        exprOpW (fun _ => 0) e = 0 := by
      intro Γ t e; induction e <;> simp [exprOpW, *]
    intro Γ t cm; induction cm <;> simp [compOpW, *]
  simp only [red2OpW, hZero, Nat.add_zero, Nat.mul_zero] at hD
  exact hD

/-- **Absorbed `.op`-literal closure for `compileCodec2` (`descBits ≤ ramDescH s τ w`):**
holds whenever `Wop ≤ 15873` (covering `512` raw literal bits and `≤ 1300` Elias-gamma bits with
more than `12×` margin). -/
theorem compileCodec2_descBits_le_ramDesc_op {N w C : Nat} {opW : O.Op → Nat} {Wop : Nat}
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP) (hcP : cP ≤ 41 * (τ + 1) ^ 2)
    (hs : dslRed2Size R ≤ s) (hτ : 1 ≤ τ) (hOps : Red2Ops (fun o => opW o ≤ Wop) R)
    (hWop : Wop ≤ 15873) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits ≤ ramDescH s τ w := by
  obtain ⟨hpre, hfr⟩ := codecRC2_pre_and_frames E EC R cc FB HB dst xI xP xC xR xO xF cP hN hw hc
    hL
  have hOp1 := red2OpW_le_of_ops hOps
  have hOp2 : Wop * dslRed2Size R ≤ 15873 * s := Nat.mul_le_mul hWop hs
  have hHr := headroom2_ge_linear (s := s) hN hNw hτ
  have h := compileRed2_descBits_add_le_ramDesc_op (dBits := 0) E EC R
    (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF) hN hw hNw hC52 hCQ hEW hECW hEL hECL hpre
    hfr hcP hs hτ (by omega)
  simpa only [compileCodec2, Nat.add_zero] using h

end TwoStageCodeSize

/-! ## 3. Extended word-width window (`w ≤ wTop = 192`, `RAMWordWindow'`) closures -/

section EndToEndWTop

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **End-to-end `< 2 ^ 63` description bound for 2-stage `compileCodec2` at `w ≤ wTop`
(`192`).** -/
theorem compileCodec2_descBits_lt_two_pow_63_wTop {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hww : w ≤ wTop) (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL 52 E)
    (hECL : ExtLC 52 EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 41 * (τ + 1) ^ 2) (hs : dslRed2Size R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits < 2 ^ 63 := by
  unfold wTop at hww
  exact Nat.lt_of_le_of_lt
    (compileCodec2_descBits_le_ramDesc_dsl E EC R cc FB HB dst xI xP xC xR xO xF hN hw hNw hEW
      hECW hEL hECL hc hL hcP (le_refl _) hτ1)
    (ramDescH_lt_two_pow_63_192 hs hτ hww)

/-- **End-to-end `< 2 ^ 64` description bound for 2-stage `compileCodec2` at `w ≤ wTop`
(`192`).** -/
theorem compileCodec2_descBits_lt_two_pow_64_wTop {N w : Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hww : w ≤ wTop) (hEW : ExtW N E) (hECW : ExtWC N EC) (hEL : ExtL 52 E)
    (hECL : ExtLC 52 EC) (hc : CodecSmall cc N) (hL : CodecLayoutOK2 E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 41 * (τ + 1) ^ 2) (hs : dslRed2Size R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533) :
    (compileCodec2 w E EC R cc FB HB dst xI xP xC xR xO xF).descBits < 2 ^ 64 :=
  Nat.lt_trans
    (compileCodec2_descBits_lt_two_pow_63_wTop E EC R cc FB HB dst xI xP xC xR xO xF hN hw hNw hww
      hEW hECW hEL hECL hc hL hcP hs hτ1 hτ)
    (by norm_num)

end EndToEndWTop

end Computational.Proofs.WordRAM.Compile.CodeSizeFuel
