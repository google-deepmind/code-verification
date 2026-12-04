/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Session.AutoSessRestRam

/-!
# Input-Prepending Word-RAM Transducer Adapters (`PrependConstIds`)

**Not trusted.** Provides `(idA, idB)`-prepending black-box word-RAM adapters (`prependConstIds` on
`OracleRAMTransducer` and `prependConstIds2` on `TwoStageRAMTransducer`) with **0** `ReductionDsl`
imports:

1. **Frozen constants & `IdentityKey × IdentityKey` bit-length (§1)**:
   * `dynIdsBitLen = 512`, `prependMaxXWords = 64`, `prependMaxTouched = 512`,
     `prependStepsCap = 4096`, `prependDescBitsCap = 65536`.
   * Proves `(BitCodec.encode (idA, idB)).length = 512` for all `idA idB : IdentityKey`, plus
     explicit Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) satisfiability
     and ≥ 4× slack witnesses.
2. **`touched`-irrelevance & `shiftPC` relocation (§2)**:
   * Proves `ramRunWithin_unionTouched`, `evalRAMPhase_data_congr`, `runRAMHandleLoop_data_congr`,
     and `runRAMStage1Loop_data_congr` (`c.touched` is never read by `ramStep`, so `evalKernel` and
     `eval1Kernel >>= eval2Kernel` depend on `snap₀` solely through `snap₀.data`).
   * Proves `ramRunWithin_shiftPC_append` relocating any `RAMProgram r` after a deterministic
     prefix of length `d`.
3. **Straight-line branch-free bit+word shift prelude (`prependBitsPrelude`) (§3)**:
   * Shifts `xBits` (`wordsFor w xBits.length ≤ 64`) in place behind `idsBits` (`512` bits) for
     **every** word width `64 ≤ w ≤ 192` (both aligned `512 % 64 = 0` and unaligned
     `512 % 192 = 128`), zeroing the 6 scratch registers on exit so `c.data` at `pc = d` equals
     `(ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits)).data` extensionally (`=`), in constant
     deterministic time `d = prelude.length ≤ 4096` with `0` oracle/coin queries and touched cells
     `⊆ Finset.range 74` (`card ≤ 512`).
4. **Exact `OracleComp` `=` & `AdvRedOK` / `CoinRedOK` / `AdvRed2OK` / `CoinRed2OK` transfers (§4)**:
   * Proves `evalKernel_prependConstIds_eq`, `runAdv_prependConstIds_eq`, `runCoin_prependConstIds_eq`,
     `runAdv2_prependConstIds2_eq`, and `runCoin2_prependConstIds2_eq` as syntactic `=` in
     `OracleComp` / `ProbComp` with **zero** halting or answer-bound side conditions on `T_dyn`.
   * Proves `advRedOK_prependConstIds`, `coinRedOK_prependConstIds`, `advRed2OK_prependConstIds2`,
     and `coinRed2OK_prependConstIds2` from boundedness of `T_dyn` at cost budget `c_dyn` with
     `c_dyn + 1 ≤ c` (`ramTime c qF n = ramTime c_dyn qF n + 65536`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (IdentityKey PublicKey)
open CryptoVerification.E2E.RAM (AdvRed2OK AdvRedOK CoinRed2OK CoinRedOK SessPrimArgs advCls
  advDflt advWire advWire2 coinCls coinDflt coinWire coinWire2 runAdv runAdv2 runCoin runCoin2
  sessionWireMin)
open MainSecurity (BitCodec CanonBitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer
  RAMBinOp RAMBudget RAMCfg RAMCond RAMData RAMHandleChainHaltsWithin RAMHandleLoopHalts RAMInstr
  RAMMacros RAMPhaseHalts RAMPhaseHaltsCont RAMProgram RAMSnapshot RAMStage1ChainHaltsWithin
  RAMStage1LoopHalts RAMStage2DoneHalts RAMStage2PausedHalts RAMStage2PostLoopHalts RAMStep
  RAMTransducerBounded RAMTransducerMid RAMTwoStageBounded RAMWordWindow TargetWireBridge
  TransducerWireSpec TwoStageRAMBudget TwoStageRAMTransducer TwoStageWireSpec WireCodec bitsToNat
  evalRAMPhase natFieldBits natToBits packBits packBitsAux ramInstrBits ramInstrPreCost ramLoad
  ramProgramBits ramRunPhase ramRunWithin ramStep ramStepWithin runRAMHandleLoop runRAMStage1Loop
  stepFuel supportAnsLe wordsFor writeWords)
open MainSecurity.RAMBound (RAMTwoStageTotalTime adviceBudget nativeWire ramBudget ramBudget2
  ramQueryIOK ramTime ramTime0 ramTimeK unifBridge)
open Computational.Proofs.MainSecurity.BitCodecProofs (bitsToNat_lt_two_pow encode_bitVec_length
  encode_unit_length)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_getElem packBits_length
  wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt natFieldBits_le_of_lt_pow
  natFieldBits_mono)
open Computational.Proofs.WordRAM.Session.AutoSessRestRam (ramRunWithin_straight runStraightData
  runStraightSafe runStraightTouched stepData stepSafe stepTouched)

namespace Computational.Proofs.WordRAM.Session.PrependConstIds

/-! ## §1. Frozen Constants, `IdentityKey` Bit-Lengths, & Regime A/B Slack Witnesses -/

/-- Exact encoded bit-length of `(idA, idB) : IdentityKey × IdentityKey` (`256 + 256 = 512`). -/
@[expose] def dynIdsBitLen : ℕ := 512

/-- Frozen word cap on Session reduction input `x : In` (`64` words ≥ `5.3×` max Session `rIn`
`12` words at Regime A `w = 64`, `16×` max `4` words at Regime B `w = 192`). -/
@[expose] def prependMaxXWords : ℕ := 64

/-- Frozen touched-cell cap of `prependBitsPrelude` (`512` cells ≥ `6.9×` actual `≤ 74` cells). -/
@[expose] def prependMaxTouched : ℕ := 512

/-- Frozen deterministic step cap of `prependBitsPrelude` (`4096` steps ≥ `5.9×` actual `≤ 686`). -/
@[expose] def prependStepsCap : ℕ := 4096

/-- Frozen description-bit cap of `prependBitsPrelude` (`65536` bits ≥ `1.7×` worst-case sum,
`< 2 ^ (-48)` of `adviceBudget = 2 ^ 64`). -/
@[expose] def prependDescBitsCap : ℕ := 65536

private theorem flatMap_encode_bv8_length :
    ∀ l : List (BitVec 8), (l.flatMap BitCodec.encode).length = 8 * l.length
  | [] => rfl
  | b :: bs => by
      simp only [List.flatMap_cons, List.length_append, encode_bitVec_length,
        flatMap_encode_bv8_length bs, List.length_cons]
      omega

@[simp] theorem encode_publicKey_length (pk : PublicKey) :
    (BitCodec.encode pk).length = 256 := by
  change (pk.bytes.toList.flatMap BitCodec.encode).length = 256
  rw [flatMap_encode_bv8_length, pk.bytes.toList_length]

@[simp] theorem encode_idKey_length (k : IdentityKey) :
    (BitCodec.encode k).length = 256 :=
  encode_publicKey_length k.publicKey

@[simp] theorem encode_idKeyPair_length (ids : IdentityKey × IdentityKey) :
    (BitCodec.encode ids).length = dynIdsBitLen := by
  change (BitCodec.encode ids.1 ++ BitCodec.encode ids.2).length = 512
  rw [List.length_append, encode_idKey_length, encode_idKey_length]

@[simp] theorem encode_pair_length {α β : Type} [BitCodec α] [BitCodec β] (a : α) (b : β) :
    (BitCodec.encode (a, b)).length = (BitCodec.encode a).length + (BitCodec.encode b).length :=
  List.length_append

/-- Concrete Session `rIn` bit-length bounds (`≤ 768 ≤ 4096` across all 34 Session reductions). -/
theorem sessionInLen_unit (x : Unit) : (BitCodec.encode x).length ≤ 4096 := by
  rw [encode_unit_length]; decide

theorem sessionInLen_bv256 (x : BitVec 256) : (BitCodec.encode x).length ≤ 4096 := by
  rw [encode_bitVec_length]; decide

theorem sessionInLen_bv256_pair (x : BitVec 256 × BitVec 256) :
    (BitCodec.encode x).length ≤ 4096 := by
  rw [encode_pair_length, encode_bitVec_length, encode_bitVec_length]; decide

theorem sessionInLen_bv256_triple (x : BitVec 256 × (BitVec 256 × BitVec 256)) :
    (BitCodec.encode x).length ≤ 4096 := by
  rw [encode_pair_length, encode_pair_length, encode_bitVec_length, encode_bitVec_length,
    encode_bitVec_length]
  decide

/-! ## §2. `touched`-Irrelevance & `shiftPC` Program Relocation -/

section TouchedAndShift

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Union extra `Finset ℕ` cells into a `RAMStep` outcome without altering `pc`/`data`/`time`. -/
@[expose] def RAMStep.unionTouched {r : ℕ} (T : Finset ℕ) : RAMStep r → RAMStep r
  | .next c => .next { c with touched := T ∪ c.touched }
  | .halt out c => .halt out { c with touched := T ∪ c.touched }
  | .fault => .fault

theorem ramStep_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (c : RAMCfg r) (T : Finset ℕ) :
    ramStep (spec := spec) w M p { c with touched := T ∪ c.touched } =
      RAMStep.unionTouched T <$> ramStep (spec := spec) w M p c := by
  unfold ramStep
  dsimp only
  cases hp : p[c.pc]? with
  | none => simp [RAMStep.unionTouched]
  | some instr =>
      cases instr with
      | const d v =>
          by_cases hf : Fits w v <;> simp [hf, RAMStep.unionTouched]
      | copy d s => simp [RAMStep.unionTouched]
      | bin f d i j =>
          by_cases hf : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
            simp [hf, RAMStep.unionTouched]
      | load d a => simp [RAMStep.unionTouched]
      | store a s => simp [RAMStep.unionTouched]
      | jump t => simp [RAMStep.unionTouched]
      | branch cnd t => simp [RAMStep.unionTouched]
      | rand d s =>
          simp only [map_bind]
          congr 1; funext v
          by_cases hf : Fits w v.val <;> simp [hf, RAMStep.unionTouched]
      | query ptr len out outLen =>
          dsimp only
          split_ifs with h1
          · cases BitCodec.decode (α := spec.Domain)
                (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [RAMStep.unionTouched]
            | some qrem =>
                simp only [map_bind]
                congr 1; funext ans
                split_ifs with h2
                · simp [RAMStep.unionTouched]
                · simp [RAMStep.unionTouched]
          · simp [RAMStep.unionTouched]
      | «macro» id ptr len out outLen =>
          dsimp only
          split_ifs with h1
          · simp only [map_bind]
            congr 1; funext opt
            cases opt with
            | none => simp [RAMStep.unionTouched]
            | some bits =>
                dsimp only
                split_ifs with h2
                · simp [RAMStep.unionTouched]
                · simp [RAMStep.unionTouched]
          · simp [RAMStep.unionTouched]
      | halt ptr len =>
          dsimp only
          split_ifs with h1
          · simp [RAMStep.unionTouched]
          · simp [RAMStep.unionTouched]

theorem ramStepWithin_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (maxTime : ℕ) (p : RAMProgram r)
    (c : RAMCfg r) (T : Finset ℕ) :
    ramStepWithin (spec := spec) w M maxTime p { c with touched := T ∪ c.touched } =
      RAMStep.unionTouched T <$> ramStepWithin (spec := spec) w M maxTime p c := by
  unfold ramStepWithin
  dsimp only
  cases p[c.pc]? with
  | none => simp [RAMStep.unionTouched]
  | some instr =>
      dsimp only
      split_ifs with hpre
      · rw [ramStep_unionTouched, bind_map_left, map_bind]
        congr 1; funext st
        cases st with
        | next c' =>
            dsimp only [RAMStep.unionTouched]
            split_ifs <;> simp [RAMStep.unionTouched]
        | halt out c' =>
            dsimp only [RAMStep.unionTouched]
            split_ifs <;> simp [RAMStep.unionTouched]
        | fault => simp [RAMStep.unionTouched]
      · simp [RAMStep.unionTouched]

theorem ramRunWithin_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (maxTime : ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r) (T : Finset ℕ),
      ramRunWithin (spec := spec) w M p maxTime fuel { c with touched := T ∪ c.touched } =
        (Option.map fun (out, c') => (out, { c' with touched := T ∪ c'.touched })) <$>
          ramRunWithin (spec := spec) w M p maxTime fuel c
  | 0, _, _ => by simp [ramRunWithin]
  | fuel + 1, c, T => by
      simp only [ramRunWithin, ramStepWithin_unionTouched, bind_map_left, map_bind]
      congr 1; funext st
      cases st with
      | next c' => exact ramRunWithin_unionTouched w M p maxTime fuel c' T
      | halt out c' => simp [RAMStep.unionTouched]
      | fault => simp [RAMStep.unionTouched]

theorem ramRunPhase_unionTouched {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) (snap : RAMSnapshot r) (T : Finset ℕ) (bs : List Bool) :
    ramRunPhase (spec := spec) w M p fuel ⟨snap.data, T ∪ snap.touched⟩ bs =
      (Option.map fun (out, c') => (out, { c' with touched := T ∪ c'.touched })) <$>
        ramRunPhase (spec := spec) w M p fuel snap bs := by
  unfold ramRunPhase ramLoad
  dsimp only
  split_ifs with hf
  · simpa only [Finset.union_assoc] using ramRunWithin_unionTouched (spec := spec) w M p fuel fuel
      { pc := 0
        data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩
        time := 0
        queries := 0
        touched := snap.touched ∪ Finset.range ((packBits w bs).length + 1) } T
  · simp

theorem evalRAMPhase_data_eq_empty {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :
    ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap bs) =
      ((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := spec) w M p fuel ⟨snap.data, ∅⟩ bs) := by
  have h := ramRunPhase_unionTouched (spec := spec) w M p fuel ⟨snap.data, ∅⟩ snap.touched bs
  have hsnap : (⟨snap.data, snap.touched ∪ ∅⟩ : RAMSnapshot r) = snap := by
    cases snap; simp
  rw [hsnap] at h
  unfold evalRAMPhase
  rw [h, bind_map_left, map_bind, map_bind]
  congr 1; funext opt
  cases opt <;> simp

theorem evalRAMPhase_data_congr {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r} (hdata : snap₁.data = snap₂.data) (bs : List Bool) :
    ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap₁ bs) =
      ((fun res => (res.1, res.2.data)) <$> evalRAMPhase (spec := spec) w M p fuel snap₂ bs) := by
  rw [evalRAMPhase_data_eq_empty, evalRAMPhase_data_eq_empty (snap := snap₂), hdata]

theorem evalRAMPhase_fst_congr {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r} (hdata : snap₁.data = snap₂.data) (bs : List Bool) :
    (Prod.fst <$> evalRAMPhase (spec := spec) w M p fuel snap₁ bs) =
      (Prod.fst <$> evalRAMPhase (spec := spec) w M p fuel snap₂ bs) := by
  have h := congrArg (Functor.map Prod.fst)
    (evalRAMPhase_data_congr (spec := spec) w M p fuel hdata bs)
  simpa [Functor.map_map] using h

theorem supportAnsLe_map {α β : Type} (nAns : ℕ) (f : α → β)
    (oa : OracleComp (unifSpec + spec) α) :
    supportAnsLe (spec := spec) nAns (f <$> oa) =
      f '' supportAnsLe (spec := spec) nAns oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [supportAnsLe]
  | query_bind t _ ih =>
      simp only [supportAnsLe] at ih
      cases t with
      | inl u =>
          simp only [map_bind, supportAnsLe, OracleComp.construct_query_bind,
            Set.image_iUnion, ih]
      | inr q =>
          simp only [map_bind, supportAnsLe, OracleComp.construct_query_bind,
            Set.image_iUnion, ih]

/-- Shift jump and branch targets in a single instruction by `+ d`. -/
@[expose] def shiftInstr {r : ℕ} (d : ℕ) : RAMInstr r → RAMInstr r
  | .jump t => .jump (d + t)
  | .branch cnd t => .branch cnd (d + t)
  | i => i

/-- Relocate a `RAMProgram r` to start at PC `d`. -/
@[expose] def shiftPC {r : ℕ} (d : ℕ) (q : RAMProgram r) : RAMProgram r :=
  q.map (shiftInstr d)

@[simp] theorem shiftPC_length {r : ℕ} (d : ℕ) (q : RAMProgram r) :
    (shiftPC d q).length = q.length :=
  List.length_map _

@[simp] theorem ramInstrPreCost_shiftInstr {r : ℕ} (w : ℕ) (M : RAMMacros) (d : ℕ)
    (i : RAMInstr r) (regs : Fin r → ℕ) :
    ramInstrPreCost w M (shiftInstr d i) regs = ramInstrPreCost w M i regs := by
  cases i <;> rfl

/-- Shift `pc` by `+ d` and `time` by `+ t₀` in a `RAMStep`. -/
@[expose] def RAMStep.shift {r : ℕ} (d t₀ : ℕ) : RAMStep r → RAMStep r
  | .next c => .next { c with pc := d + c.pc, time := t₀ + c.time }
  | .halt out c => .halt out { c with pc := d + c.pc, time := t₀ + c.time }
  | .fault => .fault

theorem ramStep_shiftPC_append {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (t₀ : ℕ) (c : RAMCfg r) :
    ramStep (spec := spec) w M (p₁ ++ shiftPC p₁.length q)
      { c with pc := p₁.length + c.pc, time := t₀ + c.time } =
    RAMStep.shift p₁.length t₀ <$> ramStep (spec := spec) w M q c := by
  have hget : (p₁ ++ shiftPC p₁.length q)[p₁.length + c.pc]? =
      Option.map (shiftInstr p₁.length) q[c.pc]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      shiftPC, List.getElem?_map]
  unfold ramStep
  dsimp only
  rw [hget]
  cases q[c.pc]? with
  | none => simp [RAMStep.shift]
  | some instr =>
      simp only [Option.map_some]
      cases instr with
      | const d v =>
          by_cases hf : Fits w v <;> simp [shiftInstr, hf, RAMStep.shift, Nat.add_assoc]
      | copy d s => simp [shiftInstr, RAMStep.shift, Nat.add_assoc]
      | bin f d i j =>
          by_cases hf : Fits w (f.eval (c.data.regs i) (c.data.regs j)) <;>
            simp [shiftInstr, hf, RAMStep.shift, Nat.add_assoc]
      | load d a => simp [shiftInstr, RAMStep.shift, Nat.add_assoc]
      | store a s => simp [shiftInstr, RAMStep.shift, Nat.add_assoc]
      | jump t => simp [shiftInstr, RAMStep.shift, Nat.add_assoc]
      | branch cnd t =>
          dsimp only [shiftInstr]
          split_ifs <;> simp [RAMStep.shift, Nat.add_assoc]
      | rand d s =>
          dsimp only [shiftInstr]
          simp only [map_bind]
          congr 1; funext v
          by_cases hf : Fits w v.val <;> simp [hf, RAMStep.shift, Nat.add_assoc]
      | query ptr len out outLen =>
          dsimp only [shiftInstr]
          split_ifs with h1
          · cases BitCodec.decode (α := spec.Domain)
                (MainSecurity.unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => simp [RAMStep.shift]
            | some qrem =>
                simp only [map_bind]
                congr 1; funext ans
                split_ifs with h2
                · simp [RAMStep.shift, Nat.add_assoc]
                · simp [RAMStep.shift]
          · simp [RAMStep.shift]
      | «macro» id ptr len out outLen =>
          dsimp only [shiftInstr]
          split_ifs with h1
          · simp only [map_bind]
            congr 1; funext opt
            cases opt with
            | none => simp [RAMStep.shift]
            | some bits =>
                dsimp only
                split_ifs with h2
                · simp [RAMStep.shift, Nat.add_assoc]
                · simp [RAMStep.shift]
          · simp [RAMStep.shift]
      | halt ptr len =>
          dsimp only [shiftInstr]
          split_ifs with h1
          · simp [RAMStep.shift, Nat.add_assoc]
          · simp [RAMStep.shift]

theorem ramStepWithin_shiftPC_append {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (maxTime t₀ : ℕ) (c : RAMCfg r) :
    ramStepWithin (spec := spec) w M (t₀ + maxTime) (p₁ ++ shiftPC p₁.length q)
      { c with pc := p₁.length + c.pc, time := t₀ + c.time } =
    RAMStep.shift p₁.length t₀ <$> ramStepWithin (spec := spec) w M maxTime q c := by
  have hget : (p₁ ++ shiftPC p₁.length q)[p₁.length + c.pc]? =
      Option.map (shiftInstr p₁.length) q[c.pc]? := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      shiftPC, List.getElem?_map]
  unfold ramStepWithin
  dsimp only
  rw [hget]
  cases q[c.pc]? with
  | none => simp [RAMStep.shift]
  | some instr =>
      simp only [Option.map_some, ramInstrPreCost_shiftInstr, Nat.add_assoc,
        Nat.add_le_add_iff_left]
      split_ifs with hpre
      · rw [ramStep_shiftPC_append, bind_map_left, map_bind]
        congr 1; funext st
        cases st with
        | next c' =>
            dsimp only [RAMStep.shift]
            simp only [Nat.add_le_add_iff_left]
            split_ifs <;> simp [RAMStep.shift]
        | halt out c' =>
            dsimp only [RAMStep.shift]
            simp only [Nat.add_le_add_iff_left]
            split_ifs <;> simp [RAMStep.shift]
        | fault => simp [RAMStep.shift]
      · simp [RAMStep.shift]

theorem ramRunWithin_shiftPC_append {r : ℕ} (w : ℕ) (M : RAMMacros)
    (p₁ q : RAMProgram r) (maxTime t₀ : ℕ) :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunWithin (spec := spec) w M (p₁ ++ shiftPC p₁.length q) (t₀ + maxTime) fuel
        { c with pc := p₁.length + c.pc, time := t₀ + c.time } =
      (Option.map fun (out, c') =>
        (out, { c' with pc := p₁.length + c'.pc, time := t₀ + c'.time })) <$>
        ramRunWithin (spec := spec) w M q maxTime fuel c
  | 0, _ => by simp [ramRunWithin]
  | fuel + 1, c => by
      simp only [ramRunWithin, ramStepWithin_shiftPC_append, bind_map_left, map_bind]
      congr 1; funext st
      cases st with
      | next c' => exact ramRunWithin_shiftPC_append w M p₁ q maxTime t₀ fuel c'
      | halt out c' => simp [RAMStep.shift]
      | fault => simp [RAMStep.shift]

end TouchedAndShift

section LoopDataCongr

theorem runRAMHandleLoop_data_congr {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → ℕ)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r}, snap₁.data = snap₂.data →
      ((fun res => (res.1, res.2.data)) <$>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap₁) =
      ((fun res => (res.1, res.2.data)) <$>
        runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap₂) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel snap₁ snap₂ hdata
      simp [runRAMHandleLoop, hdata]
  | query_bind q cont ih =>
      intro fuel snap₁ snap₂ hdata
      cases q with
      | inl u =>
          simp only [runRAMHandleLoop, OracleComp.construct_query_bind,
            map_bind]
          congr 1; funext coin
          exact ih coin fuel hdata
      | inr t =>
          cases fuel with
          | zero =>
              simp [runRAMHandleLoop, hdata]
          | succ fuel' =>
              have hStep (s : RAMSnapshot r) :
                  runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                    (liftM ((unifSpec + G).query (.inr t)) >>= cont) (fuel' + 1) s =
                  evalRAMPhase (spec := W_chal) w M handleP (tStep t) s (game.encQ t) >>=
                    fun p => runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                      (cont (game.decR t p.1)) fuel' p.2 := by
                simp only [runRAMHandleLoop, OracleComp.construct_query_bind]
              rw [hStep snap₁, hStep snap₂, map_bind, map_bind]
              let F : List Bool × RAMData r → OracleComp (unifSpec + W_chal) (aOut × RAMData r) :=
                fun p => (fun res => (res.1, res.2.data)) <$>
                  runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                    (cont (game.decR t p.1)) fuel' ⟨p.2, ∅⟩
              have hL : (evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap₁ (game.encQ t) >>=
                  fun p => (fun res => (res.1, res.2.data)) <$>
                    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                      (cont (game.decR t p.1)) fuel' p.2) =
                  (((fun res => (res.1, res.2.data)) <$>
                    evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap₁ (game.encQ t)) >>= F) := by
                rw [bind_map_left]
                congr 1; funext p
                exact ih (game.decR t p.1) fuel' rfl
              have hR : (evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap₂ (game.encQ t) >>=
                  fun p => (fun res => (res.1, res.2.data)) <$>
                    runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
                      (cont (game.decR t p.1)) fuel' p.2) =
                  (((fun res => (res.1, res.2.data)) <$>
                    evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap₂ (game.encQ t)) >>= F) := by
                rw [bind_map_left]
                congr 1; funext p
                exact ih (game.decR t p.1) fuel' rfl
              rw [hL, hR, evalRAMPhase_data_congr w M handleP (tStep t) hdata (game.encQ t)]

/-- Canonicalize the `touched` set of a `RAMTransducerMid` to `∅`. -/
@[expose] def clearMidTouched {ιG : Type} {G : OracleSpec ιG} {aOut : Type} {r : ℕ} :
    RAMTransducerMid G aOut r → RAMTransducerMid G aOut r
  | .done b snap => .done b ⟨snap.data, ∅⟩
  | .paused t snap cont => .paused t ⟨snap.data, ∅⟩ cont

theorem eval2Kernel_clearMidTouched {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : ℕ) :
    R.eval2Kernel wd M w mid x₂ qFuel₂ =
      R.eval2Kernel wd M w (clearMidTouched mid) x₂ qFuel₂ := by
  cases mid with
  | done b snap =>
      unfold TwoStageRAMTransducer.eval2Kernel clearMidTouched
      have h := congrArg (Functor.map w.cOut.decodeOut)
        (evalRAMPhase_fst_congr (spec := W_chal₂) wd M R.finishP R.tFin (snap₁ := snap)
          (snap₂ := ⟨snap.data, ∅⟩) rfl (w.cAOut.encode b ++ w.cIn₂.encode x₂))
      simpa only [Functor.map_map, bind_pure_comp] using h
  | paused t snap cont =>
      unfold TwoStageRAMTransducer.eval2Kernel clearMidTouched
      dsimp only
      let K : List Bool × RAMData R.r → OracleComp (unifSpec + W_chal₂) Out := fun p => do
        let bd ← (fun res => (res.1, res.2.data)) <$>
          runRAMHandleLoop (W_chal := W_chal₂) wd M R.handlePostP
            (stepFuel wd R.tPost R.tPostK w.game) w.game w.cAOut
            (cont (w.game.decR t p.1)) qFuel₂ ⟨p.2, ∅⟩
        let outBits ← Prod.fst <$>
          evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin ⟨bd.2, ∅⟩
            (w.cAOut.encode bd.1 ++ w.cIn₂.encode x₂)
        pure (w.cOut.decodeOut outBits)
      have hSide (s : RAMSnapshot R.r) :
          (do
            let (respBits, snap₁) ←
              evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes s (w.cIn₂.encode x₂)
            let (b, snap₂) ←
              runRAMHandleLoop (W_chal := W_chal₂) wd M R.handlePostP
                (stepFuel wd R.tPost R.tPostK w.game) w.game w.cAOut
                (cont (w.game.decR t respBits)) qFuel₂ snap₁
            let (outBits, _) ←
              evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin snap₂
                (w.cAOut.encode b ++ w.cIn₂.encode x₂)
            pure (w.cOut.decodeOut outBits)) =
          (((fun res => (res.1, res.2.data)) <$>
            evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes s (w.cIn₂.encode x₂)) >>= K) := by
        rw [bind_map_left]
        congr 1; funext p
        dsimp only [K]
        rw [← runRAMHandleLoop_data_congr wd M R.handlePostP _ w.game w.cAOut _ qFuel₂
              (snap₁ := p.2) (snap₂ := ⟨p.2.data, ∅⟩) rfl,
            bind_map_left]
        congr 1; funext bs2
        have hf := congrArg (Functor.map w.cOut.decodeOut)
          (evalRAMPhase_fst_congr (spec := W_chal₂) wd M R.finishP R.tFin (snap₁ := bs2.2)
            (snap₂ := ⟨bs2.2.data, ∅⟩) rfl (w.cAOut.encode bs2.1 ++ w.cIn₂.encode x₂))
        simpa only [Functor.map_map, bind_pure_comp] using hf
      rw [hSide snap, hSide ⟨snap.data, ∅⟩,
        evalRAMPhase_data_congr (spec := W_chal₂) wd M R.resumeP R.tRes
          (snap₁ := snap) (snap₂ := ⟨snap.data, ∅⟩) rfl (w.cIn₂.encode x₂)]

theorem runRAMStage1Loop_clearMid_congr {ιG ιW₁ : Type} {G : OracleSpec ιG}
    {W_chal₁ : OracleSpec ιW₁} {Ch aOut : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : ℕ} (w : ℕ) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → ℕ) (chDoneP : RAMProgram r) (tCD : ℕ)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    ∀ (fuel : ℕ) {snap₁ snap₂ : RAMSnapshot r}, snap₁.data = snap₂.data →
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          oa fuel snap₁) =
      ((fun res => (res.1, clearMidTouched res.2)) <$>
        runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game cCh cAOut
          oa fuel snap₂) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
      intro fuel snap₁ snap₂ hdata
      simp only [runRAMStage1Loop, OracleComp.construct_pure, map_bind, map_pure, clearMidTouched]
      have h := congrArg (Functor.map fun p : List Bool × RAMData r =>
          (cCh.decodeOut p.1, (RAMTransducerMid.done b ⟨p.2, ∅⟩ : RAMTransducerMid G aOut r)))
        (evalRAMPhase_data_congr (spec := W_chal₁) w M chDoneP tCD hdata (cAOut.encode b))
      simpa only [Functor.map_map, bind_pure_comp] using h
  | query_bind q cont ih =>
      intro fuel snap₁ snap₂ hdata
      cases q with
      | inl u =>
          simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind]
          congr 1; funext coin
          exact ih coin fuel hdata
      | inr t =>
          cases fuel with
          | zero =>
              simp only [runRAMStage1Loop, OracleComp.construct_query_bind, map_bind, map_pure,
                clearMidTouched]
              have h := congrArg (Functor.map fun p : List Bool × RAMData r =>
                  (cCh.decodeOut p.1,
                    (RAMTransducerMid.done cAOut.defaultVal ⟨p.2, ∅⟩ : RAMTransducerMid G aOut r)))
                (evalRAMPhase_data_congr (spec := W_chal₁) w M chDoneP tCD hdata
                  (cAOut.encode cAOut.defaultVal))
              simpa only [Functor.map_map, bind_pure_comp] using h
          | succ fuel' =>
              have hStep (s : RAMSnapshot r) :
                  runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game
                    cCh cAOut (liftM ((unifSpec + G).query (.inr t)) >>= cont) (fuel' + 1) s =
                  evalRAMPhase (spec := W_chal₁) w M handlePreP (tPre t) s (game.encQ t) >>=
                    fun p =>
                      match p.1 with
                      | true :: chBits => pure (cCh.decodeOut chBits, .paused t p.2 cont)
                      | false :: respBits =>
                          runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD
                            game cCh cAOut (cont (game.decR t respBits)) fuel' p.2
                      | [] =>
                          runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD
                            game cCh cAOut (cont (game.decR t [])) fuel' p.2 := by
                simp only [runRAMStage1Loop, OracleComp.construct_query_bind]; rfl
              rw [hStep snap₁, hStep snap₂, map_bind, map_bind]
              let F : List Bool × RAMData r →
                  OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut r) := fun p =>
                match p.1 with
                | true :: chBits => pure (cCh.decodeOut chBits, .paused t ⟨p.2, ∅⟩ cont)
                | false :: respBits =>
                    (fun res => (res.1, clearMidTouched res.2)) <$>
                      runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game
                        cCh cAOut (cont (game.decR t respBits)) fuel' ⟨p.2, ∅⟩
                | [] =>
                    (fun res => (res.1, clearMidTouched res.2)) <$>
                      runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD game
                        cCh cAOut (cont (game.decR t [])) fuel' ⟨p.2, ∅⟩
              have hSide (s : RAMSnapshot r) :
                  (evalRAMPhase (spec := W_chal₁) w M handlePreP (tPre t) s (game.encQ t) >>=
                    fun p => (fun res => (res.1, clearMidTouched res.2)) <$>
                      match p.1 with
                      | true :: chBits => pure (cCh.decodeOut chBits, .paused t p.2 cont)
                      | false :: respBits =>
                          runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD
                            game cCh cAOut (cont (game.decR t respBits)) fuel' p.2
                      | [] =>
                          runRAMStage1Loop (W_chal₁ := W_chal₁) w M handlePreP tPre chDoneP tCD
                            game cCh cAOut (cont (game.decR t [])) fuel' p.2) =
                  (((fun res => (res.1, res.2.data)) <$>
                    evalRAMPhase (spec := W_chal₁) w M handlePreP (tPre t) s (game.encQ t)) >>= F) := by
                rw [bind_map_left]
                congr 1; funext p
                rcases p with ⟨outBits, snap'⟩
                cases outBits with
                | nil => exact ih (game.decR t []) fuel' rfl
                | cons b rest =>
                    cases b with
                    | true => simp [clearMidTouched]
                    | false => exact ih (game.decR t rest) fuel' rfl
              rw [hSide snap₁, hSide snap₂,
                evalRAMPhase_data_congr w M handlePreP (tPre t) hdata (game.encQ t)]

end LoopDataCongr

/-! ## §3. Bit-Packing Algebra & Straight-Line `prependBitsPrelude` -/

section BitPackAlgebra

theorem bitsToNat_append : ∀ (a b : List Bool),
    bitsToNat (a ++ b) = bitsToNat a + 2 ^ a.length * bitsToNat b
  | [], b => by simp [bitsToNat]
  | x :: xs, b => by
      simp only [List.cons_append, bitsToNat, bitsToNat_append xs b, List.length_cons,
        Nat.pow_succ]
      ring

theorem bitsToNat_take_and (s : List Bool) (r : ℕ) :
    bitsToNat (s.take r) = (bitsToNat s) &&& (2 ^ r - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  by_cases h : r ≤ s.length
  · have hsplit : s = s.take r ++ s.drop r := (List.take_append_drop r s).symm
    have hlen : (s.take r).length = r := List.length_take_of_le h
    have hlt : bitsToNat (s.take r) < 2 ^ r := by
      have := bitsToNat_lt_two_pow (s.take r)
      rwa [hlen] at this
    conv_rhs => rw [hsplit, bitsToNat_append, hlen, Nat.mul_comm (2 ^ r)]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · have hle : s.length ≤ r := by omega
    rw [List.take_of_length_le hle]
    have hlt : bitsToNat s < 2 ^ r :=
      lt_of_lt_of_le (bitsToNat_lt_two_pow s) (Nat.pow_le_pow_right (by decide) hle)
    exact (Nat.mod_eq_of_lt hlt).symm

theorem bitsToNat_drop_shr (s : List Bool) (r : ℕ) :
    bitsToNat (s.drop r) = (bitsToNat s) >>> r := by
  rw [Nat.shiftRight_eq_div_pow]
  by_cases h : r ≤ s.length
  · have hsplit : s = s.take r ++ s.drop r := (List.take_append_drop r s).symm
    have hlen : (s.take r).length = r := List.length_take_of_le h
    have hlt : bitsToNat (s.take r) < 2 ^ r := by
      have := bitsToNat_lt_two_pow (s.take r)
      rwa [hlen] at this
    conv_rhs => rw [hsplit, bitsToNat_append, hlen, Nat.mul_comm (2 ^ r)]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos r), Nat.div_eq_of_lt hlt, Nat.zero_add]
  · have hle : s.length ≤ r := by omega
    rw [List.drop_of_length_le hle, bitsToNat]
    have hlt : bitsToNat s < 2 ^ r :=
      lt_of_lt_of_le (bitsToNat_lt_two_pow s) (Nat.pow_le_pow_right (by decide) hle)
    exact (Nat.div_eq_of_lt hlt).symm

theorem bitsToNat_or_shl (a b : List Bool) {rB : ℕ}
    (hcase : a.length = rB ∨ b = []) :
    bitsToNat (a ++ b) = bitsToNat a ||| ((bitsToNat b) <<< rB) := by
  rcases hcase with hlen | rfl
  · rw [bitsToNat_append, hlen]
    have hlt : bitsToNat a < 2 ^ rB := by
      have := bitsToNat_lt_two_pow a; rwa [hlen] at this
    have hor := Nat.shiftLeft_add_eq_or_of_lt (a := bitsToNat b) hlt
    rw [Nat.shiftLeft_eq] at hor
    rw [Nat.mul_comm, Nat.add_comm, hor, Nat.shiftLeft_eq, Nat.or_comm]
  · simp [bitsToNat]

/-- Canonical memory image of `ramLoad` on `bs` from an all-zero memory. -/
@[expose] def packedMem (w : ℕ) (bs : List Bool) : ℕ → ℕ
  | 0 => bs.length
  | i + 1 => bitsToNat ((bs.drop (i * w)).take w)

theorem writeWords_zero_packBits_eq {w : ℕ} (hw : 0 < w) (bs : List Bool) :
    writeWords (fun _ => 0) 0 (bs.length :: packBits w bs) = packedMem w bs := by
  funext addr
  cases addr with
  | zero => simp [writeWords, packedMem]
  | succ i =>
      by_cases hi : i < (packBits w bs).length
      · have hin : 0 ≤ i + 1 ∧ i + 1 < 0 + (bs.length :: packBits w bs).length := by simp; omega
        simp only [writeWords, hin, and_self, ↓reduceIte, Nat.sub_zero, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
          packBits_getElem bs i hi]
        rfl
      · have hout : ¬(0 ≤ i + 1 ∧ i + 1 < 0 + (bs.length :: packBits w bs).length) := by
          simp; omega
        simp only [writeWords, hout, ↓reduceIte]
        have hwf : wordsFor w bs.length ≤ i := by rw [packBits_length hw] at hi; omega
        have hlen : bs.length ≤ i * w := by
          by_contra hlt
          have h1 : w + i * w ≤ bs.length + w - 1 := by omega
          have h2 : i + 1 ≤ (bs.length + w - 1) / w := by
            have := Nat.div_le_div_right (c := w) h1
            rwa [Nat.add_mul_div_right _ _ hw, Nat.div_self hw, Nat.add_comm] at this
          simp only [wordsFor, Nat.ne_of_gt hw, ↓reduceIte] at hwf
          omega
        simp [packedMem, List.drop_of_length_le hlen, bitsToNat]

theorem packedMem_lt_two_pow {w : ℕ} (bs : List Bool) (i : ℕ) :
    packedMem w bs (i + 1) < 2 ^ w :=
  lt_of_lt_of_le (bitsToNat_lt_two_pow _) (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))

theorem packedMem_full_prefix {w : ℕ} (idsBits xBits : List Bool) {m : ℕ}
    (hm : (m + 1) * w ≤ idsBits.length) :
    packedMem w (idsBits ++ xBits) (m + 1) = bitsToNat ((idsBits.drop (m * w)).take w) := by
  dsimp only [packedMem]
  have h1 : m * w + w ≤ idsBits.length := by rwa [Nat.succ_mul] at hm
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem packedMem_aligned_shift {w : ℕ} (idsBits xBits : List Bool) {qW : ℕ}
    (hL : idsBits.length = qW * w) (k : ℕ) :
    packedMem w (idsBits ++ xBits) (qW + k + 1) = packedMem w xBits (k + 1) := by
  dsimp only [packedMem]
  have hmul : (qW + k) * w = idsBits.length + k * w := by rw [Nat.add_mul, hL]
  rw [hmul, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.nil_append]

theorem packedMem_unaligned_zero {w : ℕ} (idsBits xBits : List Bool) {qW rB : ℕ}
    (hL : idsBits.length = qW * w + rB) (hrB : rB < w) :
    packedMem w (idsBits ++ xBits) (qW + 1) =
      bitsToNat (idsBits.drop (qW * w)) |||
        (((packedMem w xBits 1) &&& (2 ^ (w - rB) - 1)) <<< rB) := by
  dsimp only [packedMem]
  rw [Nat.zero_mul, List.drop_zero,
    List.drop_append_of_le_length (by omega : qW * w ≤ idsBits.length)]
  have htail : (idsBits.drop (qW * w)).length = rB := by simp [hL]
  have htake : (idsBits.drop (qW * w) ++ xBits).take w =
      idsBits.drop (qW * w) ++ (xBits.take w).take (w - rB) := by
    rw [List.take_append, htail, List.take_of_length_le (by omega),
      List.take_take, Nat.min_eq_left (by omega)]
  rw [htake, bitsToNat_or_shl _ _ (Or.inl htail), bitsToNat_take_and]

theorem packedMem_unaligned_succ {w : ℕ} (idsBits xBits : List Bool) {qW rB : ℕ}
    (hL : idsBits.length = qW * w + rB) (_hrB0 : 0 < rB) (hrB : rB < w) (k : ℕ) :
    packedMem w (idsBits ++ xBits) (qW + (k + 1) + 1) =
      ((packedMem w xBits (k + 1)) >>> (w - rB)) |||
        (((packedMem w xBits (k + 2)) &&& (2 ^ (w - rB) - 1)) <<< rB) := by
  dsimp only [packedMem]
  have hoff : (qW + (k + 1)) * w = idsBits.length + (k * w + (w - rB)) := by
    rw [Nat.add_mul, Nat.succ_mul, hL]; omega
  rw [hoff, List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.nil_append]
  let s := xBits.drop (k * w)
  have hs0 : (xBits.drop (k * w)).take w = s.take w := rfl
  have hs1 : (xBits.drop ((k + 1) * w)).take w = (s.drop w).take w := by
    simp only [s, List.drop_drop, Nat.succ_mul]
  have hdrop : xBits.drop (k * w + (w - rB)) = s.drop (w - rB) := by
    simp only [s, List.drop_drop]
  rw [hs0, hs1, hdrop]
  by_cases hlen : w ≤ s.length
  · have hsplit : s.drop (w - rB) = (s.take w).drop (w - rB) ++ s.drop w := by
      conv_lhs => rw [← List.take_append_drop w s]
      rw [List.drop_append_of_le_length (by simp; omega)]
    have hl1 : ((s.take w).drop (w - rB)).length = rB := by simp [hlen]; omega
    have htake : (s.drop (w - rB)).take w =
        (s.take w).drop (w - rB) ++ ((s.drop w).take w).take (w - rB) := by
      rw [hsplit, List.take_append, hl1, List.take_of_length_le (by omega),
        List.take_take, Nat.min_eq_left (by omega)]
    rw [htake, bitsToNat_or_shl _ _ (Or.inl hl1),
      bitsToNat_drop_shr, bitsToNat_take_and ((s.drop w).take w) (w - rB)]
  · have hle : s.length ≤ w := by omega
    have hdEmpty : s.drop w = [] := List.drop_of_length_le hle
    have htake : (s.drop (w - rB)).take w = (s.take w).drop (w - rB) ++ ((s.drop w).take w).take (w - rB) := by
      rw [hdEmpty, List.take_of_length_le (by simp; omega : (s.drop (w - rB)).length ≤ w),
        List.take_of_length_le hle]
      simp
    rw [htake, bitsToNat_or_shl (rB := rB) _ _ (Or.inr (by simp [hdEmpty])),
      bitsToNat_drop_shr, bitsToNat_take_and ((s.drop w).take w) (w - rB)]

end BitPackAlgebra

section PreludeProg

@[expose] def rg0 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨0, by omega⟩
@[expose] def rg1 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨1, by omega⟩
@[expose] def rg2 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨2, by omega⟩
@[expose] def rg3 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨3, by omega⟩
@[expose] def rg4 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨4, by omega⟩
@[expose] def rg5 {r : ℕ} (hr : 6 ≤ r) : Fin r := ⟨5, by omega⟩

/-- Aligned (`rB = 0`) descending copy of `mem[1 + k]` to `mem[1 + qW + k]` (`k = n - 1 .. 0`). -/
@[expose] def copyWordsDesc {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) : ℕ → RAMProgram r
  | 0 => []
  | k + 1 =>
      [ .const (rg0 hr) (1 + k),
        .load (rg1 hr) (rg0 hr),
        .const (rg0 hr) (1 + qW + k),
        .store (rg0 hr) (rg1 hr) ] ++ copyWordsDesc hr qW k

/-- Unaligned (`0 < rB < w`) descending shift of words `k = n .. 1` into `mem[1 + qW + k]`. -/
@[expose] def shiftWordsDesc {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) : ℕ → RAMProgram r
  | 0 => []
  | k' + 1 =>
      [ .const (rg0 hr) (1 + (k' + 1)),
        .load (rg1 hr) (rg0 hr),
        .bin .and (rg1 hr) (rg1 hr) (rg3 hr),
        .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
        .const (rg0 hr) (1 + k'),
        .load (rg2 hr) (rg0 hr),
        .bin .shiftRight (rg2 hr) (rg2 hr) (rg5 hr),
        .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
        .const (rg0 hr) (1 + qW + (k' + 1)),
        .store (rg0 hr) (rg1 hr) ] ++ shiftWordsDesc hr qW k'

/-- Unaligned (`0 < rB < w`) word `k = 0` write into `mem[1 + qW]`. -/
@[expose] def shiftWordZero {r : ℕ} (hr : 6 ≤ r) (qW tailWord : ℕ) : RAMProgram r :=
  [ .const (rg0 hr) 1,
    .load (rg1 hr) (rg0 hr),
    .bin .and (rg1 hr) (rg1 hr) (rg3 hr),
    .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
    .const (rg2 hr) tailWord,
    .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
    .const (rg0 hr) (1 + qW),
    .store (rg0 hr) (rg1 hr) ]

/-- Write the `qW` full `w`-bit words of `idsBits` to `mem[1 .. qW]`. -/
@[expose] def writeIdsFullWords {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool) :
    ℕ → RAMProgram r
  | 0 => []
  | m + 1 =>
      [ .const (rg0 hr) (1 + m),
        .const (rg1 hr) (bitsToNat ((idsBits.drop (m * w)).take w)),
        .store (rg0 hr) (rg1 hr) ] ++ writeIdsFullWords hr w idsBits m

/-- Update `mem[0]` from `xBits.length` to `idsBits.length + xBits.length` and zero `rg0..rg5`. -/
@[expose] def finalizePrelude {r : ℕ} (hr : 6 ≤ r) (L : ℕ) : RAMProgram r :=
  [ .const (rg0 hr) 0,
    .load (rg1 hr) (rg0 hr),
    .const (rg2 hr) L,
    .bin .add (rg1 hr) (rg2 hr) (rg1 hr),
    .store (rg0 hr) (rg1 hr),
    .const (rg0 hr) 0,
    .const (rg1 hr) 0,
    .const (rg2 hr) 0,
    .const (rg3 hr) 0,
    .const (rg4 hr) 0,
    .const (rg5 hr) 0 ]

/-- Straight-line branch-free prelude prepending `idsBits` to `xBits` (`wordsFor w |xBits| ≤ maxXWords`)
in `mem[0..]` and resetting all registers to `0`. -/
@[expose] def prependBitsPrelude {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool)
    (maxXWords : ℕ := prependMaxXWords) : RAMProgram r :=
  let L := idsBits.length
  let qW := L / w
  let rB := L % w
  let body : RAMProgram r :=
    if rB = 0 then
      copyWordsDesc hr qW maxXWords
    else
      [ .const (rg3 hr) (2 ^ (w - rB) - 1),
        .const (rg4 hr) rB,
        .const (rg5 hr) (w - rB) ] ++
      shiftWordsDesc hr qW maxXWords ++
      shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))
  body ++ writeIdsFullWords hr w idsBits qW ++ finalizePrelude hr L

@[simp] theorem copyWordsDesc_length {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) :
    ∀ n, (copyWordsDesc hr qW n).length = 4 * n
  | 0 => rfl
  | k + 1 => by simp [copyWordsDesc, copyWordsDesc_length hr qW k]; omega

@[simp] theorem shiftWordsDesc_length {r : ℕ} (hr : 6 ≤ r) (qW : ℕ) :
    ∀ n, (shiftWordsDesc hr qW n).length = 10 * n
  | 0 => rfl
  | k + 1 => by simp [shiftWordsDesc, shiftWordsDesc_length hr qW k]; omega

@[simp] theorem writeIdsFullWords_length {r : ℕ} (hr : 6 ≤ r) (w : ℕ) (idsBits : List Bool) :
    ∀ m, (writeIdsFullWords hr w idsBits m).length = 3 * m
  | 0 => rfl
  | m + 1 => by simp [writeIdsFullWords, writeIdsFullWords_length hr w idsBits m]; omega

theorem prependBitsPrelude_length_le {r : ℕ} (hr : 6 ≤ r) {w : ℕ} (hw : 64 ≤ w)
    {idsBits : List Bool} (hIds : idsBits.length ≤ dynIdsBitLen) :
    (prependBitsPrelude hr w idsBits prependMaxXWords).length ≤ prependStepsCap := by
  have hqW : idsBits.length / w ≤ 8 := by
    have : idsBits.length ≤ 512 := hIds
    exact Nat.div_le_of_le_mul (by omega)
  unfold prependBitsPrelude prependMaxXWords prependStepsCap
  dsimp only
  split_ifs
  · simp only [List.length_append, copyWordsDesc_length, writeIdsFullWords_length,
      finalizePrelude, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, shiftWordsDesc_length, shiftWordZero, writeIdsFullWords_length,
      finalizePrelude, List.length_cons, List.length_nil]
    omega

/-! ### Deterministic Straight-Line Step Helpers -/

section DetSteps

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Sub-slice relation `sub` appears inside `p` starting at `off`. -/
private abbrev SubAt {r : ℕ} (p : RAMProgram r) (off : ℕ) (sub : RAMProgram r) : Prop :=
  ProgAt p off sub

private theorem subAt_root {r : ℕ} (sub rest : RAMProgram r) :
    SubAt (sub ++ rest) 0 sub := by
  intro i hi
  rw [Nat.zero_add, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

private theorem subAt_append {r : ℕ} {p a b : RAMProgram r} {off : ℕ}
    (h : SubAt p off (a ++ b)) :
    SubAt p off a ∧ SubAt p (off + a.length) b :=
  ProgAt.split_append h

private theorem fits_mono' {w a b : ℕ} (hb : Fits w b) (hab : a ≤ b) : Fits w a :=
  Nat.lt_of_le_of_lt hab hb

private theorem exec_copyWordsDesc {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (hr : 6 ≤ r) (qW : ℕ) :
    ∀ (n off fuel : ℕ) (c : RAMCfg r),
      SubAt p off (copyWordsDesc hr qW n) →
      c.pc = off →
      Fits w (1 + qW + n) →
      c.time + 4 * n ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramRunWithin (spec := spec) w M p maxTime (fuel + 4 * n) c =
          ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
        c'.pc = off + 4 * n ∧
        c'.time = c.time + 4 * n ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.range (1 + qW + n) ∧
        (∀ rg : Fin r, rg.val ≥ 2 → c'.data.regs rg = c.data.regs rg) ∧
        (∀ addr,
          c'.data.mem addr =
            if 1 + qW ≤ addr ∧ addr < 1 + qW + n then
              c.data.mem (1 + (addr - (1 + qW)))
            else c.data.mem addr)
  | 0, off, fuel, c, _, hpc, _, _ =>
      ⟨c, by simp, by omega, by omega, rfl, Finset.subset_union_left,
        fun _ _ => rfl, fun addr => by split_ifs with h <;> omega⟩
  | k + 1, off, fuel, c, hSub, hpc, hFit, hTime => by
      obtain ⟨hHead, hTail⟩ := subAt_append hSub
      let blk : RAMProgram r :=
        [ .const (rg0 hr) (1 + k), .load (rg1 hr) (rg0 hr),
          .const (rg0 hr) (1 + qW + k), .store (rg0 hr) (rg1 hr) ]
      have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
        (p := p) blk (fuel + 4 * k) c (hpc ▸ hHead)
        ⟨fits_mono' hFit (by omega), trivial, fits_mono' hFit (by omega), trivial, trivial⟩
        (by dsimp [blk]; omega)
      let c4 : RAMCfg r :=
        { c with
            pc := c.pc + blk.length
            data := runStraightData blk c.data
            time := c.time + blk.length
            touched := runStraightTouched blk c.data c.touched }
      have hc4_mem : c4.data.mem = Function.update c.data.mem (1 + qW + k) (c.data.mem (1 + k)) := by
        simp [c4, blk, runStraightData, stepData, RAMData.set, rg0, rg1, Function.update]
      have hc4_tch : c4.touched = insert (1 + qW + k) (insert (1 + k) c.touched) := by
        simp [c4, blk, runStraightTouched, stepData, stepTouched, RAMData.set, rg0, rg1]
      obtain ⟨c', hc', hpc', htm', hq', htc', hrg', hmem'⟩ :=
        exec_copyWordsDesc (w := w) (maxTime := maxTime) (M := M) (p := p)
          hr qW k (off + 4) fuel c4 (by simpa using hTail) (by dsimp [c4, blk]; omega)
          (fits_mono' hFit (by omega)) (by dsimp [c4, blk]; omega)
      refine ⟨c', ?_, by omega, by dsimp [c4, blk] at htm'; omega, hq', ?_, ?_, ?_⟩
      · rw [show fuel + 4 * (k + 1) = fuel + 4 * k + blk.length by dsimp [blk]; omega]
        exact hExec.trans hc'
      · intro x hx
        rcases Finset.mem_union.mp (htc' hx) with hx4 | hxr
        · rw [hc4_tch] at hx4
          simp only [Finset.mem_insert] at hx4
          rcases hx4 with rfl | rfl | hxc
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_left _ hxc
        · exact Finset.mem_union_right _
            (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxr) (by omega)))
      · intro rg hrg
        rw [hrg' rg hrg]
        have hne0 : rg ≠ rg0 hr := fun h => by subst h; simp [rg0] at hrg
        have hne1 : rg ≠ rg1 hr := fun h => by subst h; simp [rg1] at hrg
        simp [c4, blk, runStraightData, stepData, RAMData.set, hne0, hne1]
      · intro addr
        rw [hmem' addr, hc4_mem]
        by_cases hlt : 1 + qW ≤ addr ∧ addr < 1 + qW + k
        · simp only [hlt, and_self, ↓reduceIte, show addr < 1 + qW + (k + 1) by omega]
          exact Function.update_of_ne (by omega) _ _
        · simp only [hlt, ↓reduceIte]
          by_cases heq : addr = 1 + qW + k
          · subst heq
            have hcond : 1 + qW ≤ 1 + qW + k ∧ 1 + qW + k < 1 + qW + (k + 1) := by omega
            simp [hcond, show 1 + qW + k - (1 + qW) = k by omega]
          · have hcond : ¬(1 + qW ≤ addr ∧ addr < 1 + qW + (k + 1)) := by omega
            simp only [hcond, ↓reduceIte]
            exact Function.update_of_ne heq _ _

private theorem shift_word_fits {w rB vLo vHi : ℕ} (hrB0 : 0 < rB) (hrB : rB < w)
    (hLo : vLo < 2 ^ w) :
    Fits w (vHi &&& (2 ^ (w - rB) - 1)) ∧
    Fits w (((vHi &&& (2 ^ (w - rB) - 1)) <<< rB)) ∧
    Fits w (vLo >>> (w - rB)) ∧
    Fits w ((vLo >>> (w - rB)) ||| (((vHi &&& (2 ^ (w - rB) - 1)) <<< rB))) := by
  let m := vHi &&& (2 ^ (w - rB) - 1)
  have hm_lt : m < 2 ^ (w - rB) := by
    dsimp [m]; rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ (w - rB) * 2 ^ rB = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrB)]
  have hshl_lt : (m <<< rB) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, ← hpow]
    exact Nat.mul_lt_mul_of_pos_right hm_lt (Nat.two_pow_pos rB)
  have hshr_lt : vLo >>> (w - rB) < 2 ^ rB := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rwa [hpow])
  have hor_eq : (vLo >>> (w - rB)) ||| (m <<< rB) = (m <<< rB) + (vLo >>> (w - rB)) := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hshr_lt]
  have hor_lt : (m <<< rB) + (vLo >>> (w - rB)) < 2 ^ w := by
    rw [Nat.shiftLeft_eq, ← hpow]
    have hle : m + 1 ≤ 2 ^ (w - rB) := hm_lt
    calc m * 2 ^ rB + (vLo >>> (w - rB))
        < m * 2 ^ rB + 2 ^ rB := by omega
      _ = (m + 1) * 2 ^ rB := by ring
      _ ≤ 2 ^ (w - rB) * 2 ^ rB := Nat.mul_le_mul_right _ hle
  exact ⟨lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega)),
    hshl_lt,
    lt_of_lt_of_le hshr_lt (Nat.pow_le_pow_right (by decide) (by omega)),
    hor_eq.symm ▸ hor_lt⟩

private theorem exec_shiftWordsDesc {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (hr : 6 ≤ r) (qW rB : ℕ) (hrB0 : 0 < rB) (hrB : rB < w) :
    ∀ (n off fuel : ℕ) (c : RAMCfg r),
      SubAt p off (shiftWordsDesc hr qW n) →
      c.pc = off →
      c.data.regs (rg3 hr) = 2 ^ (w - rB) - 1 →
      c.data.regs (rg4 hr) = rB →
      c.data.regs (rg5 hr) = w - rB →
      (∀ j, j ≤ n + 1 → c.data.mem (1 + j) < 2 ^ w) →
      Fits w (1 + qW + n) →
      c.time + 10 * n ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramRunWithin (spec := spec) w M p maxTime (fuel + 10 * n) c =
          ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
        c'.pc = off + 10 * n ∧
        c'.time = c.time + 10 * n ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.range (1 + qW + n + 1) ∧
        (∀ rg : Fin r, rg.val ≥ 3 → c'.data.regs rg = c.data.regs rg) ∧
        (∀ addr,
          c'.data.mem addr =
            if 1 + qW + 1 ≤ addr ∧ addr ≤ 1 + qW + n then
              let k' := addr - (1 + qW + 1)
              ((c.data.mem (1 + k')) >>> (w - rB)) |||
                (((c.data.mem (1 + (k' + 1))) &&& (2 ^ (w - rB) - 1)) <<< rB)
            else c.data.mem addr)
  | 0, off, fuel, c, _, hpc, _, _, _, _, _, _ =>
      ⟨c, by simp, by omega, by omega, rfl, Finset.subset_union_left,
        fun _ _ => rfl, fun addr => by split_ifs with h <;> omega⟩
  | k' + 1, off, fuel, c, hSub, hpc, hr3, hr4, hr5, hMemW, hFit, hTime => by
      obtain ⟨hHead, hTail⟩ := subAt_append hSub
      let vHi := c.data.mem (1 + (k' + 1))
      let vLo := c.data.mem (1 + k')
      obtain ⟨hfAnd, hfShl, hfShr, hfOr⟩ :=
        shift_word_fits hrB0 hrB (vHi := vHi) (hMemW k' (by omega))
      let blk : RAMProgram r :=
        [ .const (rg0 hr) (1 + (k' + 1)), .load (rg1 hr) (rg0 hr),
          .bin .and (rg1 hr) (rg1 hr) (rg3 hr), .bin .shiftLeft (rg1 hr) (rg1 hr) (rg4 hr),
          .const (rg0 hr) (1 + k'), .load (rg2 hr) (rg0 hr),
          .bin .shiftRight (rg2 hr) (rg2 hr) (rg5 hr), .bin .or (rg1 hr) (rg2 hr) (rg1 hr),
          .const (rg0 hr) (1 + qW + (k' + 1)), .store (rg0 hr) (rg1 hr) ]
      have hSafe : runStraightSafe w blk c.data := by
        dsimp only [rg3] at hr3; dsimp only [rg4] at hr4; dsimp only [rg5] at hr5
        simp only [blk, runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
          rg0, rg1, rg2, rg3, rg4, rg5, Function.update, hr3, hr4, hr5,
          Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and]
        exact ⟨fits_mono' hFit (by omega), hfAnd, hfShl, fits_mono' hFit (by omega),
          hfShr, hfOr, hFit⟩
      have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
        (p := p) blk (fuel + 10 * k') c (hpc ▸ hHead) hSafe (by dsimp [blk]; omega)
      let c10 : RAMCfg r :=
        { c with
            pc := c.pc + blk.length
            data := runStraightData blk c.data
            time := c.time + blk.length
            touched := runStraightTouched blk c.data c.touched }
      let vOr := (vLo >>> (w - rB)) ||| (((vHi &&& (2 ^ (w - rB) - 1)) <<< rB))
      have hc10_mem : c10.data.mem = Function.update c.data.mem (1 + qW + (k' + 1)) vOr := by
        dsimp only [rg3] at hr3; dsimp only [rg4] at hr4; dsimp only [rg5] at hr5
        simp [c10, blk, vOr, vLo, vHi, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
          rg0, rg1, rg2, rg3, rg4, rg5, Function.update, hr3, hr4, hr5]
      have hc10_tch : c10.touched =
          insert (1 + qW + (k' + 1)) (insert (1 + k') (insert (1 + (k' + 1)) c.touched)) := by
        simp [c10, blk, runStraightTouched, stepData, stepTouched, RAMData.set, rg0, rg1, rg2]
      have h10_rg : ∀ rg : Fin r, rg.val ≥ 3 → c10.data.regs rg = c.data.regs rg := by
        intro rg hrg
        have hne0 : rg ≠ rg0 hr := fun h => by subst h; simp [rg0] at hrg
        have hne1 : rg ≠ rg1 hr := fun h => by subst h; simp [rg1] at hrg
        have hne2 : rg ≠ rg2 hr := fun h => by subst h; simp [rg2] at hrg
        simp [c10, blk, runStraightData, stepData, RAMData.set, hne0, hne1, hne2]
      have h10_memW : ∀ j, j ≤ k' + 1 → c10.data.mem (1 + j) < 2 ^ w := by
        intro j hj; rw [hc10_mem]
        by_cases heq : 1 + j = 1 + qW + (k' + 1)
        · rw [heq, Function.update_self]; exact hfOr
        · rw [Function.update_of_ne heq]; exact hMemW j (by omega)
      obtain ⟨c', hc', hpc', htm', hq', htc', hrg', hmem'⟩ :=
        exec_shiftWordsDesc (w := w) (maxTime := maxTime) (M := M) (p := p)
          hr qW rB hrB0 hrB k' (off + 10) fuel c10 (by simpa using hTail)
          (by dsimp [c10, blk]; omega)
          (by rw [h10_rg (rg3 hr) (by simp [rg3])]; exact hr3)
          (by rw [h10_rg (rg4 hr) (by simp [rg4])]; exact hr4)
          (by rw [h10_rg (rg5 hr) (by simp [rg5])]; exact hr5)
          h10_memW (fits_mono' hFit (by omega)) (by dsimp [c10, blk]; omega)
      refine ⟨c', ?_, by omega, by dsimp [c10, blk] at htm'; omega, hq', ?_, ?_, ?_⟩
      · rw [show fuel + 10 * (k' + 1) = fuel + 10 * k' + blk.length by dsimp [blk]; omega]
        exact hExec.trans hc'
      · intro x hx
        rcases Finset.mem_union.mp (htc' hx) with hx10 | hxr
        · rw [hc10_tch] at hx10; simp only [Finset.mem_insert] at hx10
          rcases hx10 with rfl | rfl | rfl | hxc
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_left _ hxc
        · exact Finset.mem_union_right _
            (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxr) (by omega)))
      · intro rg hrg; rw [hrg' rg hrg, h10_rg rg hrg]
      · intro addr
        rw [hmem' addr, hc10_mem]
        by_cases hlt : 1 + qW + 1 ≤ addr ∧ addr ≤ 1 + qW + k'
        · have hj1 : 1 + (addr - (1 + qW + 1)) ≠ 1 + qW + (k' + 1) := by omega
          have hj2 : 1 + (addr - (1 + qW + 1) + 1) ≠ 1 + qW + (k' + 1) := by omega
          simp only [hlt, and_self, ↓reduceIte, show addr ≤ 1 + qW + (k' + 1) by omega]
          rw [Function.update_of_ne hj1, Function.update_of_ne hj2]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : addr = 1 + qW + (k' + 1)
          · subst heq
            have hcond : 1 + qW + 1 ≤ 1 + qW + (k' + 1) ∧ 1 + qW + (k' + 1) ≤ 1 + qW + (k' + 1) := by omega
            simp [hcond, vOr, vLo, vHi, show 1 + qW + (k' + 1) - (1 + qW + 1) = k' by omega]
          · have hcond : ¬(1 + qW + 1 ≤ addr ∧ addr ≤ 1 + qW + (k' + 1)) := by omega
            simp only [hcond, ↓reduceIte]
            exact Function.update_of_ne heq _ _

private theorem exec_shiftWordZero {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (hr : 6 ≤ r) (qW rB tailWord : ℕ) (hrB : rB < w) (hTail : tailWord < 2 ^ rB)
    {off fuel : ℕ} {c : RAMCfg r}
    (hSub : SubAt p off (shiftWordZero hr qW tailWord))
    (hpc : c.pc = off)
    (hr3 : c.data.regs (rg3 hr) = 2 ^ (w - rB) - 1)
    (hr4 : c.data.regs (rg4 hr) = rB)
    (hFitAddr : Fits w (1 + qW))
    (hTime : c.time + 8 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramRunWithin (spec := spec) w M p maxTime (fuel + 8) c =
        ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
      c'.pc = off + 8 ∧
      c'.time = c.time + 8 ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ c.touched ∪ Finset.range (1 + qW + 1) ∧
      (∀ rg : Fin r, rg.val ≥ 3 → c'.data.regs rg = c.data.regs rg) ∧
      c'.data.mem = Function.update c.data.mem (1 + qW)
        (tailWord ||| (((c.data.mem 1) &&& (2 ^ (w - rB) - 1)) <<< rB)) := by
  let m0 := (c.data.mem 1) &&& (2 ^ (w - rB) - 1)
  have hm_lt : m0 < 2 ^ (w - rB) := by
    dsimp [m0]; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hpow : 2 ^ (w - rB) * 2 ^ rB = 2 ^ w := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hrB)]
  have hfAnd : Fits w m0 := lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by decide) (by omega))
  have hfShl : Fits w (m0 <<< rB) := by
    rw [Fits, Nat.shiftLeft_eq, ← hpow]; exact Nat.mul_lt_mul_of_pos_right hm_lt (Nat.two_pow_pos rB)
  have hfTail : Fits w tailWord :=
    lt_of_lt_of_le hTail (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hrB))
  have hfOr : Fits w (tailWord ||| (m0 <<< rB)) := by
    have hor_eq : tailWord ||| (m0 <<< rB) = (m0 <<< rB) + tailWord := by
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hTail]
    have hle : m0 + 1 ≤ 2 ^ (w - rB) := hm_lt
    rw [Fits, hor_eq, Nat.shiftLeft_eq, ← hpow]
    calc m0 * 2 ^ rB + tailWord
        < m0 * 2 ^ rB + 2 ^ rB := by omega
      _ = (m0 + 1) * 2 ^ rB := by ring
      _ ≤ 2 ^ (w - rB) * 2 ^ rB := Nat.mul_le_mul_right _ hle
  have hSafe : runStraightSafe w (shiftWordZero hr qW tailWord) c.data := by
    dsimp only [rg3] at hr3; dsimp only [rg4] at hr4
    simp only [shiftWordZero, runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
      rg0, rg1, rg2, rg3, rg4, Function.update, hr3, hr4,
      Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte, and_true, true_and]
    exact ⟨fits_mono' hFitAddr (by omega), hfAnd, hfShl, hfTail, hfOr, hFitAddr⟩
  have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
    (p := p) (shiftWordZero hr qW tailWord) fuel c (hpc ▸ hSub) hSafe
    (by simp [shiftWordZero]; omega)
  let c8 : RAMCfg r :=
    { c with
        pc := c.pc + (shiftWordZero hr qW tailWord).length
        data := runStraightData (shiftWordZero hr qW tailWord) c.data
        time := c.time + (shiftWordZero hr qW tailWord).length
        touched := runStraightTouched (shiftWordZero hr qW tailWord) c.data c.touched }
  refine ⟨c8, by simpa [c8, shiftWordZero] using hExec, by simp [c8, shiftWordZero, hpc],
    by simp [c8, shiftWordZero], rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [c8, shiftWordZero, runStraightTouched, stepData, stepTouched, RAMData.set,
      rg0, rg1, rg2, Function.update, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceDIte,
      Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxc
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_left _ hxc
  · intro rg hrg
    have hne0 : rg ≠ rg0 hr := fun h => by subst h; simp [rg0] at hrg
    have hne1 : rg ≠ rg1 hr := fun h => by subst h; simp [rg1] at hrg
    have hne2 : rg ≠ rg2 hr := fun h => by subst h; simp [rg2] at hrg
    simp [c8, shiftWordZero, runStraightData, stepData, RAMData.set, hne0, hne1, hne2]
  · dsimp only [rg3] at hr3; dsimp only [rg4] at hr4
    simp [c8, shiftWordZero, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
      rg0, rg1, rg2, rg3, rg4, Function.update, hr3, hr4]

private theorem exec_writeIdsFullWords {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (hr : 6 ≤ r) (idsBits : List Bool) :
    ∀ (m off fuel : ℕ) (c : RAMCfg r),
      SubAt p off (writeIdsFullWords hr w idsBits m) →
      c.pc = off →
      Fits w (1 + m) →
      c.time + 3 * m ≤ maxTime →
      ∃ c' : RAMCfg r,
        ramRunWithin (spec := spec) w M p maxTime (fuel + 3 * m) c =
          ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
        c'.pc = off + 3 * m ∧
        c'.time = c.time + 3 * m ∧
        c'.queries = c.queries ∧
        c'.touched ⊆ c.touched ∪ Finset.range (1 + m) ∧
        (∀ rg : Fin r, rg.val ≥ 2 → c'.data.regs rg = c.data.regs rg) ∧
        (∀ addr,
          c'.data.mem addr =
            if 1 ≤ addr ∧ addr < 1 + m then
              bitsToNat ((idsBits.drop ((addr - 1) * w)).take w)
            else c.data.mem addr)
  | 0, off, fuel, c, _, hpc, _, _ =>
      ⟨c, by simp, by omega, by omega, rfl, Finset.subset_union_left,
        fun _ _ => rfl, fun addr => by split_ifs with h <;> omega⟩
  | m + 1, off, fuel, c, hSub, hpc, hFit, hTime => by
      obtain ⟨hHead, hTail⟩ := subAt_append hSub
      let vw := bitsToNat ((idsBits.drop (m * w)).take w)
      have hfv : Fits w vw :=
        lt_of_lt_of_le (bitsToNat_lt_two_pow _)
          (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))
      let blk : RAMProgram r :=
        [ .const (rg0 hr) (1 + m), .const (rg1 hr) vw, .store (rg0 hr) (rg1 hr) ]
      have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
        (p := p) blk (fuel + 3 * m) c (hpc ▸ hHead)
        ⟨fits_mono' hFit (by omega), hfv, trivial, trivial⟩ (by dsimp [blk]; omega)
      let c3 : RAMCfg r :=
        { c with
            pc := c.pc + blk.length
            data := runStraightData blk c.data
            time := c.time + blk.length
            touched := runStraightTouched blk c.data c.touched }
      have hc3_mem : c3.data.mem = Function.update c.data.mem (1 + m) vw := by
        simp [c3, blk, runStraightData, stepData, RAMData.set, rg0, rg1, Function.update]
      have hc3_tch : c3.touched = insert (1 + m) c.touched := by
        simp [c3, blk, runStraightTouched, stepData, stepTouched, RAMData.set, rg0, rg1, Function.update]
      obtain ⟨c', hc', hpc', htm', hq', htc', hrg', hmem'⟩ :=
        exec_writeIdsFullWords (w := w) (maxTime := maxTime) (M := M) (p := p)
          hr idsBits m (off + 3) fuel c3 (by simpa using hTail) (by dsimp [c3, blk]; omega)
          (fits_mono' hFit (by omega)) (by dsimp [c3, blk]; omega)
      refine ⟨c', ?_, by omega, by dsimp [c3, blk] at htm'; omega, hq', ?_, ?_, ?_⟩
      · rw [show fuel + 3 * (m + 1) = fuel + 3 * m + blk.length by dsimp [blk]; omega]
        exact hExec.trans hc'
      · intro x hx
        rcases Finset.mem_union.mp (htc' hx) with hx3 | hxr
        · rw [hc3_tch] at hx3
          rcases Finset.mem_insert.mp hx3 with rfl | hxc
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
          · exact Finset.mem_union_left _ hxc
        · exact Finset.mem_union_right _
            (Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxr) (by omega)))
      · intro rg hrg
        rw [hrg' rg hrg]
        have hne0 : rg ≠ rg0 hr := fun h => by subst h; simp [rg0] at hrg
        have hne1 : rg ≠ rg1 hr := fun h => by subst h; simp [rg1] at hrg
        simp [c3, blk, runStraightData, stepData, RAMData.set, hne0, hne1]
      · intro addr
        rw [hmem' addr, hc3_mem]
        by_cases hlt : 1 ≤ addr ∧ addr < 1 + m
        · simp only [hlt, and_self, ↓reduceIte, show addr < 1 + (m + 1) by omega]
        · simp only [hlt, ↓reduceIte]
          by_cases heq : addr = 1 + m
          · subst heq
            have hcond : 1 ≤ 1 + m ∧ 1 + m < 1 + (m + 1) := by omega
            simp [hcond, vw, show 1 + m - 1 = m by omega]
          · have hcond : ¬(1 ≤ addr ∧ addr < 1 + (m + 1)) := by omega
            simp only [hcond, ↓reduceIte]
            exact Function.update_of_ne heq _ _

private theorem exec_finalizePrelude {r w maxTime : ℕ} {M : RAMMacros} {p : RAMProgram r}
    (hr : 6 ≤ r) (L : ℕ) {off fuel : ℕ} {c : RAMCfg r}
    (hSub : SubAt p off (finalizePrelude hr L))
    (hpc : c.pc = off)
    (hFitTot : Fits w (L + c.data.mem 0))
    (hRegsHi : ∀ rg : Fin r, rg.val ≥ 6 → c.data.regs rg = 0)
    (hTime : c.time + 11 ≤ maxTime) :
    ∃ c' : RAMCfg r,
      ramRunWithin (spec := spec) w M p maxTime (fuel + 11) c =
        ramRunWithin (spec := spec) w M p maxTime fuel c' ∧
      c'.pc = off + 11 ∧
      c'.time = c.time + 11 ∧
      c'.queries = c.queries ∧
      c'.touched ⊆ insert 0 c.touched ∧
      c'.data.regs = (fun _ => 0) ∧
      c'.data.mem = Function.update c.data.mem 0 (L + c.data.mem 0) := by
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hfL : Fits w L := lt_of_le_of_lt (Nat.le_add_right _ _) hFitTot
  have hSafe : runStraightSafe w (finalizePrelude hr L) c.data := by
    simp [finalizePrelude, runStraightSafe, stepSafe, stepData, RAMData.set, RAMBinOp.eval,
      rg0, rg1, rg2, rg3, rg4, rg5, Function.update]
    exact ⟨hf0, hfL, hFitTot, hf0⟩
  have hExec := ramRunWithin_straight (spec := spec) (w := w) (maxTime := maxTime) (M := M)
    (p := p) (finalizePrelude hr L) fuel c (hpc ▸ hSub) hSafe (by simp [finalizePrelude]; omega)
  let c11 : RAMCfg r :=
    { c with
        pc := c.pc + (finalizePrelude hr L).length
        data := runStraightData (finalizePrelude hr L) c.data
        time := c.time + (finalizePrelude hr L).length
        touched := runStraightTouched (finalizePrelude hr L) c.data c.touched }
  refine ⟨c11, by simpa [c11, finalizePrelude] using hExec, by simp [c11, finalizePrelude, hpc],
    by simp [c11, finalizePrelude], rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [c11, finalizePrelude, runStraightTouched, stepData, stepTouched, RAMData.set,
      rg0, rg1, rg2, Function.update, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | rfl | hxc <;> simp [*]
  · funext rg
    rcases rg with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
        simp [c11, finalizePrelude, runStraightData, stepData, RAMData.set,
          rg0, rg1, rg2, rg3, rg4, rg5, Function.update]
    | n + 6 =>
        have hge : (⟨n + 6, hv⟩ : Fin r).val ≥ 6 := by simp
        have hne0 : (⟨n + 6, hv⟩ : Fin r) ≠ rg0 hr := fun h => by cases h
        have hne1 : (⟨n + 6, hv⟩ : Fin r) ≠ rg1 hr := fun h => by cases h
        have hne2 : (⟨n + 6, hv⟩ : Fin r) ≠ rg2 hr := fun h => by cases h
        have hne3 : (⟨n + 6, hv⟩ : Fin r) ≠ rg3 hr := fun h => by cases h
        have hne4 : (⟨n + 6, hv⟩ : Fin r) ≠ rg4 hr := fun h => by cases h
        have hne5 : (⟨n + 6, hv⟩ : Fin r) ≠ rg5 hr := fun h => by cases h
        simp [c11, finalizePrelude, runStraightData, stepData, RAMData.set,
          hne0, hne1, hne2, hne3, hne4, hne5, hRegsHi ⟨n + 6, hv⟩ hge]
  · simp [c11, finalizePrelude, runStraightData, stepData, RAMData.set, RAMBinOp.eval,
      rg0, rg1, rg2, Function.update]

/-- **Master deterministic execution theorem for `prependBitsPrelude`:**
starting from `ramLoad w (RAMSnapshot.empty r) xBits`, `prependBitsPrelude` runs in exactly
`d = prelude.length` deterministic steps with `0` queries, touched cells
`T_pre ⊆ Finset.range (2 + idsBits.length / w + maxXWords)`, and resulting `c'.data` **extensionally
equal (`=`)** to `(ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits)).data`! -/
theorem prependBitsPrelude_exec_empty {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w) (M : RAMMacros)
    (idsBits xBits : List Bool) (maxXWords : ℕ) (q : RAMProgram r) (tInit : ℕ)
    (hxWords : wordsFor w xBits.length ≤ maxXWords)
    (hFitTot : Fits w (idsBits.length + xBits.length))
    (hFitAddr : Fits w (2 + idsBits.length / w + maxXWords)) :
    let pre := prependBitsPrelude hr w idsBits maxXWords
    let d := pre.length
    let c_tgt0 : RAMCfg r :=
      { pc := 0
        data := ⟨(RAMData.zero r).regs,
          writeWords (fun _ => 0) 0 ((idsBits ++ xBits).length :: packBits w (idsBits ++ xBits))⟩
        time := 0
        queries := 0
        touched := ∅ }
    ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits) =
      some { c_tgt0 with touched := ∅ ∪ Finset.range ((packBits w (idsBits ++ xBits)).length + 1) } ∧
    ∃ T_pre : Finset ℕ,
      T_pre ⊆ Finset.range (2 + idsBits.length / w + maxXWords) ∧
      ramRunPhase (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) (RAMSnapshot.empty r) xBits =
        (Option.map fun (out, c') =>
          (out, { c' with
                    pc := d + c'.pc
                    time := d + c'.time
                    touched := T_pre ∪ c'.touched })) <$>
          ramRunWithin (spec := spec) w M q tInit tInit c_tgt0 := by
  intro pre d c_tgt0
  have hw0 : 0 < w := by omega
  let L := idsBits.length
  let qW := L / w
  let rB := L % w
  have hL : L = qW * w + rB := by
    dsimp [qW, rB]; rw [Nat.mul_comm]; exact (Nat.div_add_mod L w).symm
  have hrB_lt : rB < w := Nat.mod_lt L hw0
  have hFitAddr' : Fits w (2 + qW + maxXWords) := hFitAddr
  have hFitXLen : Fits w xBits.length :=
    lt_of_le_of_lt (Nat.le_add_left _ _) hFitTot
  have hFitXPack : Fits w ((packBits w xBits).length + 1) := by
    rw [packBits_length hw0]
    exact fits_mono' hFitAddr' (by linarith [hxWords, Nat.zero_le qW])
  have hxlen : xBits.length ≤ maxXWords * w := by
    by_contra hgt
    have h1 : maxXWords * w + w ≤ xBits.length + w - 1 := by omega
    have h2 : maxXWords + 1 ≤ wordsFor w xBits.length := by
      simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte]
      have := Nat.div_le_div_right (c := w) h1
      rwa [Nat.add_comm (maxXWords * w) w, Nat.add_mul_div_right _ _ hw0,
        Nat.div_self hw0, Nat.add_comm 1 maxXWords] at this
    omega
  have hFitAllPack : Fits w ((packBits w (idsBits ++ xBits)).length + 1) := by
    rw [packBits_length hw0, List.length_append]
    have hwf : wordsFor w (idsBits.length + xBits.length) ≤ qW + maxXWords + 1 := by
      simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte]
      have hL' : idsBits.length = qW * w + rB := hL
      have hnum : idsBits.length + xBits.length + w - 1 ≤ (qW + maxXWords + 1) * w + (w - 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact le_trans (Nat.div_le_div_right hnum) (by
        rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0,
          Nat.div_eq_of_lt (by omega), Nat.zero_add])
    exact fits_mono' hFitAddr' (by omega)
  have hLoadAll : ramLoad w (RAMSnapshot.empty r) (idsBits ++ xBits) =
      some { c_tgt0 with touched := ∅ ∪ Finset.range ((packBits w (idsBits ++ xBits)).length + 1) } := by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hFitTot, hFitAllPack, c_tgt0]
  refine ⟨hLoadAll, ?_⟩
  let bodyProg : RAMProgram r :=
    if rB = 0 then copyWordsDesc hr qW maxXWords else
      [ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ] ++
      shiftWordsDesc hr qW maxXWords ++
      shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))
  have hSubPre : SubAt (pre ++ shiftPC d q) 0
      ((bodyProg ++ writeIdsFullWords hr w idsBits qW) ++ finalizePrelude hr L) :=
    subAt_root pre (shiftPC d q)
  obtain ⟨hSub12, hSubFin⟩ := subAt_append hSubPre
  obtain ⟨hSubBody, hSubFull⟩ := subAt_append hSub12
  let c0 : RAMCfg r :=
    { pc := 0
      data := ⟨(RAMData.zero r).regs, writeWords (fun _ => 0) 0 (xBits.length :: packBits w xBits)⟩
      time := 0
      queries := 0
      touched := ∅ ∪ Finset.range ((packBits w xBits).length + 1) }
  have hLoadX : ramLoad w (RAMSnapshot.empty r) xBits = some c0 := by
    simp [ramLoad, RAMSnapshot.empty, RAMData.zero, hFitXLen, hFitXPack, c0]
  have hc0_mem : c0.data.mem = packedMem w xBits :=
    writeWords_zero_packBits_eq hw0 xBits
  have hd_split : d = bodyProg.length + 3 * qW + 11 := by
    simp [d, pre, prependBitsPrelude, bodyProg, rB, qW, L, finalizePrelude]; omega
  -- 1. Execute `bodyProg` (`rB = 0` or `0 < rB`)
  have hBodyExec : ∃ cB : RAMCfg r,
      ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
          ((tInit + 11 + 3 * qW) + bodyProg.length) c0 =
        ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
          (tInit + 11 + 3 * qW) cB ∧
      cB.pc = bodyProg.length ∧
      cB.time = bodyProg.length ∧
      cB.queries = 0 ∧
      cB.touched ⊆ Finset.range (2 + qW + maxXWords) ∧
      (∀ rg : Fin r, rg.val ≥ 6 → cB.data.regs rg = 0) ∧
      cB.data.mem 0 = xBits.length ∧
      (∀ addr, 1 + qW ≤ addr → cB.data.mem addr = packedMem w (idsBits ++ xBits) addr) := by
    by_cases hrB0 : rB = 0
    · have hbLen : bodyProg.length = 4 * maxXWords := by simp [bodyProg, hrB0]
      rw [hbLen]
      obtain ⟨cB, hcB, hpcB, htmB, hqB, htcB, hrgB, hmemB⟩ :=
        exec_copyWordsDesc (spec := spec) (w := w) (maxTime := d + tInit) (M := M) hr qW
          maxXWords 0 (tInit + 11 + 3 * qW) c0 (by simpa [bodyProg, hrB0] using hSubBody) rfl
          (fits_mono' hFitAddr' (by omega))
          (by dsimp [c0]; omega)
      refine ⟨cB, hcB, by omega, by dsimp [c0] at htmB; omega, hqB, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp (htcB hx) with hx0 | hxr
        · dsimp [c0] at hx0
          simp only [Finset.empty_union, Finset.mem_range, packBits_length hw0] at hx0
          exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxr) (by omega))
      · intro rg hrg; rw [hrgB rg (by omega)]; rfl
      · rw [hmemB 0]; simp [hc0_mem, packedMem]
      · intro addr haddr
        rw [hmemB addr, hc0_mem]
        have hL0 : L = qW * w := by omega
        by_cases hlt : addr < 1 + qW + maxXWords
        · simp only [haddr, hlt, and_self, ↓reduceIte]
          have hk : addr = qW + (addr - (1 + qW)) + 1 := by omega
          rw [Nat.add_comm 1 (addr - (1 + qW))]
          conv_rhs => rw [hk]
          exact (packedMem_aligned_shift idsBits xBits hL0 (addr - (1 + qW))).symm
        · have hcond : ¬(1 + qW ≤ addr ∧ addr < 1 + qW + maxXWords) := by omega
          simp only [hcond, ↓reduceIte]
          obtain ⟨i, rfl⟩ : ∃ i, addr = i + 1 := ⟨addr - 1, by omega⟩
          have hi1 : xBits.length ≤ i * w :=
            le_trans hxlen (Nat.mul_le_mul_right w (by omega))
          have hi2 : (idsBits ++ xBits).length ≤ i * w := by
            rw [List.length_append]
            have := Nat.mul_le_mul_right w (by omega : qW + maxXWords ≤ i)
            rw [Nat.add_mul, ← hL0] at this; omega
          simp [packedMem, List.drop_of_length_le hi1, List.drop_of_length_le hi2, bitsToNat]
    · have hrB_pos : 0 < rB := Nat.pos_of_ne_zero hrB0
      have hbLen : bodyProg.length = 3 + 10 * maxXWords + 8 := by
        simp [bodyProg, hrB0, shiftWordZero]; omega
      rw [hbLen]
      have hSubU : SubAt (pre ++ shiftPC d q) 0
          (([ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ] ++
            shiftWordsDesc hr qW maxXWords) ++
            shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))) := by
        simpa [bodyProg, hrB0, List.append_assoc] using hSubBody
      obtain ⟨hSub12U, hSubZ⟩ := subAt_append hSubU
      obtain ⟨hSubSet, hSubSW⟩ := subAt_append hSub12U
      have hfMask : Fits w (2 ^ (w - rB) - 1) := by
        have : 2 ^ (w - rB) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
        have hpos : 0 < 2 ^ (w - rB) := Nat.two_pow_pos _
        unfold Fits; omega
      have hfw : w < 2 ^ w := Nat.lt_two_pow_self
      let F0 := (tInit + 11 + 3 * qW) + 8 + 10 * maxXWords
      let blkSet : RAMProgram r :=
        [ .const (rg3 hr) (2 ^ (w - rB) - 1), .const (rg4 hr) rB, .const (rg5 hr) (w - rB) ]
      have hExecSet := ramRunWithin_straight (spec := spec) (w := w) (maxTime := d + tInit) (M := M)
        (p := pre ++ shiftPC d q) blkSet F0 c0 hSubSet
        ⟨hfMask, lt_trans hrB_lt hfw, lt_of_le_of_lt (by omega) hfw, trivial⟩
        (by dsimp [c0, blkSet]; omega)
      let cs3 : RAMCfg r :=
        { c0 with
            pc := c0.pc + blkSet.length
            data := runStraightData blkSet c0.data
            time := c0.time + blkSet.length
            touched := runStraightTouched blkSet c0.data c0.touched }
      have hcs3_r3 : cs3.data.regs (rg3 hr) = 2 ^ (w - rB) - 1 := by
        simp [cs3, blkSet, runStraightData, stepData, RAMData.set, rg3, rg4, rg5, Function.update]
      have hcs3_r4 : cs3.data.regs (rg4 hr) = rB := by
        simp [cs3, blkSet, runStraightData, stepData, RAMData.set, rg4, rg5, Function.update]
      have hcs3_r5 : cs3.data.regs (rg5 hr) = w - rB := by
        simp [cs3, blkSet, runStraightData, stepData, RAMData.set]
      obtain ⟨cS, hcS, hpcS, htmS, hqS, htcS, hrgS, hmemS⟩ :=
        exec_shiftWordsDesc (spec := spec) (w := w) (maxTime := d + tInit) (M := M) hr qW rB
          hrB_pos hrB_lt maxXWords 3 ((tInit + 11 + 3 * qW) + 8) cs3 (by simpa using hSubSW)
          (by dsimp [cs3, c0, blkSet])
          hcs3_r3 hcs3_r4 hcs3_r5
          (fun j _ => by
            dsimp only [cs3, blkSet, runStraightData, stepData, RAMData.set]
            rw [hc0_mem, Nat.add_comm 1 j]
            exact packedMem_lt_two_pow (w := w) xBits j)
          (fits_mono' hFitAddr' (by omega))
          (by dsimp [cs3, c0, blkSet]; omega)
      have htail_lt : bitsToNat (idsBits.drop (qW * w)) < 2 ^ rB := by
        have htl : (idsBits.drop (qW * w)).length = rB := by simp [L, hL]
        exact htl ▸ bitsToNat_lt_two_pow _
      have hSubZ' : SubAt (pre ++ shiftPC d q) (3 + 10 * maxXWords)
          (shiftWordZero hr qW (bitsToNat (idsBits.drop (qW * w)))) := by
        have hOff : 0 + ([RAMInstr.const (rg3 hr) (2 ^ (w - rB) - 1),
            RAMInstr.const (rg4 hr) rB, RAMInstr.const (rg5 hr) (w - rB)] ++
            shiftWordsDesc hr qW maxXWords).length = 3 + 10 * maxXWords := by
          simp [shiftWordsDesc_length]; omega
        rwa [hOff] at hSubZ
      obtain ⟨cZ, hcZ, hpcZ, htmZ, hqZ, htcZ, hrgZ, hmemZ⟩ :=
        exec_shiftWordZero (spec := spec) (w := w) (maxTime := d + tInit) (M := M) hr qW rB
          (bitsToNat (idsBits.drop (qW * w))) hrB_lt htail_lt
          (off := 3 + 10 * maxXWords) (fuel := tInit + 11 + 3 * qW) (c := cS)
          hSubZ' hpcS
          (by rw [hrgS (rg3 hr) (by simp [rg3])]; exact hcs3_r3)
          (by rw [hrgS (rg4 hr) (by simp [rg4])]; exact hcs3_r4)
          (fits_mono' hFitAddr' (by omega))
          (by dsimp [cs3, c0, blkSet] at htmS; omega)
      have hF_eq : (tInit + 11 + 3 * qW) + (3 + 10 * maxXWords + 8) = F0 + 3 := by dsimp [F0]; omega
      refine ⟨cZ, ?_, by omega, by dsimp [cs3, c0, blkSet] at htmS; omega, hqZ.trans hqS, ?_, ?_, ?_, ?_⟩
      · rw [hF_eq]
        exact hExecSet.trans (hcS.trans hcZ)
      · intro x hx
        rcases Finset.mem_union.mp (htcZ hx) with hxS | hxrZ
        · rcases Finset.mem_union.mp (htcS hxS) with hx0 | hxrS
          · dsimp [cs3, blkSet, runStraightTouched, stepTouched, c0] at hx0
            simp only [Finset.empty_union, Finset.mem_range, packBits_length hw0] at hx0
            exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hxrS; omega)
        · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hxrZ) (by omega))
      · intro rg hrg
        rw [hrgZ rg (by omega), hrgS rg (by omega)]
        have hne3 : rg ≠ rg3 hr := fun h => by subst h; simp [rg3] at hrg
        have hne4 : rg ≠ rg4 hr := fun h => by subst h; simp [rg4] at hrg
        have hne5 : rg ≠ rg5 hr := fun h => by subst h; simp [rg5] at hrg
        simp [cs3, blkSet, runStraightData, stepData, c0, RAMData.zero, RAMData.set, hne3, hne4, hne5]
      · rw [hmemZ, Function.update_of_ne (by omega), hmemS 0]
        dsimp only [cs3, blkSet, runStraightData, stepData, RAMData.set]
        simp [hc0_mem, packedMem]
      · intro addr haddr
        rw [hmemZ]
        by_cases heq0 : addr = 1 + qW
        · subst heq0
          rw [Function.update_self]
          have hm1 : cS.data.mem 1 = packedMem w xBits 1 := by
            rw [hmemS 1]
            have hcnd : ¬(1 + qW + 1 ≤ 1 ∧ 1 ≤ 1 + qW + maxXWords) := by omega
            simp only [hcnd, ↓reduceIte]
            dsimp only [cs3, blkSet, runStraightData, stepData, RAMData.set]
            rw [hc0_mem]
          rw [hm1, Nat.add_comm 1 qW]
          exact (packedMem_unaligned_zero idsBits xBits hL hrB_lt).symm
        · rw [Function.update_of_ne heq0, hmemS addr]
          by_cases hle : addr ≤ 1 + qW + maxXWords
          · have hcnd : 1 + qW + 1 ≤ addr ∧ addr ≤ 1 + qW + maxXWords := by omega
            simp only [hcnd, and_self, ↓reduceIte]
            dsimp only [cs3, blkSet, runStraightData, stepData, RAMData.set]
            rw [hc0_mem]
            let k' := addr - (1 + qW + 1)
            have hk1 : 1 + (addr - (1 + qW + 1)) = k' + 1 := by omega
            have hk2 : 1 + (addr - (1 + qW + 1) + 1) = k' + 2 := by omega
            have haddr_eq : addr = qW + (k' + 1) + 1 := by omega
            rw [hk1, hk2]
            conv_rhs => rw [haddr_eq]
            exact (packedMem_unaligned_succ idsBits xBits hL hrB_pos hrB_lt k').symm
          · have hcnd : ¬(1 + qW + 1 ≤ addr ∧ addr ≤ 1 + qW + maxXWords) := by omega
            simp only [hcnd, ↓reduceIte]
            dsimp only [cs3, blkSet, runStraightData, stepData, RAMData.set]
            rw [hc0_mem]
            obtain ⟨i, rfl⟩ : ∃ i, addr = i + 1 := ⟨addr - 1, by omega⟩
            have hi1 : xBits.length ≤ i * w :=
              le_trans hxlen (Nat.mul_le_mul_right w (by omega))
            have hi2 : (idsBits ++ xBits).length ≤ i * w := by
              rw [List.length_append]
              have := Nat.mul_le_mul_right w (by omega : qW + maxXWords + 1 ≤ i)
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
              omega
            simp [packedMem, List.drop_of_length_le hi1, List.drop_of_length_le hi2, bitsToNat]
  obtain ⟨cB, hcB, hpcB, htmB, hqB, htcB, hrgB, hmemB0, hmemBHi⟩ := hBodyExec
  -- 2. Execute `writeIdsFullWords`
  obtain ⟨cW, hcW, hpcW, htmW, hqW_eq, htcW, hrgW, hmemW⟩ :=
    exec_writeIdsFullWords (spec := spec) (w := w) (maxTime := d + tInit) (M := M) hr idsBits
      qW bodyProg.length (tInit + 11) cB (by simpa using hSubFull)
      hpcB (fits_mono' hFitAddr' (by omega)) (by omega)
  -- 3. Execute `finalizePrelude`
  have hcW_mem0 : cW.data.mem 0 = xBits.length := by
    rw [hmemW 0]; simp [hmemB0]
  obtain ⟨cF, hcF, hpcF, htmF, hqF, htcF, hregsF, hmemF⟩ :=
    exec_finalizePrelude (spec := spec) (w := w) (maxTime := d + tInit) (M := M) hr L
      (off := bodyProg.length + 3 * qW) (fuel := tInit) (c := cW)
      (by simpa [writeIdsFullWords_length] using hSubFin)
      hpcW (by rw [hcW_mem0]; exact hFitTot)
      (fun rg hrg => by rw [hrgW rg (by omega), hrgB rg hrg])
      (by omega)
  -- 4. Verify `cF` matches `{ c_tgt0 with pc := d + 0, time := d + 0, touched := cF.touched ∪ ∅ }`
  have hcF_mem : cF.data.mem = c_tgt0.data.mem := by
    rw [hmemF, hcW_mem0]
    dsimp only [c_tgt0]
    rw [writeWords_zero_packBits_eq hw0 (idsBits ++ xBits)]
    funext addr
    cases addr with
    | zero => simp [packedMem, L]
    | succ i =>
        rw [Function.update_of_ne (Nat.succ_ne_zero i), hmemW (i + 1)]
        by_cases hi : i < qW
        · have hcnd : 1 ≤ i + 1 ∧ i + 1 < 1 + qW := by omega
          simp only [hcnd, and_self, ↓reduceIte, Nat.add_sub_cancel]
          exact (packedMem_full_prefix idsBits xBits (by
            have : (i + 1) * w ≤ qW * w := Nat.mul_le_mul_right w (by omega)
            omega)).symm
        · have hcnd : ¬(1 ≤ i + 1 ∧ i + 1 < 1 + qW) := by omega
          simp only [hcnd, ↓reduceIte]
          exact hmemBHi (i + 1) (by omega)
  have hcF_data : cF.data = c_tgt0.data := by
    rcases cF_d : cF.data with ⟨regs, mem⟩
    dsimp only [c_tgt0, RAMData.zero]
    have hr_eq : regs = (fun _ => 0) := by rw [← hregsF, cF_d]
    have hm_eq : mem = writeWords (fun _ => 0) 0 ((idsBits ++ xBits).length :: packBits w (idsBits ++ xBits)) := by
      have := hcF_mem; rw [cF_d] at this; exact this
    rw [hr_eq, hm_eq]
  have hcF_tc : cF.touched ⊆ Finset.range (2 + qW + maxXWords) := by
    intro x hx
    rcases Finset.mem_insert.mp (htcF hx) with rfl | hxW
    · exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_union.mp (htcW hxW) with hxB | hxrW
      · exact htcB hxB
      · exact Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hxrW) (by omega))
  refine ⟨cF.touched, hcF_tc, ?_⟩
  unfold ramRunPhase
  rw [hLoadX]
  dsimp only
  have hFuelInit : d + tInit = (tInit + 11 + 3 * qW) + bodyProg.length := by omega
  have hRunPre : ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) (d + tInit) c0 =
      ramRunWithin (spec := spec) w M (pre ++ shiftPC d q) (d + tInit) tInit cF := by
    rw [← hFuelInit] at hcB
    exact hcB.trans (hcW.trans hcF)
  rw [hRunPre]
  let c_u : RAMCfg r := { c_tgt0 with touched := cF.touched ∪ c_tgt0.touched }
  have hcF_shape : cF = { c_u with pc := pre.length + c_u.pc, time := pre.length + c_u.time } := by
    have hd_def : d = pre.length := rfl
    rcases cF with ⟨pcF, dataF, timeF, queriesF, touchedF⟩
    dsimp only at hpcF htmF hqF hqW_eq hqB hcF_data
    have hpc_d : pcF = pre.length + 0 := by omega
    have htm_d : timeF = pre.length + 0 := by omega
    have hq_0 : queriesF = 0 := hqF.trans (hqW_eq.trans hqB)
    subst hcF_data hpc_d htm_d hq_0
    simp [c_u, c_tgt0]
  rw [hcF_shape]
  dsimp only [d]
  rw [ramRunWithin_shiftPC_append,
      show c_u = { c_tgt0 with touched := cF.touched ∪ c_tgt0.touched } from rfl,
      ramRunWithin_unionTouched, Functor.map_map]
  congr 1; funext opt
  cases opt with
  | none => rfl
  | some vc => rcases vc with ⟨out, c'⟩; simp [c_tgt0]

theorem evalRAMPhase_prependBitsPrelude_data_eq {r w : ℕ} (hr : 6 ≤ r) (hw : 64 ≤ w)
    (M : RAMMacros) (idsBits xBits : List Bool) (maxXWords : ℕ) (q : RAMProgram r) (tInit : ℕ)
    (hxWords : wordsFor w xBits.length ≤ maxXWords)
    (hFitTot : Fits w (idsBits.length + xBits.length))
    (hFitAddr : Fits w (2 + idsBits.length / w + maxXWords)) :
    let pre := prependBitsPrelude hr w idsBits maxXWords
    let d := pre.length
    ((fun res => (res.1, res.2.data)) <$>
      evalRAMPhase (spec := spec) w M (pre ++ shiftPC d q) (d + tInit)
        (RAMSnapshot.empty r) xBits) =
    ((fun res => (res.1, res.2.data)) <$>
      evalRAMPhase (spec := spec) w M q tInit (RAMSnapshot.empty r) (idsBits ++ xBits)) := by
  intro pre d
  obtain ⟨hLoadAll, T_pre, _, hPhase⟩ :=
    prependBitsPrelude_exec_empty (spec := spec) hr hw M idsBits xBits maxXWords q tInit
      hxWords hFitTot hFitAddr
  let c_tgt0 : RAMCfg r :=
    { pc := 0
      data := ⟨(RAMData.zero r).regs,
        writeWords (fun _ => 0) 0 ((idsBits ++ xBits).length :: packBits w (idsBits ++ xBits))⟩
      time := 0
      queries := 0
      touched := ∅ }
  have hRhs : ramRunPhase (spec := spec) w M q tInit (RAMSnapshot.empty r) (idsBits ++ xBits) =
      (Option.map fun (out, c') =>
        (out, { c' with touched := Finset.range ((packBits w (idsBits ++ xBits)).length + 1) ∪ c'.touched })) <$>
        ramRunWithin (spec := spec) w M q tInit tInit c_tgt0 := by
    unfold ramRunPhase
    rw [hLoadAll]
    dsimp only
    have hc_eq : { c_tgt0 with touched := ∅ ∪ Finset.range ((packBits w (idsBits ++ xBits)).length + 1) } =
        { c_tgt0 with touched := Finset.range ((packBits w (idsBits ++ xBits)).length + 1) ∪ c_tgt0.touched } := by
      simp [c_tgt0]
    rw [hc_eq]
    exact ramRunWithin_unionTouched (spec := spec) w M q tInit tInit c_tgt0 _
  unfold evalRAMPhase
  rw [hPhase, hRhs, bind_map_left, bind_map_left, map_bind, map_bind]
  congr 1; funext opt
  cases opt <;> simp

end DetSteps

/-! ### Description-Bit Bounds (`ramProgramBits`) -/

section DescBounds

private theorem lt_two_pow_natToBits_length : ∀ n : ℕ, n < 2 ^ (natToBits n).length
  | 0 => by simp [natToBits]
  | n + 1 => by
      rw [natToBits]
      simp only [List.length_cons, Nat.pow_succ]
      have ih := lt_two_pow_natToBits_length ((n + 1) / 2)
      omega

private theorem natFieldBits_add_general (a b : ℕ) :
    natFieldBits (a + b) ≤ natFieldBits a + natFieldBits b := by
  have ha := lt_two_pow_natToBits_length a
  have hb := lt_two_pow_natToBits_length b
  have hab : a + b < 2 ^ ((natToBits a).length + (natToBits b).length + 1) := by
    have h1 : 2 ^ (natToBits a).length ≤ 2 ^ ((natToBits a).length + (natToBits b).length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have h2 : 2 ^ (natToBits b).length ≤ 2 ^ ((natToBits a).length + (natToBits b).length) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    rw [Nat.pow_succ]
    omega
  have hle := natFieldBits_le_of_lt_pow hab
  unfold natFieldBits at hle ⊢
  omega

theorem natFieldBits_add_le {d : ℕ} (hd : d ≤ prependStepsCap) (t : ℕ) :
    natFieldBits (d + t) ≤ natFieldBits t + 28 := by
  unfold prependStepsCap at hd
  have hd_bits : natFieldBits d ≤ 28 :=
    natFieldBits_le_of_lt_pow (k := 13) (by omega)
  have hadd := natFieldBits_add_general d t
  omega

end DescBounds

end PreludeProg

/-! ## §4. `prependConstIds` & `prependConstIds2`: Exact `=` & Resource-Bound Transfers -/

/-- Wrap a 1-stage `T_dyn : OracleRAMTransducer` (`6 ≤ T_dyn.r`) so `initP` prepends `idsBits` to
its input bit-string while keeping `handleP`, `finishP`, `tStep`, `tFin`, and `tStepK` identical. -/
@[expose] def prependConstIds (w : ℕ) (idsBits : List Bool)
    (T_dyn : OracleRAMTransducer) : OracleRAMTransducer :=
  if hr : 6 ≤ T_dyn.r then
    let pre := prependBitsPrelude hr w idsBits prependMaxXWords
    { r := T_dyn.r
      initP := pre ++ shiftPC pre.length T_dyn.initP
      handleP := T_dyn.handleP
      finishP := T_dyn.finishP
      tInit := pre.length + T_dyn.tInit
      tStep := T_dyn.tStep
      tFin := T_dyn.tFin
      tStepK := T_dyn.tStepK }
  else T_dyn

/-- Wrap a 2-stage `T_dyn : TwoStageRAMTransducer` (`6 ≤ T_dyn.r`) so Stage-1 `initP` prepends
`idsBits` to `x₁` while keeping all other 5 phase programs and fuels identical. -/
@[expose] def prependConstIds2 (w : ℕ) (idsBits : List Bool)
    (T_dyn : TwoStageRAMTransducer) : TwoStageRAMTransducer :=
  if hr : 6 ≤ T_dyn.r then
    let pre := prependBitsPrelude hr w idsBits prependMaxXWords
    { r := T_dyn.r
      initP := pre ++ shiftPC pre.length T_dyn.initP
      handlePreP := T_dyn.handlePreP
      chDoneP := T_dyn.chDoneP
      resumeP := T_dyn.resumeP
      handlePostP := T_dyn.handlePostP
      finishP := T_dyn.finishP
      tInit := pre.length + T_dyn.tInit
      tPre := T_dyn.tPre
      tCD := T_dyn.tCD
      tRes := T_dyn.tRes
      tPost := T_dyn.tPost
      tFin := T_dyn.tFin
      tPreK := T_dyn.tPreK
      tPostK := T_dyn.tPostK }
  else T_dyn

private theorem wordsFor_le_prependMaxXWords {w : ℕ} (hw : 64 ≤ w) {bs : List Bool}
    (hLen : bs.length ≤ 4096) :
    wordsFor w bs.length ≤ prependMaxXWords := by
  have hw0 : 0 < w := by omega
  simp only [wordsFor, Nat.ne_of_gt hw0, ↓reduceIte, prependMaxXWords]
  have hnum : bs.length + w - 1 ≤ 64 * w + (w - 1) := by omega
  exact le_trans (Nat.div_le_div_right hnum) (by
    rw [Nat.add_comm _ (w - 1), Nat.add_mul_div_right _ _ hw0,
      Nat.div_eq_of_lt (by omega), Nat.zero_add])

private theorem fits_prepend_tot {w : ℕ} (hw : 64 ≤ w) {idsBits xBits : List Bool}
    (hIds : idsBits.length ≤ dynIdsBitLen) (hX : xBits.length ≤ 4096) :
    Fits w (idsBits.length + xBits.length) := by
  unfold Fits dynIdsBitLen at *
  exact lt_of_lt_of_le (by omega : idsBits.length + xBits.length < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) hw)

private theorem fits_prepend_addr {w : ℕ} (hw : 64 ≤ w) {idsBits : List Bool}
    (hIds : idsBits.length ≤ dynIdsBitLen) :
    Fits w (2 + idsBits.length / w + prependMaxXWords) := by
  have hqW : idsBits.length / w ≤ 8 := by
    unfold dynIdsBitLen at hIds; exact Nat.div_le_of_le_mul (by omega)
  unfold Fits prependMaxXWords
  exact lt_of_lt_of_le (by omega : 2 + idsBits.length / w + 64 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide) hw)

/-- **Exact kernel equality (`=`) in `OracleComp (unifSpec + W_chal)` for `prependConstIds`**
(zero halting or answer-length assumptions on `T_dyn`). -/
theorem evalKernel_prependConstIds_eq {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {Ids In aIn aOut Out : Type} [BitCodec Ids] [BitCodec In]
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : ℕ) (hw : 64 ≤ w) (M : RAMMacros)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (ids : Ids) (hIds : (BitCodec.encode ids).length ≤ dynIdsBitLen)
    (dIdsIn : Ids × In) (dIn : In)
    (cAIn : WireCodec aIn) (cAOut : WireCodec aOut) (cOut : WireCodec Out)
    (game : GameWireCodec G) (bridge : TargetWireBridge W_chal T)
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) (qFuel : ℕ) :
    let w_fixed : TransducerWireSpec G W_chal T In aIn aOut Out :=
      ⟨nativeWire dIn, cAIn, cAOut, cOut, game, bridge⟩
    let w_dyn : TransducerWireSpec G W_chal T (Ids × In) aIn aOut Out :=
      ⟨nativeWire dIdsIn, cAIn, cAOut, cOut, game, bridge⟩
    (prependConstIds w (BitCodec.encode ids) T_dyn).evalKernel w M w_fixed A x qFuel =
      T_dyn.evalKernel w M w_dyn A (ids, x) qFuel := by
  intro w_fixed w_dyn
  simp only [prependConstIds, hr, ↓reduceDIte]
  unfold OracleRAMTransducer.evalKernel
  dsimp only [w_fixed, w_dyn, nativeWire]
  let K : List Bool × RAMData T_dyn.r → OracleComp (unifSpec + W_chal) Out := fun p => do
    let bd ← (fun res => (res.1, res.2.data)) <$>
      runRAMHandleLoop (W_chal := W_chal) w M T_dyn.handleP
        (stepFuel w T_dyn.tStep T_dyn.tStepK game) game cAOut (A (cAIn.decodeOut p.1))
        qFuel ⟨p.2, ∅⟩
    let outBits ← Prod.fst <$>
      evalRAMPhase (spec := W_chal) w M T_dyn.finishP T_dyn.tFin ⟨bd.2, ∅⟩ (cAOut.encode bd.1)
    pure (cOut.decodeOut outBits)
  have hRewrite {rP : RAMProgram T_dyn.r} {tI : ℕ} (bs : List Bool) :
      (do
        let (aBits, snap₀) ← evalRAMPhase (spec := W_chal) w M rP tI (RAMSnapshot.empty T_dyn.r) bs
        let oa := A (cAIn.decodeOut aBits)
        let (b, snap₁) ←
          runRAMHandleLoop (W_chal := W_chal) w M T_dyn.handleP
            (stepFuel w T_dyn.tStep T_dyn.tStepK game) game cAOut oa qFuel snap₀
        let (outBits, _) ←
          evalRAMPhase (spec := W_chal) w M T_dyn.finishP T_dyn.tFin snap₁ (cAOut.encode b)
        pure (cOut.decodeOut outBits)) =
      (((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := W_chal) w M rP tI (RAMSnapshot.empty T_dyn.r) bs) >>= K) := by
    rw [bind_map_left]
    congr 1; funext p
    dsimp only [K]
    rw [← runRAMHandleLoop_data_congr w M T_dyn.handleP _ game cAOut _ qFuel
          (snap₁ := p.2) (snap₂ := ⟨p.2.data, ∅⟩) rfl,
        bind_map_left]
    congr 1; funext bs2
    have hf := congrArg (Functor.map cOut.decodeOut)
      (evalRAMPhase_fst_congr (spec := W_chal) w M T_dyn.finishP T_dyn.tFin (snap₁ := bs2.2)
        (snap₂ := ⟨bs2.2.data, ∅⟩) rfl (cAOut.encode bs2.1))
    simpa only [Functor.map_map, bind_pure_comp] using hf
  rw [hRewrite (BitCodec.encode x), hRewrite (BitCodec.encode (ids, x))]
  have hEnc : BitCodec.encode (ids, x) = BitCodec.encode ids ++ BitCodec.encode x := rfl
  rw [hEnc, evalRAMPhase_prependBitsPrelude_data_eq hr hw M (BitCodec.encode ids)
    (BitCodec.encode x) prependMaxXWords T_dyn.initP T_dyn.tInit
    (wordsFor_le_prependMaxXWords hw hX) (fits_prepend_tot hw hIds hX)
    (fits_prepend_addr hw hIds)]

/-- **Exact `=` in `OracleComp (unifSpec + W)` for `runAdv` on `prependConstIds`.** -/
theorem runAdv_prependConstIds_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF qOut c : ℕ)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey)
    (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runAdv P W g dIn dA w qF qOut c (prependConstIds w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runAdv P W g dIdsIn dA w qF qOut c T_dyn A ((idA, idB), x) := by
  unfold runAdv OracleRAMTransducer.eval advWire
  rw [evalKernel_prependConstIds_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ g _ A x hX qF]

/-- **Exact `=` in `ProbComp` for `runCoin` on `prependConstIds`.** -/
theorem runCoin_prependConstIds_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF c : ℕ)
    (T_dyn : OracleRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey)
    (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runCoin P g dIn dA w qF c (prependConstIds w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runCoin P g dIdsIn dA w qF c T_dyn A ((idA, idB), x) := by
  unfold runCoin OracleRAMTransducer.eval coinWire
  rw [evalKernel_prependConstIds_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ g _ A x hX qF]

/-- **Exact 2-stage `(eval1 >>= eval2)` equality (`=`) for `prependConstIds2`.** -/
theorem evalTwoStage_prependConstIds2_eq {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {Ids In₁ Ch In₂ aIn aOut Out : Type} [BitCodec Ids] [BitCodec In₁]
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : ℕ) (hw : 64 ≤ w) (M : RAMMacros)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (ids : Ids) (hIds : (BitCodec.encode ids).length ≤ dynIdsBitLen)
    (dIdsIn : Ids × In₁) (dIn₁ : In₁)
    (cCh : WireCodec Ch) (cIn₂ : WireCodec In₂)
    (cAIn : WireCodec aIn) (cAOut : WireCodec aOut) (cOut : WireCodec Out)
    (game : GameWireCodec G)
    (bridge₁ : TargetWireBridge W_chal₁ T) (bridge₂ : TargetWireBridge W_chal₂ T)
    (A : aIn → OracleComp (unifSpec + G) aOut)
    (x₁ : In₁) (hX : (BitCodec.encode x₁).length ≤ 4096) (x₂ : In₂) (qFuel₁ qFuel₂ : ℕ) :
    let R' := prependConstIds2 w (BitCodec.encode ids) T_dyn
    let w_fixed : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out :=
      ⟨nativeWire dIn₁, cCh, cIn₂, cAIn, cAOut, cOut, game, bridge₁, bridge₂⟩
    let w_dyn : TwoStageWireSpec G W_chal₁ W_chal₂ T (Ids × In₁) Ch In₂ aIn aOut Out :=
      ⟨nativeWire dIdsIn, cCh, cIn₂, cAIn, cAOut, cOut, game, bridge₁, bridge₂⟩
    (do
      let r ← R'.eval1 w M w_fixed A x₁ qFuel₁
      R'.eval2 w M w_fixed r.2 x₂ qFuel₂) =
    (do
      let r ← T_dyn.eval1 w M w_dyn A (ids, x₁) qFuel₁
      T_dyn.eval2 w M w_dyn r.2 x₂ qFuel₂) := by
  intro R' w_fixed w_dyn
  let R_exp : TwoStageRAMTransducer :=
    { r := T_dyn.r
      initP := prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords ++
        shiftPC (prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords).length T_dyn.initP
      handlePreP := T_dyn.handlePreP, chDoneP := T_dyn.chDoneP, resumeP := T_dyn.resumeP
      handlePostP := T_dyn.handlePostP, finishP := T_dyn.finishP
      tInit := (prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords).length + T_dyn.tInit
      tPre := T_dyn.tPre, tCD := T_dyn.tCD, tRes := T_dyn.tRes
      tPost := T_dyn.tPost, tFin := T_dyn.tFin, tPreK := T_dyn.tPreK, tPostK := T_dyn.tPostK }
  have hR' : R' = R_exp := dite_eq_left_of_eq_true (eq_true hr)
  have hUnfold := congrArg (fun X : TwoStageRAMTransducer =>
    do
      let r ← X.eval1 w M w_fixed A x₁ qFuel₁
      X.eval2 w M w_fixed r.2 x₂ qFuel₂) hR'
  rw [hUnfold]
  dsimp only [TwoStageRAMTransducer.eval1, TwoStageRAMTransducer.eval2,
    TwoStageRAMTransducer.eval1Kernel, R_exp, w_fixed, w_dyn, nativeWire]
  let K2 : RAMTransducerMid G aOut T_dyn.r → OracleComp T Out := fun m =>
    simulateQ bridge₂.toQueryImpl
      (T_dyn.eval2Kernel w M w_dyn m x₂ qFuel₂)
  have hEval2Eq (mid : RAMTransducerMid G aOut T_dyn.r) :
      simulateQ bridge₂.toQueryImpl
        (R_exp.eval2Kernel w M w_fixed mid x₂ qFuel₂) =
      K2 (clearMidTouched mid) := by
    dsimp only [K2]
    have hSame : R_exp.eval2Kernel w M w_fixed mid x₂ qFuel₂ =
        T_dyn.eval2Kernel w M w_dyn mid x₂ qFuel₂ := by
      cases mid <;> rfl
    rw [hSame, eval2Kernel_clearMidTouched]
  have hEval2Dyn (mid : RAMTransducerMid G aOut T_dyn.r) :
      simulateQ bridge₂.toQueryImpl (T_dyn.eval2Kernel w M w_dyn mid x₂ qFuel₂) =
      K2 (clearMidTouched mid) := by
    dsimp only [K2]; rw [eval2Kernel_clearMidTouched]
  suffices hKern :
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M
          (prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords ++
            shiftPC (prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords).length T_dyn.initP)
          ((prependBitsPrelude hr w (BitCodec.encode ids) prependMaxXWords).length + T_dyn.tInit)
          (RAMSnapshot.empty T_dyn.r) (BitCodec.encode x₁) >>= fun (aBits, snap₀) =>
          runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
            (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
            (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) =
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M T_dyn.initP T_dyn.tInit
          (RAMSnapshot.empty T_dyn.r) (BitCodec.encode (ids, x₁)) >>= fun (aBits, snap₀) =>
          runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
            (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
            (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) by
    have hSim := congrArg (fun oc => simulateQ bridge₁.toQueryImpl oc >>= K2) hKern
    simp only [simulateQ_map, bind_map_left] at hSim
    exact Eq.trans
      (by congr 1; funext r; exact hEval2Eq r.2)
      (hSim.trans (by congr 1; funext r; exact (hEval2Dyn r.2).symm))
  let K1 : List Bool × RAMData T_dyn.r →
      OracleComp (unifSpec + W_chal₁) (RAMTransducerMid G aOut T_dyn.r) := fun p =>
    Prod.snd <$> ((fun res => (res.1, clearMidTouched res.2)) <$>
      runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
        (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
        (A (cAIn.decodeOut p.1)) qFuel₁ ⟨p.2, ∅⟩)
  have hS1 {rP : RAMProgram T_dyn.r} {tI : ℕ} (bs : List Bool) :
      ((fun res => clearMidTouched res.2) <$>
        (evalRAMPhase (spec := W_chal₁) w M rP tI (RAMSnapshot.empty T_dyn.r) bs >>=
          fun (aBits, snap₀) =>
            runRAMStage1Loop (W_chal₁ := W_chal₁) w M T_dyn.handlePreP
              (stepFuel w T_dyn.tPre T_dyn.tPreK game) T_dyn.chDoneP T_dyn.tCD game cCh cAOut
              (A (cAIn.decodeOut aBits)) qFuel₁ snap₀)) =
      (((fun res => (res.1, res.2.data)) <$>
        evalRAMPhase (spec := W_chal₁) w M rP tI (RAMSnapshot.empty T_dyn.r) bs) >>= K1) := by
    rw [map_bind, bind_map_left]
    congr 1; funext p
    dsimp only [K1]
    rw [← runRAMStage1Loop_clearMid_congr w M T_dyn.handlePreP _ T_dyn.chDoneP T_dyn.tCD
          game cCh cAOut _ qFuel₁ (snap₁ := p.2) (snap₂ := ⟨p.2.data, ∅⟩) rfl,
        Functor.map_map]
  rw [hS1 (BitCodec.encode x₁), hS1 (BitCodec.encode (ids, x₁))]
  have hEnc : BitCodec.encode (ids, x₁) = BitCodec.encode ids ++ BitCodec.encode x₁ := rfl
  rw [hEnc, evalRAMPhase_prependBitsPrelude_data_eq hr hw M (BitCodec.encode ids)
    (BitCodec.encode x₁) prependMaxXWords T_dyn.initP T_dyn.tInit
    (wordsFor_le_prependMaxXWords hw hX) (fits_prepend_tot hw hIds hX)
    (fits_prepend_addr hw hIds)]

/-- **Exact `=` in `OracleComp (unifSpec + W)` for `runAdv2` on `prependConstIds2`.** -/
theorem runAdv2_prependConstIds2_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι ιW : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)] (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF qOut c : ℕ)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey)
    (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runAdv2 P W g dIn dA w qF qOut c (prependConstIds2 w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runAdv2 P W g dIdsIn dA w qF qOut c T_dyn A ((idA, idB), x) := by
  unfold runAdv2 advWire2
  rw [evalTwoStage_prependConstIds2_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ _ _ g _ _ A x hX () qF qF]

/-- **Exact `=` in `ProbComp` for `runCoin2` on `prependConstIds2`.** -/
theorem runCoin2_prependConstIds2_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ι : Type} {G : OracleSpec ι} {In aIn : Type} [BitCodec In] [BitCodec aIn]
    (P : SessPrimArgs ℓ Pt) (g : GameWireCodec G)
    (dIdsIn : (IdentityKey × IdentityKey) × In) (dIn : In) (dA : aIn)
    {w : ℕ} (hw : 64 ≤ w) (qF c : ℕ)
    (T_dyn : TwoStageRAMTransducer) (hr : 6 ≤ T_dyn.r)
    (idA idB : IdentityKey)
    (A : aIn → OracleComp (unifSpec + G) Bool)
    (x : In) (hX : (BitCodec.encode x).length ≤ 4096) :
    runCoin2 P g dIn dA w qF c (prependConstIds2 w (BitCodec.encode (idA, idB)) T_dyn) A x =
      runCoin2 P g dIdsIn dA w qF c T_dyn A ((idA, idB), x) := by
  unfold runCoin2 coinWire2
  rw [evalTwoStage_prependConstIds2_eq w hw RAMMacros.none T_dyn hr (idA, idB)
    (by rw [encode_idKeyPair_length]) dIdsIn dIn _ _ _ _ _ g _ _ A x hX () qF qF]

end Computational.Proofs.WordRAM.Session.PrependConstIds
