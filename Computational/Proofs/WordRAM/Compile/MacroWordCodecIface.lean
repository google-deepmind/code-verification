/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import

/-!
# Phase-level codec interface: `DesI` / `SerI` → `Phase.DesOK` / `Phase.SerOK` (`CodecIface`)

Untrusted. Bridges H7's operand/result templates (`OpIface.DesI`, `QueryCodec.DesIP`,
`OpIface.SerI`, `Ser.serCode`, `OpNonFlat.desNoTbl`) to H8's phase-level contracts
(`Phase.DesOK`, `Phase.SerOK`) and `CompileCodec.CodecHolesR` / `CompileCodec2`:

* §1 **Phase wrappers (`desPhaseWrap`, `serPhaseWrap`, `DesIP.toDesOK`, `DesI.toDesOK`,
  `SerI.toSerOKP`)** and `SmallP N` bounds:
  - `desPhaseWrap w code o` (`len + 7`): sets constants, `rSB := 1` (`ramLoad` puts `|bs|` at
    `mem[0]` and `packBits w bs` at `mem[1..]`), reserves destination cell `rR := hp` (`hp += 1`),
    runs `code (o + 6)`, and loads `regX := mem[rR]`.
  - `serPhaseWrap w code o` (`len + 5`): sets constants, `rR := regX`, `rSB := regHp` (`regC` is
    already `regHp` at `Phase.SerPre`), and runs `code (o + 5)` (`stk = 0`).
* §2 **Value-flat phase serializer (`SerPostVF`, `ser_det_vf`, `serPhaseWrap_serOKP_valFlat`,
  `serPhaseWrap_serOK_repr`)**: proves `Ser.serCode t o π` executes deterministically on **every**
  `t : Ty S` and **every** `v : t.denote` (even types with `.list`/`.tbl` arms such as
  `e2eTargetGameCodec.R`), writing a `LooseWordEnc` whenever `ValFlat t v` holds, with carrier-free
  uniform time cap `flatReprTS nd m + 5` from `Interface.Repr`.
* §3 **Wire round-trip (`e2eSig_lawful`, `InWord`, `OutWord`, `decodeOut_of_outWord`), `codecRC`
  `BlockAt` extractors, and `compileCodec_descBits_congr`.**
* §4 **Concrete phase `CodecCode` families (`flatPhaseCodec`, `noTblDesPhaseCodec`)**: both satisfy
  `CodecSmall`, `KindRedAdvice.WrappedFlatBounds` (`+ 7 ≤ + 10` on `des`, `+ 5` on `ser`),
  `Phase.DesOK`, and `Phase.SerOK` (`noTblDesPhaseCodec` additionally deserializes arbitrary
  `NoTbl` `.list` inputs via `OpNonFlat.desNoTbl`).
* §5 **`OpImplCodeSmall` for `atomicPureOpImpl` / `atomicSpqrKemOpImpl` and per-`n` `kindRedCodec`
  layout + advice (`< 2 ^ 63` / `≤ 2 ^ 64`) instantiations at `flatPhaseCodec` and
  `noTblDesPhaseCodec`** (both `35 ≤ w ≤ 154` and widened `35 ≤ w ≤ 192` variants).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordCodecIface

open _root_.MainSecurity (BitCodec LawfulBitCodec WireCodec RAMMacros RAMProgram RAMCfg RAMData
  RAMInstr RAMBinOp RAMCond Fits packBits wordBits writeWords OracleRAMTransducer)
open _root_.ReductionDsl (Sig Ty Ops Comp Iface GameCodec CostedReduction SigCodec Samplers atomicSig
  AtomicPureOp AtomicSpqrKemOp atomicPureOps atomicSpqrKemOps opMacros opSampMacros bits)
open OracleComp OracleSpec
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_uint8 lawfulBitCodec_bitVec
  lawfulBitCodec_fin lawfulBitCodec_list lawfulBitCodec_vector)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes atomicSig_lawful
  lawfulBitCodec_uint32 lawfulBitCodec_bytes lawfulBitCodec_publicKey lawfulBitCodec_identityKey
  lawfulBitCodec_ghostState lawfulBitCodec_binState)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_encode encode_length wordDec_loose
  wFits_of_valFitsW looseWordEnc_wordEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds goto_data)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp ValFitsW Repr compSize)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe execs_cons execs_nil
  Repr_update Repr_stable straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_ite_true
  det_ite_false)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rX rC rT rI rONE rZ rWR rSB
  navCode navFrom navFrom_append navIn_append nav_stable set_mem set_regs writeWords_nil)
open Computational.Proofs.WordRAM.Compile.MacroWord.Words (writeWords_out)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime iteC iteC_parts nav_pre push_data push_safe load_data serPre_frameT serPre_goto
  serPre_fst writeWords_cons writeWords_append ser_unit ser_bool ser_nat ser_base det_tag
  det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode desAlloc desTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length
  desSz_le serSz_le)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (noQ_of_block)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerI DesI SerIPre SerIPost
  DesIPre DesIPost)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat (tyNodes_pos)
open Computational.Proofs.WordRAM.Compile.CompileSim (SerOKP)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regOut regLen regSt DesPre DesPost DesOK
  SerPre SerPost SerOK Repr_valFitsW stStoreCode pairLoadCode finLoadCode serPreCode serPostCode
  LayoutOK InOK)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseProg compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode initPC handlePC finishPC codecRC
  compileCodec blockAt_whole blockAt_cons_right)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord (sp_serCode sp_desCode)
open Computational.Proofs.WordRAM.Compile.MacroWordFlatCodec (flatTD flatTS flatReprTS
  desTime_le_wordCodec
  serLen_le_repr serTime_le_repr)
open Computational.Proofs.WordRAM.Compile.QueryCodec (ValFlat valFlat_of_tyFlat DesIP DesI.toDesIP
  desValFlat desWrapEpi desWrapEpi_exec sp_desWrapEpi)

/-! ## 1. Phase-level `DesIP` / `DesI` → `Phase.DesOK` and `SerI` → `Phase.SerOK` wrappers -/

/-- Prologue of the phase deserializer wrapper (6 instructions: set constants, `rSB := 1` for
`ramLoad`'s payload start at `mem[1..]`, `rR := regHp`, `regHp += 1`). -/
@[expose] def desPhasePro (w : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w,
   .copy rSB rONE, .copy rR regHp, .bin .add regHp regHp rONE]

/-- Wrapped phase deserializer code at offset `o` (length `D0.len + 7`). -/
@[expose] def desPhaseWrap (w : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  desPhasePro w ++ code (o + 6) ++ desWrapEpi

theorem desPhaseWrap_length {w len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) :
    (desPhaseWrap w code o).length = len + 7 := by
  simp [desPhaseWrap, desPhasePro, desWrapEpi, hl]

theorem desPhasePro_exec (w : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (desPhasePro w) c
    c1.data.mem = c.data.mem ∧
    c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
    c1.data.regs rSB = 1 ∧ c1.data.regs rR = c.data.regs regHp ∧
    c1.data.regs regHp = c.data.regs regHp + 1 ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧
    c1.data.regs regOut = c.data.regs regOut := by
  simp (config := {decide := true}) [desPhasePro, execs_cons, execs_nil, exec, RAMData.set,
    RAMBinOp.eval]

/-- Prologue of the phase serializer wrapper (5 instructions: set constants, `rR := regX`,
`rSB := regHp`; `regC` is already `regHp` at `Phase.SerPre`). -/
@[expose] def serPhasePro (w : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rR regX, .copy rSB regHp]

/-- Wrapped phase serializer code at offset `o` (length `S0.len + 5`, `stk = 0`). -/
@[expose] def serPhaseWrap (w : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  serPhasePro w ++ code (o + 5)

theorem serPhaseWrap_length {w len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) :
    (serPhaseWrap w code o).length = len + 5 := by
  simp [serPhaseWrap, serPhasePro, hl]

theorem serPhasePro_exec (w : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (serPhasePro w) c
    c1.data.mem = c.data.mem ∧
    c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧
    c1.data.regs rR = c.data.regs regX ∧ c1.data.regs rSB = c.data.regs regHp ∧
    c1.data.regs regC = c.data.regs regC ∧ c1.data.regs regHp = c.data.regs regHp ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧
    c1.data.regs regOut = c.data.regs regOut := by
  simp (config := {decide := true}) [serPhasePro, execs_cons, execs_nil, exec, RAMData.set]

/-- Word-unpacked loose wire output relation for type `t`. -/
@[expose] def OutWord {S : Sig} [SigCodec S] (w : Nat) (t : Ty S) (bs : List Bool) (v : t.denote) : Prop :=
  ∃ ws : List Nat, bs = ws.flatMap (wordBits w) ∧ t.LooseWordEnc w v ws

section PhaseWrappers

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **`DesIP` → `Phase.DesOK` wrapper.** -/
theorem DesIP.toDesOK {w : Nat} {t : Ty S} {P : t.denote → Prop} (D0 : DesIP w t P)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB tD : Nat)
    (hblk : BlockAt p o (desPhaseWrap w D0.code o))
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → P v ∧ ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD ∧ D0.time v + 7 ≤ tD) :
    DesOK (spec := spec) w M sEnc p o (D0.len + 7) HB tD t In := by
  intro bs v hin
  obtain ⟨hPv, hvf, hl, halloc, htime⟩ := hIn bs v hin
  simp only [desPhaseWrap, List.append_assoc] at hblk
  have hPro : BlockAt p o (desPhasePro w) := hblk.left
  have hBody : BlockAt p (o + 6) (D0.code (o + 6)) :=
    blockAt_cast _ hblk.right.left (by simp [desPhasePro])
  have hEpi : BlockAt p (o + (6 + D0.len)) desWrapEpi :=
    blockAt_cast _ hblk.right.right (by simp [desPhasePro, D0.code_length]; omega)
  obtain ⟨gD, hDB⟩ := D0.ok (spec := spec) M p (o + 6) v (packBits w bs) hPv hvf hl hBody
  have hNQ := noQ_of_block hBody (D0.qfree (o + 6))
  rw [D0.code_length] at hNQ
  have hDBq : BlockSpec (spec := spec) w M p (o + 6) D0.len
      (DesIPre w (packBits w bs) (D0.alloc v))
      (fun c c' => c' = gD c ∧ DesIPost w t v (packBits w bs) (D0.alloc v) c c')
      (D0.time v) (fun c => pure (some (gD c))) := hDB
  have h1 := block_mono (straight_spec (spec := spec) w M p (desPhasePro w) o hPro)
    (Pre' := DesPre w HB tD bs)
    (Post' := fun c c1 => c1 = execs (desPhasePro w) c ∧ DesPre w HB tD bs c)
    (fun c _ ⟨_, _, _, _, hF⟩ => by
      have hfw : Fits w w := Nat.lt_two_pow_self
      have hf1 : Fits w 1 := Phase.fits_mono (by omega) hF
      have hf0 : Fits w 0 := Phase.fits_mono (Nat.zero_le 1) hf1
      have hhp1 : Fits w (c.data.regs regHp + 1) := Phase.fits_mono (by omega) hF
      simp (config := {decide := true}) [desPhasePro, SafeAll, Safe, exec, RAMData.set,
        RAMBinOp.eval, hf1, hf0, hfw, hhp1])
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  have h12 := det_seq h1 hDBq (fun c _ _ _ ⟨_, hmem, hlenHB, _, hHBhp, hF⟩ => by
    obtain ⟨hm, h1', h0', hwr, hsb, hR', hhp, -, -, -⟩ := desPhasePro_exec w c
    refine ⟨h1', h0', hwr, by rw [hR', hhp]; omega, by rw [hsb, hhp]; omega,
      Or.inr (by rw [hsb, hR']; omega), ?_, by rw [hhp]; exact Phase.fits_mono (by omega) hF⟩
    intro i hi
    rw [hm, hsb, Nat.add_comm 1 i, hmem (i + 1) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  have h3 := straight_spec (spec := spec) w M p desWrapEpi (o + (6 + D0.len)) hEpi
  have h123 := det_seq h12 h3 (fun _ _ _ _ _ => by simp [desWrapEpi, SafeAll, Safe])
  have hlen : ((desPhasePro w).length + D0.len) + desWrapEpi.length = D0.len + 7 := by
    simp [desPhasePro, desWrapEpi]; omega
  rw [hlen] at h123
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_
    (by dsimp only [desPhasePro, desWrapEpi, List.length]; omega)⟩
  rintro c c' - ⟨-, -, -, hHBhp, -⟩ -
    ⟨⟨⟨-, -⟩, -, -, ⟨hhp2, hrR2, -, hRepr2, hmem2, hK2⟩⟩, rfl, -⟩
  obtain ⟨hm1, -, -, -, -, hR1, hhp1, -, hst1, -⟩ := desPhasePro_exec w c
  obtain ⟨hm3, hX3, hhp3, -, hst3, -, -, -⟩ := desWrapEpi_exec (gD (execs (desPhasePro w) c))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hm3, hhp3, hhp2, hX3, hrR2]
    exact hRepr2 HB (by rw [hhp1]; omega)
  · rw [hhp3, hhp2, hhp1]; omega
  · rw [hhp3, hhp2, hhp1]; omega
  · intro a ha
    rw [hm3, hmem2 a (by rw [hR1]; omega) (Or.inl (by rw [hhp1]; omega)), hm1]
  · rw [hst3, hK2 regSt (by decide) (by decide), hst1]

/-- **`OpIface.DesI` → `Phase.DesOK` wrapper.** -/
theorem DesI.toDesOK {w : Nat} {t : Ty S} (D0 : DesI w t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB tD : Nat)
    (hblk : BlockAt p o (desPhaseWrap w D0.code o))
    (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v → ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) ∧
      D0.alloc v + 3 ≤ tD ∧ D0.time v + 7 ≤ tD) :
    DesOK (spec := spec) w M sEnc p o (D0.len + 7) HB tD t In :=
  DesIP.toDesOK (DesI.toDesIP D0) M p o HB tD hblk In (fun bs v h => ⟨trivial, hIn bs v h⟩)

/-- **`OpIface.SerI` (`stk = 0`) → `Phase.SerOK` wrapper.** Word and time bounds are conditioned
on `Phase.SerPre` so unbounded carriers (`List UInt8`, `.nat`) are bounded by `Repr` in
`[HB, Hmax)`. -/
theorem SerI.toSerOKP {w : Nat} (hw : 0 < w) {t : Ty S} (S0 : SerI w t) (hstk : S0.stk = 0)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (hblk : BlockAt p o (serPhaseWrap w S0.code o))
    (P : t.denote → Prop) (tS0 hw0 : Nat) (hcap : tS0 + hw0 ≤ tS)
    (hbound : ∀ v c, P v → SerPre w sEnc HB Hmax tS t v c →
      S0.words v ≤ hw0 ∧ S0.time v + 5 ≤ tS0) :
    SerOKP (spec := spec) w M sEnc p o (S0.len + 5) HB Hmax tS t P
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) := by
  refine ⟨tS0, hw0, hcap, fun v hP => ?_⟩
  by_cases hex : ∃ c, SerPre w sEnc HB Hmax tS t v c
  · obtain ⟨c₀, hc₀⟩ := hex
    obtain ⟨hwords, htime⟩ := hbound v c₀ hP hc₀
    have hrC : rC = regC := rfl
    simp only [serPhaseWrap] at hblk
    have hPro : BlockAt p o (serPhasePro w) := hblk.left
    have hBody : BlockAt p (o + 5) (S0.code (o + 5)) :=
      blockAt_cast _ hblk.right (by simp [serPhasePro])
    obtain ⟨gS, hSB⟩ := S0.ok (spec := spec) M p (o + 5) HB v hBody
    have h1 := block_mono (straight_spec (spec := spec) w M p (serPhasePro w) o hPro)
      (Pre' := SerPre w sEnc HB Hmax tS t v)
      (Post' := fun c c1 => c1 = execs (serPhasePro w) c ∧ SerPre w sEnc HB Hmax tS t v c)
      (fun _ _ _ => by
        have hfw : Fits w w := Nat.lt_two_pow_self
        have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
        have hf0 : Fits w 0 := Phase.fits_mono (Nat.zero_le 1) hf1
        simp [serPhasePro, SafeAll, Safe, hf1, hf0, hfw])
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
    have h12 := det_seq h1 hSB (fun c _ _ _ ⟨_, hR, hcur, _, hHmax, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hR', hsb, hC, hhp, -, -, -⟩ := serPhasePro_exec w c
      refine ⟨h1', h0', hwr, by rw [hhp, hsb], by rw [hsb, hstk, hrC, hC, hcur]; omega, ?_, ?_⟩
      · rw [hm, hhp, hR']; exact hR
      · rw [hrC, hC, hcur]; exact Phase.fits_mono (by omega) hF)
    have hlen : (serPhasePro w).length + S0.len = S0.len + 5 := by
      simp [serPhasePro]; omega
    rw [hlen] at h12
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ (by dsimp only [serPhasePro, List.length]; omega)⟩
    rintro c c' - ⟨hR, -, -, -, -⟩ - ⟨-, rfl, -, ⟨ws, hl, hwsl, hm2, hC2, -, hK2⟩⟩
    rw [hrC] at hm2 hC2
    obtain ⟨hm1, -, -, -, -, -, hC1, hhp1, hfp1, hst1, hout1⟩ := serPhasePro_exec w c
    have hvf : ValFitsW w sEnc t v := Repr_valFitsW w sEnc HB _ _ t v _ hR
    refine ⟨ws, ⟨⟨ws, rfl, hl⟩, hvf⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext a
      rw [hm2 a (by rw [hstk]; omega), hm1, hC1]
    · rw [hC2, hC1, hwsl]
    · rw [hK2 regHp (by decide), hhp1]
    · rw [hK2 regFp (by decide), hfp1]
    · rw [hK2 regOut (by decide), hout1]
    · rw [hK2 regSt (by decide), hst1]
  · exact ⟨id, fun c ⟨_, hc⟩ _ _ => False.elim (hex ⟨c, hc⟩),
      fun c ⟨_, hc⟩ _ _ => False.elim (hex ⟨c, hc⟩)⟩

end PhaseWrappers

/-! ## 2. Value-flat phase serializer (`SerPostVF`, `ser_det_vf`, `serPhaseWrap_serOKP_valFlat`) -/

section SerValFlat

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Exit of `serCode` on arbitrary `t : Ty S` and `v : t.denote`: writes `serLen w t v` words and
produces a `LooseWordEnc` whenever `ValFlat t v` holds. -/
@[expose] def SerPostVF (w : Nat) (t : Ty S) (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  ∃ ws, (ValFlat t v → t.LooseWordEnc w v ws) ∧ ws.length = serLen w t v ∧
    c'.data.mem = writeWords c.data.mem (c.data.regs rC) ws ∧
    c'.data.regs rC = c.data.regs rC + serLen w t v ∧
    ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c'.data.regs i = c.data.regs i

theorem serPostVF_of_serPost {w : Nat} {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs}
    (h : MacroWord.Ser.SerPost w t v c c') : SerPostVF w t v c c' := by
  obtain ⟨ws, he, hl, hm, hc, hr⟩ := h
  exact ⟨ws, fun _ => he, hl, hm, hc, hr⟩

theorem serPostVF_data {w : Nat} {t : Ty S} {v : t.denote} {c d c' : RAMCfg numRegs}
    (h : c.data = d.data) (hp : SerPostVF w t v d c') : SerPostVF w t v c c' := by
  simp only [SerPostVF, h] at hp ⊢; exact hp

theorem serPostVF_goto {w : Nat} {t : Ty S} {v : t.denote} {c c' : RAMCfg numRegs} (x : Nat)
    (h : SerPostVF w t v c c') : SerPostVF w t v c (goto c' x) := by
  simpa [SerPostVF, goto] using h

theorem post_nav_vf {w : Nat} {t : Ty S} {v : t.denote} {π : List Bool} (c c' : RAMCfg numRegs)
    (h1 : c.data.regs rONE = 1) (hp : SerPostVF w t v (execs (navCode π) c) c') :
    SerPostVF w t v c c' := by
  have hd := MacroWord.Nav.navCode_data π c h1
  obtain ⟨ws, a, b, m, r, q⟩ := hp
  simp only [hd, set_regs, set_mem, Function.update_apply] at m r q
  refine ⟨ws, a, b, m, by simpa using r, fun i i1 i2 i3 i4 => ?_⟩
  rw [q i i1 i2 i3 i4]; simp [i1]

theorem det_after_nav_vf {w hb H R : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hnav : BlockAt p o (navCode π)) (hH : Fits w H) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hrest : DetB (spec := spec) w M p (o + (navCode π).length) L
      (fun c => MacroWord.Ser.SerPre w hb H R t v π c ∧
        c.data.regs rX = navFrom c.data.mem R π) g (SerPostVF w t v) T) :
    DetB (spec := spec) w M p o ((navCode π).length + L)
      (MacroWord.Ser.SerPre w hb H R t v π)
      (fun c => g (execs (navCode π) c)) (SerPostVF w t v) ((navCode π).length + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hnav).mono'
    (Pre' := MacroWord.Ser.SerPre w hb H R t v π) (Q' := fun _ _ => True)
    (fun c h => MacroWord.Nav.navCode_safe w H hH π c h.2.1 (h.1 ▸ h.2.2.2.2.2.1))
    (fun _ _ _ h => h) le_rfl
  exact (MacroExtDet.det_seq hA hrest (fun c _ h _ => nav_pre c h)).mono'
    (fun _ h => h) (fun c _ h hq => post_nav_vf c _ h.2.1 hq.2) le_rfl

theorem post_cons_vf {w : Nat} {t' : Ty S} {v' : t'.denote} {t : Ty S} {v : t.denote} (k : Nat)
    {c c1 c' : RAMCfg numRegs}
    (h1 : c1.data.mem = Function.update c.data.mem (c.data.regs rC) k)
    (h2 : c1.data.regs rC = c.data.regs rC + 1)
    (h3 : ∀ i, i ≠ rX → i ≠ rC → i ≠ rT → i ≠ rI → c1.data.regs i = c.data.regs i)
    (hl : serLen w t' v' = 1 + serLen w t v)
    (hvf : ValFlat t' v' → ValFlat t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (k :: ws))
    (hp : SerPostVF w t v c1 c') : SerPostVF w t' v' c c' := by
  obtain ⟨ws, he, hl', hm, hc, hr⟩ := hp
  refine ⟨k :: ws, fun h => henc ws (he (hvf h)), by simp [hl', hl]; omega,
    by rw [hm, h1, h2, writeWords_cons], by rw [hc, h2, hl]; omega,
    fun i a b d e => by rw [hr i a b d e, h3 i a b d e]⟩

theorem ser_arm_vf {w hb H R : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (o : Nat) (k : Fin numRegs) (kv : Nat)
    (t' : Ty S) (v' : t'.denote) (π : List Bool) (t : Ty S) (v : t.denote) (b : Bool)
    (hcode : BlockAt p o ([.store rC k, .bin .add rC rC rONE] ++ serCode t (o + 2) (π ++ [b])))
    (IH : BlockAt p (o + 2) (serCode t (o + 2) (π ++ [b])) →
      ∃ g, DetB (spec := spec) w M p (o + 2) (serCode t (o + 2) (π ++ [b])).length
        (MacroWord.Ser.SerPre w hb H R t v (π ++ [b])) g (SerPostVF w t v)
        (serTime w t v (π ++ [b])))
    (hk : ∀ c, MacroWord.Ser.SerPre w hb H R t' v' π c → c.data.regs k = kv)
    (hx : ∀ c, MacroWord.Ser.SerPre w hb H R t' v' π c →
      navFrom c.data.mem R π + (if b then 1 else 0) < H ∧
      Repr w sEnc hb H c.data.mem t v (c.data.mem (navFrom c.data.mem R π + if b then 1 else 0)))
    (hl : serLen w t' v' = 1 + serLen w t v)
    (hvf : ValFlat t' v' → ValFlat t v)
    (henc : ∀ ws, t.LooseWordEnc w v ws → t'.LooseWordEnc w v' (kv :: ws)) :
    ∃ g, DetB (spec := spec) w M p o (2 + (serCode t (o + 2) (π ++ [b])).length)
      (MacroWord.Ser.SerPre w hb H R t' v' π) g (SerPostVF w t' v')
      (2 + serTime w t v (π ++ [b])) := by
  obtain ⟨g, hg⟩ := IH (by simpa using hcode.right)
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hcode.left).mono'
    (Pre' := MacroWord.Ser.SerPre w hb H R t' v' π) (Q' := fun _ _ => True)
    (fun c h => push_safe k c h.2.1 (by have := h.2.2.2.2.2.2.2; rw [hl] at this
                                        exact MacroWord.Nav.fits_mono this (by omega)))
    (fun _ _ _ h => h) le_rfl
  refine ⟨_, (MacroExtDet.det_seq hA hg ?_).mono' (fun _ h => h) (fun c _ h hq => ?_)
    le_rfl⟩
  · intro c _ h _
    obtain ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩ := h
    obtain ⟨hxH, hrx⟩ := hx c ⟨hR, h1, hz, hw, hC, hn, hr, hf⟩
    obtain ⟨pm, pc, pr⟩ := push_data k c h1
    have hagree : ∀ a, a < H →
        (execs [.store rC k, .bin .add rC rC rONE] c).data.mem a = c.data.mem a := by
      intro a ha; rw [pm, Function.update_of_ne (by omega)]
    obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
    refine ⟨by rw [pr _ (by decide), hR], by rw [pr _ (by decide), h1],
      by rw [pr _ (by decide), hz], by rw [pr _ (by decide), hw], by rw [pc]; omega,
      navIn_append _ _ _ _ _ e2 (by rw [e1]; exact hxH), ?_, ?_⟩
    · rw [navFrom_append, e1, hagree _ hxH, pm]
      exact Repr_update w sEnc (Or.inr (by omega)) _ _ _ hrx
    · rw [pc]; rw [hl] at hf; rw [Nat.add_assoc]; exact hf
  · have hk' := hk c h
    obtain ⟨pm, pc, pr⟩ := push_data k c h.2.1
    refine post_cons_vf kv (c1 := execs [.store rC k, .bin .add rC rC rONE] c)
      (by rw [pm, hk']) pc (fun i _ b' _ _ => pr i b') hl hvf henc hq.2

theorem serPostVF_frameT {w : Nat} {t : Ty S} {v : t.denote} {c c1 c' : RAMCfg numRegs}
    (hm : c1.data.mem = c.data.mem) (hr : ∀ i, i ≠ rT → c1.data.regs i = c.data.regs i)
    (hp : SerPostVF w t v c1 c') : SerPostVF w t v c c' := by
  obtain ⟨ws, a, b, m, rc, q⟩ := hp
  refine ⟨ws, a, b, by rw [m, hm, hr rC (by decide)], by rw [rc, hr rC (by decide)],
    fun i i1 i2 i3 i4 => by rw [q i i1 i2 i3 i4, hr i i3]⟩

theorem det_load_rest_vf {w hb H R : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    {t : Ty S} {v : t.denote} {π : List Bool} {o L T : Nat}
    (hL : BlockAt p o [RAMInstr.load rT rX]) {g : RAMCfg numRegs → RAMCfg numRegs}
    (hI : DetB (spec := spec) w M p (o + 1) L
      (fun c => MacroWord.Ser.SerPre w hb H R t v π c ∧
        c.data.regs rX = navFrom c.data.mem R π ∧
        c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) g (SerPostVF w t v) T) :
    DetB (spec := spec) w M p o (1 + L)
      (fun c => MacroWord.Ser.SerPre w hb H R t v π c ∧
        c.data.regs rX = navFrom c.data.mem R π)
      (fun c => g (execs [RAMInstr.load rT rX] c)) (SerPostVF w t v) (1 + T) := by
  have hA := (det_straight (spec := spec) (w := w) (M := M) (p := p) _ o hL).mono'
    (Pre' := fun c => MacroWord.Ser.SerPre w hb H R t v π c ∧
      c.data.regs rX = navFrom c.data.mem R π)
    (Q' := fun _ _ => True) (fun _ _ => by simp [SafeAll, Safe]) (fun _ _ _ h => h) le_rfl
  refine DetB.len_eq ((MacroExtDet.det_seq hA hI (fun c _ h _ => ?_)).mono'
    (fun _ h => h) (fun c _ _ hq => ?_) (by simp only [List.length_singleton, le_refl]))
    (by simp only [List.length_singleton])
  · obtain ⟨lm, lt, lr⟩ := load_data c
    refine ⟨serPre_frameT lm lr h.1, by rw [lr rX (by decide), lm]; exact h.2, ?_⟩
    rw [lt, lm, h.2]
  · obtain ⟨lm, -, lr⟩ := load_data c
    exact serPostVF_frameT lm lr hq.2

theorem serPre_snd_vf {w hb H R : Nat} {t u : Ty S} {v : (Ty.prod t u).denote} {π : List Bool}
    {c c1 : RAMCfg numRegs}
    (h : MacroWord.Ser.SerPre w hb H R (.prod t u) v π c) (hp : SerPostVF w t v.1 c c1) :
    MacroWord.Ser.SerPre w hb H R u v.2 (π ++ [true]) c1 := by
  obtain ⟨hR, h1, hz, hw, hC, hn, ⟨-, -, h3, -, h5⟩, hf⟩ := h
  obtain ⟨ws, -, hl, hm, hc, hr⟩ := hp
  have hagree : ∀ a, a < H → c1.data.mem a = c.data.mem a := by
    intro a ha; rw [hm]; exact writeWords_out _ _ _ _ (Or.inl (by omega))
  obtain ⟨e1, e2⟩ := nav_stable hagree R π hn
  refine ⟨by rw [hr _ (by decide) (by decide) (by decide) (by decide), hR],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), h1],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), hz],
    by rw [hr _ (by decide) (by decide) (by decide) (by decide), hw], by rw [hc]; omega,
    navIn_append _ _ _ _ _ e2 (by rw [e1]; simp; omega), ?_, ?_⟩
  · rw [navFrom_append, e1]; simp only [ite_true]; rw [hagree _ (by omega)]
    exact Repr_stable w sEnc (fun a _ ha => hagree a ha) _ _ _ h5
  · rw [hc, Nat.add_assoc]; simpa [serLen] using hf

theorem serPost_prod_vf {w : Nat} {t u : Ty S} {v : (Ty.prod t u).denote}
    {c c1 c' : RAMCfg numRegs}
    (h1 : SerPostVF w t v.1 c c1) (h2 : SerPostVF w u v.2 c1 c') :
    SerPostVF w (.prod t u) v c c' := by
  obtain ⟨ws1, he1, hl1, hm1, hc1, hr1⟩ := h1
  obtain ⟨ws2, he2, hl2, hm2, hc2, hr2⟩ := h2
  refine ⟨ws1 ++ ws2, fun hvf => ⟨ws1, ws2, rfl, he1 hvf.1, he2 hvf.2⟩,
    by simp [serLen, hl1, hl2], ?_, ?_, fun i a b d e => by rw [hr2 i a b d e, hr1 i a b d e]⟩
  · rw [hm2, hm1, hc1, writeWords_append, hl1]
  · rw [hc2, hc1]; simp [serLen]; omega

/-- **Total value-flat serializer.** For **every** `t : Ty S` and **every** `v : t.denote`,
`serCode t o π` executes deterministically within `serTime w t v π` steps and satisfies
`SerPostVF w t v` (producing `LooseWordEnc` whenever `ValFlat t v` holds). -/
theorem ser_det_vf {w hb H R : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (hw : 0 < w) (hH : Fits w H) :
    ∀ (t : Ty S) (o : Nat) (π : List Bool) (v : t.denote),
      BlockAt p o (serCode t o π) →
      ∃ g, DetB (spec := spec) w M p o (serCode t o π).length
        (MacroWord.Ser.SerPre w hb H R t v π) g (SerPostVF w t v) (serTime w t v π)
  | .unit, o, π, v, _ => by
      obtain ⟨g, h⟩ := ser_unit (spec := spec) (w := w) (M := M) (p := p) o π hb H R v
      exact ⟨g, h.mono' (fun _ h => h) (fun _ _ _ hq => serPostVF_of_serPost hq) le_rfl⟩
  | .bool, o, π, v, hc => by
      obtain ⟨g, h⟩ := ser_bool (spec := spec) (w := w) (M := M) (p := p) o π hb H R v hc hH
      exact ⟨g, h.mono' (fun _ h => h) (fun _ _ _ hq => serPostVF_of_serPost hq) le_rfl⟩
  | .nat, o, π, v, hc => by
      obtain ⟨g, h⟩ := ser_nat (spec := spec) (w := w) (M := M) (p := p) o π hb H R v hc hH
      exact ⟨g, h.mono' (fun _ h => h) (fun _ _ _ hq => serPostVF_of_serPost hq) le_rfl⟩
  | .base b, o, π, v, hc => by
      obtain ⟨g, h⟩ := ser_base (spec := spec) (M := M) (p := p) hw o π hb H R b v hc hH
      exact ⟨g, h.mono' (fun _ h => h) (fun _ _ _ hq => serPostVF_of_serPost hq) le_rfl⟩
  | .list t, o, π, v, _ => by
      have h := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun i hi => by simp at hi)
      refine ⟨id, DetB.len_eq (h.mono' (fun _ _ => trivial) (fun _ _ _ _ => ?_)
        (by simp [serTime])) (by simp [serCode])⟩
      exact ⟨[], fun hvf => hvf.elim, by simp [serLen], by simp [writeWords_nil],
        by simp [serLen], fun _ _ _ _ _ => rfl⟩
  | .tbl t, o, π, v, _ => by
      have h := det_straight (spec := spec) (w := w) (M := M) (p := p) [] o
        (fun i hi => by simp at hi)
      refine ⟨id, DetB.len_eq (h.mono' (fun _ _ => trivial) (fun _ _ _ _ => ?_)
        (by simp [serTime])) (by simp [serCode])⟩
      exact ⟨[], fun hvf => hvf.elim, by simp [serLen], by simp [writeWords_nil],
        by simp [serLen], fun _ _ _ _ _ => rfl⟩
  | .opt t, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ iteC (.eq rX rZ) (o + (navCode π).length)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [false]))
          (fun _ => [.store rC rZ, .bin .add rC rC rONE])) := hc
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hc'.right
      have hlen : (serCode (.opt t) o π).length = (navCode π).length +
          ((2 + (serCode t (o + (navCode π).length + 1 + 2) (π ++ [false])).length) + 2 + 2) := by
        simp [serCode, iteC]; omega
      cases v with
      | none =>
          have hT2 := (det_tag (spec := spec) (w := w) (M := M) (hb := hb) (H := H) (R := R)
            _ rZ 0 (Ty.opt t) none π hT (fun c h => h.2.2.1) rfl rfl).mono'
            (fun _ h => h) (fun _ _ _ hq => serPostVF_of_serPost hq) le_rfl
          have hI := det_ite_true (.eq rX rZ)
            (Pre := fun c => MacroWord.Ser.SerPre w hb H R (Ty.opt t) none π c ∧
              c.data.regs rX = navFrom c.data.mem R π) hbr hj hT2
            (fun c _ h => by
              simp only [condHolds, decide_eq_true_eq]; rw [h.2, h.1.2.2.1]
              exact h.1.2.2.2.2.2.2.1)
            (fun c _ h => serPre_goto _ h.1)
          have hN := det_after_nav_vf (spec := spec) (M := M) hc'.left hH
            (hI.mono' (fun _ h => h)
              (fun c _ _ hq => serPostVF_data (goto_data c _).symm hq) le_rfl)
          exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
            (by simp [serTime])) (by rw [hlen]; simp; omega)⟩
      | some a =>
          obtain ⟨gA, hA⟩ := ser_arm_vf (spec := spec) (M := M) (p := p) (hb := hb) (H := H)
            (R := R) (o + (navCode π).length + 1) rONE 1 (Ty.opt t) (some a) π t a false hE
            (fun hcA => ser_det_vf hw hH t _ _ a hcA) (fun c h => h.2.1)
            (fun c h => by
              obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, h4⟩, -⟩ := h
              simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ⟨by omega, h4⟩)
            rfl (fun h => h) (fun ws h => ⟨ws, rfl, h⟩)
          have hI := det_ite_false (.eq rX rZ)
            (Pre := fun c => MacroWord.Ser.SerPre w hb H R (Ty.opt t) (some a) π c ∧
              c.data.regs rX = navFrom c.data.mem R π) hbr hj (DetB.len_eq hA (by simp; omega))
            (fun c _ h => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [h.2, h.1.2.2.1]
              have := h.1.2.2.2.2.2.2.1.1; omega)
            (fun c _ h => serPre_goto _ h.1)
          have hN := det_after_nav_vf (spec := spec) (M := M) hc'.left hH
            (hI.mono' (fun _ h => h)
              (fun c _ _ hq => serPostVF_goto _ (serPostVF_data (goto_data c _).symm hq)) le_rfl)
          exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
            (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩
  | .sum t u, o, π, v, hc => by
      have hc' : BlockAt p o (navCode π ++ ([.load rT rX] ++ iteC (.eq rT rZ)
          (o + (navCode π).length + 1)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
          (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++ serCode t (o' + 2) (π ++ [true])))) :=
        hc
      have hI0 : BlockAt p (o + (navCode π).length + 1) (iteC (.eq rT rZ)
          (o + (navCode π).length + 1)
          (fun o' => [.store rC rONE, .bin .add rC rC rONE] ++ serCode u (o' + 2) (π ++ [true]))
          (fun o' => [.store rC rZ, .bin .add rC rC rONE] ++
            serCode t (o' + 2) (π ++ [true]))) := hc'.right.right
      obtain ⟨hbr, hj, hE, hT⟩ := iteC_parts hI0
      have hlen : (serCode (.sum t u) o π).length = (navCode π).length + (1 +
          ((2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 +
            (2 + (serCode t (o + (navCode π).length + 1 +
              (2 + (serCode u (o + (navCode π).length + 1 + 1 + 2) (π ++ [true])).length) + 2 + 2)
              (π ++ [true])).length))) := by
        simp [serCode, iteC]; simp only [serCode_length]; omega
      cases v with
      | inl a =>
          obtain ⟨gA, hA⟩ := ser_arm_vf (spec := spec) (M := M) (p := p) (hb := hb) (H := H)
            (R := R) _ rZ 0 (Ty.sum t u) (.inl a) π t a true hT
            (fun hcA => ser_det_vf hw hH t _ _ a hcA) (fun c h => h.2.2.1)
            (fun c h => by
              obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h
              simp only [ite_true]; exact ⟨by omega, h5⟩)
            rfl (fun h => h) (fun ws h => ⟨ws, rfl, h⟩)
          have hI2 := det_ite_true (.eq rT rZ)
            (Pre := fun c => MacroWord.Ser.SerPre w hb H R (Ty.sum t u) (.inl a) π c ∧
              c.data.regs rX = navFrom c.data.mem R π ∧
              c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
            (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
            (fun c _ h => by
              simp only [condHolds, decide_eq_true_eq]; rw [h.2.2, h.1.2.2.1]
              exact h.1.2.2.2.2.2.2.1.2.2.2.1)
            (fun c _ h => serPre_goto _ h.1)
          have hN := det_after_nav_vf (spec := spec) (M := M) hc'.left hH
            (det_load_rest_vf hc'.right.left
              (hI2.mono' (fun _ h => h)
                (fun c _ _ hq => serPostVF_data (goto_data c _).symm hq) le_rfl))
          exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
            (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩
      | inr b =>
          obtain ⟨gA, hA⟩ := ser_arm_vf (spec := spec) (M := M) (p := p) (hb := hb) (H := H)
            (R := R) _ rONE 1 (Ty.sum t u) (.inr b) π u b true hE
            (fun hcA => ser_det_vf hw hH u _ _ b hcA) (fun c h => h.2.1)
            (fun c h => by
              obtain ⟨-, -, -, -, -, -, ⟨-, -, h3, -, h5⟩, -⟩ := h
              simp only [ite_true]; exact ⟨by omega, h5⟩)
            rfl (fun h => h) (fun ws h => ⟨ws, rfl, h⟩)
          have hI2 := det_ite_false (.eq rT rZ)
            (Pre := fun c => MacroWord.Ser.SerPre w hb H R (Ty.sum t u) (.inr b) π c ∧
              c.data.regs rX = navFrom c.data.mem R π ∧
              c.data.regs rT = c.data.mem (navFrom c.data.mem R π)) hbr hj
            (DetB.len_eq hA (by simp only [List.length_append, List.length_cons, List.length_nil]))
            (fun c _ h => by
              simp only [condHolds, decide_eq_false_iff_not]; rw [h.2.2, h.1.2.2.1]
              rw [h.1.2.2.2.2.2.2.1.2.2.2.1]; omega)
            (fun c _ h => serPre_goto _ h.1)
          have hN := det_after_nav_vf (spec := spec) (M := M) hc'.left hH
            (det_load_rest_vf hc'.right.left
              (hI2.mono' (fun _ h => h)
                (fun c _ _ hq => serPostVF_goto _ (serPostVF_data (goto_data c _).symm hq)) le_rfl))
          exact ⟨_, DetB.len_eq (hN.mono' (fun _ h => h) (fun _ _ _ h => h)
            (by simp [serTime]; omega)) (by rw [hlen]; simp [serCode_length]; omega)⟩
  | .prod t u, o, π, v, hc => by
      have hc' : BlockAt p o (serCode t o (π ++ [false]) ++
          serCode u (o + (serCode t o (π ++ [false])).length) (π ++ [true])) := hc
      obtain ⟨g1, h1⟩ := ser_det_vf (M := M) (hb := hb) (R := R)
        hw hH t o (π ++ [false]) v.1 hc'.left
      obtain ⟨g2, h2⟩ := ser_det_vf (M := M) (hb := hb) (R := R)
        hw hH u _ (π ++ [true]) v.2 hc'.right
      have h1' := h1.mono' (Pre' := MacroWord.Ser.SerPre w hb H R (.prod t u) v π)
        (Q' := fun c c' => MacroWord.Ser.SerPre w hb H R (.prod t u) v π c ∧
          SerPostVF w t v.1 c c')
        (fun _ h => serPre_fst h) (fun _ _ h hq => ⟨h, hq⟩) le_rfl
      exact ⟨_, DetB.len_eq ((MacroExtDet.det_seq h1' h2
          (fun _ _ _ hq => serPre_snd_vf hq.1 hq.2)).mono'
        (fun _ h => h) (fun _ _ _ hq => serPost_prod_vf hq.1.2 hq.2) (by simp [serTime]))
        (by simp [serCode])⟩

/-- **`serPhaseWrap` → `Phase.SerOK` on arbitrary `t : Ty S`** (`ValFlat`-guarded `OutWord`). -/
theorem serPhaseWrap_serOKP_valFlat {w : Nat} (hw : 0 < w) (t : Ty S)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (hblk : BlockAt p o (serPhaseWrap w (fun o' => serCode t o' []) o))
    (P : t.denote → Prop) (tS0 hw0 : Nat) (hcap : tS0 + hw0 ≤ tS)
    (hbound : ∀ v c, P v → SerPre w sEnc HB Hmax tS t v c →
      serLen w t v ≤ hw0 ∧ serTime w t v [] + 5 ≤ tS0) :
    SerOKP (spec := spec) w M sEnc p o (serSz t [] + 5) HB Hmax tS t P
      (fun bs v => (ValFlat t v → OutWord w t bs v) ∧ ValFitsW w sEnc t v) := by
  refine ⟨tS0, hw0, hcap, fun v hP => ?_⟩
  by_cases hex : ∃ c, SerPre w sEnc HB Hmax tS t v c
  · obtain ⟨c₀, hc₀⟩ := hex
    obtain ⟨hwords, htime⟩ := hbound v c₀ hP hc₀
    have hrC : rC = regC := rfl
    simp only [serPhaseWrap] at hblk
    have hPro : BlockAt p o (serPhasePro w) := hblk.left
    have hBody : BlockAt p (o + 5) (serCode t (o + 5) []) :=
      blockAt_cast _ hblk.right (by simp [serPhasePro])
    have hSB : ∃ g, DetB (spec := spec) w M p (o + 5) (serSz t [])
        (fun c => c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
          c.data.regs regHp = c.data.regs rC ∧ Fits w (c.data.regs regHp) ∧
          Repr w sEnc HB (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧
          Fits w (c.data.regs rC + serLen w t v))
        g (SerPostVF w t v) (serTime w t v []) := by
      refine det_param (spec := spec) _ (fun c => (c.data.regs regHp, c.data.regs rR))
        (fun P c => c.data.regs regHp = P.1 ∧ c.data.regs rR = P.2 ∧
          c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
          c.data.regs regHp = c.data.regs rC ∧ Fits w (c.data.regs regHp) ∧
          Repr w sEnc HB (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧
          Fits w (c.data.regs rC + serLen w t v))
        (SerPostVF w t v) (fun c h => ⟨rfl, rfl, h⟩) (fun ⟨H, R⟩ => ?_)
      by_cases hH : Fits w H
      · obtain ⟨g, hg⟩ := ser_det_vf (spec := spec) (M := M) (p := p) (hb := HB) (H := H) (R := R)
          hw hH t (o + 5) [] v hBody
        refine ⟨g, DetB.len_eq (hg.mono' (fun c h => ?_) (fun _ _ _ hq _ => hq) le_rfl)
          (serCode_length t (o + 5) [])⟩
        obtain ⟨eH, eR, h1, h0, hwr, hc, _, hrep, hf⟩ := h
        exact ⟨eR, h1, h0, hwr, by omega, trivial, by simpa [navFrom, eH, eR] using hrep, hf⟩
      · have hvac : ∀ c : RAMCfg numRegs,
            c.data.regs regHp = (H, R).1 ∧ c.data.regs rR = (H, R).2 ∧
            c.data.regs rONE = 1 ∧ c.data.regs rZ = 0 ∧ c.data.regs rWR = w ∧
            c.data.regs regHp = c.data.regs rC ∧ Fits w (c.data.regs regHp) ∧
            Repr w sEnc HB (c.data.regs regHp) c.data.mem t v (c.data.regs rR) ∧
            Fits w (c.data.regs rC + serLen w t v) → False := by
          rintro c ⟨eH, -, -, -, -, -, hF, -⟩
          dsimp only at eH
          rw [eH] at hF
          exact hH hF
        exact ⟨id, DetB.len_eq ⟨fun c ⟨_, hc⟩ _ _ => False.elim (hvac c hc),
          fun c ⟨_, hc⟩ _ _ => False.elim (hvac c hc)⟩
          (serCode_length t (o + 5) [])⟩
    obtain ⟨gS, hSB⟩ := hSB
    have h1 := block_mono (straight_spec (spec := spec) w M p (serPhasePro w) o hPro)
      (Pre' := SerPre w sEnc HB Hmax tS t v)
      (Post' := fun c c1 => c1 = execs (serPhasePro w) c ∧ SerPre w sEnc HB Hmax tS t v c)
      (fun _ _ _ => by
        have hfw : Fits w w := Nat.lt_two_pow_self
        have hf1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
        have hf0 : Fits w 0 := Phase.fits_mono (Nat.zero_le 1) hf1
        simp [serPhasePro, SafeAll, Safe, hf1, hf0, hfw])
      (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
    have h12 := det_seq h1 hSB (fun c _ _ _ ⟨_, hR, hcur, _, hHmax, hF⟩ => by
      obtain ⟨hm, h1', h0', hwr, hR', _, hC, hhp, -, -, -⟩ := serPhasePro_exec w c
      refine ⟨h1', h0', hwr, by rw [hhp, hrC, hC, hcur], ?_, ?_, ?_⟩
      · rw [hhp]; exact Phase.fits_mono (by omega) hF
      · rw [hm, hhp, hR']; exact hR
      · rw [hrC, hC, hcur]; exact Phase.fits_mono (by omega) hF)
    have hlen : (serPhasePro w).length + serSz t [] = serSz t [] + 5 := by
      simp [serPhasePro]; omega
    rw [hlen] at h12
    refine ⟨_, block_mono h12 (fun _ _ h => h) ?_ (by dsimp only [serPhasePro, List.length]; omega)⟩
    rintro c c' - ⟨hR, -, -, -, -⟩ - ⟨-, rfl, -, ⟨ws, hl, hwsl, hm2, hC2, hK2⟩⟩
    rw [hrC] at hm2 hC2
    obtain ⟨hm1, -, -, -, -, -, hC1, hhp1, hfp1, hst1, hout1⟩ := serPhasePro_exec w c
    have hvf : ValFitsW w sEnc t v := Repr_valFitsW w sEnc HB _ _ t v _ hR
    refine ⟨ws, ⟨fun hv => ⟨ws, rfl, hl hv⟩, hvf⟩, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm2, hm1, hC1]
    · rw [hC2, hC1, hwsl]
    · rw [hK2 regHp (by decide) (by decide) (by decide) (by decide), hhp1]
    · rw [hK2 regFp (by decide) (by decide) (by decide) (by decide), hfp1]
    · rw [hK2 regOut (by decide) (by decide) (by decide) (by decide), hout1]
    · rw [hK2 regSt (by decide) (by decide) (by decide) (by decide), hst1]
  · exact ⟨id, fun c ⟨_, hc⟩ _ _ => False.elim (hex ⟨c, hc⟩),
      fun c ⟨_, hc⟩ _ _ => False.elim (hex ⟨c, hc⟩)⟩

/-- Carrier-free heap-window specialization of `serPhaseWrap_serOKP_valFlat`:
`flatReprTS nd m + 5 ≤ tS` discharges both word and time bounds for every `v` represented in
`[HB, Hmax)` with `Hmax - HB ≤ m` and `tyNodes t ≤ nd`. -/
theorem serPhaseWrap_serOK_repr {w nd m : Nat} (hw : 0 < w) (t : Ty S)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax tS : Nat)
    (hnd : tyNodes t ≤ nd) (hm : Hmax - HB ≤ m) (htS : 2 * (flatReprTS nd m + 5) ≤ tS)
    (hblk : BlockAt p o (serPhaseWrap w (fun o' => serCode t o' []) o)) :
    SerOK (spec := spec) w M sEnc p o (serSz t [] + 5) HB Hmax tS t
      (fun bs v => (ValFlat t v → OutWord w t bs v) ∧ ValFitsW w sEnc t v) := by
  have hb : ∀ (v : t.denote) c, True → SerPre w sEnc HB Hmax tS t v c →
      serLen w t v ≤ flatReprTS nd m + 5 ∧ serTime w t v [] + 5 ≤ flatReprTS nd m + 5 := by
    intro v c _ hc
    obtain ⟨hR, -, hHB, hHmax, -⟩ := hc
    have hm' : c.data.regs regHp - HB ≤ m := by omega
    have h1 := serLen_le_repr t v (c.data.regs regX) hR
    have h2 := serTime_le_repr t v (c.data.regs regX) hR hnd hm'
    have h3 : tyNodes t * (2 + (c.data.regs regHp - HB)) ≤ nd * (2 + m) :=
      Nat.mul_le_mul hnd (by omega)
    unfold flatReprTS at h2
    refine ⟨by unfold flatReprTS; nlinarith, by unfold flatReprTS; omega⟩
  obtain ⟨tS', hw', hsum, h⟩ := serPhaseWrap_serOKP_valFlat (spec := spec) hw t M p o HB Hmax
    tS hblk (fun _ => True) (flatReprTS nd m + 5) (flatReprTS nd m + 5) (by omega) hb
  exact ⟨tS', hw', hsum, fun v => h v trivial⟩

end SerValFlat

/-! ## 3. Wire round-trip (`e2eSig_lawful`, `InWord`, `OutWord`) and `codecRC` `BlockAt` helpers -/

section RoundTrip

variable {S : Sig} [SigCodec S]

/-- Canonical `wordCodec` input relation for `t` guarded by `P`. -/
@[expose] def InWord (w : Nat) (t : Ty S) (P : t.denote → Prop) (bs : List Bool) (v : t.denote) : Prop :=
  bs = @BitCodec.encode _ (t.wordCodec w) v ∧ ValFitsW w sEnc t v ∧ P v

theorem inWord_loose {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    {P : t.denote → Prop} {bs : List Bool} {v : t.denote} (h : InWord w t P bs v) :
    P v ∧ ValFitsW w sEnc t v ∧ t.LooseWordEnc w v (packBits w bs) := by
  obtain ⟨rfl, hvf, hp⟩ := h
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hwfit : t.WFits (max w 1) v := by
    rw [hmax]; exact wFits_of_valFitsW hw t v hvf
  have hpk : packBits w (@BitCodec.encode _ (t.wordCodec w) v) = t.wordEnc w v := by
    simpa [hmax] using packBits_encode w t v hwfit
  exact ⟨hp, hvf, hpk ▸ looseWordEnc_wordEnc hw t hno v⟩

theorem wordDec_of_outWord {w : Nat} (hw : 0 < w) (hS : DslBitCodecProofs.SigCodec.Lawful S)
    {t : Ty S} (hno : t.NoTbl) {bs : List Bool} {v : t.denote}
    (hout : OutWord w t bs v) (hvf : ValFitsW w sEnc t v) :
    @BitCodec.decode _ (t.wordCodec w) bs = some (v, []) := by
  obtain ⟨ws, rfl, hl⟩ := hout
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hfit : t.WFits w v := wFits_of_valFitsW hw t v hvf
  have hd := wordDec_loose hS hw t hno v ws [] hfit hl
  rw [List.append_nil] at hd
  change t.wordDec (max w 1) (ws.flatMap (wordBits w)) = some (v, [])
  rwa [hmax]

/-- Round-trip of `WireCodec.decodeOut` when `wc.decode = (t.wordCodec w).decode`. -/
theorem decodeOut_of_outWord {w : Nat} (hw : 0 < w) (hS : DslBitCodecProofs.SigCodec.Lawful S)
    {t : Ty S} (hno : t.NoTbl) (wc : WireCodec t.denote)
    (hdec : wc.decode = @BitCodec.decode _ (t.wordCodec w))
    {bs : List Bool} {v : t.denote} (hout : OutWord w t bs v) (hvf : ValFitsW w sEnc t v) :
    wc.decodeOut bs = v := by
  have hd := wordDec_of_outWord hw hS hno hout hvf
  simp [WireCodec.decodeOut, hdec, hd]

end RoundTrip

section BlockExtractors

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem blockAt_init_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 0
      ([.const regHp HB] ++ (cc.des rIn 1 ++ (stStoreCode FB ++
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5) ++
          (pairLoadCode dst ++ (serPreCode ++
            (cc.ser aIn (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) ++
              (serPostCode w ++ [.halt regOut regLen])))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).init.pre.length =
      1 + cc.desLen rIn + 5 := by
    simp [codecRC, initPC, cc.des_length, stStoreCode]; omega
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, initPC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_step_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.des Cd.Q 0 ++ (stStoreCode FB ++
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5) ++
          (pairLoadCode dst ++ (serPreCode ++
            (cc.ser Cd.R (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) ++
              (serPostCode w ++ [.halt regOut regLen]))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).step.pre.length =
      cc.desLen Cd.Q + 5 := by
    simp [codecRC, handlePC, cc.des_length, stStoreCode]
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, handlePC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_fin_layout (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.des aOut 0 ++ (stStoreCode FB ++
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5) ++
          (finLoadCode dst ++ (serPreCode ++
            (cc.ser out (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) ++
              (serPostCode w ++ [.halt regOut regLen]))))))) := by
  set P := compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish with hP
  have hpre_len : (codecRC w E EC R cc FB HB dst xI xS xF).fin.pre.length =
      cc.desLen aOut + 5 := by
    simp [codecRC, finishPC, cc.des_length, stStoreCode]
  rw [hP, compilePhase, hpre_len]
  simp only [phaseProg, codecRC, finishPC, List.append_assoc]
  exact blockAt_whole _

theorem blockAt_init_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) 1
      (cc.des rIn 1) :=
  (blockAt_cons_right (blockAt_init_layout w E EC R cc FB HB dst xI xS xF) (o' := 1) rfl).left

theorem blockAt_step_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) 0
      (cc.des Cd.Q 0) :=
  (blockAt_step_layout w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_fin_des (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat) :
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) 0
      (cc.des aOut 0) :=
  (blockAt_fin_layout w E EC R cc FB HB dst xI xS xF).left

theorem blockAt_init_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)).length =
      compLen E EC R.init) :
    let oS := 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).init R.init) oS
      (cc.ser aIn oS) := by
  dsimp only
  have h0 := blockAt_init_layout w E EC R cc FB HB dst xI xS xF
  have h1 := blockAt_cons_right h0 (o' := 1) rfl
  have h2 := blockAt_cons_right h1 (o' := 1 + cc.desLen rIn) (by simp [cc.des_length])
  have h3 := blockAt_cons_right h2 (o' := 1 + cc.desLen rIn + 5) (by simp [stStoreCode])
  have h4 := blockAt_cons_right h3 (o' := 1 + cc.desLen rIn + 5 + compLen E EC R.init)
    (by rw [hlB])
  have h5 := blockAt_cons_right h4 (o' := 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7)
    (by simp [pairLoadCode])
  exact (blockAt_cons_right h5 (o' := 1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2)
    (by simp [serPreCode])).left

theorem blockAt_step_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)).length =
      compLen E EC R.handle) :
    let oS := cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).step R.handle) oS
      (cc.ser Cd.R oS) := by
  dsimp only
  have h0 := blockAt_step_layout w E EC R cc FB HB dst xI xS xF
  have h1 := blockAt_cons_right h0 (o' := cc.desLen Cd.Q) (by simp [cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := cc.desLen Cd.Q + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := cc.desLen Cd.Q + 5 + compLen E EC R.handle)
    (by rw [hlB])
  have h4 := blockAt_cons_right h3 (o' := cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7)
    (by simp [pairLoadCode])
  exact (blockAt_cons_right h4 (o' := cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2)
    (by simp [serPreCode])).left

theorem blockAt_fin_ser (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    (hlB : (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)).length =
      compLen E EC R.finish) :
    let oS := cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2
    BlockAt (compilePhase w E EC (codecRC w E EC R cc FB HB dst xI xS xF).fin R.finish) oS
      (cc.ser out oS) := by
  dsimp only
  have h0 := blockAt_fin_layout w E EC R cc FB HB dst xI xS xF
  have h1 := blockAt_cons_right h0 (o' := cc.desLen aOut) (by simp [cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := cc.desLen aOut + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := cc.desLen aOut + 5 + compLen E EC R.finish)
    (by rw [hlB])
  have h4 := blockAt_cons_right h3 (o' := cc.desLen aOut + 5 + compLen E EC R.finish + 3)
    (by simp [finLoadCode])
  exact (blockAt_cons_right h4 (o' := cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2)
    (by simp [serPreCode])).left

end BlockExtractors

/-! ## 4. Concrete phase `CodecCode` families (`flatPhaseCodec`, `noTblDesPhaseCodec`) -/

section ConcreteCodecs

variable {S : Sig}

/-- **Wrapped flat phase codec** (`desPhaseWrap` on `desCode`, `serPhaseWrap` on `serCode`). -/
@[expose] def flatPhaseCodec (w tD tS : Nat) : CodecCode S where
  des t o := desPhaseWrap w (fun o' => desCode t o' [] false) o
  ser t o := serPhaseWrap w (fun o' => serCode t o' []) o
  desLen t := desSz t [] false + 7
  serLen t := serSz t [] + 5
  tD := tD
  tS := tS
  des_length t o := desPhaseWrap_length (fun o' => desCode_length t o' [] false) o
  ser_length t o := serPhaseWrap_length (fun o' => serCode_length t o' []) o

/-- Decidability of `Ty.NoTbl`. -/
instance decNoTbl : (t : Ty S) → Decidable t.NoTbl
  | .base _ | .unit | .bool | .nat => isTrue trivial
  | .tbl _ => isFalse False.elim
  | .opt t | .list t => decNoTbl t
  | .prod t u | .sum t u =>
      match decNoTbl t, decNoTbl u with
      | isTrue ht, isTrue hu => isTrue ⟨ht, hu⟩
      | isFalse ht, _ => isFalse (fun h => ht h.1)
      | _, isFalse hu => isFalse (fun h => hu h.2)

section PhaseCodecSpecs

variable [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **`flatPhaseCodec` → `Phase.DesOK` (`ValFlat` inputs of bit-length `≤ n`).** -/
theorem flatPhaseCodec_desOK_valFlat {w tD tS nd n : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (hnd : tyNodes t ≤ nd) (htD : flatTD nd n + 7 ≤ tD)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((flatPhaseCodec w tD tS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((flatPhaseCodec w tD tS).desLen t) HB tD t
      (fun bs v => InWord w t (ValFlat t) bs v ∧ bs.length ≤ n) := by
  refine DesIP.toDesOK (desValFlat w hw t) M p o HB tD hblk _ (fun bs v ⟨hin, hbs⟩ => ?_)
  obtain ⟨hvflat, hvf, hl⟩ := inWord_loose hw hno hin
  rw [hin.1] at hbs
  have halloc := MacroWordFlatCodec.desAlloc_le_wordCodec hw t v
  have htime := desTime_le_wordCodec hw t v hnd hbs
  have hpos := tyNodes_pos t
  unfold flatTD at htime htD
  refine ⟨hvflat, hvf, hl, ?_, ?_⟩ <;> (dsimp only [desValFlat]; omega)

/-- **`flatPhaseCodec` → `Phase.DesOK` (`tyFlat` inputs of bit-length `≤ n`).** -/
theorem flatPhaseCodec_desOK {w tD tS nd n : Nat} (hw : 0 < w) {t : Ty S} (hf : tyFlat t)
    (hno : t.NoTbl) (hnd : tyNodes t ≤ nd) (htD : flatTD nd n + 7 ≤ tD)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB : Nat)
    (hblk : BlockAt p o ((flatPhaseCodec w tD tS).des t o)) :
    DesOK (spec := spec) w M sEnc p o ((flatPhaseCodec w tD tS).desLen t) HB tD t
      (fun bs v => InWord w t (fun _ => True) bs v ∧ bs.length ≤ n) := by
  intro bs v ⟨⟨he, hvf, _⟩, hbs⟩
  exact flatPhaseCodec_desOK_valFlat hw hno hnd htD M p o HB hblk bs v
    ⟨⟨he, hvf, valFlat_of_tyFlat t hf v⟩, hbs⟩

/-- **`flatPhaseCodec` → `Phase.SerOK`** (`ValFlat`-guarded `OutWord`, carrier-free
`flatReprTS`). -/
theorem flatPhaseCodec_serOK_valFlat {w tD tS nd m : Nat} (hw : 0 < w) (t : Ty S)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hnd : tyNodes t ≤ nd) (hm : Hmax - HB ≤ m) (htS : 2 * (flatReprTS nd m + 5) ≤ tS)
    (hblk : BlockAt p o ((flatPhaseCodec w tD tS).ser t o)) :
    SerOK (spec := spec) w M sEnc p o ((flatPhaseCodec w tD tS).serLen t) HB Hmax tS t
      (fun bs v => (ValFlat t v → OutWord w t bs v) ∧ ValFitsW w sEnc t v) :=
  serPhaseWrap_serOK_repr hw t M p o HB Hmax tS hnd hm htS hblk

/-- **`flatPhaseCodec` → `Phase.SerOK` (`tyFlat` output type, carrier-free `flatReprTS`).** -/
theorem flatPhaseCodec_serOK {w tD tS nd m : Nat} (hw : 0 < w) {t : Ty S} (hf : tyFlat t)
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : Nat)
    (hnd : tyNodes t ≤ nd) (hm : Hmax - HB ≤ m) (htS : 2 * (flatReprTS nd m + 5) ≤ tS)
    (hblk : BlockAt p o ((flatPhaseCodec w tD tS).ser t o)) :
    SerOK (spec := spec) w M sEnc p o ((flatPhaseCodec w tD tS).serLen t) HB Hmax tS t
      (fun bs v => OutWord w t bs v ∧ ValFitsW w sEnc t v) := by
  obtain ⟨tS', hw', hsum, h⟩ :=
    flatPhaseCodec_serOK_valFlat (spec := spec) hw t M p o HB Hmax hnd hm htS hblk
  refine ⟨tS', hw', hsum, fun v => ?_⟩
  obtain ⟨g, hg⟩ := h v
  refine ⟨g, block_mono hg (fun _ _ h => h) ?_ le_rfl⟩
  rintro c c' _ _ _ ⟨ws, ⟨hout, hvf⟩, rest⟩
  exact ⟨ws, ⟨hout (valFlat_of_tyFlat t hf v), hvf⟩, rest⟩

end PhaseCodecSpecs

end ConcreteCodecs

end Computational.Proofs.WordRAM.Compile.MacroWordCodecIface
