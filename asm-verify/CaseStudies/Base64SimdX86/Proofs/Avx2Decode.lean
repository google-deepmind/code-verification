/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Base64SimdX86.Generated.Base64X86Atoms
public import CaseStudies.Base64SimdX86.Proofs.StreamContract
public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit

import CaseStudies.Base64SimdX86.Generated.Base64X86Avx2DecodeCerts
import CaseStudies.Base64SimdX86.Proofs.DataTables
import CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
import CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
import ProofLib.X86.Lowering.Cert
import ProofLib.X86.Program.Tiers

/-!
# Placement-Generic AVX2 Stream Decoder Proof (`CaseStudies.Base64SimdX86.Proofs.Avx2Decode`)

Proves that `base64_stream_decode_avx2` (`libbase64_x86_64.elf`) satisfies
`StreamContract.streamDecodeFnSpec` over arbitrary `pl : LinkPlacement` whenever
`c.avx2Enabled = true`, via ProofLib V5 Tier-1 `BufReaches` with x86 `BufRawSem`.
-/

set_option autoImplicit false

namespace CaseStudies.Base64SimdX86.Proofs

open CaseStudies.Base64SimdX86.Base64
open CaseStudies.Base64SimdX86.X86
open CaseStudies.Base64SimdX86.Generated.Base64X86Avx2DecodeCerts
open CaseStudies.Base64SimdX86.Proofs.DataTables
open CaseStudies.Base64SimdX86.Proofs.Base64SimdPure
open CaseStudies.Base64SimdX86.Proofs.Base64StreamBridge
open AtomSep.ObjLink X86.ObjLink
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open ProofLib.X86.Program
open scoped X86.SepNotation

/-! ## 1. Certificate Environment, Mem2Reg Plan, and Read-Only Buffer Table -/

private abbrev avx2DecFn : V4Fn := base64_stream_decode_avx2Cert.l2Fn

private def avx2DecPlan : Mem2RegPlan where
  kept := [{ slot := 0, off := 124, len := 2 }, { slot := 0, off := 126, len := 1 }]

private theorem avx2DecPlan_valid :
    checkMem2Reg avx2DecFn avx2DecPlan = true := by
  decide

private abbrev avx2DecPfn : PromotedFn := promoteFn avx2DecFn avx2DecPlan

private abbrev x86BufRaw : BufRawSem := BufRawSem.ofArch x86V4Arch (mkCallCfg none)

private def avx2DecSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 1  => pl.atomAddr cst4_offcAtom.id
  | 2  => pl.atomAddr cst32_off0Atom.id
  | 3  => pl.atomAddr avx2_rodata_s3Atom.id + 2#64
  | 4  => pl.atomAddr cst32_off80Atom.id
  | 5  => pl.atomAddr avx2_rodata_s3Atom.id + 3#64
  | 6  => pl.atomAddr cst32_offa0Atom.id
  | 7  => pl.atomAddr avx2_rodata_s3Atom.id + 4#64
  | 8  => pl.atomAddr cst4_off10Atom.id
  | 9  => pl.atomAddr cst32_off1a0Atom.id
  | 10 => pl.atomAddr cst32_off100Atom.id
  | 11 => pl.atomAddr cst32_off60Atom.id
  | 12 => pl.atomAddr cst32_off20Atom.id
  | 13 => pl.atomAddr cst32_offc0Atom.id
  | 14 => pl.atomAddr cst32_off1e0Atom.id
  | 15 => pl.atomAddr cst32_offe0Atom.id
  | 16 => pl.atomAddr base64_table_dec_32bit_d1Atom.id
  | 17 => pl.atomAddr base64_table_dec_32bit_d0Atom.id
  | 18 => pl.atomAddr base64_table_dec_32bit_d2Atom.id
  | 19 => pl.atomAddr base64_table_dec_32bit_d3Atom.id
  | 20 => pl.atomAddr base64_table_dec_8bitAtom.id
  | _  => 0#64

private def avx2DecEnvCtx (pl : LinkPlacement) : ProofLib.X86.V4.X86EnvCtx where
  symAddr := avx2DecSymAddr pl
  calls _ _ _ := False
  callsInd _ _ _ := False

private def checkAvx2DecDataRef (d : X86DataRefSite) : Bool :=
  !d.isGot &&
  match d.symId with
  | 1  => decide (d.target = .atom cst4_offcAtom.id 0 ∧ d.effAddend = 0)
  | 2  => decide (d.target = .atom cst32_off0Atom.id 0 ∧ d.effAddend = 0)
  | 3  => decide (d.target = .atom avx2_rodata_s3Atom.id 0 ∧ d.effAddend = 2)
  | 4  => decide (d.target = .atom cst32_off80Atom.id 0 ∧ d.effAddend = 0)
  | 5  => decide (d.target = .atom avx2_rodata_s3Atom.id 0 ∧ d.effAddend = 3)
  | 6  => decide (d.target = .atom cst32_offa0Atom.id 0 ∧ d.effAddend = 0)
  | 7  => decide (d.target = .atom avx2_rodata_s3Atom.id 0 ∧ d.effAddend = 4)
  | 8  => decide (d.target = .atom cst4_off10Atom.id 0 ∧ d.effAddend = 0)
  | 9  => decide (d.target = .atom cst32_off1a0Atom.id 0 ∧ d.effAddend = 0)
  | 10 => decide (d.target = .atom cst32_off100Atom.id 0 ∧ d.effAddend = 0)
  | 11 => decide (d.target = .atom cst32_off60Atom.id 0 ∧ d.effAddend = 0)
  | 12 => decide (d.target = .atom cst32_off20Atom.id 0 ∧ d.effAddend = 0)
  | 13 => decide (d.target = .atom cst32_offc0Atom.id 0 ∧ d.effAddend = 0)
  | 14 => decide (d.target = .atom cst32_off1e0Atom.id 0 ∧ d.effAddend = 0)
  | 15 => decide (d.target = .atom cst32_offe0Atom.id 0 ∧ d.effAddend = 0)
  | 16 => decide (d.target = .sym "base64_table_dec_32bit_d1" false ∧ d.effAddend = 0)
  | 17 => decide (d.target = .sym "base64_table_dec_32bit_d0" false ∧ d.effAddend = 0)
  | 18 => decide (d.target = .sym "base64_table_dec_32bit_d2" false ∧ d.effAddend = 0)
  | 19 => decide (d.target = .sym "base64_table_dec_32bit_d3" false ∧ d.effAddend = 0)
  | 20 => decide (d.target = .sym "base64_table_dec_8bit" false ∧ d.effAddend = 0)
  | _  => false

private theorem avx2Dec_dataRefs_all_ok :
    base64_stream_decode_avx2Cert.dataRefs.all checkAvx2DecDataRef = true := by
  decide

private theorem avx2Dec_callees_nil :
    base64_stream_decode_avx2Cert.callees = [] := rfl

private theorem avx2Dec_hasCallInd_false :
    base64_stream_decode_avx2Cert.hasCallInd = false := rfl

private theorem avx2Dec_switchSites_ok :
    base64_stream_decode_avx2Cert.switchSites.all (fun sw =>
      decide (sw.target = .atom avx2_base64_stream_decode_avx2Atom.id 0 ∧
              sw.addend = 0 ∧ sw.armOffs = [95, 156, 140, 148])) = true := by
  decide

private theorem ptsTo_extract_quad8 {base : BitVec 64} {a0 a1 a2 a3 : BitVec 64} :
    X86.ptsTo base .discarded
      (AsmCore.leBytes64 a0 ++ AsmCore.leBytes64 a1 ++ AsmCore.leBytes64 a2 ++ AsmCore.leBytes64 a3) ⊢
      X86.ptsTo (base + 0#64) .discarded (AsmCore.leBytes64 a0) ∗
      X86.ptsTo (base + 8#64) .discarded (AsmCore.leBytes64 a1) ∗
      X86.ptsTo (base + 16#64) .discarded (AsmCore.leBytes64 a2) ∗
      X86.ptsTo (base + 24#64) .discarded (AsmCore.leBytes64 a3) := by
  have h1 := X86.ptsTo_split (addr := base) (q := .discarded)
    (bs := AsmCore.leBytes64 a0 ++ (AsmCore.leBytes64 a1 ++ (AsmCore.leBytes64 a2 ++ AsmCore.leBytes64 a3)))
    (k := 8) (by simp) (by simp)
  have h2 := X86.ptsTo_split (addr := base + 8#64) (q := .discarded)
    (bs := AsmCore.leBytes64 a1 ++ (AsmCore.leBytes64 a2 ++ AsmCore.leBytes64 a3))
    (k := 8) (by simp) (by simp)
  have h3 := X86.ptsTo_split (addr := base + 16#64) (q := .discarded)
    (bs := AsmCore.leBytes64 a2 ++ AsmCore.leBytes64 a3)
    (k := 8) (by simp) (by simp)
  simp only [List.take_left' (leBytes64_len_eq _), List.drop_left' (leBytes64_len_eq _)] at h1 h2 h3
  simp only [List.append_assoc]
  have hAdd0 : base + 0#64 = base := by bv_omega
  have hAdd16 : base + 8#64 + 8#64 = base + 16#64 := by bv_omega
  have hAdd24 : base + 16#64 + 8#64 = base + 24#64 := by bv_omega
  rw [h1, h2, hAdd16, h3, hAdd0, hAdd24]
  exact X86.Entails.rfl

private theorem ptsTo_join16 {base : BitVec 64} {lo hi : BitVec 128} :
    (X86.ptsTo base .discarded (AsmCore.leBytes128 lo) ∗
     X86.ptsTo (base + 16#64) .discarded (AsmCore.leBytes128 hi)) =
    X86.ptsTo base .discarded (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) := by
  have h := X86.ptsTo_split (addr := base) (q := .discarded)
    (bs := AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi) (k := 16)
    (by simp) (by simp)
  simp only [List.take_left' (leBytes128_len_eq _), List.drop_left' (leBytes128_len_eq _)] at h
  exact h.symm

private theorem avx2Dec_envExtOk
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAvx2 : c.avx2Enabled = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_avx2Atom pl)
    (hJumpTable : ctx ⊢ RODataAtomLoaded avx2_base64_stream_decode_avx2Atom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymDec32D0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymDec32D1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymDec32D2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymDec32D3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id) :
    X86AtomEnvExtOk runCfg .erased none (ctx ∗ X86.cpuOwn c) pl (avx2DecEnvCtx pl) (fun _ => 0)
      base64_stream_decode_avx2Cert where
  codeLoaded := X86.Entails.trans (X86.sepConj_elim_left _ _) hCode
  noExtern := hNoExt
  calleeAddrs := by rw [avx2Dec_callees_nil]; intro _ h; cases h
  calleeSound := by rw [avx2Dec_callees_nil]; intro _ h; cases h
  calleeGotSlots := by rw [avx2Dec_callees_nil]; intro _ h; cases h
  calleeStacks := by rw [avx2Dec_callees_nil]; intro _ h; cases h
  dataRefAddrs := by
    intro d hd
    have hOk := (List.all_eq_true.mp avx2Dec_dataRefs_all_ok) d hd
    unfold checkAvx2DecDataRef at hOk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
    rcases hOk with ⟨_, hCase⟩
    match hSid : d.symId with
    | 1 | 2 | 4 | 6 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]; exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr]⟩
    | 3 | 5 | 7 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]; exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr]⟩
    | 16 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]
        exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr, LinkPlacement.targetBase, hSymDec32D1]⟩
    | 17 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]
        exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr, LinkPlacement.targetBase, hSymDec32D0]⟩
    | 18 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]
        exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr, LinkPlacement.targetBase, hSymDec32D2]⟩
    | 19 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]
        exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr, LinkPlacement.targetBase, hSymDec32D3]⟩
    | 20 =>
        rw [hSid] at hCase
        simp only [decide_eq_true_eq] at hCase
        rcases hCase with ⟨hTgt, hAdd⟩
        rw [hTgt, hAdd]
        exact ⟨rfl, by simp [avx2DecEnvCtx, avx2DecSymAddr, LinkPlacement.targetBase, hSymDec8]⟩
    | 0 | _ + 21 => rw [hSid] at hCase; simp at hCase
  dataRefGotSlots := by
    intro d hd hGot
    have hOk := (List.all_eq_true.mp avx2Dec_dataRefs_all_ok) d hd
    unfold checkAvx2DecDataRef at hOk
    simp [hGot] at hOk
  callIndSound := by rw [avx2Dec_hasCallInd_false]; intro h; cases h
  switchTables := by
    intro sw hsw
    have hOk := (List.all_eq_true.mp avx2Dec_switchSites_ok) sw hsw
    simp only [decide_eq_true_eq] at hOk
    rcases hOk with ⟨hTgt, hAdd, hArms⟩
    rw [hTgt, hAdd, hArms]
    refine ⟨rfl, fun i hi => ?_⟩
    have hJt : (ctx ∗ X86.cpuOwn c) ⊢
        X86.ptsTo (pl.atomAddr avx2_base64_stream_decode_avx2Atom.id + 0#64) .discarded
          (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 95#64)) ∗
        X86.ptsTo (pl.atomAddr avx2_base64_stream_decode_avx2Atom.id + 8#64) .discarded
          (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 156#64)) ∗
        X86.ptsTo (pl.atomAddr avx2_base64_stream_decode_avx2Atom.id + 16#64) .discarded
          (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 140#64)) ∗
        X86.ptsTo (pl.atomAddr avx2_base64_stream_decode_avx2Atom.id + 24#64) .discarded
          (AsmCore.leBytes64 (pl.atomAddr base64_stream_decode_avx2AtomId + 148#64)) :=
      X86.Entails.trans (X86.sepConj_elim_left _ _)
        (X86.Entails.trans hJumpTable
          (X86.Entails.trans (avx2_decode_avx2_jumpTable_ptsTo pl) ptsTo_extract_quad8))
    have hi4 : i < 4 := hi
    have hAdd0 : pl.atomAddr avx2_base64_stream_decode_avx2Atom.id + BitVec.ofInt 64 0 =
        pl.atomAddr avx2_base64_stream_decode_avx2Atom.id := by bv_omega
    simp only [LinkPlacement.targetBase_atom_zero, hAdd0]
    match i, hi4 with
    | 0, _ => exact X86.Entails.trans hJt (X86.sepConj_elim_left _ _)
    | 1, _ =>
        exact X86.Entails.trans hJt
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))
    | 2, _ =>
        exact X86.Entails.trans hJt
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))
    | 3, _ =>
        exact X86.Entails.trans hJt
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))
  cpuOk :=
    cpuOk_of_profile (c := c) (by change X86CpuReq.avx2.holds (some c); simpa [X86CpuReq.holds] using hAvx2)
      (X86.sepConj_elim_right _ _)

private def roMem (pl : LinkPlacement) : BufMem :=
  [ .init (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes
  , .init (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes
  , .init (pl.atomAddr cst4_offcAtom.id) .discarded (AsmCore.leBytes32 0x0f2f2f2f#32)
  , .init (pl.atomAddr cst4_off10Atom.id) .discarded (AsmCore.leBytes32 0x00011000#32)
  , .init (pl.atomAddr avx2_rodata_s3Atom.id + 2#64) .discarded [0x0f#8]
  , .init (pl.atomAddr avx2_rodata_s3Atom.id + 3#64) .discarded [0x2f#8]
  , .init (pl.atomAddr avx2_rodata_s3Atom.id + 4#64) .discarded (AsmCore.leBytes16 0x0140#16)
  , .init (pl.atomAddr cst32_off0Atom.id) .discarded (AsmCore.leBytes128 decLutHi ++ AsmCore.leBytes128 decLutHi)
  , .init (pl.atomAddr cst32_off20Atom.id) .discarded (AsmCore.leBytes128 decMask0F ++ AsmCore.leBytes128 decMask0F)
  , .init (pl.atomAddr cst32_off60Atom.id) .discarded (AsmCore.leBytes128 decMaskHiElf ++ AsmCore.leBytes128 decMaskHiElf)
  , .init (pl.atomAddr cst32_off80Atom.id) .discarded (AsmCore.leBytes128 decLutLo ++ AsmCore.leBytes128 decLutLo)
  , .init (pl.atomAddr cst32_offa0Atom.id) .discarded (AsmCore.leBytes128 decLutRoll ++ AsmCore.leBytes128 decLutRoll)
  , .init (pl.atomAddr cst32_offc0Atom.id) .discarded (AsmCore.leBytes128 decMask2F ++ AsmCore.leBytes128 decMask2F)
  , .init (pl.atomAddr cst32_offe0Atom.id) .discarded (AsmCore.leBytes128 decMul2 ++ AsmCore.leBytes128 decMul2)
  , .init (pl.atomAddr cst32_off100Atom.id) .discarded
      (AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 0 128) ++
       AsmCore.leBytes128 (avx2DecPackPermIdxElf.extractLsb' 128 128))
  , .init (pl.atomAddr cst32_off1a0Atom.id) .discarded (AsmCore.leBytes128 decShufMaskAvx2Elf ++ AsmCore.leBytes128 decShufMaskAvx2Elf)
  , .init (pl.atomAddr cst32_off1e0Atom.id) .discarded (AsmCore.leBytes128 decMul1 ++ AsmCore.leBytes128 decMul1) ]

private theorem pers_sepConj_pair {ctx A B : X86.SepProp} [X86.SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ (A ∗ B) :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono hA hB)

private theorem ctx_entails_roMem {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    (hRodataS3 : ctx ⊢ RODataAtomLoaded avx2_rodata_s3Atom pl)
    (hCst4OffC : ctx ⊢ RODataAtomLoaded cst4_offcAtom pl)
    (hCst4Off10 : ctx ⊢ RODataAtomLoaded cst4_off10Atom pl)
    (hCst32Off0 : ctx ⊢ RODataAtomLoaded cst32_off0Atom pl)
    (hCst32Off20 : ctx ⊢ RODataAtomLoaded cst32_off20Atom pl)
    (hCst32Off60 : ctx ⊢ RODataAtomLoaded cst32_off60Atom pl)
    (hCst32Off80 : ctx ⊢ RODataAtomLoaded cst32_off80Atom pl)
    (hCst32OffA0 : ctx ⊢ RODataAtomLoaded cst32_offa0Atom pl)
    (hCst32OffC0 : ctx ⊢ RODataAtomLoaded cst32_offc0Atom pl)
    (hCst32OffE0 : ctx ⊢ RODataAtomLoaded cst32_offe0Atom pl)
    (hCst32Off100 : ctx ⊢ RODataAtomLoaded cst32_off100Atom pl)
    (hCst32Off1A0 : ctx ⊢ RODataAtomLoaded cst32_off1a0Atom pl)
    (hCst32Off1E0 : ctx ⊢ RODataAtomLoaded cst32_off1e0Atom pl)
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hDec32D0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hDec32D1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hDec32D2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hDec32D3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl) :
    ctx ⊢ interpBufMem x86V4Arch.logic (roMem pl) := by
  simp only [roMem, interpBufMem_x86_init, interpBufMem_x86_nil]
  refine pers_sepConj_pair (X86.Entails.trans hDec8 (base64_table_dec_8bit_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hDec32D0 (base64_table_dec_32bit_d0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hDec32D1 (base64_table_dec_32bit_d1_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hDec32D2 (base64_table_dec_32bit_d2_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hDec32D3 (base64_table_dec_32bit_d3_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst4OffC (cst4_offc_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst4Off10 (cst4_off10_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hRodataS3 (avx2_rodata_s3_off2_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hRodataS3 (avx2_rodata_s3_off3_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hRodataS3 (avx2_rodata_s3_off4_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off0 (by rw [← ptsTo_join16]; exact cst32_off0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off20 (by rw [← ptsTo_join16]; exact cst32_off20_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off60 (by rw [← ptsTo_join16]; exact cst32_off60_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off80 (by rw [← ptsTo_join16]; exact cst32_off80_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32OffA0 (by rw [← ptsTo_join16]; exact cst32_offa0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32OffC0 (by rw [← ptsTo_join16]; exact cst32_offc0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32OffE0 (by rw [← ptsTo_join16]; exact cst32_offe0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off100 (by rw [← ptsTo_join16]; exact cst32_off100_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off1A0 (by rw [← ptsTo_join16]; exact cst32_off1a0_ptsTo pl)) ?_
  refine pers_sepConj_pair (X86.Entails.trans hCst32Off1E0 (by rw [← ptsTo_join16]; exact cst32_off1e0_ptsTo pl)) ?_
  exact X86.Entails.trans (by sep_perm : ctx ⊢ ctx ∗ X86.emp) (X86.sepConj_elim_right _ _)

private def avx2DecStop (pl : LinkPlacement)
    (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes : List (BitVec 8)) (outLen : Nat) :
    StepOutcome → BufMem → Prop
  | .ret [.int .w64 ret64] _, m' =>
      ∃ (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8)
        (padAfter outAfter : List (BitVec 8)) (outlenAfter : BitVec 64)
        (pLo pHi : List (BitVec 8)),
        padAfter.length = 3 ∧
        pLo.length = 2 ∧
        pHi.length = 1 ∧
        m' = [ .init statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter padAfter)
             , .init outPtr .full outAfter
             , .init outlenPtr .full (AsmCore.leBytes64 outlenAfter)
             , .init (ab 0 + 124#64) .full pLo
             , .init (ab 0 + 126#64) .full pHi
             , .init srcPtr .discarded srcBytes ] ++ roMem pl ∧
        match decode srcBytes with
        | some decoded =>
            ret64.truncate 32 = 1#32 ∧
            bytesAfter = 0#32 ∧
            outAfter.length = outLen ∧
            outAfter.take decoded.length = decoded ∧
            outlenAfter = BitVec.ofNat 64 decoded.length
        | none =>
            (ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32) ∧
            outAfter.length = outLen
  | _, _ => False

/-! ## 2. Buffer Helpers, `x86BufRaw` Steppers, and AVX2/Dec32 Algebraic Bridges -/

private abbrev workMem (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64) : BufMem :=
  [ .init statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad)
  , .init outPtr .full outBs
  , .init outlenPtr .full (AsmCore.leBytes64 outlenInit)
  , .init (ab 0 + 124#64) .full [statePad.getD 0 0#8, statePad.getD 1 0#8]
  , .init (ab 0 + 126#64) .full [statePad.getD 2 0#8]
  , .init srcPtr .discarded srcBytes ] ++ roMem pl

private theorem updateBytes_length (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_encodeLE_length (bs : List (BitVec 8)) (off : Nat) (w : MemW) (v : Val)
    (h : off + w.bytes ≤ bs.length) :
    (updateBytes bs off (Val.encodeLE w v)).length = bs.length :=
  updateBytes_length bs (Val.encodeLE w v) off (by rw [Val.encodeLE_length]; exact h)

private theorem updateBytes_take_prefix (bs patch pfx : List (BitVec 8)) (off k : Nat)
    (hOff : off = pfx.length) (hRange : off + patch.length ≤ bs.length) (hk : k ≤ patch.length)
    (hPfx : bs.take off = pfx) :
    (updateBytes bs off patch).take (off + k) = pfx ++ patch.take k := by
  simp only [updateBytes]
  have hTakeLen : (bs.take off).length = off := by simp [List.length_take]; omega
  rw [List.append_assoc, List.take_append, hTakeLen]
  have h1 : (bs.take off).take (off + k) = pfx := by
    rw [List.take_take, Nat.min_eq_right (by omega), hPfx]
  have h2 : off + k - off = k := by omega
  rw [h1, h2, List.take_append_of_le_length hk]

private theorem updateBytes_w128_pair_prefix (bs : List (BitVec 8)) (lo hi : BitVec 128)
    (pfx : List (BitVec 8)) (off : Nat)
    (hOff : off = pfx.length) (hRange : off + 32 ≤ bs.length) (hPfx : bs.take off = pfx) :
    let bs1 := updateBytes bs off (AsmCore.leBytes128 lo)
    let bs2 := updateBytes bs1 (off + 16) (AsmCore.leBytes128 hi)
    bs2.length = bs.length ∧
    bs2.take (off + 24) = pfx ++ (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi).take 24 := by
  have hLen1 : (updateBytes bs off (AsmCore.leBytes128 lo)).length = bs.length :=
    updateBytes_length bs _ off (by simp []; omega)
  have hLen2 : (updateBytes (updateBytes bs off (AsmCore.leBytes128 lo)) (off + 16) (AsmCore.leBytes128 hi)).length = bs.length := by
    rw [updateBytes_length _ _ _ (by rw [hLen1]; simp []; omega), hLen1]
  have hPfx1 : (updateBytes bs off (AsmCore.leBytes128 lo)).take (off + 16) = pfx ++ AsmCore.leBytes128 lo := by
    have h := updateBytes_take_prefix bs (AsmCore.leBytes128 lo) pfx off 16 hOff
      (by simp []; omega) (by simp []) hPfx
    simpa [List.take_of_length_le (Nat.le_of_eq (leBytes128_len_eq lo))] using h
  have hPfx2 : (updateBytes (updateBytes bs off (AsmCore.leBytes128 lo)) (off + 16) (AsmCore.leBytes128 hi)).take (off + 24) =
      (pfx ++ AsmCore.leBytes128 lo) ++ (AsmCore.leBytes128 hi).take 8 := by
    have h := updateBytes_take_prefix (updateBytes bs off (AsmCore.leBytes128 lo))
      (AsmCore.leBytes128 hi) (pfx ++ AsmCore.leBytes128 lo) (off + 16) 8
      (by simp [hOff]) (by rw [hLen1]; simp []; omega)
      (by simp []) hPfx1
    simpa [Nat.add_assoc] using h
  refine ⟨hLen2, ?_⟩
  have h24 : (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi).take 24 =
      AsmCore.leBytes128 lo ++ (AsmCore.leBytes128 hi).take 8 := by
    rw [List.take_append, leBytes128_len_eq,
      List.take_of_length_le (by rw [leBytes128_len_eq]; omega)]
  rw [hPfx2, List.append_assoc, h24]

private theorem val_encodeLE_w8 (b : BitVec 8) : Val.encodeLE .w8 (.int .w8 b) = [b] := rfl
private theorem val_encodeLE_w16 (v : BitVec 16) : Val.encodeLE .w16 (.int .w16 v) = AsmCore.leBytes16 v := rfl
private theorem val_encodeLE_w32 (v : BitVec 32) : Val.encodeLE .w32 (.int .w32 v) = AsmCore.leBytes32 v := rfl
private theorem val_encodeLE_w64 (v : BitVec 64) : Val.encodeLE .w64 (.int .w64 v) = AsmCore.leBytes64 v := rfl
private theorem val_encodeLE_w128 (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl

private theorem buf_read_at_of_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    (hAddr : addr = addr') (hRead : c.read addr' w = some v) : c.read addr w = some v := by
  subst hAddr; exact hRead

private theorem buf_write_at_of_eq {c : BufCell} {addr addr' : BitVec 64} {w : MemW} {v : Val}
    {cs' : List BufCell} (hAddr : addr = addr') (hWrite : c.write addr' w v = some cs') :
    c.write addr w v = some cs' := by
  subst hAddr; exact hWrite

private theorem buf_read_src_w8 (srcPtr : BitVec 64) (srcBytes : List (BitVec 8))
    (off : Nat) (hBound : srcBytes.length ≤ 2 ^ 64) (hLt : off < srcBytes.length) :
    (BufCell.init srcPtr .discarded srcBytes).read (srcPtr + BitVec.ofNat 64 off) .w8 =
      some (.int .w8 (srcBytes.getD off 0#8)) := by
  rw [BufCell.read_init_w8 srcPtr .discarded srcBytes off hBound hLt]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]

private theorem buf_read_dec8 (pl : LinkPlacement) (b : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_8bitAtom.id) .discarded base64_table_dec_8bitAtom.bytes).read
      (pl.atomAddr base64_table_dec_8bitAtom.id + b.zeroExtend 64) .w8 =
      some (.int .w8 (dec8BitTable b)) := by
  have hExt : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [hExt, BufCell.read_init_w8 _ _ _ b.toNat
    (by rw [base64_table_dec_8bitAtom_bytes_length]; omega)
    (by rw [base64_table_dec_8bitAtom_bytes_length]; exact b.isLt)]
  rw [base64_table_dec_8bit_byte]

private theorem buf_read_dec32_d0 (pl : LinkPlacement) (b : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d0Atom.id) .discarded base64_table_dec_32bit_d0Atom.bytes).read
      ((b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d0Atom.id) .w32 =
      some (.int .w32 (dec32BitD0 b)) := by
  have hAddr : (b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d0Atom.id =
      pl.atomAddr base64_table_dec_32bit_d0Atom.id + BitVec.ofNat 64 (4 * b.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; have := b.isLt; simp; omega
  rw [hAddr, BufCell.read_init_w32 _ _ _ (4 * b.toNat)
    (by rw [base64_table_dec_32bit_d0Atom_bytes_length]; omega)
    (by rw [base64_table_dec_32bit_d0Atom_bytes_length]; have := b.isLt; omega)]
  rw [base64_table_dec_32bit_d0_word32]

private theorem buf_read_dec32_d1 (pl : LinkPlacement) (b : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d1Atom.id) .discarded base64_table_dec_32bit_d1Atom.bytes).read
      ((b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d1Atom.id) .w32 =
      some (.int .w32 (dec32BitD1 b)) := by
  have hAddr : (b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d1Atom.id =
      pl.atomAddr base64_table_dec_32bit_d1Atom.id + BitVec.ofNat 64 (4 * b.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; have := b.isLt; simp; omega
  rw [hAddr, BufCell.read_init_w32 _ _ _ (4 * b.toNat)
    (by rw [base64_table_dec_32bit_d1Atom_bytes_length]; omega)
    (by rw [base64_table_dec_32bit_d1Atom_bytes_length]; have := b.isLt; omega)]
  rw [base64_table_dec_32bit_d1_word32]

private theorem buf_read_dec32_d2 (pl : LinkPlacement) (b : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d2Atom.id) .discarded base64_table_dec_32bit_d2Atom.bytes).read
      ((b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d2Atom.id) .w32 =
      some (.int .w32 (dec32BitD2 b)) := by
  have hAddr : (b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d2Atom.id =
      pl.atomAddr base64_table_dec_32bit_d2Atom.id + BitVec.ofNat 64 (4 * b.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; have := b.isLt; simp; omega
  rw [hAddr, BufCell.read_init_w32 _ _ _ (4 * b.toNat)
    (by rw [base64_table_dec_32bit_d2Atom_bytes_length]; omega)
    (by rw [base64_table_dec_32bit_d2Atom_bytes_length]; have := b.isLt; omega)]
  rw [base64_table_dec_32bit_d2_word32]

private theorem buf_read_dec32_d3 (pl : LinkPlacement) (b : BitVec 8) :
    (BufCell.init (pl.atomAddr base64_table_dec_32bit_d3Atom.id) .discarded base64_table_dec_32bit_d3Atom.bytes).read
      ((b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d3Atom.id) .w32 =
      some (.int .w32 (dec32BitD3 b)) := by
  have hAddr : (b.zeroExtend 64 <<< 2#64) + pl.atomAddr base64_table_dec_32bit_d3Atom.id =
      pl.atomAddr base64_table_dec_32bit_d3Atom.id + BitVec.ofNat 64 (4 * b.toNat) := by
    rw [BitVec.add_comm]; congr 1
    apply BitVec.eq_of_toNat_eq; have := b.isLt; simp; omega
  rw [hAddr, BufCell.read_init_w32 _ _ _ (4 * b.toNat)
    (by rw [base64_table_dec_32bit_d3Atom_bytes_length]; omega)
    (by rw [base64_table_dec_32bit_d3Atom_bytes_length]; have := b.isLt; omega)]
  rw [base64_table_dec_32bit_d3_word32]

private theorem buf_read_cst32_lo (base : BitVec 64) (lo hi : BitVec 128) :
    (BufCell.init base .discarded (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi)).read base .w128 =
      some (.v128 lo) := by
  rw [BufCell.read_init_zero _ _ _ .w128 (by simp []) (by simp [MemW.bytes])]
  simp only [MemW.bytes, List.take_left' (leBytes128_len_eq _), val_decodeLE_leBytes128]

private theorem buf_read_cst32_hi (base : BitVec 64) (lo hi : BitVec 128) :
    (BufCell.init base .discarded (AsmCore.leBytes128 lo ++ AsmCore.leBytes128 hi)).read (base + 16#64) .w128 =
      some (.v128 hi) := by
  rw [BufCell.read_init_at _ _ _ 16 .w128 (by simp []) (by simp [MemW.bytes])]
  simp only [MemW.bytes, List.drop_left' (leBytes128_len_eq _),
    List.take_of_length_le (Nat.le_of_eq (leBytes128_len_eq _)), val_decodeLE_leBytes128]

private theorem buf_step_isaRaw_det2 {α : Type} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {m : BufMem} {Q : α → BufMem → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {ins : List Val} {o0 o1 : Val}
    (hTab : x86BufRaw.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ outs', x86BufRaw.rawRel id ins outs' → outs' = [o0, o1])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (o1 :: o0 :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw id argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_rel hTab hIns fun outs hRel _ => by
    rw [hDet outs hRel]; exact hCont

-- Deterministic `x86BufRaw` steppers for the 13 AVX2 `RawId`s (0 global attributes).
section RawSteppers
variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
  {m : BufMem} {Q : α → BufMem → Prop} {argVars : List VarId}

private theorem raw_step_11 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pshufb a b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 11 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_12 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (a &&& b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 12 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_25 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedInt (.pcmpeq .b8) a b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 25 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_32 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedInt (.padd .b8) a b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 32 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_62_4 {a : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .int .w64 4#64])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computeSseShift (.psrl .d32) a 4) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 62 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_62 {a : BitVec 128} {n : BitVec 64}
    (hIns : envGetList env argVars = [.v128 a, .int .w64 n])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computeSseShift (.psrl .d32) a n.toNat) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 62 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_114 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pmaddubsw a b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 114 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_115 {a b : BitVec 128}
    (hIns : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computePackedIntExt .pmaddwd a b) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 115 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_117 {a b : BitVec 128} {imm : BitVec 64}
    (hIns : envGetList env argVars = [.v128 a, .v128 b, .int .w64 imm])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.computeBlendImm128 .blendps a b (imm.truncate 8)) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 117 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_118 {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.packLanes 8 (fun _ => x.truncate 8) 16 0#128) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 118 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_119 {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.packLanes 16 (fun _ => x.truncate 16) 8 0#128) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 119 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_120 {x : BitVec 64}
    (hIns : envGetList env argVars = [.int .w64 x])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 (X86.packLanes 32 (fun _ => x.truncate 32) 4 0#128) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 120 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det1 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_121 {aLo aHi bLo bHi : BitVec 128}
    (hIns : envGetList env argVars = [.v128 aLo, .v128 aHi, .v128 bLo, .v128 bHi])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.v128 ((vpermd256 (aHi ++ aLo) (bHi ++ bLo)).extractLsb' 128 128) ::
       .v128 ((vpermd256 (aHi ++ aLo) (bHi ++ bLo)).extractLsb' 0 128) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 121 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det2 (by rfl) hIns (fun _ h => h) hCont

private theorem raw_step_123 {aLo aHi bLo bHi : BitVec 128}
    (hIns : envGetList env argVars = [.v128 aLo, .v128 aHi, .v128 bLo, .v128 bHi])
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest
      (.bool (((~~~(aHi ++ aLo)) &&& (bHi ++ bLo)) == 0#256) ::
       .bool (((aHi ++ aLo) &&& (bHi ++ bLo)) == 0#256) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.isaRaw 123 argVars) :: rest) env regs k) Q x86BufRaw :=
  buf_step_isaRaw_det2 (by rfl) hIns (fun _ h => h) hCont

end RawSteppers

private theorem packed_padd_b8_comm (a b : BitVec 128) :
    X86.computePackedInt (.padd .b8) a b = X86.computePackedInt (.padd .b8) b a := by
  apply eq_of_xmmLane_eq (w := 8) (by decide) (by decide)
  intro i hi
  simp only [X86.computePackedInt, X86.SseElemSize.bits, X86.SseElemSize.lanes,
    xmmLane_packLanes (w := 8) (n := 16) (by decide) hi (by omega)]
  exact BitVec.add_comm _ _

private theorem packed_pcmpeq_b8_comm (a b : BitVec 128) :
    X86.computePackedInt (.pcmpeq .b8) a b = X86.computePackedInt (.pcmpeq .b8) b a := by
  apply eq_of_xmmLane_eq (w := 8) (by decide) (by decide)
  intro i hi
  simp only [X86.computePackedInt, X86.SseElemSize.bits, X86.SseElemSize.lanes,
    xmmLane_packLanes (w := 8) (n := 16) (by decide) hi (by omega)]
  by_cases h : X86.xmmLane a 8 i = X86.xmmLane b 8 i
  · simp [h]
  · simp [h, Ne.symm h]

private theorem blendps_imm_mask4 (a b : BitVec 128) (imm1 imm2 : BitVec 8)
    (h : imm1 &&& 0x0F#8 = imm2 &&& 0x0F#8) :
    X86.computeBlendImm128 .blendps a b imm1 = X86.computeBlendImm128 .blendps a b imm2 := by
  apply eq_of_xmmLane_eq (w := 32) (by decide) (by decide)
  intro i hi
  simp only [X86.computeBlendImm128, xmmLane_packLanes (w := 32) (n := 4) (by decide) hi (by omega)]
  have hb : imm1.getLsbD i = imm2.getLsbD i := by
    have hEq := congrArg (fun x => x.getLsbD i) h
    have hi4 : i < 4 := hi
    have hMask : (0x0F#8).getLsbD i = true := by
      match i, hi4 with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    simpa [BitVec.getLsbD_and, hMask] using hEq
  rw [hb]

/-! ## 3. Phase 3: Exit Blocks (`B94..B104`), Duff Tail (`B72..B93`), and `B6` -/

private theorem leBytes16_word16_pair (p0 p1 : BitVec 8) :
    AsmCore.leBytes16 (AsmCore.word16OfBytesLE [p0, p1] 0) = [p0, p1] := by
  simp only [AsmCore.leBytes16, AsmCore.word16OfBytesLE, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [hi]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append]; simp [show ¬(8 + i < 8) by omega]

private theorem leBytes64_append32 (lo hi : BitVec 32) :
    AsmCore.leBytes64 (hi ++ lo) = AsmCore.leBytes32 lo ++ AsmCore.leBytes32 hi := by
  simp only [AsmCore.leBytes64, AsmCore.leBytes32, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi'
     simp only [BitVec.getLsbD_extractLsb', hi', decide_true, Bool.true_and, Nat.zero_add]
     rw [BitVec.getLsbD_append]
     split
     · first | rfl | omega
     · first | omega | (congr 1; omega))

private theorem bvInsertBits_32_32_eq (lo hi : BitVec 32) :
    bvInsertBits W.w32.bits W.w32.bits (lo.zeroExtend 64) (hi.zeroExtend 64) =
    (hi ++ lo) := by
  dsimp only [bvInsertBits, W.bits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  have hM1 : BitVec.ofNat 64 (2 ^ 32 - 1) = 0x00000000FFFFFFFF#64 := by decide
  have hM2 : ~~~(BitVec.ofNat 64 (2 ^ 32 - 1) <<< 32) = 0x00000000FFFFFFFF#64 := by decide
  rw [hM2, hM1]
  have hLoMask : ∀ k < 64, (0x00000000FFFFFFFF#64).getLsbD k = decide (k < 32) := by
    intro k hk; revert k; decide
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    hLoMask i hi', hi']
  by_cases h32 : i < 32
  · simp [h32]
  · have hSub : i - 32 < 64 := by omega
    have hSub32 : i - 32 < 32 := by omega
    simp [h32, hLoMask (i - 32) hSub, hSub, hSub32]

local macro "b_enter" : tactic =>
  `(tactic| (buf_enter
             try dsimp only [ProofLib.V4.L2.Fact.resolveAlias, ProofLib.V4.L2.Fact.resolveAliasAux,
               ProofLib.V4.L2.cmpPredInvert, List.reverse, List.reverseAux,
               List.map, Nat.reduceAdd]))

local macro "b_mem" : tactic =>
  `(tactic| try dsimp only [workMem, List.cons_append, List.nil_append])

private theorem bv64_add_ofNat_1 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 n + 1#64 = a + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv64_add_ofNat_add (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem bv64_sub_ofNat_1 {n : Nat} (h0 : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : BitVec.ofNat 64 (n - 1) + 1#64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64), Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : n - 1 + 1 < 2 ^ 64)]
    omega
  rw [← h1, BitVec.add_assoc, show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 from rfl,
    BitVec.add_zero]

private theorem bv64_ofNat_ne_zero {n : Nat} (h0 : 0 < n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  have h0n : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

private theorem trunc_zext {m n : Nat} (h : m ≤ n) (x : BitVec m) :
    (x.zeroExtend n).truncate m = x := by
  simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le x h]

private theorem b_if_true {c : Prop} [Decidable c] {a b : Prop} (h : c) (ha : a) :
    (if c then a else b) := by
  split
  · exact ha
  · contradiction

private theorem b_if_false {c : Prop} [Decidable c] {a b : Prop} (h : ¬c) (hb : b) :
    (if c then a else b) := by
  split
  · contradiction
  · exact hb

private theorem b_ite_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem b_ite_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem trunc8_trunc32_zext64 (x : BitVec 8) :
    ((x.zeroExtend 64).truncate 32).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

private theorem trunc8_bvInsertBits_0_8 (a b : BitVec 8) :
    (((bvInsertBits 0 8 (a.zeroExtend 64) (b.zeroExtend 64)).truncate 32).zeroExtend 64).truncate 8 = b := by
  dsimp only [bvInsertBits]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hM1 : BitVec.ofNat 64 (2 ^ 8 - 1) = 0x00000000000000ff#64 := by decide
  have hM2 : ~~~(BitVec.ofNat 64 (2 ^ 8 - 1) <<< 0) = 0xffffffffffffff00#64 := by decide
  rw [hM2, hM1]
  have h2 : (255#8 : BitVec 8).getLsbD i = true := by revert i hi; decide
  simp [BitVec.truncate_eq_setWidth, hi]
  intro _; exact h2

private theorem trunc32_zext64_beq_254 (x : BitVec 8) :
    ((x.zeroExtend 64).truncate 32 == BitVec.truncate 32 254#64) = true ↔ x = 254#8 := by
  rw [beq_iff_eq]; constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h; have hx := x.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)] at this
    exact this
  · intro h; subst h; rfl

private theorem trunc32_zext64_beq_255 (x : BitVec 8) :
    ((x.zeroExtend 64).truncate 32 == BitVec.truncate 32 255#64) = true ↔ x = 255#8 := by
  rw [beq_iff_eq]; constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h; have hx := x.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32)] at this
    exact this
  · intro h; subst h; rfl

private theorem zext32_eq_iff (x c : BitVec 8) :
    x.zeroExtend 32 = c.zeroExtend 32 ↔ x = c := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    have hx := x.isLt; have hc := c.isLt
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)] at this
    exact this
  · intro h; subst h; rfl

private theorem zext32_beq_254 (x : BitVec 8) :
    (x.zeroExtend 32 == BitVec.truncate 32 254#64) = true ↔ x = 254#8 := by
  rw [beq_iff_eq]; exact zext32_eq_iff x 254#8

private theorem zext32_beq_255 (x : BitVec 8) :
    (x.zeroExtend 32 == BitVec.truncate 32 255#64) = true ↔ x = 255#8 := by
  rw [beq_iff_eq]; exact zext32_eq_iff x 255#8

private theorem gt253_iff (x : BitVec 8) : (253#8).ult x = true ↔ 254 ≤ x.toNat := by
  simp [BitVec.ult]; omega

private theorem state_update_ok (statePad : List (BitVec 8)) (hPad : statePad.length = 3)
    (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8) :
    let s0 := base64StateBytes 0#32 0#32 0#8 statePad
    let s1 := updateBytes s0 0 (AsmCore.leBytes64 (flagsAfter ++ bytesAfter))
    let s2 := updateBytes s1 8 [carryAfter]
    let s3 := updateBytes s2 11 [statePad.getD 2 0#8]
    let s4 := updateBytes s3 9 (AsmCore.leBytes16 (AsmCore.word16OfBytesLE [statePad.getD 0 0#8, statePad.getD 1 0#8] 0))
    s4 = base64StateBytes bytesAfter flagsAfter carryAfter statePad := by
  rcases statePad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> try simp at hPad
  dsimp only
  rw [leBytes64_append32]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    leBytes16_word16_pair, base64StateBytes, updateBytes, AsmCore.leBytes32,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take, List.drop]

private theorem state_update_err (statePad : List (BitVec 8)) (hPad : statePad.length = 3)
    (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8) :
    let s0 := base64StateBytes 0#32 0#32 0#8 statePad
    let s1 := updateBytes s0 0 (AsmCore.leBytes32 bytesAfter)
    let s2 := updateBytes s1 8 [carryAfter]
    let s3 := updateBytes s2 11 [statePad.getD 2 0#8]
    let s4 := updateBytes s3 9 (AsmCore.leBytes16 (AsmCore.word16OfBytesLE [statePad.getD 0 0#8, statePad.getD 1 0#8] 0))
    let s5 := updateBytes s4 4 (AsmCore.leBytes32 (flagsAfter ||| 0x00000400#32))
    s5 = base64StateBytes bytesAfter (flagsAfter ||| 0x00000400#32) carryAfter statePad := by
  rcases statePad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> try simp at hPad
  dsimp only
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    leBytes16_word16_pair, base64StateBytes, updateBytes, AsmCore.leBytes32,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    List.take, List.drop]

private theorem updateBytes_len12 {bs : List (BitVec 8)} {off : Nat} {w : MemW} {v : Val}
    (h : bs.length = 12) (ho : off + w.bytes ≤ 12) :
    (updateBytes bs off (Val.encodeLE w v)).length = 12 := by
  rw [updateBytes_encodeLE_length _ _ _ _ (by omega), h]

private theorem step_exit_B103
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (ret64 : BitVec 64) (bytesAfter flagsAfter : BitVec 32) (carryAfter : BitVec 8)
    (outOff : Nat)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hDec : match decode srcBytes with
      | some decoded =>
          ret64.truncate 32 = 1#32 ∧ bytesAfter = 0#32 ∧
          outBs.take decoded.length = decoded ∧ outOff = decoded.length
      | none => ret64.truncate 32 = 0#32 ∨ bytesAfter ≠ 0#32) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      103
      [.int .w64 ret64, .int .w64 outPtr, .int .w64 outlenPtr, .int .w64 (outPtr + BitVec.ofNat 64 outOff)]
      (initRegs avx2DecPlan)
      ([ .init statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter statePad)
       , .init outPtr .full outBs
       , .init outlenPtr .full (AsmCore.leBytes64 outlenInit)
       , .init (ab 0 + 124#64) .full [statePad.getD 0 0#8, statePad.getD 1 0#8]
       , .init (ab 0 + 126#64) .full [statePad.getD 2 0#8]
       , .init srcPtr .discarded srcBytes ] ++ roMem pl)
      x86BufRaw := by
  b_enter
  buf_pure
  b_enter
  buf_pure
  buf_store 2
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_zero outlenPtr (AsmCore.leBytes64 outlenInit) .w64 _ (by simp) (by simp))
  b_mem
  buf_pure
  have hSub : (outPtr + BitVec.ofNat 64 outOff) - outPtr = BitVec.ofNat 64 outOff := by bv_omega
  have hUpd : updateBytes (AsmCore.leBytes64 outlenInit) 0
      (Val.encodeLE .w64 (.int .w64 ((outPtr + BitVec.ofNat 64 outOff) - outPtr))) =
      AsmCore.leBytes64 (BitVec.ofNat 64 outOff) := by
    rw [hSub, val_encodeLE_w64]
    simp [updateBytes]
  refine ⟨bytesAfter, flagsAfter, carryAfter, statePad, outBs, BitVec.ofNat 64 outOff,
    [statePad.getD 0 0#8, statePad.getD 1 0#8], [statePad.getD 2 0#8],
    hPad, rfl, rfl, ?_, ?_⟩
  · rw [hUpd]; rfl
  · cases hD : decode srcBytes with
    | some decoded =>
        rw [hD] at hDec
        rcases hDec with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, hOutLen, h3, by rw [h4]⟩
    | none =>
        rw [hD] at hDec
        exact ⟨hDec, hOutLen⟩

private theorem step_exit_B99
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 bytes64 carry64 : BitVec 64) (outOff : Nat)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hDec : match decode srcBytes with
      | some decoded =>
          bytes64.truncate 32 = 0#32 ∧ outBs.take decoded.length = decoded ∧ outOff = decoded.length
      | none => bytes64.truncate 32 ≠ 0#32) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      99
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 bytes64, .int .w64 (ab 0 + 168#64)
      , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hStateLen : (base64StateBytes 0#32 0#32 0#8 statePad).length = 12 := by
    simp [base64StateBytes, hPad]
  b_mem
  b_enter
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_zero statePtr _ .w64 _ (by rw [hStateLen]; omega) (by rw [hStateLen]; decide))
  b_mem
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 8 .w8 _
        (by rw [updateBytes_len12 hStateLen (by decide)]; omega)
        (by rw [updateBytes_len12 hStateLen (by decide)]; decide))
  b_mem
  buf_load 4
  · exact buf_read_at_of_eq (by bv_omega)
      (BufCell.read_init_zero (ab 0 + 126#64) .full _ .w8 (by simp) (by simp [MemW.bytes]))
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 11 .w8 _
        (by rw [updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)]; omega)
        (by rw [updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)]; decide))
  b_mem
  buf_load 3
  · exact buf_read_at_of_eq (by bv_omega)
      (BufCell.read_init_zero (ab 0 + 124#64) .full _ .w16 (by simp) (by simp [MemW.bytes]))
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 9 .w16 _
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)]; omega)
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)]; decide))
  b_mem
  buf_pure
  have hStateEq := state_update_ok statePad hPad (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8)
  rw [bvInsertBits_32_32_eq]
  dsimp only [Val.decodeLE, List.take, MemW.bytes, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [val_encodeLE_w64, val_encodeLE_w8, val_encodeLE_w16]
  dsimp only [List.getD] at hStateEq
  rw [hStateEq]
  exact step_exit_B103 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
    1#64 (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8) outOff hPad hOutLen
    (by
      cases hD : decode srcBytes with
      | some decoded =>
          rw [hD] at hDec
          exact ⟨rfl, hDec.1, hDec.2.1, hDec.2.2⟩
      | none =>
          rw [hD] at hDec
          exact Or.inr hDec)

private theorem step_exit_B102
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 bytes64 carry64 : BitVec 64) (outOff : Nat)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hNone : decode srcBytes = none) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      102
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 bytes64, .int .w64 (ab 0 + 168#64)
      , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hStateLen : (base64StateBytes 0#32 0#32 0#8 statePad).length = 12 := by
    simp [base64StateBytes, hPad]
  b_mem
  b_enter
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_zero statePtr _ .w32 _ (by rw [hStateLen]; omega) (by rw [hStateLen]; decide))
  b_mem
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 8 .w8 _
        (by rw [updateBytes_len12 hStateLen (by decide)]; omega)
        (by rw [updateBytes_len12 hStateLen (by decide)]; decide))
  b_mem
  buf_pure
  buf_load 4
  · exact buf_read_at_of_eq (by bv_omega)
      (BufCell.read_init_zero (ab 0 + 126#64) .full _ .w8 (by simp) (by simp [MemW.bytes]))
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 11 .w8 _
        (by rw [updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)]; omega)
        (by rw [updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)]; decide))
  b_mem
  buf_pure
  buf_load 3
  · exact buf_read_at_of_eq (by bv_omega)
      (BufCell.read_init_zero (ab 0 + 124#64) .full _ .w16 (by simp) (by simp [MemW.bytes]))
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 9 .w16 _
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)]; omega)
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)]; decide))
  b_mem
  buf_pure
  buf_store 0
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_init_at statePtr _ 4 .w32 _
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)) (by decide)]; omega)
        (by rw [updateBytes_len12 (updateBytes_len12 (updateBytes_len12 (updateBytes_len12 hStateLen (by decide)) (by decide)) (by decide)) (by decide)]; decide))
  b_mem
  buf_pure
  have hStateEq := state_update_err statePad hPad (bytes64.truncate 32) (flags64.truncate 32) (carry64.truncate 8)
  dsimp only [Val.decodeLE, List.take, MemW.bytes, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [val_encodeLE_w32, val_encodeLE_w8, val_encodeLE_w16]
  dsimp only [List.getD] at hStateEq
  rw [hStateEq]
  exact step_exit_B103 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
    0#64 (bytes64.truncate 32) (flags64.truncate 32 ||| 0x400#32) (carry64.truncate 8) outOff hPad hOutLen
    (by rw [hNone]; exact Or.inl rfl)

private theorem updateBytes_w8_prefix (bs pfx : List (BitVec 8)) (off : Nat) (b : BitVec 8)
    (hOff : off = pfx.length) (hLt : off < bs.length) (hPfx : bs.take off = pfx) :
    (updateBytes bs off [b]).length = bs.length ∧
    (updateBytes bs off [b]).take (off + 1) = pfx ++ [b] := by
  refine ⟨updateBytes_length bs [b] off (by simp; omega), ?_⟩
  simpa using updateBytes_take_prefix bs [b] pfx off 1 hOff (by simp; omega) (by simp) hPfx

private theorem list_drop_eq_cons_getD {α : Type} [Inhabited α] (xs : List α) (off : Nat)
    (h : off < xs.length) (d : α) :
    xs.drop off = xs.getD off d :: xs.drop (off + 1) := by
  rw [List.drop_eq_getElem_cons h]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem list_drop_eq_nil_of_ge {α : Type} (xs : List α) (off : Nat) (h : xs.length ≤ off) :
    xs.drop off = [] :=
  List.drop_eq_nil_iff.mpr h

private theorem step_B72_zero
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 srcPos : BitVec 64) (outOff : Nat)
    (hPad : statePad.length = 3) (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hDec : match decode srcBytes with
      | some decoded => outBs.take decoded.length = decoded ∧ outOff = decoded.length
      | none => False) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      72
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 0#64, .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPos, .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [b_ite_pos rfl]
  b_enter; buf_pure
  exact step_exit_B99 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
    flags64 0#64 carry64 outOff hPad hOutLen
    (by cases hD : decode srcBytes with
        | some decoded => rw [hD] at hDec; exact ⟨rfl, hDec.1, hDec.2⟩
        | none => rw [hD] at hDec; exact False.elim hDec)

private theorem step_duff_B85
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (pos outOff : Nat) (q2Pad : Bool) (q2 : BitVec 8)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hPosLe : pos ≤ srcBytes.length)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = if q2Pad then 0x200#32 else 0#32)
    (hCarry : q2Pad = false → carry64.truncate 8 = q2 <<< 6)
    (hEofNone : pos = srcBytes.length → decode srcBytes = none)
    (hPadEnd : pos + 1 = srcBytes.length → dec8BitTable (srcBytes.getD pos 0#8) = 254#8 →
      match decode srcBytes with
      | some decoded => outBs.take decoded.length = decoded ∧ outOff = decoded.length
      | none => False)
    (hPadTrail : pos + 1 < srcBytes.length → dec8BitTable (srcBytes.getD pos 0#8) = 254#8 →
      decode srcBytes = none)
    (hBadQ3 : pos < srcBytes.length →
      (q2Pad = true ∧ dec8BitTable (srcBytes.getD pos 0#8) ≠ 254#8) ∨
      (q2Pad = false ∧ dec8BitTable (srcBytes.getD pos 0#8) = 255#8) →
      decode srcBytes = none)
    (hCont : ∀ (_hLt : pos < srcBytes.length), q2Pad = false →
      let q3 := dec8BitTable (srcBytes.getD pos 0#8)
      q3 ≠ 254#8 → q3 ≠ 255#8 →
      outOff < outBs.length ∧
      ∀ (carry' : BitVec 64),
        BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
          (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
          72
          [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - (pos + 1)))
          , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 (pos + 1))
          , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
          , .int .w64 (outPtr + BitVec.ofNat 64 (outOff + 1)), .int .w64 carry' ]
          (initRegs avx2DecPlan)
          (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad
            (updateBytes outBs outOff [(q2 <<< 6) ||| q3]) outlenInit)
          x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      85
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - pos))
      , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 pos)
      , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  by_cases hEof : pos = srcBytes.length
  · rw [b_ite_pos (by simp [hEof])]
    b_enter; buf_pure
    exact step_exit_B99 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
      flags64 3#64 carry64 outOff hPad hOutLen (by rw [hEofNone hEof]; dsimp only; decide)
  · have hPosLt : pos < srcBytes.length := by omega
    have hNZ : BitVec.ofNat 64 (srcBytes.length - pos) ≠ 0#64 :=
      bv64_ofNat_ne_zero (by omega) (by omega)
    rw [b_ite_neg (by simp [hNZ])]
    b_enter; buf_pure
    buf_load 5
    · exact buf_read_src_w8 srcPtr srcBytes pos hSrcBound hPosLt
    buf_pure
    buf_load 6
    · exact buf_read_at_of_eq (BitVec.add_comm _ _) (buf_read_dec8 pl (srcBytes.getD pos 0#8))
    buf_pure
    have hSub : BitVec.ofNat 64 (srcBytes.length - pos) + 0xffffffffffffffff#64 =
        BitVec.ofNat 64 (srcBytes.length - (pos + 1)) := by
      have h := bv64_sub_ofNat_1 (n := srcBytes.length - pos) (by omega) (by omega)
      simpa [Nat.sub_sub] using h
    by_cases hQ3Pad : dec8BitTable (srcBytes.getD pos 0#8) = 254#8
    · -- q3 = '=' → B87 → B88 (flags |= 0x400) → B92
      rw [b_ite_neg (by simp only [bne_iff_ne, ne_eq, hQ3Pad, not_true_eq_false, not_false_eq_true])]
      b_enter; buf_pure
      have hNo800 : (flags64.truncate 32 &&& 0x800#32) = 0#32 := by
        rw [hFl]; cases q2Pad <;> decide
      rw [b_ite_neg (by simp only [bne_iff_ne, ne_eq, hNo800, not_true_eq_false, not_false_eq_true])]
      b_enter; buf_pure; b_enter; buf_pure
      rw [hSub]
      refine (Nat.eq_or_lt_of_le (show pos + 1 ≤ srcBytes.length by omega)).elim (fun hEnd => ?_) (fun hEndLt => ?_)
      · have hZ : BitVec.ofNat 64 (srcBytes.length - (pos + 1)) = 0#64 := by
          rw [show srcBytes.length - (pos + 1) = 0 by omega]
        refine b_if_true (by simp only [beq_iff_eq, hZ]) ?_
        rw [hZ]
        exact step_B72_zero pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
          _ carry64 _ outOff hPad hOutLen (hPadEnd hEnd hQ3Pad)
      · have hNZ' : BitVec.ofNat 64 (srcBytes.length - (pos + 1)) ≠ 0#64 :=
          bv64_ofNat_ne_zero (by omega) (by omega)
        refine b_if_false (by simp only [beq_iff_eq, hNZ', not_false_eq_true]) ?_
        b_enter; buf_pure
        have hHas400 : (flags64.truncate 32 ||| 0x400#32) &&& 0x400#32 ≠ 0#32 := by
          rw [hFl]; cases q2Pad <;> decide
        refine b_if_false (by simp only [beq_iff_eq, hHas400, not_false_eq_true]) ?_
        b_enter; buf_pure
        exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
          _ 0#64 carry64 outOff hPad hOutLen (hPadTrail hEndLt hQ3Pad)
    · -- q3 ≠ '=' → B89
      rw [b_ite_pos (by simp only [bne_iff_ne, ne_eq, hQ3Pad, not_false_eq_true])]
      b_enter; buf_pure
      cases q2Pad with
      | true =>
          have hHas200 : (flags64.truncate 32 &&& 0x200#32) ≠ 0#32 := by rw [hFl]; decide
          rw [b_ite_pos (by simp only [bne_iff_ne, ne_eq, hHas200, not_false_eq_true])]
          exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
            flags64 3#64 carry64 outOff hPad hOutLen (hBadQ3 hPosLt (Or.inl ⟨rfl, hQ3Pad⟩))
      | false =>
          have hFl0 : flags64.truncate 32 = 0#32 := hFl
          have hNo200 : (flags64.truncate 32 &&& 0x200#32) = 0#32 := by rw [hFl0]; rfl
          rw [b_ite_neg (by simp only [bne_iff_ne, ne_eq, hNo200, not_true_eq_false, not_false_eq_true])]
          b_enter; buf_pure
          by_cases hQ3Bad : dec8BitTable (srcBytes.getD pos 0#8) = 255#8
          · rw [b_ite_pos (by simp only [beq_iff_eq, hQ3Bad])]
            exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
              flags64 3#64 carry64 outOff hPad hOutLen (hBadQ3 hPosLt (Or.inr ⟨rfl, hQ3Bad⟩))
          · rw [b_ite_neg (by simp only [beq_iff_eq, hQ3Bad, not_false_eq_true])]
            have ⟨hOut2Lt, hRec⟩ := hCont hPosLt rfl hQ3Pad hQ3Bad
            have hCar := hCarry rfl
            b_enter; buf_pure
            buf_store 1
            · exact BufCell.write_init_at outPtr outBs outOff .w8 _ hOutBound (by simp [MemW.bytes]; omega)
            b_mem; buf_pure
            have hEnc : Val.encodeLE .w8 (.int .w8 (dec8BitTable (srcBytes.getD pos 0#8) ||| carry64.truncate 8)) =
                [(q2 <<< 6) ||| dec8BitTable (srcBytes.getD pos 0#8)] := by
              rw [val_encodeLE_w8, hCar, BitVec.or_comm]
            have hSrc1 : srcPtr + BitVec.ofNat 64 pos + 1#64 = srcPtr + BitVec.ofNat 64 (pos + 1) :=
              bv64_add_ofNat_1 srcPtr pos
            have hOut1 : outPtr + BitVec.ofNat 64 outOff + 1#64 = outPtr + BitVec.ofNat 64 (outOff + 1) :=
              bv64_add_ofNat_1 outPtr outOff
            b_enter; buf_pure
            rw [hSub, hEnc, hSrc1, hOut1]
            refine (Nat.eq_or_lt_of_le (show pos + 1 ≤ srcBytes.length by omega)).elim (fun hEnd => ?_) (fun hEndLt => ?_)
            · have hZ : BitVec.ofNat 64 (srcBytes.length - (pos + 1)) = 0#64 := by
                rw [show srcBytes.length - (pos + 1) = 0 by omega]
              refine b_if_true (by simp only [beq_iff_eq, hZ]) ?_
              exact hRec _
            · have hNZ' : BitVec.ofNat 64 (srcBytes.length - (pos + 1)) ≠ 0#64 :=
                bv64_ofNat_ne_zero (by omega) (by omega)
              refine b_if_false (by simp only [beq_iff_eq, hNZ', not_false_eq_true]) ?_
              b_enter; buf_pure
              have hNo400 : (flags64.truncate 32 &&& 0x400#32) = 0#32 := by rw [hFl0]; rfl
              refine b_if_true (by simp only [beq_iff_eq, hNo400]) ?_
              exact hRec _

private theorem step_duff_B78
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (pos outOff : Nat) (q1 : BitVec 8)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hPosLe : pos ≤ srcBytes.length)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hCarry : carry64.truncate 8 = q1 <<< 4)
    (hEofNone : pos = srcBytes.length → decode srcBytes = none)
    (hBadQ2 : pos < srcBytes.length → dec8BitTable (srcBytes.getD pos 0#8) = 255#8 → decode srcBytes = none)
    (hEof3None : pos + 1 = srcBytes.length → dec8BitTable (srcBytes.getD pos 0#8) ≠ 255#8 → decode srcBytes = none)
    (hPadEnd2 : pos + 2 = srcBytes.length →
      dec8BitTable (srcBytes.getD pos 0#8) = 254#8 →
      dec8BitTable (srcBytes.getD (pos + 1) 0#8) = 254#8 →
      match decode srcBytes with
      | some decoded => outBs.take decoded.length = decoded ∧ outOff = decoded.length
      | none => False)
    (hPadEnd1 : pos + 2 = srcBytes.length →
      let q2 := dec8BitTable (srcBytes.getD pos 0#8)
      q2 ≠ 254#8 → q2 ≠ 255#8 →
      dec8BitTable (srcBytes.getD (pos + 1) 0#8) = 254#8 →
      outOff < outBs.length ∧
      match decode srcBytes with
      | some decoded =>
          (updateBytes outBs outOff [(q1 <<< 4) ||| (q2 >>> 2)]).take decoded.length = decoded ∧
          outOff + 1 = decoded.length
      | none => False)
    (hPadTrail : pos + 2 < srcBytes.length →
      dec8BitTable (srcBytes.getD pos 0#8) ≠ 255#8 →
      dec8BitTable (srcBytes.getD (pos + 1) 0#8) = 254#8 →
      decode srcBytes = none)
    (hBadQ3 : pos + 1 < srcBytes.length →
      let q2 := dec8BitTable (srcBytes.getD pos 0#8)
      let q3 := dec8BitTable (srcBytes.getD (pos + 1) 0#8)
      (q2 = 254#8 ∧ q3 ≠ 254#8) ∨ (q2 ≠ 254#8 ∧ q2 ≠ 255#8 ∧ q3 = 255#8) →
      decode srcBytes = none)
    (hOut1Lt : pos < srcBytes.length →
      dec8BitTable (srcBytes.getD pos 0#8) ≠ 254#8 →
      dec8BitTable (srcBytes.getD pos 0#8) ≠ 255#8 →
      outOff < outBs.length)
    (hCont : ∀ (_hLt : pos + 1 < srcBytes.length),
      let q2 := dec8BitTable (srcBytes.getD pos 0#8)
      let q3 := dec8BitTable (srcBytes.getD (pos + 1) 0#8)
      q2 ≠ 254#8 → q2 ≠ 255#8 → q3 ≠ 254#8 → q3 ≠ 255#8 →
      outOff + 1 < outBs.length ∧
      ∀ (carry' : BitVec 64),
        BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
          (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
          72
          [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - (pos + 2)))
          , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 (pos + 2))
          , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
          , .int .w64 (outPtr + BitVec.ofNat 64 (outOff + 2)), .int .w64 carry' ]
          (initRegs avx2DecPlan)
          (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad
            (updateBytes (updateBytes outBs outOff [(q1 <<< 4) ||| (q2 >>> 2)]) (outOff + 1) [(q2 <<< 6) ||| q3]) outlenInit)
          x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      78
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - pos))
      , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 pos)
      , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  by_cases hEof : pos = srcBytes.length
  · rw [b_ite_pos (by simp [hEof])]
    b_enter; buf_pure
    exact step_exit_B99 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
      flags64 2#64 carry64 outOff hPad hOutLen (by rw [hEofNone hEof]; dsimp only; decide)
  · have hPosLt : pos < srcBytes.length := by omega
    have hNZ : BitVec.ofNat 64 (srcBytes.length - pos) ≠ 0#64 :=
      bv64_ofNat_ne_zero (by omega) (by omega)
    rw [b_ite_neg (by simp [hNZ])]
    b_enter; buf_pure
    buf_load 5
    · exact buf_read_src_w8 srcPtr srcBytes pos hSrcBound hPosLt
    buf_pure
    buf_load 6
    · exact buf_read_at_of_eq (BitVec.add_comm _ _) (buf_read_dec8 pl (srcBytes.getD pos 0#8))
    buf_pure
    have hSub : BitVec.ofNat 64 (srcBytes.length - pos) + 0xffffffffffffffff#64 =
        BitVec.ofNat 64 (srcBytes.length - (pos + 1)) := by
      have h := bv64_sub_ofNat_1 (n := srcBytes.length - pos) (by omega) (by omega)
      simpa [Nat.sub_sub] using h
    have hSrc1 : srcPtr + BitVec.ofNat 64 pos + 1#64 = srcPtr + BitVec.ofNat 64 (pos + 1) :=
      bv64_add_ofNat_1 srcPtr pos
    by_cases hQ2Pad : dec8BitTable (srcBytes.getD pos 0#8) = 254#8
    · rw [b_ite_pos ((zext32_beq_254 _).mpr hQ2Pad)]
      b_enter; buf_pure
      have hNo800 : (flags64.truncate 32 &&& 0x800#32) = 0#32 := by rw [hFl]; rfl
      rw [b_ite_neg (by simp only [bne_iff_ne, ne_eq, hNo800, not_true_eq_false, not_false_eq_true])]
      b_enter; buf_pure; b_enter; buf_pure
      rw [hSub, hSrc1]
      exact step_duff_B85 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
        _ carry64 (pos + 1) outOff true 0#8 hSrcLt hPad (by omega) hOutLen
        (by rw [trunc_zext (by decide), hFl]; rfl) (fun h => by cases h)
        (fun hE => hEof3None hE (by rw [hQ2Pad]; decide))
        (fun hE h3 => hPadEnd2 hE hQ2Pad h3)
        (fun hT h3 => hPadTrail hT (by rw [hQ2Pad]; decide) h3)
        (fun hLt hCase => by
          rcases hCase with ⟨_, h3⟩ | ⟨hF, _⟩
          · exact hBadQ3 hLt (Or.inl ⟨hQ2Pad, h3⟩)
          · cases hF)
        (fun _ hF => by cases hF)
    · rw [b_ite_neg (by rw [zext32_beq_254]; exact hQ2Pad)]
      b_enter; buf_pure
      by_cases hQ2Bad : dec8BitTable (srcBytes.getD pos 0#8) = 255#8
      · refine b_if_true ((trunc32_zext64_beq_255 _).mpr hQ2Bad) ?_
        exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
          flags64 2#64 carry64 outOff hPad hOutLen (hBadQ2 hPosLt hQ2Bad)
      · refine b_if_false (by rw [trunc32_zext64_beq_255]; exact hQ2Bad) ?_
        have hOut1Lt' := hOut1Lt hPosLt hQ2Pad hQ2Bad
        b_enter; buf_pure
        buf_store 1
        · exact BufCell.write_init_at outPtr outBs outOff .w8 _ hOutBound (by simp [MemW.bytes]; omega)
        b_mem; buf_pure
        have hEnc : Val.encodeLE .w8 (.int .w8
            ((((dec8BitTable (srcBytes.getD pos 0#8)).zeroExtend 64).truncate 32).truncate 8 >>> 2 ||| carry64.truncate 8)) =
            [(q1 <<< 4) ||| (dec8BitTable (srcBytes.getD pos 0#8) >>> 2)] := by
          rw [val_encodeLE_w8, trunc8_trunc32_zext64, hCarry, BitVec.or_comm]
        have hOut1 : outPtr + BitVec.ofNat 64 outOff + 1#64 = outPtr + BitVec.ofNat 64 (outOff + 1) :=
          bv64_add_ofNat_1 outPtr outOff
        have hBs1Len : (updateBytes outBs outOff [(q1 <<< 4) ||| (dec8BitTable (srcBytes.getD pos 0#8) >>> 2)]).length =
            decodedBufCap srcBytes.length := by
          rw [updateBytes_length _ _ _ (by simp; omega), hOutLen]
        b_enter; buf_pure
        rw [hEnc, hSub, hSrc1, hOut1]
        exact step_duff_B85 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad
          (updateBytes outBs outOff [(q1 <<< 4) ||| (dec8BitTable (srcBytes.getD pos 0#8) >>> 2)]) outlenInit
          flags64 _ (pos + 1) (outOff + 1) false (dec8BitTable (srcBytes.getD pos 0#8))
          hSrcLt hPad (by omega) hBs1Len hFl
          (fun _ => trunc8_bvInsertBits_0_8 _ _)
          (fun hE => hEof3None hE hQ2Bad)
          (fun hE h3 => (hPadEnd1 hE hQ2Pad hQ2Bad h3).2)
          (fun hT h3 => hPadTrail hT hQ2Bad h3)
          (fun hLt hCase => by
            rcases hCase with ⟨hF, _⟩ | ⟨_, h3⟩
            · cases hF
            · exact hBadQ3 hLt (Or.inr ⟨hQ2Pad, hQ2Bad, h3⟩))
          (fun hLt _ h3p h3b => by
            have ⟨hLt2, hR⟩ := hCont hLt hQ2Pad hQ2Bad h3p h3b
            exact ⟨by rw [updateBytes_length _ _ _ (by simp; omega)]; exact hLt2, hR⟩)

private theorem step_duff_B75
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (pos outOff : Nat) (q0 : BitVec 8)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hPosLe : pos ≤ srcBytes.length)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (_hFl : flags64.truncate 32 = 0#32)
    (hCarry : carry64.truncate 8 = q0 <<< 2)
    (hEofNone : pos = srcBytes.length → decode srcBytes = none)
    (hBadQ1 : pos < srcBytes.length → 254 ≤ (dec8BitTable (srcBytes.getD pos 0#8)).toNat → decode srcBytes = none)
    (hCont : ∀ (_hLt : pos < srcBytes.length),
      let q1 := dec8BitTable (srcBytes.getD pos 0#8)
      ¬(254 ≤ q1.toNat) →
      outOff < outBs.length ∧
      ∀ (carry' : BitVec 64), carry'.truncate 8 = q1 <<< 4 →
        BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
          (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
          78
          [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - (pos + 1)))
          , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 (pos + 1))
          , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
          , .int .w64 (outPtr + BitVec.ofNat 64 (outOff + 1)), .int .w64 carry' ]
          (initRegs avx2DecPlan)
          (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad
            (updateBytes outBs outOff [(q0 <<< 2) ||| (q1 >>> 4)]) outlenInit)
          x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      75
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - pos))
      , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 pos)
      , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
      , .int .w64 (outPtr + BitVec.ofNat 64 outOff), .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  by_cases hEof : pos = srcBytes.length
  · rw [b_ite_pos (by simp [hEof])]
    b_enter; buf_pure
    exact step_exit_B99 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
      flags64 1#64 carry64 outOff hPad hOutLen (by rw [hEofNone hEof]; dsimp only; decide)
  · have hPosLt : pos < srcBytes.length := by omega
    have hNZ : BitVec.ofNat 64 (srcBytes.length - pos) ≠ 0#64 :=
      bv64_ofNat_ne_zero (by omega) (by omega)
    rw [b_ite_neg (by simp [hNZ])]
    b_enter; buf_pure
    buf_load 5
    · exact buf_read_src_w8 srcPtr srcBytes pos hSrcBound hPosLt
    buf_pure
    buf_load 6
    · exact buf_read_at_of_eq (BitVec.add_comm _ _) (buf_read_dec8 pl (srcBytes.getD pos 0#8))
    buf_pure
    by_cases hQ1Bad : 254 ≤ (dec8BitTable (srcBytes.getD pos 0#8)).toNat
    · rw [b_ite_pos ((gt253_iff _).mpr hQ1Bad)]
      b_enter; buf_pure
      exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
        flags64 1#64 carry64 outOff hPad hOutLen (hBadQ1 hPosLt hQ1Bad)
    · rw [b_ite_neg (by rw [gt253_iff]; exact hQ1Bad)]
      have ⟨hOut0Lt, hRec⟩ := hCont hPosLt hQ1Bad
      b_enter; buf_pure
      buf_store 1
      · exact BufCell.write_init_at outPtr outBs outOff .w8 _ hOutBound (by simp [MemW.bytes]; omega)
      b_mem; buf_pure
      have hEnc : Val.encodeLE .w8 (.int .w8
          ((((dec8BitTable (srcBytes.getD pos 0#8)).zeroExtend 64).truncate 32).truncate 8 >>> 4 ||| carry64.truncate 8)) =
          [(q0 <<< 2) ||| (dec8BitTable (srcBytes.getD pos 0#8) >>> 4)] := by
        rw [val_encodeLE_w8, trunc8_trunc32_zext64, hCarry, BitVec.or_comm]
      have hSub : BitVec.ofNat 64 (srcBytes.length - pos) + 0xffffffffffffffff#64 =
          BitVec.ofNat 64 (srcBytes.length - (pos + 1)) := by
        have h := bv64_sub_ofNat_1 (n := srcBytes.length - pos) (by omega) (by omega)
        simpa [Nat.sub_sub] using h
      have hSrc1 : srcPtr + BitVec.ofNat 64 pos + 1#64 = srcPtr + BitVec.ofNat 64 (pos + 1) :=
        bv64_add_ofNat_1 srcPtr pos
      have hOut1 : outPtr + BitVec.ofNat 64 outOff + 1#64 = outPtr + BitVec.ofNat 64 (outOff + 1) :=
        bv64_add_ofNat_1 outPtr outOff
      rw [hEnc, hSub, hSrc1, hOut1]
      exact hRec _ (trunc8_bvInsertBits_0_8 _ _)

private theorem duffDecode_bad_c0 (c0 : BitVec 8) (tl : List (BitVec 8))
    (h0 : 254 ≤ (dec8BitTable c0).toNat) : (duffDecode (c0 :: tl)).1 = false := by
  rcases tl with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp [duffDecode, h0]

private theorem duffDecode_bad_c1 (c0 c1 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : 254 ≤ (dec8BitTable c1).toNat) :
    (duffDecode (c0 :: c1 :: tl)).1 = false := by
  rcases tl with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [duffDecode, h0, h1]

private theorem duffDecode_len_ge_1 (c0 c1 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat) :
    1 ≤ (duffDecode (c0 :: c1 :: tl)).2.2.length := by
  rcases tl with _ | ⟨c2, _ | ⟨c3, rest⟩⟩
  · simp [duffDecode, h0, h1]
  · simp only [duffDecode, h0, h1, ↓reduceIte]
    split
    · simp
    · split <;> simp
  · simp only [duffDecode, h0, h1, ↓reduceIte]
    split
    · simp
    · split
      · split <;> simp
      · split
        · simp
        · split <;> simp

private theorem duffDecode_two_nz (c0 c1 : BitVec 8)
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat) :
    (duffDecode [c0, c1]).2.1 ≠ 0#32 := by
  simp [duffDecode, h0, h1]

private theorem duffDecode_bad_c2 (c0 c1 c2 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2 : dec8BitTable c2 = 255#8) :
    (duffDecode (c0 :: c1 :: c2 :: tl)).1 = false := by
  rcases tl with _ | ⟨_, _⟩ <;> simp [duffDecode, h0, h1, h2]

private theorem duffDecode_three_nz (c0 c1 c2 : BitVec 8)
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2b : dec8BitTable c2 ≠ 255#8) :
    (duffDecode [c0, c1, c2]).2.1 ≠ 0#32 := by
  simp only [duffDecode, h0, h1, beq_iff_eq, h2b, ↓reduceIte]
  split <;> (dsimp only; decide)

private theorem duffDecode_len_ge_2 (c0 c1 c2 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2p : dec8BitTable c2 ≠ 254#8) (h2b : dec8BitTable c2 ≠ 255#8) :
    2 ≤ (duffDecode (c0 :: c1 :: c2 :: tl)).2.2.length := by
  rcases tl with _ | ⟨c3, rest⟩
  · simp [duffDecode, h0, h1, h2p, h2b]
  · simp only [duffDecode, h0, h1, beq_iff_eq, h2p, h2b, ↓reduceIte]
    split
    · simp
    · split <;> simp

private theorem duffDecode_pad2_eq (c0 c1 c2 c3 : BitVec 8)
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2p : dec8BitTable c2 = 254#8) (h3p : dec8BitTable c3 = 254#8) :
    duffDecode [c0, c1, c2, c3] = (true, 0#32, [(dec8BitTable c0 <<< 2) ||| (dec8BitTable c1 >>> 4)]) := by
  simp [duffDecode, h0, h1, h2p, h3p]

private theorem duffDecode_pad1_eq (c0 c1 c2 c3 : BitVec 8)
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2p : dec8BitTable c2 ≠ 254#8) (h2b : dec8BitTable c2 ≠ 255#8)
    (h3p : dec8BitTable c3 = 254#8) :
    duffDecode [c0, c1, c2, c3] =
      (true, 0#32, [(dec8BitTable c0 <<< 2) ||| (dec8BitTable c1 >>> 4),
                    (dec8BitTable c1 <<< 4) ||| (dec8BitTable c2 >>> 2)]) := by
  simp [duffDecode, h0, h1, h2p, h2b, h3p]

private theorem duffDecode_pad_trail (c0 c1 c2 c3 : BitVec 8) (tl : List (BitVec 8))
    (hne : tl.isEmpty = false)
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2b : dec8BitTable c2 ≠ 255#8) (h3p : dec8BitTable c3 = 254#8) :
    (duffDecode (c0 :: c1 :: c2 :: c3 :: tl)).1 = false := by
  simp only [duffDecode, h0, h1, beq_iff_eq, h2b, h3p, ↓reduceIte, hne]
  split <;> simp

private theorem duffDecode_bad_c3 (c0 c1 c2 c3 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (hCase : (dec8BitTable c2 = 254#8 ∧ dec8BitTable c3 ≠ 254#8) ∨
      (dec8BitTable c2 ≠ 254#8 ∧ dec8BitTable c2 ≠ 255#8 ∧ dec8BitTable c3 = 255#8)) :
    (duffDecode (c0 :: c1 :: c2 :: c3 :: tl)).1 = false := by
  rcases hCase with ⟨h2p, h3np⟩ | ⟨h2np, h2nb, h3b⟩
  · simp [duffDecode, h0, h1, h2p, h3np]
  · simp [duffDecode, h0, h1, h2np, h2nb, h3b]

private theorem duffDecode_step4 (c0 c1 c2 c3 : BitVec 8) (tl : List (BitVec 8))
    (h0 : ¬254 ≤ (dec8BitTable c0).toNat) (h1 : ¬254 ≤ (dec8BitTable c1).toNat)
    (h2p : dec8BitTable c2 ≠ 254#8) (h2b : dec8BitTable c2 ≠ 255#8)
    (h3p : dec8BitTable c3 ≠ 254#8) (h3b : dec8BitTable c3 ≠ 255#8) :
    duffDecode (c0 :: c1 :: c2 :: c3 :: tl) =
      ((duffDecode tl).1, (duffDecode tl).2.1,
       ((dec8BitTable c0 <<< 2) ||| (dec8BitTable c1 >>> 4)) ::
       ((dec8BitTable c1 <<< 4) ||| (dec8BitTable c2 >>> 2)) ::
       ((dec8BitTable c2 <<< 6) ||| dec8BitTable c3) :: (duffDecode tl).2.2) := by
  simp [duffDecode, h0, h1, h2p, h2b, h3p, h3b]

private theorem step_duff_B72
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (rem : Nat) :
    ∀ (off : Nat) (outBs outPfx : List (BitVec 8)) (flags64 carry64 : BitVec 64),
      off ≤ srcBytes.length →
      srcBytes.length - off = rem →
      outBs.length = decodedBufCap srcBytes.length →
      outBs.take outPfx.length = outPfx →
      outPfx.length + (duffDecode (srcBytes.drop off)).2.2.length ≤ decodedBufCap srcBytes.length →
      (∀ decoded, decode srcBytes = some decoded →
        decoded = outPfx ++ (duffDecode (srcBytes.drop off)).2.2 ∧
        (duffDecode (srcBytes.drop off)).1 = true ∧
        (duffDecode (srcBytes.drop off)).2.1 = 0#32) →
      (decode srcBytes = none →
        (duffDecode (srcBytes.drop off)).1 = false ∨
        (duffDecode (srcBytes.drop off)).2.1 ≠ 0#32) →
      (off < srcBytes.length → flags64.truncate 32 = 0#32) →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        72
        [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 (srcBytes.length - off))
        , .int .w64 (ab 0 + 168#64), .int .w64 (srcPtr + BitVec.ofNat 64 off)
        , .int .w64 statePtr, .int .w64 outlenPtr, .int .w64 (statePtr + 9#64)
        , .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length), .int .w64 carry64 ]
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
        x86BufRaw := by
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro off outBs outPfx flags64 carry64 hOffLe hRemEq hOutLen hPfx hCap hSome hNone hFl
    have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
    have hNoneOf : ((duffDecode (srcBytes.drop off)).1 = false ∨
        (duffDecode (srcBytes.drop off)).2.1 ≠ 0#32) → decode srcBytes = none := by
      intro hBad; cases hD : decode srcBytes with
      | none => rfl
      | some d =>
          have ⟨_, h1, h2⟩ := hSome d hD
          rcases hBad with hF | hNZ
          · rw [h1] at hF; cases hF
          · exact False.elim (hNZ h2)
    by_cases hRem0 : rem = 0
    · have hSub0 : srcBytes.length - off = 0 := by omega
      have hDrop : srcBytes.drop off = [] := list_drop_eq_nil_of_ge srcBytes off (by omega)
      rw [hSub0]
      exact step_B72_zero pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
        flags64 carry64 _ outPfx.length hPad hOutLen
        (by cases hD : decode srcBytes with
            | some decoded =>
                have ⟨hEq, _, _⟩ := hSome decoded hD
                rw [hDrop] at hEq; simp only [duffDecode, List.append_nil] at hEq
                subst hEq; exact ⟨hPfx, rfl⟩
            | none =>
                have hBad := hNone hD; rw [hDrop] at hBad; simp [duffDecode] at hBad)
    · have hOffLt0 : off < srcBytes.length := by omega
      have hFl0 : flags64.truncate 32 = 0#32 := hFl hOffLt0
      have hNZ0 : BitVec.ofNat 64 (srcBytes.length - off) ≠ 0#64 :=
        bv64_ofNat_ne_zero (by omega) (by omega)
      b_mem; b_enter; buf_pure
      rw [b_ite_neg (by simp [hNZ0])]
      b_enter; buf_pure
      buf_load 5
      · exact buf_read_src_w8 srcPtr srcBytes off hSrcBound hOffLt0
      buf_pure
      buf_load 6
      · exact buf_read_at_of_eq (BitVec.add_comm _ _) (buf_read_dec8 pl (srcBytes.getD off 0#8))
      buf_pure
      let c0 := srcBytes.getD off 0#8
      let q0 := dec8BitTable c0
      have hDr0 : srcBytes.drop off = c0 :: srcBytes.drop (off + 1) :=
        list_drop_eq_cons_getD srcBytes off hOffLt0 0#8
      by_cases hQ0Bad : 254 ≤ q0.toNat
      · refine b_if_true ((gt253_iff _).mpr hQ0Bad) ?_
        b_enter; buf_pure
        exact step_exit_B102 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
          flags64 0#64 carry64 outPfx.length hPad hOutLen
          (hNoneOf (Or.inl (by rw [hDr0]; exact duffDecode_bad_c0 c0 _ hQ0Bad)))
      · refine b_if_false (by rw [gt253_iff]; exact hQ0Bad) ?_
        b_enter; buf_pure
        have hSub1 : BitVec.ofNat 64 (srcBytes.length - off) + 0xffffffffffffffff#64 =
            BitVec.ofNat 64 (srcBytes.length - (off + 1)) := by
          have h := bv64_sub_ofNat_1 (n := srcBytes.length - off) (by omega) (by omega)
          simpa [Nat.sub_sub] using h
        have hSrc1 : srcPtr + BitVec.ofNat 64 off + 1#64 = srcPtr + BitVec.ofNat 64 (off + 1) :=
          bv64_add_ofNat_1 srcPtr off
        rw [hSub1, hSrc1]
        exact step_duff_B75 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit
          flags64 _ (off + 1) outPfx.length q0 hSrcLt hPad (by omega) hOutLen hFl0
          (trunc8_bvInsertBits_0_8 _ _)
          (fun hE1 => hNoneOf (Or.inr (by
            rw [hDr0, list_drop_eq_nil_of_ge srcBytes (off + 1) (by omega)]
            simp [duffDecode, q0, hQ0Bad])))
          (fun hLt1 hQ1Bad => hNoneOf (Or.inl (by
            rw [hDr0, list_drop_eq_cons_getD srcBytes (off + 1) hLt1 0#8]
            exact duffDecode_bad_c1 c0 _ _ hQ0Bad hQ1Bad)))
          (fun hLt1 hQ1Ok => by
            let c1 := srcBytes.getD (off + 1) 0#8
            let q1 := dec8BitTable c1
            have hDr1 : srcBytes.drop off = c0 :: c1 :: srcBytes.drop (off + 2) := by
              rw [hDr0, list_drop_eq_cons_getD srcBytes (off + 1) hLt1 0#8]
            have hOut0Lt : outPfx.length < outBs.length := by
              rw [hOutLen]; have := duffDecode_len_ge_1 c0 c1 (srcBytes.drop (off + 2)) hQ0Bad hQ1Ok
              rw [← hDr1] at this; omega
            refine ⟨hOut0Lt, fun carry1 hCar1 => ?_⟩
            let out0 := (q0 <<< 2) ||| (q1 >>> 4)
            have hBs1Spec := updateBytes_w8_prefix outBs outPfx outPfx.length out0 rfl hOut0Lt hPfx
            let outBs1 := updateBytes outBs outPfx.length [out0]
            have hBs1Len : outBs1.length = decodedBufCap srcBytes.length := by rw [hBs1Spec.1, hOutLen]
            exact step_duff_B78 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outlenInit
              flags64 carry1 (off + 2) (outPfx.length + 1) q1 hSrcLt hPad (by omega) hBs1Len hFl0 hCar1
              (fun hE2 => hNoneOf (Or.inr (by
                rw [hDr1, list_drop_eq_nil_of_ge srcBytes (off + 2) (by omega)]
                exact duffDecode_two_nz c0 c1 hQ0Bad hQ1Ok)))
              (fun hLt2 hQ2Bad => hNoneOf (Or.inl (by
                rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) hLt2 0#8]
                exact duffDecode_bad_c2 c0 c1 _ _ hQ0Bad hQ1Ok hQ2Bad)))
              (fun hE3 hQ2Not255 => hNoneOf (Or.inr (by
                rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                  list_drop_eq_nil_of_ge srcBytes (off + 3) (by omega)]
                exact duffDecode_three_nz c0 c1 _ hQ0Bad hQ1Ok hQ2Not255)))
              (fun hE4 hQ2P hQ3P => by
                have hDr3 : srcBytes.drop off = [c0, c1, srcBytes.getD (off + 2) 0#8, srcBytes.getD (off + 3) 0#8] := by
                  rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                    list_drop_eq_cons_getD srcBytes (off + 3) (by omega) 0#8,
                    list_drop_eq_nil_of_ge srcBytes (off + 4) (by omega)]
                have hDuff4 := duffDecode_pad2_eq c0 c1 _ _ hQ0Bad hQ1Ok hQ2P hQ3P
                rw [← hDr3] at hDuff4
                cases hD : decode srcBytes with
                | some decoded =>
                    have ⟨hEq, _, _⟩ := hSome decoded hD
                    rw [hDuff4] at hEq; rw [hEq]
                    exact ⟨by simpa only [List.length_append, List.length_singleton] using hBs1Spec.2, by simp⟩
                | none =>
                    have hBad := hNone hD; rw [hDuff4] at hBad; simp at hBad)
              (fun hE4 hQ2NP hQ2NB hQ3P => by
                have hDr3 : srcBytes.drop off = [c0, c1, srcBytes.getD (off + 2) 0#8, srcBytes.getD (off + 3) 0#8] := by
                  rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                    list_drop_eq_cons_getD srcBytes (off + 3) (by omega) 0#8,
                    list_drop_eq_nil_of_ge srcBytes (off + 4) (by omega)]
                have hDuff4 := duffDecode_pad1_eq c0 c1 _ _ hQ0Bad hQ1Ok hQ2NP hQ2NB hQ3P
                rw [← hDr3] at hDuff4
                have hCap2 : outPfx.length + 2 ≤ decodedBufCap srcBytes.length := by
                  rw [hDuff4] at hCap; simp at hCap; omega
                have hLt1' : outPfx.length + 1 < outBs1.length := by rw [hBs1Len]; omega
                refine ⟨hLt1', ?_⟩
                let out1 := (q1 <<< 4) ||| (dec8BitTable (srcBytes.getD (off + 2) 0#8) >>> 2)
                have hBs2Spec := updateBytes_w8_prefix outBs1 (outPfx ++ [out0]) (outPfx.length + 1) out1
                  (by simp) hLt1' (by simpa only [List.length_append, List.length_singleton] using hBs1Spec.2)
                cases hD : decode srcBytes with
                | some decoded =>
                    have ⟨hEq, _, _⟩ := hSome decoded hD
                    rw [hDuff4] at hEq; rw [hEq]
                    exact ⟨by simpa only [List.append_assoc, List.cons_append, List.nil_append,
                      List.length_append, List.length_cons, List.length_nil] using hBs2Spec.2, by simp⟩
                | none =>
                    have hBad := hNone hD; rw [hDuff4] at hBad; simp at hBad)
              (fun hTrail hQ2NB hQ3P => hNoneOf (Or.inl (by
                have hNE : (srcBytes.drop (off + 4)).isEmpty = false := by
                  cases hTl : srcBytes.drop (off + 4) with
                  | nil => have := List.drop_eq_nil_iff.mp hTl; omega
                  | cons _ _ => rfl
                rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                  list_drop_eq_cons_getD srcBytes (off + 3) (by omega) 0#8]
                exact duffDecode_pad_trail c0 c1 _ _ _ hNE hQ0Bad hQ1Ok hQ2NB hQ3P)))
              (fun hLt3 hCase => hNoneOf (Or.inl (by
                rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                  list_drop_eq_cons_getD srcBytes (off + 3) hLt3 0#8]
                exact duffDecode_bad_c3 c0 c1 _ _ _ hQ0Bad hQ1Ok hCase)))
              (fun hLt2 hQ2NP hQ2NB => by
                rw [hBs1Len]
                have := duffDecode_len_ge_2 c0 c1 (srcBytes.getD (off + 2) 0#8) (srcBytes.drop (off + 3))
                  hQ0Bad hQ1Ok hQ2NP hQ2NB
                rw [← list_drop_eq_cons_getD srcBytes (off + 2) hLt2 0#8, ← hDr1] at this; omega)
              (fun hLt3 hQ2NP hQ2NB hQ3NP hQ3NB => by
                let q2 := dec8BitTable (srcBytes.getD (off + 2) 0#8)
                let q3 := dec8BitTable (srcBytes.getD (off + 3) 0#8)
                let out1 := (q1 <<< 4) ||| (q2 >>> 2)
                let out2 := (q2 <<< 6) ||| q3
                have hDr3 : srcBytes.drop off = c0 :: c1 :: srcBytes.getD (off + 2) 0#8 :: srcBytes.getD (off + 3) 0#8 :: srcBytes.drop (off + 4) := by
                  rw [hDr1, list_drop_eq_cons_getD srcBytes (off + 2) (by omega) 0#8,
                    list_drop_eq_cons_getD srcBytes (off + 3) hLt3 0#8]
                have hDuffStep := duffDecode_step4 c0 c1 (srcBytes.getD (off + 2) 0#8)
                  (srcBytes.getD (off + 3) 0#8) (srcBytes.drop (off + 4)) hQ0Bad hQ1Ok hQ2NP hQ2NB hQ3NP hQ3NB
                rw [← hDr3] at hDuffStep
                have hCap3 : (outPfx ++ [out0, out1, out2]).length + (duffDecode (srcBytes.drop (off + 4))).2.2.length ≤ decodedBufCap srcBytes.length := by
                  rw [hDuffStep] at hCap; simp at hCap ⊢; omega
                have hOut1Lt' : outPfx.length + 1 < outBs1.length := by rw [hBs1Len]; simp at hCap3; omega
                have hBs2Spec := updateBytes_w8_prefix outBs1 (outPfx ++ [out0]) (outPfx.length + 1) out1
                  (by simp) hOut1Lt' (by simpa only [List.length_append, List.length_singleton] using hBs1Spec.2)
                let outBs2 := updateBytes outBs1 (outPfx.length + 1) [out1]
                have hOut2Lt' : outPfx.length + 2 < outBs2.length := by
                  rw [hBs2Spec.1, hBs1Len]; simp at hCap3; omega
                have hBs3Spec := updateBytes_w8_prefix outBs2 (outPfx ++ [out0, out1]) (outPfx.length + 2) out2
                  (by simp) hOut2Lt' (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
                    List.length_append, List.length_cons, List.length_nil] using hBs2Spec.2)
                refine ⟨by rw [hBs1Len]; simp at hCap3; omega, fun carry' => ?_⟩
                have hLen3 : (outPfx ++ [out0, out1, out2]).length = outPfx.length + 3 := by simp
                have hCall := ih (rem - 4) (by omega) (off + 4) (updateBytes outBs2 (outPfx.length + 2) [out2])
                  (outPfx ++ [out0, out1, out2]) flags64 carry' (by omega) (by omega)
                  (by rw [hBs3Spec.1, hBs2Spec.1, hBs1Len])
                  (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
                    List.length_append, List.length_cons, List.length_nil] using hBs3Spec.2)
                  hCap3
                  (fun d hD => by
                    have ⟨h1, h2, h3⟩ := hSome d hD; rw [hDuffStep] at h1 h2 h3
                    exact ⟨by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1, h2, h3⟩)
                  (fun hD => by have h := hNone hD; rw [hDuffStep] at h; exact h)
                  (fun _ => hFl0)
                simpa only [hLen3, Nat.add_assoc] using hCall))

private theorem step_from_B6
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off ≤ srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      6
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_enter; buf_pure
  have hRem : BitVec.ofNat 64 srcBytes.length + srcPtr - (srcPtr + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (srcBytes.length - off) := by
    have : BitVec.ofNat 64 srcBytes.length + srcPtr - (srcPtr + BitVec.ofNat 64 off) =
        BitVec.ofNat 64 srcBytes.length - BitVec.ofNat 64 off := by bv_omega
    rw [this]; apply BitVec.eq_of_toNat_eq
    have h1 : srcBytes.length < 2 ^ 64 := by omega
    have h2 : off < 2 ^ 64 := by omega
    have h3 : srcBytes.length - off < 2 ^ 64 := by omega
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]; omega
  have ⟨hCap, hSome', hNone'⟩ := decode_pfx_duffDecode_tail hOffLe hValid
  rw [hRem]
  exact step_duff_B72 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outlenInit
    hSrcLt hPad (srcBytes.length - off) off outBs outPfx flags64 carry64 hOffLe rfl
    hOutLen hPfx hCap
    (fun decoded hD => by
      have ⟨outRest, hEq, hDuff⟩ := hSome' decoded hD
      rw [hDuff]; exact ⟨hEq, rfl, rfl⟩)
    hNone' (fun _ => hFl)

/-! ## 4. Phase 2: Dec32 Fast Path (`B5`, `B27..B50`, `B60..B71`) -/

private theorem dec32_quad_advance {srcBytes outBs outPfx : List (BitVec 8)} {off : Nat}
    (hBound : off + 8 ≤ srcBytes.length)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOk : (dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
            (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)).msb = false) :
    let w := dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
               (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)
    let outBs' := updateBytes outBs outPfx.length (AsmCore.leBytes32 w)
    outPfx.length + 4 ≤ outBs.length ∧
    outBs'.length = decodedBufCap srcBytes.length ∧
    ∃ outPfx', decodeValidQuads (srcBytes.take (off + 4)) = some outPfx' ∧
      outPfx'.length = outPfx.length + 3 ∧
      outBs'.take outPfx'.length = outPfx' := by
  have hTakeLen : (srcBytes.take off).length = off := by simp [List.length_take]; omega
  have ⟨hOff4, hOutEq⟩ := decodeValidQuads_length hValid
  rw [hTakeLen] at hOff4 hOutEq
  have hCap4 : outPfx.length + 4 ≤ outBs.length := by
    rw [hOutLen, hOutEq]
    exact (decode_write_bounds (n := srcBytes.length) (off := off) hOff4).1 hBound
  have hStep := dec32_step_slice (by omega : off + 4 ≤ srcBytes.length) hValid hOk
  dsimp only at hStep ⊢
  let w := dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
             (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)
  have hWLen : (AsmCore.leBytes32 w).length = 4 := rfl
  refine ⟨hCap4, ?_, outPfx ++ (AsmCore.leBytes32 w).take 3, hStep.1, ?_, ?_⟩
  · rw [updateBytes_length _ _ _ (by rw [hWLen]; exact hCap4), hOutLen]
  · simp [hWLen]
  · have hT := updateBytes_take_prefix outBs (AsmCore.leBytes32 w) outPfx outPfx.length 3
      rfl (by rw [hWLen]; exact hCap4) (by rw [hWLen]; omega) hPfx
    simpa only [List.length_append, List.length_take, hWLen, Nat.min_eq_left (by decide : 3 ≤ 4)] using hT

private theorem slt_zero_eq_msb (w : BitVec 32) : w.slt 0#32 = w.msb := by
  simp only [BitVec.slt, BitVec.toInt_eq_msb_cond]
  cases hm : w.msb <;> simp <;> omega

private theorem bv64_ushiftRight_nat {n k : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hdiv : n / 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt hdiv, Nat.shiftRight_eq_div_pow]

private theorem evalBinOp_lshr_ofNat {n : Nat} {k : BitVec 8} (hlt : n < 2 ^ 64) (hk : k.toNat < 64) :
    evalBinOp (if false = true then BinOp.ashr else BinOp.lshr) W.w64
      (BitVec.ofNat 64 n) (BitVec.ofNat 64 k.toNat) = BitVec.ofNat 64 (n / 2 ^ k.toNat) := by
  have hMod : (BitVec.ofNat 64 k.toNat).toNat % W.w64.bits = k.toNat := by
    simp only [W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hk]
  change BitVec.ofNat 64 n >>> ((BitVec.ofNat 64 k.toNat).toNat % W.w64.bits) = _
  rw [hMod]; exact bv64_ushiftRight_nat hlt

private theorem bv64_sub_ofNat_k {n k : Nat} (hle : k ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (n - k) := by
  have h1 : BitVec.ofNat 64 (n - k) + BitVec.ofNat 64 k = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n - k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (by omega : n - k + k < 2 ^ 64)]
    omega
  have h2 : BitVec.ofNat 64 k + BitVec.ofNat 64 (2 ^ 64 - k) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    by_cases hk0 : k = 0
    · subst hk0; decide
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, 
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 2 ^ 64 - k < 2 ^ 64),
        show k + (2 ^ 64 - k) = 2 ^ 64 by omega, Nat.mod_self]
  rw [← h1, BitVec.add_assoc, h2, BitVec.add_zero]

private theorem bv8_trunc_and_pow2_ne {n k : Nat} (hk : k < 8) :
    ((BitVec.ofNat 64 n).truncate 8 &&& BitVec.ofNat 8 (2 ^ k)) ≠ 0#8 ↔
      2 ^ k ≤ n % 2 ^ (k + 1) := by
  have hBit : ∀ i < 8, (BitVec.ofNat 8 (2 ^ k)).getLsbD i = decide (i = k) := by
    intro i hi
    rw [BitVec.getLsbD_ofNat]
    by_cases heq : i = k
    · subst heq; simp [hi, Nat.testBit_two_pow_self]
    · simp [hi, Nat.testBit_two_pow_of_ne (Ne.symm heq), heq]
  have hNe : ((BitVec.ofNat 64 n).truncate 8 &&& BitVec.ofNat 8 (2 ^ k)) ≠ 0#8 ↔
      ((BitVec.ofNat 64 n).truncate 8).getLsbD k = true := by
    constructor
    · intro hne
      cases hK : ((BitVec.ofNat 64 n).truncate 8).getLsbD k with
      | true => rfl
      | false =>
          exfalso; apply hne; apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hBit i hi]
          by_cases heq : i = k
          · subst heq; rw [hK]; rfl
          · simp [heq]
    · intro hT hEq
      have h1 := congrArg (fun v => v.getLsbD k) hEq
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hBit k hk, hT] at h1
      simp at h1
  rw [hNe]
  have hk64 : k < 64 := by omega
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, hk64, decide_true,
    Bool.true_and, BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow,
    bne_iff_ne, ne_eq]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  have hMod : (n / 2 ^ k) % 2 = (n % 2 ^ (k + 1)) / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_left_div_self]
  rw [hMod]
  have hLt2 : n % 2 ^ (k + 1) < 2 ^ k * 2 := by
    rw [← Nat.pow_succ]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  constructor
  · intro h
    cases Nat.lt_or_ge (n % 2 ^ (k + 1)) (2 ^ k) with
    | inl hLt => exfalso; exact h (Nat.div_eq_of_lt hLt)
    | inr hGe => exact hGe
  · intro hGe h0
    have := (Nat.div_eq_zero_iff_lt hPos).mp h0
    omega

private theorem bv8_trunc_and_pow2_eq {n k : Nat} (hk : k < 8) (hLt : ¬(2 ^ k ≤ n % 2 ^ (k + 1))) :
    ((BitVec.ofNat 64 n).truncate 8 &&& BitVec.ofNat 8 (2 ^ k)) = 0#8 :=
  Classical.byContradiction fun hne => hLt ((bv8_trunc_and_pow2_ne hk).mp hne)

/-- Step the 8 loads (`5,5,8,7,5,9,5,10`) of one Dec32 quad at input offset `off + k` (`k = 0` or `k > 0`). -/
local macro "dec32_load_quad0" pl:term "," srcPtr:term "," srcBytes:term "," off:term "," hSrcBound:term : tactic =>
  `(tactic| (
    buf_load 5
    · exact buf_read_src_w8 $srcPtr $srcBytes $off $hSrcBound (by omega)
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_1 $srcPtr $off)
        (buf_read_src_w8 $srcPtr $srcBytes ($off + 1) $hSrcBound (by omega))
    buf_pure
    buf_load 8
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d1 $pl (($srcBytes).getD ($off + 1) 0#8))
    buf_pure
    buf_load 7
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d0 $pl (($srcBytes).getD $off 0#8))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off 2)
        (buf_read_src_w8 $srcPtr $srcBytes ($off + 2) $hSrcBound (by omega))
    buf_pure
    buf_load 9
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d2 $pl (($srcBytes).getD ($off + 2) 0#8))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off 3)
        (buf_read_src_w8 $srcPtr $srcBytes ($off + 3) $hSrcBound (by omega))
    buf_pure
    buf_load 10
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d3 $pl (($srcBytes).getD ($off + 3) 0#8))
    buf_pure
    rw [dec32Quad_d1_d0_eq]))

local macro "dec32_load_quadk" pl:term "," srcPtr:term "," srcBytes:term "," off:term "," k:term "," hSrcBound:term : tactic =>
  `(tactic| (
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off $k)
        (buf_read_src_w8 $srcPtr $srcBytes ($off + $k) $hSrcBound (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off ($k + 1))
        (buf_read_src_w8 $srcPtr $srcBytes ($off + ($k + 1)) $hSrcBound (by omega))
    buf_pure
    buf_load 8
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d1 $pl (($srcBytes).getD ($off + ($k + 1)) 0#8))
    buf_pure
    buf_load 7
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d0 $pl (($srcBytes).getD ($off + $k) 0#8))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off ($k + 2))
        (buf_read_src_w8 $srcPtr $srcBytes ($off + ($k + 2)) $hSrcBound (by omega))
    buf_pure
    buf_load 9
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d2 $pl (($srcBytes).getD ($off + ($k + 2)) 0#8))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add $srcPtr $off ($k + 3))
        (buf_read_src_w8 $srcPtr $srcBytes ($off + ($k + 3)) $hSrcBound (by omega))
    buf_pure
    buf_load 10
    · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl)
        (buf_read_dec32_d3 $pl (($srcBytes).getD ($off + ($k + 3)) 0#8))
    buf_pure
    rw [dec32Quad_d1_d0_eq]))

private theorem step_dec32_B47
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 8 + 4 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      47
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  by_cases hBit2 : 4 ≤ r14Nat % 8
  · have hNE : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 4#8) ≠ 0#8 :=
      (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 2) (by decide)).mpr hBit2
    refine b_if_false (by simp only [beq_iff_eq, hNE, not_false_eq_true]) ?_
    b_enter; buf_pure
    dec32_load_quad0 pl, srcPtr, srcBytes, off, hSrcBound
    cases hMsb : (dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
        (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)).msb with
    | true =>
        refine b_if_true (by rw [slt_zero_eq_msb, hMsb]) ?_
        exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
          flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx
    | false =>
        refine b_if_false (by rw [slt_zero_eq_msb, hMsb]; decide) ?_
        have ⟨hCap4, hLen', outPfx', hVal', hPLen', hPfx'⟩ :=
          dec32_quad_advance (by omega) hValid hOutLen hPfx hMsb
        b_enter; buf_pure
        buf_store 1
        · exact BufCell.write_init_at outPtr outBs outPfx.length .w32 _ hOutBound (by simp [MemW.bytes]; exact hCap4)
        b_mem; buf_pure
        b_enter; buf_pure
        rw [val_encodeLE_w32, bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen']
        exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ outPfx' outlenInit
          flags64 carry64 (off + 4) hSrcLt hPad hLen' (by omega) hFl hVal' hPfx'
  · have hEq : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 4#8) = 0#8 :=
      bv8_trunc_and_pow2_eq (n := r14Nat) (k := 2) (by decide) hBit2
    refine b_if_true (by simp only [beq_iff_eq, hEq]) ?_
    exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx

private theorem step_dec32_B39
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hBit3 : 8 ≤ r14Nat % 16)
    (hOffRem : off + r14Nat % 16 + 4 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      39
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  -- Quad 0 (off + 0)
  dec32_load_quad0 pl, srcPtr, srcBytes, off, hSrcBound
  cases hM0 : (dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
      (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)).msb with
  | true =>
      refine b_if_true (by rw [slt_zero_eq_msb, hM0]) ?_
      exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
        flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx
  | false =>
      refine b_if_false (by rw [slt_zero_eq_msb, hM0]; decide) ?_
      have ⟨hCap0, hLen1, pfx1, hVal1, hPLen1, hPfx1⟩ :=
        dec32_quad_advance (by omega) hValid hOutLen hPfx hM0
      b_enter; buf_pure
      buf_store 1
      · exact BufCell.write_init_at outPtr outBs outPfx.length .w32 _ hOutBound (by simp [MemW.bytes]; exact hCap0)
      b_mem; rw [val_encodeLE_w32]; buf_pure
      -- Quad 1 (off + 4)
      dec32_load_quadk pl, srcPtr, srcBytes, off, 4, hSrcBound
      cases hM1 : (dec32Quad (srcBytes.getD (off + 4) 0#8) (srcBytes.getD (off + 5) 0#8)
          (srcBytes.getD (off + 6) 0#8) (srcBytes.getD (off + 7) 0#8)).msb with
      | true =>
          refine b_if_true (by rw [slt_zero_eq_msb, hM1]) ?_
          b_enter; buf_pure
          rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen1]
          exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx1 outlenInit
            flags64 carry64 (off + 4) hSrcLt hPad hLen1 (by omega) hFl hVal1 hPfx1
      | false =>
          refine b_if_false (by rw [slt_zero_eq_msb, hM1]; decide) ?_
          have ⟨hCap1, hLen2, pfx2, hVal2, hPLen2, hPfx2⟩ :=
            dec32_quad_advance (by omega) hVal1 hLen1 hPfx1 hM1
          b_enter; buf_pure
          buf_store 1
          · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen1])
              (BufCell.write_init_at outPtr _ pfx1.length .w32 _ (by rw [hLen1]; unfold decodedBufCap; omega)
                (by simp [MemW.bytes]; exact hCap1))
          b_mem; rw [val_encodeLE_w32]; buf_pure
          have hPLen2' : pfx2.length = outPfx.length + 6 := by omega
          rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen2']
          exact step_dec32_B47 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx2 outlenInit
            flags64 carry64 (off + 8) r14Nat hSrcLt hPad hLen2 hFl hVal2 hPfx2 (by omega)

private theorem step_dec32_B38
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 16 + 4 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      38
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  by_cases hBit3 : 8 ≤ r14Nat % 16
  · have hNE : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 8#8) ≠ 0#8 :=
      (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 3) (by decide)).mpr hBit3
    refine b_if_false (by simp only [beq_iff_eq, hNE, not_false_eq_true]) ?_
    exact step_dec32_B39 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx hBit3 hOffRem
  · have hEq : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 8#8) = 0#8 :=
      bv8_trunc_and_pow2_eq (n := r14Nat) (k := 3) (by decide) hBit3
    refine b_if_true (by simp only [beq_iff_eq, hEq]) ?_
    exact step_dec32_B47 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx (by omega)

private theorem step_dec32_B37
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 32 + 4 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      37
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
  b_mem; b_enter; buf_pure
  by_cases hBit4 : 16 ≤ r14Nat % 32
  · have hNE : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 16#8) ≠ 0#8 :=
      (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 4) (by decide)).mpr hBit4
    refine b_if_true (by simp only [bne_iff_ne, ne_eq, hNE, not_false_eq_true]) ?_
    b_enter; buf_pure
    -- Quad 0 (off + 0)
    dec32_load_quad0 pl, srcPtr, srcBytes, off, hSrcBound
    cases hM0 : (dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
        (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)).msb with
    | true =>
        refine b_if_true (by rw [slt_zero_eq_msb, hM0]) ?_
        exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
          flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx
    | false =>
        refine b_if_false (by rw [slt_zero_eq_msb, hM0]; decide) ?_
        have ⟨hCap0, hLen1, pfx1, hVal1, hPLen1, hPfx1⟩ :=
          dec32_quad_advance (by omega) hValid hOutLen hPfx hM0
        b_enter; buf_pure
        buf_store 1
        · exact BufCell.write_init_at outPtr outBs outPfx.length .w32 _ hOutBound (by simp [MemW.bytes]; exact hCap0)
        b_mem; rw [val_encodeLE_w32]; buf_pure
        -- Quad 1 (off + 4)
        dec32_load_quadk pl, srcPtr, srcBytes, off, 4, hSrcBound
        cases hM1 : (dec32Quad (srcBytes.getD (off + 4) 0#8) (srcBytes.getD (off + 5) 0#8)
            (srcBytes.getD (off + 6) 0#8) (srcBytes.getD (off + 7) 0#8)).msb with
        | true =>
            refine b_if_true (by rw [slt_zero_eq_msb, hM1]) ?_
            b_enter; buf_pure
            rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen1]
            exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx1 outlenInit
              flags64 carry64 (off + 4) hSrcLt hPad hLen1 (by omega) hFl hVal1 hPfx1
        | false =>
            refine b_if_false (by rw [slt_zero_eq_msb, hM1]; decide) ?_
            have ⟨hCap1, hLen2, pfx2, hVal2, hPLen2, hPfx2⟩ :=
              dec32_quad_advance (by omega) hVal1 hLen1 hPfx1 hM1
            b_enter; buf_pure
            buf_store 1
            · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen1])
                (BufCell.write_init_at outPtr _ pfx1.length .w32 _ (by rw [hLen1]; unfold decodedBufCap; omega)
                  (by simp [MemW.bytes]; exact hCap1))
            b_mem; rw [val_encodeLE_w32]; buf_pure
            have hPLen2' : pfx2.length = outPfx.length + 6 := by omega
            -- Quad 2 (off + 8)
            dec32_load_quadk pl, srcPtr, srcBytes, off, 8, hSrcBound
            cases hM2 : (dec32Quad (srcBytes.getD (off + 8) 0#8) (srcBytes.getD (off + 9) 0#8)
                (srcBytes.getD (off + 10) 0#8) (srcBytes.getD (off + 11) 0#8)).msb with
            | true =>
                refine b_if_true (by rw [slt_zero_eq_msb, hM2]) ?_
                b_enter; buf_pure
                rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen2']
                exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx2 outlenInit
                  flags64 carry64 (off + 8) hSrcLt hPad hLen2 (by omega) hFl hVal2 hPfx2
            | false =>
                refine b_if_false (by rw [slt_zero_eq_msb, hM2]; decide) ?_
                have ⟨hCap2, hLen3, pfx3, hVal3, hPLen3, hPfx3⟩ :=
                  dec32_quad_advance (by omega) hVal2 hLen2 hPfx2 hM2
                b_enter; buf_pure
                buf_store 1
                · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen2'])
                    (BufCell.write_init_at outPtr _ pfx2.length .w32 _ (by rw [hLen2]; unfold decodedBufCap; omega)
                      (by simp [MemW.bytes]; exact hCap2))
                b_mem; rw [val_encodeLE_w32]; buf_pure
                have hPLen3' : pfx3.length = outPfx.length + 9 := by omega
                -- Quad 3 (off + 12)
                dec32_load_quadk pl, srcPtr, srcBytes, off, 12, hSrcBound
                cases hM3 : (dec32Quad (srcBytes.getD (off + 12) 0#8) (srcBytes.getD (off + 13) 0#8)
                    (srcBytes.getD (off + 14) 0#8) (srcBytes.getD (off + 15) 0#8)).msb with
                | true =>
                    refine b_if_true (by rw [slt_zero_eq_msb, hM3]) ?_
                    b_enter; buf_pure
                    rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen3']
                    exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx3 outlenInit
                      flags64 carry64 (off + 12) hSrcLt hPad hLen3 (by omega) hFl hVal3 hPfx3
                | false =>
                    refine b_if_false (by rw [slt_zero_eq_msb, hM3]; decide) ?_
                    have ⟨hCap3, hLen4, pfx4, hVal4, hPLen4, hPfx4⟩ :=
                      dec32_quad_advance (by omega) hVal3 hLen3 hPfx3 hM3
                    b_enter; buf_pure
                    buf_store 1
                    · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen3'])
                        (BufCell.write_init_at outPtr _ pfx3.length .w32 _ (by rw [hLen3]; unfold decodedBufCap; omega)
                          (by simp [MemW.bytes]; exact hCap3))
                    b_mem; rw [val_encodeLE_w32]; buf_pure
                    have hPLen4' : pfx4.length = outPfx.length + 12 := by omega
                    by_cases hBit3 : 8 ≤ r14Nat % 16
                    · have hNE3 : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 8#8) ≠ 0#8 :=
                        (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 3) (by decide)).mpr hBit3
                      refine b_if_true (by simp only [bne_iff_ne, ne_eq, hNE3, not_false_eq_true]) ?_
                      rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen4']
                      exact step_dec32_B39 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx4 outlenInit
                        flags64 carry64 (off + 16) r14Nat hSrcLt hPad hLen4 hFl hVal4 hPfx4 hBit3 (by omega)
                    · have hEq3 : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 8#8) = 0#8 :=
                        bv8_trunc_and_pow2_eq (n := r14Nat) (k := 3) (by decide) hBit3
                      refine b_if_false (by simp only [bne_iff_ne, ne_eq, hEq3, not_true_eq_false, not_false_eq_true]) ?_
                      rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen4']
                      exact step_dec32_B47 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx4 outlenInit
                        flags64 carry64 (off + 16) r14Nat hSrcLt hPad hLen4 hFl hVal4 hPfx4 (by omega)
  · have hEq : ((BitVec.ofNat 64 r14Nat).truncate 8 &&& 16#8) = 0#8 :=
      bv8_trunc_and_pow2_eq (n := r14Nat) (k := 4) (by decide) hBit4
    refine b_if_false (by simp only [bne_iff_ne, ne_eq, hEq, not_true_eq_false, not_false_eq_true]) ?_
    exact step_dec32_B38 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx (by omega)

/-- 4-quad half-step (`B32 → B33 → B34 → B35 → B36 → B28/B37`) factored out so `step_dec32_B28` stays flat and fast. -/
private theorem step_dec32_B32
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs3 outPfx0 outPfx3 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat iters : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen3 : outBs3.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid3 : decodeValidQuads (srcBytes.take (off + 12)) = some outPfx3)
    (hPLen3 : outPfx3.length = outPfx0.length + 9)
    (hPfx3 : outBs3.take outPfx3.length = outPfx3)
    (hM3 : (dec32Quad (srcBytes.getD (off + 12) 0#8) (srcBytes.getD (off + 13) 0#8)
        (srcBytes.getD (off + 14) 0#8) (srcBytes.getD (off + 15) 0#8)).msb = false)
    (hItersPos : 0 < iters)
    (hOffRem : off + 32 * iters + r14Nat % 32 + 4 ≤ srcBytes.length)
    (hRec : ∀ (outBs' outPfx' : List (BitVec 8)),
      0 < iters - 1 →
      outBs'.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take (off + 32)) = some outPfx' →
      outBs'.take outPfx'.length = outPfx' →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        28
        [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
        , .int .w64 (srcPtr + BitVec.ofNat 64 (off + 32)), .int .w64 (ab 0 + 168#64)
        , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
        , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx'.length)
        , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat), .int .w64 (BitVec.ofNat 64 (iters - 1)) ]
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs' outlenInit)
        x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      32
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx0.length)
      , .int .w64 carry64
      , .int .w64 ((dec32Quad (srcBytes.getD (off + 12) 0#8) (srcBytes.getD (off + 13) 0#8)
          (srcBytes.getD (off + 14) 0#8) (srcBytes.getD (off + 15) 0#8)).zeroExtend 64)
      , .int .w64 (BitVec.ofNat 64 r14Nat), .int .w64 (BitVec.ofNat 64 iters) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs3 outlenInit)
      x86BufRaw := by
  have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
  have hOutBound3 : outBs3.length ≤ 2 ^ 64 := by rw [hOutLen3]; unfold decodedBufCap; omega
  have ⟨hCap3, hLen4, pfx4, hVal4, hPLen4, hPfx4⟩ :=
    dec32_quad_advance (by omega) hValid3 hOutLen3 hPfx3 hM3
  have hPLen4' : pfx4.length = outPfx0.length + 12 := by omega
  b_mem; b_enter; buf_pure
  -- Store Quad 3 (at outPfx0.length + 9 = outPfx3.length)
  buf_store 1
  · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen3])
      (BufCell.write_init_at outPtr outBs3 outPfx3.length .w32 _ hOutBound3 (by simp [MemW.bytes]; exact hCap3))
  b_mem; rw [val_encodeLE_w32]; buf_pure
  -- Quad 4 (off + 16)
  dec32_load_quadk pl, srcPtr, srcBytes, off, 16, hSrcBound
  cases hM4 : (dec32Quad (srcBytes.getD (off + 16) 0#8) (srcBytes.getD (off + 17) 0#8)
      (srcBytes.getD (off + 18) 0#8) (srcBytes.getD (off + 19) 0#8)).msb with
  | true =>
      refine b_if_true (by rw [slt_zero_eq_msb, hM4]) ?_
      b_enter; buf_pure
      rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen4']
      exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx4 outlenInit
        flags64 carry64 (off + 16) hSrcLt hPad hLen4 (by omega) hFl hVal4 hPfx4
  | false =>
      refine b_if_false (by rw [slt_zero_eq_msb, hM4]; decide) ?_
      have ⟨hCap4, hLen5, pfx5, hVal5, hPLen5, hPfx5⟩ :=
        dec32_quad_advance (by omega) hVal4 hLen4 hPfx4 hM4
      b_enter; buf_pure
      buf_store 1
      · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen4'])
          (BufCell.write_init_at outPtr _ pfx4.length .w32 _ (by rw [hLen4]; unfold decodedBufCap; omega)
            (by simp [MemW.bytes]; exact hCap4))
      b_mem; rw [val_encodeLE_w32]; buf_pure
      have hPLen5' : pfx5.length = outPfx0.length + 15 := by omega
      -- Quad 5 (off + 20)
      dec32_load_quadk pl, srcPtr, srcBytes, off, 20, hSrcBound
      cases hM5 : (dec32Quad (srcBytes.getD (off + 20) 0#8) (srcBytes.getD (off + 21) 0#8)
          (srcBytes.getD (off + 22) 0#8) (srcBytes.getD (off + 23) 0#8)).msb with
      | true =>
          refine b_if_true (by rw [slt_zero_eq_msb, hM5]) ?_
          b_enter; buf_pure
          rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen5']
          exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx5 outlenInit
            flags64 carry64 (off + 20) hSrcLt hPad hLen5 (by omega) hFl hVal5 hPfx5
      | false =>
          refine b_if_false (by rw [slt_zero_eq_msb, hM5]; decide) ?_
          have ⟨hCap5, hLen6, pfx6, hVal6, hPLen6, hPfx6⟩ :=
            dec32_quad_advance (by omega) hVal5 hLen5 hPfx5 hM5
          b_enter; buf_pure
          buf_store 1
          · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen5'])
              (BufCell.write_init_at outPtr _ pfx5.length .w32 _ (by rw [hLen5]; unfold decodedBufCap; omega)
                (by simp [MemW.bytes]; exact hCap5))
          b_mem; rw [val_encodeLE_w32]; buf_pure
          have hPLen6' : pfx6.length = outPfx0.length + 18 := by omega
          -- Quad 6 (off + 24)
          dec32_load_quadk pl, srcPtr, srcBytes, off, 24, hSrcBound
          cases hM6 : (dec32Quad (srcBytes.getD (off + 24) 0#8) (srcBytes.getD (off + 25) 0#8)
              (srcBytes.getD (off + 26) 0#8) (srcBytes.getD (off + 27) 0#8)).msb with
          | true =>
              refine b_if_true (by rw [slt_zero_eq_msb, hM6]) ?_
              b_enter; buf_pure
              rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen6']
              exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx6 outlenInit
                flags64 carry64 (off + 24) hSrcLt hPad hLen6 (by omega) hFl hVal6 hPfx6
          | false =>
              refine b_if_false (by rw [slt_zero_eq_msb, hM6]; decide) ?_
              have ⟨hCap6, hLen7, pfx7, hVal7, hPLen7, hPfx7⟩ :=
                dec32_quad_advance (by omega) hVal6 hLen6 hPfx6 hM6
              b_enter; buf_pure
              buf_store 1
              · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen6'])
                  (BufCell.write_init_at outPtr _ pfx6.length .w32 _ (by rw [hLen6]; unfold decodedBufCap; omega)
                    (by simp [MemW.bytes]; exact hCap6))
              b_mem; rw [val_encodeLE_w32]; buf_pure
              have hPLen7' : pfx7.length = outPfx0.length + 21 := by omega
              -- Quad 7 (off + 28)
              dec32_load_quadk pl, srcPtr, srcBytes, off, 28, hSrcBound
              cases hM7 : (dec32Quad (srcBytes.getD (off + 28) 0#8) (srcBytes.getD (off + 29) 0#8)
                  (srcBytes.getD (off + 30) 0#8) (srcBytes.getD (off + 31) 0#8)).msb with
              | true =>
                  refine b_if_true (by rw [slt_zero_eq_msb, hM7]) ?_
                  b_enter; buf_pure
                  rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen7']
                  exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx7 outlenInit
                    flags64 carry64 (off + 28) hSrcLt hPad hLen7 (by omega) hFl hVal7 hPfx7
              | false =>
                  refine b_if_false (by rw [slt_zero_eq_msb, hM7]; decide) ?_
                  have ⟨hCap7, hLen8, pfx8, hVal8, hPLen8, hPfx8⟩ :=
                    dec32_quad_advance (by omega) hVal7 hLen7 hPfx7 hM7
                  b_enter; buf_pure
                  buf_store 1
                  · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen7'])
                      (BufCell.write_init_at outPtr _ pfx7.length .w32 _ (by rw [hLen7]; unfold decodedBufCap; omega)
                        (by simp [MemW.bytes]; exact hCap7))
                  b_mem; rw [val_encodeLE_w32]; buf_pure
                  have hPLen8' : pfx8.length = outPfx0.length + 24 := by omega
                  have hSubI : BitVec.ofNat 64 iters + 0xffffffffffffffff#64 = BitVec.ofNat 64 (iters - 1) :=
                    bv64_sub_ofNat_1 hItersPos (by omega)
                  rw [hSubI, bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen8']
                  refine (Nat.eq_or_lt_of_le (show 1 ≤ iters by omega)).elim (fun hOne => ?_) (fun hGt1 => ?_)
                  · have hZ : BitVec.ofNat 64 (iters - 1) = 0#64 := by
                      rw [show iters - 1 = 0 by omega]
                    refine b_if_false (by simp only [bne_iff_ne, ne_eq, hZ, not_true_eq_false, not_false_eq_true]) ?_
                    exact step_dec32_B37 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx8 outlenInit
                      flags64 carry64 (off + 32) r14Nat hSrcLt hPad hLen8 hFl hVal8 hPfx8 (by omega)
                  · have hNZ : BitVec.ofNat 64 (iters - 1) ≠ 0#64 :=
                      bv64_ofNat_ne_zero (by omega) (by omega)
                    refine b_if_true (by simp only [bne_iff_ne, ne_eq, hNZ, not_false_eq_true]) ?_
                    exact hRec _ pfx8 (by omega) hLen8 hVal8 hPfx8

private theorem step_dec32_B28
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hFl : flags64.truncate 32 = 0#32)
    (iters : Nat) :
    ∀ (off : Nat) (outBs outPfx : List (BitVec 8)),
      0 < iters →
      outBs.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take off) = some outPfx →
      outBs.take outPfx.length = outPfx →
      off + 32 * iters + r14Nat % 32 + 4 ≤ srcBytes.length →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        28
        [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
        , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
        , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
        , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
        , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat), .int .w64 (BitVec.ofNat 64 iters) ]
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
        x86BufRaw := by
  induction iters with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro off outBs outPfx _ hOutLen hValid hPfx hOffRem
    have hSrcBound : srcBytes.length ≤ 2 ^ 64 := by omega
    have hOutBound : outBs.length ≤ 2 ^ 64 := by rw [hOutLen]; unfold decodedBufCap; omega
    b_mem; b_enter; buf_pure
    -- Quad 0 (off + 0)
    dec32_load_quad0 pl, srcPtr, srcBytes, off, hSrcBound
    cases hM0 : (dec32Quad (srcBytes.getD off 0#8) (srcBytes.getD (off + 1) 0#8)
        (srcBytes.getD (off + 2) 0#8) (srcBytes.getD (off + 3) 0#8)).msb with
    | true =>
        refine b_if_true (by rw [slt_zero_eq_msb, hM0]) ?_
        exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
          flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx
    | false =>
        refine b_if_false (by rw [slt_zero_eq_msb, hM0]; decide) ?_
        have ⟨hCap0, hLen1, pfx1, hVal1, hPLen1, hPfx1⟩ :=
          dec32_quad_advance (by omega) hValid hOutLen hPfx hM0
        b_enter; buf_pure
        buf_store 1
        · exact BufCell.write_init_at outPtr outBs outPfx.length .w32 _ hOutBound (by simp [MemW.bytes]; exact hCap0)
        b_mem; rw [val_encodeLE_w32]; buf_pure
        -- Quad 1 (off + 4)
        dec32_load_quadk pl, srcPtr, srcBytes, off, 4, hSrcBound
        cases hM1 : (dec32Quad (srcBytes.getD (off + 4) 0#8) (srcBytes.getD (off + 5) 0#8)
            (srcBytes.getD (off + 6) 0#8) (srcBytes.getD (off + 7) 0#8)).msb with
        | true =>
            refine b_if_true (by rw [slt_zero_eq_msb, hM1]) ?_
            b_enter; buf_pure
            rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen1]
            exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx1 outlenInit
              flags64 carry64 (off + 4) hSrcLt hPad hLen1 (by omega) hFl hVal1 hPfx1
        | false =>
            refine b_if_false (by rw [slt_zero_eq_msb, hM1]; decide) ?_
            have ⟨hCap1, hLen2, pfx2, hVal2, hPLen2, hPfx2⟩ :=
              dec32_quad_advance (by omega) hVal1 hLen1 hPfx1 hM1
            b_enter; buf_pure
            buf_store 1
            · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen1])
                (BufCell.write_init_at outPtr _ pfx1.length .w32 _ (by rw [hLen1]; unfold decodedBufCap; omega)
                  (by simp [MemW.bytes]; exact hCap1))
            b_mem; rw [val_encodeLE_w32]; buf_pure
            have hPLen2' : pfx2.length = outPfx.length + 6 := by omega
            -- Quad 2 (off + 8)
            dec32_load_quadk pl, srcPtr, srcBytes, off, 8, hSrcBound
            cases hM2 : (dec32Quad (srcBytes.getD (off + 8) 0#8) (srcBytes.getD (off + 9) 0#8)
                (srcBytes.getD (off + 10) 0#8) (srcBytes.getD (off + 11) 0#8)).msb with
            | true =>
                refine b_if_true (by rw [slt_zero_eq_msb, hM2]) ?_
                b_enter; buf_pure
                rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen2']
                exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx2 outlenInit
                  flags64 carry64 (off + 8) hSrcLt hPad hLen2 (by omega) hFl hVal2 hPfx2
            | false =>
                refine b_if_false (by rw [slt_zero_eq_msb, hM2]; decide) ?_
                have ⟨hCap2, hLen3, pfx3, hVal3, hPLen3, hPfx3⟩ :=
                  dec32_quad_advance (by omega) hVal2 hLen2 hPfx2 hM2
                b_enter; buf_pure
                buf_store 1
                · exact buf_write_at_of_eq (by rw [bv64_add_ofNat_add, ← hPLen2'])
                    (BufCell.write_init_at outPtr _ pfx2.length .w32 _ (by rw [hLen2]; unfold decodedBufCap; omega)
                      (by simp [MemW.bytes]; exact hCap2))
                b_mem; rw [val_encodeLE_w32]; buf_pure
                have hPLen3' : pfx3.length = outPfx.length + 9 := by omega
                -- Quad 3 (off + 12)
                dec32_load_quadk pl, srcPtr, srcBytes, off, 12, hSrcBound
                cases hM3 : (dec32Quad (srcBytes.getD (off + 12) 0#8) (srcBytes.getD (off + 13) 0#8)
                    (srcBytes.getD (off + 14) 0#8) (srcBytes.getD (off + 15) 0#8)).msb with
                | true =>
                    refine b_if_true (by rw [slt_zero_eq_msb, hM3]) ?_
                    b_enter; buf_pure
                    rw [bv64_add_ofNat_add, bv64_add_ofNat_add, ← hPLen3']
                    exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ pfx3 outlenInit
                      flags64 carry64 (off + 12) hSrcLt hPad hLen3 (by omega) hFl hVal3 hPfx3
                | false =>
                    refine b_if_false (by rw [slt_zero_eq_msb, hM3]; decide) ?_
                    exact step_dec32_B32 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ outPfx pfx3 outlenInit
                      flags64 carry64 off r14Nat (k + 1) hSrcLt hPad hLen3 hFl hVal3 hPLen3' hPfx3 hM3
                      (by omega) hOffRem
                      (fun outBs' outPfx' hPos hLen' hVal' hPfx' =>
                        ih (off + 32) outBs' outPfx' hPos hLen' hVal' hPfx' (by omega))

private theorem step_from_B5
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off ≤ srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      5
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  have hRem : srcPtr - (srcPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 srcBytes.length =
      BitVec.ofNat 64 (srcBytes.length - off) := by
    have h1 : srcPtr - (srcPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 srcBytes.length =
        BitVec.ofNat 64 srcBytes.length - BitVec.ofNat 64 off := by bv_omega
    rw [h1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : srcBytes.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : srcBytes.length - off < 2 ^ 64)]
    omega
  rw [hRem]
  have hCmp8 : (8#64).ule (BitVec.ofNat 64 (srcBytes.length - off)) = decide (8 ≤ srcBytes.length - off) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : srcBytes.length - off < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64)]
  by_cases hGe8 : 8 ≤ srcBytes.length - off
  · refine b_if_true (by simp only [hCmp8, decide_eq_true hGe8]) ?_
    b_enter; buf_pure
    have hSub4 : BitVec.ofNat 64 (srcBytes.length - off) + 0xfffffffffffffffc#64 =
        BitVec.ofNat 64 (srcBytes.length - off - 4) :=
      bv64_sub_ofNat_k (n := srcBytes.length - off) (k := 4) (by omega) (by omega)
    rw [hSub4, evalBinOp_lshr_ofNat (k := 5#8) (by omega) (by decide)]
    rw [show (2 ^ (5#8).toNat : Nat) = 32 from rfl]
    by_cases hIters0 : (srcBytes.length - off - 4) / 32 = 0
    · have hZ : BitVec.ofNat 64 ((srcBytes.length - off - 4) / 32) = 0#64 := by rw [hIters0]
      refine b_if_true (by simp only [beq_iff_eq, hZ]) ?_
      exact step_dec32_B37 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
        flags64 carry64 off (srcBytes.length - off - 4) hSrcLt hPad hOutLen hFl hValid hPfx (by omega)
    · have hNZ : BitVec.ofNat 64 ((srcBytes.length - off - 4) / 32) ≠ 0#64 :=
        bv64_ofNat_ne_zero (by omega) (by omega)
      refine b_if_false (by simp only [beq_iff_eq, hNZ, not_false_eq_true]) ?_
      exact step_dec32_B28 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outlenInit
        flags64 carry64 (srcBytes.length - off - 4) hSrcLt hPad hFl ((srcBytes.length - off - 4) / 32)
        off outBs outPfx (by omega) hOutLen hValid hPfx (by omega)
  · refine b_if_false (by simp only [hCmp8, decide_eq_false hGe8]; decide) ?_
    exact step_from_B6 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off hSrcLt hPad hOutLen hOffLe hFl hValid hPfx

/-! ### Phase 1 — AVX2 256-bit SIMD fast path (`B11..B26`, `B51..B70`) -/

private theorem buf_read_src_w128 (srcPtr : BitVec 64) (srcBytes : List (BitVec 8))
    (off : Nat) (hBound : srcBytes.length ≤ 2 ^ 64) (hRange : off + 16 ≤ srcBytes.length) :
    (BufCell.init srcPtr .discarded srcBytes).read (srcPtr + BitVec.ofNat 64 off) .w128 =
      some (.v128 (AsmCore.word128OfBytesLE srcBytes off)) :=
  BufCell.read_init_w128 srcPtr .discarded srcBytes off hBound hRange

private theorem word128OfBytesLE_eq_drop_take (bs : List (BitVec 8)) (off : Nat) :
    AsmCore.word128OfBytesLE bs off = AsmCore.word128OfBytesLE ((bs.drop off).take 16) 0 := by
  unfold AsmCore.word128OfBytesLE AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  have hget : ∀ k, k < 16 → bs.getD (off + k) 0#8 = ((bs.drop off).take 16).getD k 0#8 := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
  have h0 : bs.getD off 0#8 = ((bs.drop off).take 16).getD 0 0#8 := by
    rw [← Nat.add_zero off]; exact hget 0 (by omega)
  simp only [Nat.add_assoc, Nat.zero_add, h0,
    hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
    hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]

private theorem leBytes128_word128OfBytesLE_at (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  rw [word128OfBytesLE_eq_drop_take]
  exact ProofLib.X86.V4.leBytes128_word128OfBytesLE (by simp; omega)

private theorem extractLsb'_0_128_append (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 0 128 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add,
    decide_eq_true hi', Bool.true_and, b_ite_pos hi']

private theorem extractLsb'_128_128_append (hi lo : BitVec 128) :
    (hi ++ lo).extractLsb' 128 128 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    decide_eq_true hi', Bool.true_and, b_ite_neg (show ¬(128 + i < 128) by omega),
    Nat.add_sub_cancel_left]

private theorem ymmBytes_word128_pair (bs : List (BitVec 8)) (off : Nat)
    (h : off + 32 ≤ bs.length) :
    ymmBytes (AsmCore.word128OfBytesLE bs (off + 16) ++ AsmCore.word128OfBytesLE bs off) =
      (bs.drop off).take 32 := by
  rw [ymmBytes_eq_leBytes128, extractLsb'_0_128_append, extractLsb'_128_128_append,
    leBytes128_word128OfBytesLE_at bs off (by omega),
    leBytes128_word128OfBytesLE_at bs (off + 16) (by omega)]
  have hTake : (bs.drop off).take 32 = (bs.drop off).take 16 ++ ((bs.drop off).drop 16).take 16 := by
    have := List.take_add (l := bs.drop off) (i := 16) (j := 16)
    simpa using this
  rw [hTake, List.drop_drop]

private theorem append128_and_append128 (aHi aLo bHi bLo : BitVec 128) :
    ((aHi ++ aLo) &&& (bHi ++ bLo)) = ((aHi &&& bHi) ++ (aLo &&& bLo)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  split <;> rfl

private theorem decValidMask128_eq_comm (x : BitVec 128) :
    X86.computePackedIntExt .pshufb decLutHi
        (X86.computeSseShift (.psrl .d32) x 4 &&& decMaskHiElf) &&&
      X86.computePackedIntExt .pshufb decLutLo (x &&& decMask0F) =
      decValidMask128 decMaskHiElf decMask0F x := by
  unfold decValidMask128 decLoNibbles128 decHiNibbles128
  exact BitVec.and_comm _ _

private theorem decValidMask128_eq_and_comm (x : BitVec 128) :
    X86.computePackedIntExt .pshufb decLutLo (decMask0F &&& x) &&&
      X86.computePackedIntExt .pshufb decLutHi
        (decMaskHiElf &&& X86.computeSseShift (.psrl .d32) x 4) =
      decValidMask128 decMaskHiElf decMask0F x := by
  unfold decValidMask128 decLoNibbles128 decHiNibbles128
  rw [BitVec.and_comm decMask0F x, BitVec.and_comm decMaskHiElf]

private theorem decValidMask128_eq_comm_and_comm (x : BitVec 128) :
    X86.computePackedIntExt .pshufb decLutHi
        (decMaskHiElf &&& X86.computeSseShift (.psrl .d32) x 4) &&&
      X86.computePackedIntExt .pshufb decLutLo (decMask0F &&& x) =
      decValidMask128 decMaskHiElf decMask0F x := by
  rw [BitVec.and_comm, decValidMask128_eq_and_comm]

private theorem decTranslate128_norm (x : BitVec 128) :
    X86.computePackedInt (.padd .b8)
        (X86.computePackedIntExt .pshufb decLutRoll
          (X86.computePackedInt (.padd .b8)
            (X86.computeSseShift (.psrl .d32) x 4 &&& decMaskHiElf)
            (X86.computePackedInt (.pcmpeq .b8) x decMask2F)))
        x =
      decTranslate128 decMaskHiElf x := by
  unfold decTranslate128 decHiNibbles128
  rw [packed_padd_b8_comm (X86.computeSseShift (.psrl .d32) x 4 &&& decMaskHiElf),
      packed_padd_b8_comm _ x]

private theorem avx2_chunk_advance {srcBytes outBs outPfx : List (BitVec 8)} {off : Nat}
    (hBound : off + 45 ≤ srcBytes.length)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOk : (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 16)) ++
            decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes off)) = 0#256) :
    let xLo := AsmCore.word128OfBytesLE srcBytes off
    let xHi := AsmCore.word128OfBytesLE srcBytes (off + 16)
    let rLo := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 decMaskHiElf xLo)
    let rHi := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 decMaskHiElf xHi)
    let perm := vpermd256 avx2DecPackPermIdxElf (rHi ++ rLo)
    let outLo := X86.computeBlendImm128 .blendps (perm.extractLsb' 0 128) 0#128 0xc0#8
    let outHi := X86.computeBlendImm128 .blendps (perm.extractLsb' 128 128) 0#128 0x0c#8
    let outBs1 := updateBytes outBs outPfx.length (AsmCore.leBytes128 outLo)
    let outBs2 := updateBytes outBs1 (outPfx.length + 16) (AsmCore.leBytes128 outHi)
    outPfx.length + 32 ≤ outBs.length ∧
    outBs2.length = decodedBufCap srcBytes.length ∧
    ∃ outPfx', decodeValidQuads (srcBytes.take (off + 32)) = some outPfx' ∧
      outPfx'.length = outPfx.length + 24 ∧
      outBs2.take outPfx'.length = outPfx' := by
  have ⟨h4, hLenPfx⟩ := decodeValidQuads_length hValid
  have hTakeLen : (srcBytes.take off).length = off := by simp; omega
  rw [hTakeLen] at h4 hLenPfx
  have hCap := (decode_write_bounds h4).2.2 hBound
  have hOutRange : outPfx.length + 32 ≤ outBs.length := by omega
  let xLo := AsmCore.word128OfBytesLE srcBytes off
  let xHi := AsmCore.word128OfBytesLE srcBytes (off + 16)
  let v : BitVec 256 := xHi ++ xLo
  have hv : ymmBytes v = (srcBytes.drop off).take 32 := ymmBytes_word128_pair srcBytes off (by omega)
  have hOkV : (decValidMask128 decMaskHiElf decMask0F (v.extractLsb' 128 128) ++
      decValidMask128 decMaskHiElf decMask0F (v.extractLsb' 0 128)) = 0#256 := by
    simpa [v, extractLsb'_0_128_append, extractLsb'_128_128_append] using hOk
  have hStep := avx2_dec_step_slice hValid hv (Or.inr rfl) (Or.inr rfl) hOkV
  dsimp only [v] at hStep
  rw [extractLsb'_0_128_append, extractLsb'_128_128_append] at hStep
  let rLo := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 decMaskHiElf xLo)
  let rHi := decReshuffle128 decShufMaskAvx2Elf (decTranslate128 decMaskHiElf xHi)
  let perm := vpermd256 avx2DecPackPermIdxElf (rHi ++ rLo)
  let outLo := X86.computeBlendImm128 .blendps (perm.extractLsb' 0 128) 0#128 0xc0#8
  let outHi := X86.computeBlendImm128 .blendps (perm.extractLsb' 128 128) 0#128 0x0c#8
  have hUpd := updateBytes_w128_pair_prefix outBs outLo outHi outPfx outPfx.length rfl hOutRange hPfx
  refine ⟨hOutRange, by rw [hUpd.1, hOutLen], ?_⟩
  have hOutElf : AsmCore.leBytes128 outLo ++ AsmCore.leBytes128 outHi =
      ymmBytes (vpblendd256 perm 0#256 0xC0#8) := by
    rw [ymmBytes_eq_leBytes128]
    unfold vpblendd256
    rw [extractLsb'_0_128_append, extractLsb'_128_128_append]
    rfl
  have h24 : (ymmLow24Bytes (vpblendd256 perm 0#256 0xC0#8)).length = 24 := by
    rw [ymmLow24Bytes_eq_take, ymmBytes_eq_leBytes128]
    simp
  refine ⟨outPfx ++ ymmLow24Bytes (vpblendd256 perm 0#256 0xC0#8), hStep.1, ?_, ?_⟩
  · simp [h24]
  · rw [List.length_append, h24, hUpd.2, hOutElf, ← ymmLow24Bytes_eq_take]

private structure Avx2Align (pl : LinkPlacement) : Prop where
  off0   : (pl.atomAddr cst32_off0Atom.id &&& 31#64) = 0#64
  off80  : (pl.atomAddr cst32_off80Atom.id &&& 31#64) = 0#64
  offa0  : (pl.atomAddr cst32_offa0Atom.id &&& 31#64) = 0#64
  off100 : (pl.atomAddr cst32_off100Atom.id &&& 31#64) = 0#64
  off1a0 : (pl.atomAddr cst32_off1a0Atom.id &&& 31#64) = 0#64

private theorem bv64_and31_of_mod32 {x : BitVec 64} (h : x.toNat % 32 = 0) :
    (x &&& 31#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hMod : x.toNat &&& 31 = x.toNat % 32 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod x.toNat 5
  simp [hMod, h]

private theorem ctx_entails_avx2Align {ctx : X86.SepProp} [X86.SepPersistent ctx] {pl : LinkPlacement}
    (hCst32Off0 : ctx ⊢ RODataAtomLoaded cst32_off0Atom pl)
    (hCst32Off80 : ctx ⊢ RODataAtomLoaded cst32_off80Atom pl)
    (hCst32OffA0 : ctx ⊢ RODataAtomLoaded cst32_offa0Atom pl)
    (hCst32Off100 : ctx ⊢ RODataAtomLoaded cst32_off100Atom pl)
    (hCst32Off1A0 : ctx ⊢ RODataAtomLoaded cst32_off1a0Atom pl) :
    ctx ⊢ ⌜Avx2Align pl⌝ := by
  have h0 : ctx ⊢ ⌜(pl.atomAddr cst32_off0Atom.id &&& 31#64) = 0#64⌝ :=
    X86.Entails.trans (X86.Entails.trans hCst32Off0 (roDataAtomLoaded_bounds _ _))
      (X86.pure_elim fun h => X86.pure_intro (bv64_and31_of_mod32 h.1))
  have h80 : ctx ⊢ ⌜(pl.atomAddr cst32_off80Atom.id &&& 31#64) = 0#64⌝ :=
    X86.Entails.trans (X86.Entails.trans hCst32Off80 (roDataAtomLoaded_bounds _ _))
      (X86.pure_elim fun h => X86.pure_intro (bv64_and31_of_mod32 h.1))
  have ha0 : ctx ⊢ ⌜(pl.atomAddr cst32_offa0Atom.id &&& 31#64) = 0#64⌝ :=
    X86.Entails.trans (X86.Entails.trans hCst32OffA0 (roDataAtomLoaded_bounds _ _))
      (X86.pure_elim fun h => X86.pure_intro (bv64_and31_of_mod32 h.1))
  have h100 : ctx ⊢ ⌜(pl.atomAddr cst32_off100Atom.id &&& 31#64) = 0#64⌝ :=
    X86.Entails.trans (X86.Entails.trans hCst32Off100 (roDataAtomLoaded_bounds _ _))
      (X86.pure_elim fun h => X86.pure_intro (bv64_and31_of_mod32 h.1))
  have h1a0 : ctx ⊢ ⌜(pl.atomAddr cst32_off1a0Atom.id &&& 31#64) = 0#64⌝ :=
    X86.Entails.trans (X86.Entails.trans hCst32Off1A0 (roDataAtomLoaded_bounds _ _))
      (X86.pure_elim fun h => X86.pure_intro (bv64_and31_of_mod32 h.1))
  have hAll := pers_sepConj_pair h0 (pers_sepConj_pair h80 (pers_sepConj_pair ha0 (pers_sepConj_pair h100 h1a0)))
  refine X86.Entails.trans hAll ?_
  refine X86.pure_sepConj_elim_left fun a0 => ?_
  refine X86.pure_sepConj_elim_left fun a80 => ?_
  refine X86.pure_sepConj_elim_left fun aa0 => ?_
  refine X86.pure_sepConj_elim_left fun a100 => ?_
  exact X86.pure_elim fun a1a0 => X86.pure_intro ⟨a0, a80, aa0, a100, a1a0⟩

private theorem buf_step_assert_align {α : Type} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {rest : List PromotedOp} {env : List Val} {regs : RegEnv}
    {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}
    {a : BitVec 64}
    (hA : (a &&& 31#64) = 0#64)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.bool ((a &&& 31#64) == 0#64) :: env) regs k) Q x86BufRaw) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.assert 0) :: rest) (.bool ((a &&& 31#64) == 0#64) :: env) regs k) Q x86BufRaw :=
  BufFuncMReaches.assert (by simp [envGet, Val.asBool, hA]) hCont

private theorem bv64_sub_neg128 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 n - 0xffffffffffffff80#64 = a + BitVec.ofNat 64 (n + 128) := by
  have h : a + BitVec.ofNat 64 n - 0xffffffffffffff80#64 = a + BitVec.ofNat 64 n + 128#64 := by bv_omega
  rw [h]; exact bv64_add_ofNat_add a n 128

private theorem bv8_msb_ofNat64 {n : Nat} :
    ((BitVec.ofNat 64 n).truncate 8).slt 0#8 = decide (128 ≤ n % 256) := by
  have hSlt : ∀ x : BitVec 8, x.slt 0#8 = x.msb := by
    intro x; simp [BitVec.slt, BitVec.toInt_eq_msb_cond]
    cases x.msb <;> simp <;> omega
  rw [hSlt]
  have hTr : (BitVec.ofNat 64 n).truncate 8 = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq; simp []
  rw [hTr, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_ofNat]

local macro "avx2_raw" : tactic =>
  `(tactic| repeat (first
    | (refine raw_step_11 rfl ?_; try buf_pure)
    | (refine raw_step_12 rfl ?_; try buf_pure)
    | (refine raw_step_25 rfl ?_; try buf_pure)
    | (refine raw_step_32 rfl ?_; try buf_pure)
    | (refine raw_step_62_4 rfl ?_; try buf_pure)
    | (refine raw_step_114 rfl ?_; try buf_pure)
    | (refine raw_step_115 rfl ?_; try buf_pure)
    | (refine raw_step_117 rfl ?_; try buf_pure)
    | (refine raw_step_118 rfl ?_; try buf_pure)
    | (refine raw_step_119 rfl ?_; try buf_pure)
    | (refine raw_step_120 rfl ?_; try buf_pure)
    | (refine raw_step_121 rfl ?_; try buf_pure)
    | (refine raw_step_123 rfl ?_; try buf_pure)))

local macro "avx2_ro_load" idx:num : tactic =>
  `(tactic| (
    buf_load $idx
    · first
      | exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_cst32_lo _ _ _)
      | exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_cst32_hi _ _ _)
    try buf_pure))

local macro "avx2_ro_step" hAlign:ident : tactic =>
  `(tactic| repeat (first
    | (refine raw_step_11 rfl ?_; try buf_pure)
    | (refine raw_step_12 rfl ?_; try buf_pure)
    | (refine raw_step_25 rfl ?_; try buf_pure)
    | (refine raw_step_32 rfl ?_; try buf_pure)
    | (refine raw_step_62_4 rfl ?_; try buf_pure)
    | (refine raw_step_114 rfl ?_; try buf_pure)
    | (refine raw_step_115 rfl ?_; try buf_pure)
    | (refine raw_step_117 rfl ?_; try buf_pure)
    | (refine raw_step_121 rfl ?_; try buf_pure)
    | (refine raw_step_123 rfl ?_; try buf_pure)
    | (refine buf_step_assert_align (by
        dsimp only [avx2DecSymAddr]
        first
        | exact ($hAlign).off0
        | exact ($hAlign).off80
        | exact ($hAlign).offa0
        | exact ($hAlign).off100
        | exact ($hAlign).off1a0) ?_; try buf_pure)
    | avx2_ro_load 16
    | avx2_ro_load 17
    | avx2_ro_load 18
    | avx2_ro_load 19
    | avx2_ro_load 20
    | avx2_ro_load 21
    | avx2_ro_load 22
    | avx2_ro_load 23
    | avx2_ro_load 24
    | avx2_ro_load 25))

private theorem step_avx2_bail_B59
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx1 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 32 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid1 : decodeValidQuads (srcBytes.take (off + 32)) = some outPfx1)
    (hPLen1 : outPfx1.length = outPfx.length + 24)
    (hPfx1 : outBs.take outPfx1.length = outPfx1) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      59
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 32, bv64_add_ofNat_add outPtr outPfx.length 24, ← hPLen1]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx1 outlenInit
    flags64 carry64 (off + 32) hSrcLt hPad hOutLen hOffLe hFl hValid1 hPfx1

private theorem step_avx2_bail_B61
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx2 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 64 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid2 : decodeValidQuads (srcBytes.take (off + 64)) = some outPfx2)
    (hPLen2 : outPfx2.length = outPfx.length + 48)
    (hPfx2 : outBs.take outPfx2.length = outPfx2) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      61
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 64, bv64_add_ofNat_add outPtr outPfx.length 48, ← hPLen2]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx2 outlenInit
    flags64 carry64 (off + 64) hSrcLt hPad hOutLen hOffLe hFl hValid2 hPfx2

private theorem step_avx2_bail_B63
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx3 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 96 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid3 : decodeValidQuads (srcBytes.take (off + 96)) = some outPfx3)
    (hPLen3 : outPfx3.length = outPfx.length + 72)
    (hPfx3 : outBs.take outPfx3.length = outPfx3) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      63
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 96, bv64_add_ofNat_add outPtr outPfx.length 72, ← hPLen3]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx3 outlenInit
    flags64 carry64 (off + 96) hSrcLt hPad hOutLen hOffLe hFl hValid3 hPfx3

private theorem step_avx2_bail_B65
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx4 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 128 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid4 : decodeValidQuads (srcBytes.take (off + 128)) = some outPfx4)
    (hPLen4 : outPfx4.length = outPfx.length + 96)
    (hPfx4 : outBs.take outPfx4.length = outPfx4) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      65
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_sub_neg128 srcPtr off, bv64_add_ofNat_add outPtr outPfx.length 96, ← hPLen4]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx4 outlenInit
    flags64 carry64 (off + 128) hSrcLt hPad hOutLen hOffLe hFl hValid4 hPfx4

private theorem step_avx2_bail_B67
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx5 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 160 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid5 : decodeValidQuads (srcBytes.take (off + 160)) = some outPfx5)
    (hPLen5 : outPfx5.length = outPfx.length + 120)
    (hPfx5 : outBs.take outPfx5.length = outPfx5) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      67
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 160, bv64_add_ofNat_add outPtr outPfx.length 120, ← hPLen5]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx5 outlenInit
    flags64 carry64 (off + 160) hSrcLt hPad hOutLen hOffLe hFl hValid5 hPfx5

private theorem step_avx2_bail_B68
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx6 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 192 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid6 : decodeValidQuads (srcBytes.take (off + 192)) = some outPfx6)
    (hPLen6 : outPfx6.length = outPfx.length + 144)
    (hPfx6 : outBs.take outPfx6.length = outPfx6) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      68
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 192, bv64_add_ofNat_add outPtr outPfx.length 144, ← hPLen6]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx6 outlenInit
    flags64 carry64 (off + 192) hSrcLt hPad hOutLen hOffLe hFl hValid6 hPfx6

private theorem step_avx2_bail_B70
    (pl : LinkPlacement) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx outPfx7 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hOffLe : off + 224 ≤ srcBytes.length) (hFl : flags64.truncate 32 = 0#32)
    (hValid7 : decodeValidQuads (srcBytes.take (off + 224)) = some outPfx7)
    (hPLen7 : outPfx7.length = outPfx.length + 168)
    (hPfx7 : outBs.take outPfx7.length = outPfx7) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      70
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64 ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [bv64_add_ofNat_add srcPtr off 224, bv64_add_ofNat_add outPtr outPfx.length 168, ← hPLen7]
  exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx7 outlenInit
    flags64 carry64 (off + 224) hSrcLt hPad hOutLen hOffLe hFl hValid7 hPfx7

private theorem append_extractLsb'_128_0 (v : BitVec 256) :
    v.extractLsb' 128 128 ++ v.extractLsb' 0 128 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [show i < 128 by omega]
  · simp [show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]

private theorem decValidMask128_eq_direct (x : BitVec 128) :
    X86.computePackedIntExt .pshufb decLutLo (x &&& decMask0F) &&&
      X86.computePackedIntExt .pshufb decLutHi
        (X86.computeSseShift (.psrl .d32) x 4 &&& decMaskHiElf) =
      decValidMask128 decMaskHiElf decMask0F x := rfl

private theorem decReshuffle128_eq_direct (t : BitVec 128) :
    X86.computePackedIntExt .pshufb
      (X86.computePackedIntExt .pmaddwd
        (X86.computePackedIntExt .pmaddubsw t decMul1) decMul2)
      decShufMaskAvx2Elf =
      decReshuffle128 decShufMaskAvx2Elf t := rfl

private theorem blendps_trunc8_0_eq_c0 (a b : BitVec 128) :
    X86.computeBlendImm128 .blendps a b (BitVec.truncate 8 0#64) =
      X86.computeBlendImm128 .blendps a b 0xc0#8 :=
  blendps_imm_mask4 a b 0#8 0xc0#8 (by decide)

private theorem trunc8_12_eq : BitVec.truncate 8 12#64 = 0x0c#8 := rfl

private theorem bv64_add_ofNat_eq {a : BitVec 64} {m n : Nat} (h : m = n) :
    a + BitVec.ofNat 64 m = a + BitVec.ofNat 64 n := by subst h; rfl

private theorem outBs_le_2p64 {n len : Nat} (hSrcLt : n < 2 ^ 61) (hLen : len = decodedBufCap n) :
    len ≤ 2 ^ 64 := by
  rw [hLen]; unfold decodedBufCap; omega

private theorem buf_write_out_w128 (outPtr : BitVec 64) (outBs : List (BitVec 8))
    (off : Nat) (v : BitVec 128) (hBound : outBs.length ≤ 2 ^ 64) (hRange : off + 16 ≤ outBs.length) :
    (BufCell.init outPtr .full outBs).write (outPtr + BitVec.ofNat 64 off) .w128 (.v128 v) =
      some [.init outPtr .full (updateBytes outBs off (AsmCore.leBytes128 v))] :=
  BufCell.write_init_at outPtr outBs off .w128 (.v128 v) hBound hRange

private theorem step_avx2_B56
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 64 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      56
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  have hOutB := outBs_le_2p64 hSrcLt hOutLen
  by_cases hBit5 : 32 ≤ r14Nat % 64
  · have hNe := (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 5) (by decide)).mpr hBit5
    refine b_if_false (by simp only [beq_iff_eq, hNe, not_false_eq_true]) ?_
    b_enter; buf_pure
    buf_load 5
    · exact buf_read_src_w128 srcPtr srcBytes off (by omega) (by omega)
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 16)
        (buf_read_src_w128 srcPtr srcBytes (off + 16) (by omega) (by omega))
    buf_pure
    avx2_ro_step hAlign
    rw [append128_and_append128]
    by_cases hOk :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes off)) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk]) ?_
      have hAdv := avx2_chunk_advance (by omega : off + 45 ≤ srcBytes.length) hValid hOutLen hPfx hOk
      rcases hAdv with ⟨hOutRange, hOutLen1, outPfx1, hValid1, hPLen1, hPfx1⟩
      b_enter; buf_pure
      avx2_ro_step hAlign
      buf_store 1
      · exact buf_write_out_w128 outPtr outBs outPfx.length _ hOutB (by omega)
      b_mem; buf_pure
      buf_store 1
      · exact buf_write_at_of_eq (bv64_add_ofNat_add outPtr outPfx.length 16)
          (buf_write_out_w128 outPtr _ (outPfx.length + 16) _
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB)
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
      b_mem; buf_pure
      simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
        blendps_trunc8_0_eq_c0, trunc8_12_eq]
      exact step_avx2_bail_B59 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ outPfx outPfx1
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen1 (by omega) hFl hValid1 hPLen1 hPfx1
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk, not_false_eq_true]) ?_
      exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
        flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx
  · have hEq := bv8_trunc_and_pow2_eq (n := r14Nat) (k := 5) (by decide) hBit5
    refine b_if_true (by simp only [beq_iff_eq, hEq]) ?_
    exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx

private theorem step_avx2_B24
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hBit6 : 64 ≤ r14Nat % 128)
    (hOffRem : off + r14Nat % 128 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      24
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  have hOutB := outBs_le_2p64 hSrcLt hOutLen
  -- Chunk 0 validate (off + 0)
  buf_load 5
  · exact buf_read_src_w128 srcPtr srcBytes off (by omega) (by omega)
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 16)
      (buf_read_src_w128 srcPtr srcBytes (off + 16) (by omega) (by omega))
  buf_pure
  avx2_ro_step hAlign
  rw [append128_and_append128]
  by_cases hOk0 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes off)) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0]) ?_
    have hAdv0 := avx2_chunk_advance (by omega : off + 45 ≤ srcBytes.length) hValid hOutLen hPfx hOk0
    rcases hAdv0 with ⟨hOutRange0, hOutLen1, outPfx1, hValid1, hPLen1, hPfx1⟩
    -- B25: Chunk 0 store + Chunk 1 validate (off + 32)
    b_enter; buf_pure
    avx2_ro_step hAlign
    buf_store 1
    · exact buf_write_out_w128 outPtr outBs outPfx.length _ hOutB (by omega)
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (bv64_add_ofNat_add outPtr outPfx.length 16)
        (buf_write_out_w128 outPtr _ (outPfx.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 32)
        (buf_read_src_w128 srcPtr srcBytes (off + 32) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 32 + 16) (by omega) (by omega))
    buf_pure
    avx2_ro_step hAlign
    rw [append128_and_append128]
    by_cases hOk1 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1]) ?_
      have hOutB1 := outBs_le_2p64 hSrcLt hOutLen1
      have hAdv1 := avx2_chunk_advance (by omega : off + 32 + 45 ≤ srcBytes.length) hValid1 hOutLen1 hPfx1 hOk1
      rcases hAdv1 with ⟨hOutRange1, hOutLen2, outPfx2, hValid2, hPLen2, hPfx2⟩
      -- B26: Chunk 1 store + advance (+64/+48) → B56
      b_enter; buf_pure
      avx2_ro_step hAlign
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr _ outPfx1.length _ hOutB1 (by omega))
      b_mem; buf_pure
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr _ (outPfx1.length + 16) _
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB1)
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
      b_mem; buf_pure
      simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
        blendps_trunc8_0_eq_c0, trunc8_12_eq]
      rw [bv64_add_ofNat_add srcPtr off 64, bv64_add_ofNat_add outPtr outPfx.length 48,
        show outPfx.length + 48 = outPfx2.length by omega]
      exact step_avx2_B56 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ outPfx2
        outlenInit flags64 carry64 (off + 64) r14Nat hSrcLt hPad hOutLen2 hFl
        (by simpa [Nat.add_assoc] using hValid2) hPfx2 (by omega)
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1, not_false_eq_true]) ?_
      exact step_avx2_bail_B59 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad _ outPfx outPfx1
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen1 (by omega) hFl hValid1 hPLen1 hPfx1
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0, not_false_eq_true]) ?_
    exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx

private theorem step_avx2_B23
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 128 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      23
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  by_cases hBit6 : 64 ≤ r14Nat % 128
  · have hNe := (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 6) (by decide)).mpr hBit6
    refine b_if_false (by simp only [beq_iff_eq, hNe, not_false_eq_true]) ?_
    exact step_avx2_B24 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx
      outlenInit flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx hBit6 hOffRem
  · have hEq := bv8_trunc_and_pow2_eq (n := r14Nat) (k := 6) (by decide) hBit6
    refine b_if_true (by simp only [beq_iff_eq, hEq]) ?_
    exact step_avx2_B56 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx
      outlenInit flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx (by omega)

private theorem step_avx2_B53
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs1 outPfx outPfx1 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen1 : outBs1.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid1 : decodeValidQuads (srcBytes.take (off + 32)) = some outPfx1)
    (hPLen1 : outPfx1.length = outPfx.length + 24)
    (hPfx1 : outBs1.take outPfx1.length = outPfx1)
    (hBit7 : 128 ≤ r14Nat % 256)
    (hOffRem : off + r14Nat % 256 + 13 ≤ srcBytes.length)
    (hOk1 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32))) = 0#256) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      53
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
      , .v128 decLutHi, .v128 decLutLo, .v128 decLutRoll
      , .v128 (avx2DecPackPermIdxElf.extractLsb' 0 128), .v128 0#128
      , .v128 (AsmCore.word128OfBytesLE srcBytes (off + 32))
      , .v128 (X86.computeSseShift (.psrl .d32) (AsmCore.word128OfBytesLE srcBytes (off + 32)) 4 &&& decMaskHiElf)
      , .v128 decLutHi, .v128 decLutLo, .v128 decLutRoll
      , .v128 (avx2DecPackPermIdxElf.extractLsb' 128 128), .v128 0#128
      , .v128 (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16))
      , .v128 (X86.computeSseShift (.psrl .d32) (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) 4 &&& decMaskHiElf) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outlenInit)
      x86BufRaw := by
  b_mem
  have hOutB1 := outBs_le_2p64 hSrcLt hOutLen1
  have hAdv1 := avx2_chunk_advance (by omega : off + 32 + 45 ≤ srcBytes.length) hValid1 hOutLen1 hPfx1 hOk1
  rcases hAdv1 with ⟨hOutRange1, hOutLen2, outPfx2, hValid2, hPLen2, hPfx2⟩
  -- B53: Chunk 1 store + Chunk 2 validate (off + 64)
  b_enter; buf_pure
  avx2_ro_step hAlign
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr _ outPfx1.length _ hOutB1 (by omega))
  b_mem; buf_pure
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr _ (outPfx1.length + 16) _
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB1)
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
  b_mem; buf_pure
  simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
    blendps_trunc8_0_eq_c0, trunc8_12_eq]
  generalize hOut2Eq : updateBytes (updateBytes outBs1 _ _) _ _ = outBs2 at hOutLen2 hPfx2 ⊢
  clear hOut2Eq
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 64)
      (buf_read_src_w128 srcPtr srcBytes (off + 64) (by omega) (by omega))
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_read_src_w128 srcPtr srcBytes (off + 64 + 16) (by omega) (by omega))
  buf_pure
  avx2_ro_step hAlign
  rw [append128_and_append128]
  by_cases hOk2 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 64 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 64))) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk2]) ?_
    have hOutB2 := outBs_le_2p64 hSrcLt hOutLen2
    have hValid2' : decodeValidQuads (srcBytes.take (off + 64)) = some outPfx2 := by
      simpa [Nat.add_assoc] using hValid2
    have hAdv2 := avx2_chunk_advance (by omega : off + 64 + 45 ≤ srcBytes.length) hValid2' hOutLen2 hPfx2 hOk2
    rcases hAdv2 with ⟨hOutRange2, hOutLen3, outPfx3, hValid3, hPLen3, hPfx3⟩
    -- B54: Chunk 2 store + Chunk 3 validate (off + 96)
    b_enter; buf_pure
    avx2_ro_step hAlign
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr _ outPfx2.length _ hOutB2 (by omega))
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr _ (outPfx2.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB2)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    generalize hOut3Eq : updateBytes (updateBytes outBs2 _ _) _ _ = outBs3 at hOutLen3 hPfx3 ⊢
    clear hOut3Eq
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 96)
        (buf_read_src_w128 srcPtr srcBytes (off + 96) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 96 + 16) (by omega) (by omega))
    buf_pure
    avx2_ro_step hAlign
    rw [append128_and_append128]
    by_cases hOk3 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk3]) ?_
      have hOutB3 := outBs_le_2p64 hSrcLt hOutLen3
      have hValid3' : decodeValidQuads (srcBytes.take (off + 96)) = some outPfx3 := by
        simpa [Nat.add_assoc] using hValid3
      have hAdv3 := avx2_chunk_advance (by omega : off + 96 + 45 ≤ srcBytes.length) hValid3' hOutLen3 hPfx3 hOk3
      rcases hAdv3 with ⟨hOutRange3, hOutLen4, outPfx4, hValid4, hPLen4, hPfx4⟩
      -- B55: Chunk 3 store + advance (+128/+96) + bit 6 branch → B24 / B56
      b_enter; buf_pure
      avx2_ro_step hAlign
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr _ outPfx3.length _ hOutB3 (by omega))
      b_mem; buf_pure
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr _ (outPfx3.length + 16) _
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB3)
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
      b_mem; buf_pure
      simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
        blendps_trunc8_0_eq_c0, trunc8_12_eq]
      generalize hOut4Eq : updateBytes (updateBytes outBs3 _ _) _ _ = outBs4 at hOutLen4 hPfx4 ⊢
      clear hOut4Eq
      rw [bv64_sub_neg128 srcPtr off, bv64_add_ofNat_add outPtr outPfx.length 96,
        show outPfx.length + 96 = outPfx4.length by omega]
      have hValid4' : decodeValidQuads (srcBytes.take (off + 128)) = some outPfx4 := by
        simpa [Nat.add_assoc] using hValid4
      by_cases hBit6 : 64 ≤ r14Nat % 128
      · have hNe := (bv8_trunc_and_pow2_ne (n := r14Nat) (k := 6) (by decide)).mpr hBit6
        refine b_if_true (by simp only [bne_iff_ne, ne_eq, hNe, not_false_eq_true]) ?_
        exact step_avx2_B24 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs4 outPfx4
          outlenInit flags64 carry64 (off + 128) r14Nat hSrcLt hPad hOutLen4 hFl hValid4' hPfx4 hBit6 (by omega)
      · have hEq := bv8_trunc_and_pow2_eq (n := r14Nat) (k := 6) (by decide) hBit6
        refine b_if_false (by simp only [bne_iff_ne, ne_eq, hEq, not_true_eq_false]; decide) ?_
        exact step_avx2_B56 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs4 outPfx4
          outlenInit flags64 carry64 (off + 128) r14Nat hSrcLt hPad hOutLen4 hFl hValid4' hPfx4 (by omega)
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk3, not_false_eq_true]) ?_
      exact step_avx2_bail_B63 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs3 outPfx outPfx3
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen3 (by omega) hFl
        (by simpa [Nat.add_assoc] using hValid3) (by omega) hPfx3
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk2, not_false_eq_true]) ?_
    exact step_avx2_bail_B61 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs2 outPfx outPfx2
      outlenInit flags64 carry64 off hSrcLt hPad hOutLen2 (by omega) hFl
      (by simpa [Nat.add_assoc] using hValid2) (by omega) hPfx2

private theorem step_avx2_B51
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hBit7 : 128 ≤ r14Nat % 256)
    (hOffRem : off + r14Nat % 256 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      51
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  have hOutB := outBs_le_2p64 hSrcLt hOutLen
  -- Chunk 0 validate (off + 0)
  buf_load 5
  · exact buf_read_src_w128 srcPtr srcBytes off (by omega) (by omega)
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 16)
      (buf_read_src_w128 srcPtr srcBytes (off + 16) (by omega) (by omega))
  buf_pure
  avx2_ro_step hAlign
  rw [append128_and_append128]
  by_cases hOk0 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes off)) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0]) ?_
    have hAdv0 := avx2_chunk_advance (by omega : off + 45 ≤ srcBytes.length) hValid hOutLen hPfx hOk0
    rcases hAdv0 with ⟨hOutRange0, hOutLen1, outPfx1, hValid1, hPLen1, hPfx1⟩
    -- B52: Chunk 0 store + Chunk 1 validate (off + 32)
    b_enter; buf_pure
    avx2_ro_step hAlign
    buf_store 1
    · exact buf_write_out_w128 outPtr outBs outPfx.length _ hOutB (by omega)
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (bv64_add_ofNat_add outPtr outPfx.length 16)
        (buf_write_out_w128 outPtr _ (outPfx.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    generalize hOut1Eq : updateBytes (updateBytes outBs _ _) _ _ = outBs1 at hOutLen1 hPfx1 ⊢
    clear hOut1Eq
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 32)
        (buf_read_src_w128 srcPtr srcBytes (off + 32) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 32 + 16) (by omega) (by omega))
    buf_pure
    avx2_ro_step hAlign
    rw [append128_and_append128]
    by_cases hOk1 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1]) ?_
      exact step_avx2_B53 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outPfx outPfx1
        outlenInit flags64 carry64 off r14Nat hSrcLt hPad hOutLen1 hFl hValid1 hPLen1 hPfx1 hBit7 hOffRem hOk1
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1, not_false_eq_true]) ?_
      exact step_avx2_bail_B59 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outPfx outPfx1
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen1 (by omega) hFl hValid1 hPLen1 hPfx1
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0, not_false_eq_true]) ?_
    exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
      flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx

private theorem step_avx2_B22
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs outPfx : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outBs.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid : decodeValidQuads (srcBytes.take off) = some outPfx)
    (hPfx : outBs.take outPfx.length = outPfx)
    (hOffRem : off + r14Nat % 256 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      22
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
      , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
      , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  rw [BitVec.and_self]
  by_cases hBit7 : 128 ≤ r14Nat % 256
  · refine b_if_true (by rw [bv8_msb_ofNat64]; exact decide_eq_true hBit7) ?_
    exact step_avx2_B51 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx
      outlenInit flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx hBit7 hOffRem
  · refine b_if_false (by rw [bv8_msb_ofNat64, decide_eq_false hBit7]; decide) ?_
    exact step_avx2_B23 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx
      outlenInit flags64 carry64 off r14Nat hSrcLt hPad hOutLen hFl hValid hPfx (by omega)

private theorem packLanes_cst4_offc :
    X86.packLanes 32 (fun _ => BitVec.truncate 32 0x0f2f2f2f#64) 4 0#128 = decMaskHiElf := by
  decide

private theorem packLanes_cst4_off10 :
    X86.packLanes 32 (fun _ => BitVec.truncate 32 0x00011000#64) 4 0#128 = decMul2 := by
  decide

private theorem packLanes_s3_off2 :
    X86.packLanes 8 (fun _ => BitVec.truncate 8 0x0f#64) 16 0#128 = decMask0F := by
  decide

private theorem packLanes_s3_off3 :
    X86.packLanes 8 (fun _ => BitVec.truncate 8 0x2f#64) 16 0#128 = decMask2F := by
  decide

private theorem packLanes_s3_off4 :
    X86.packLanes 16 (fun _ => BitVec.truncate 16 0x0140#64) 8 0#128 = decMul1 := by
  decide

private theorem buf_read_cst4_32 (base : BitVec 64) (v : BitVec 32) :
    (BufCell.init base .discarded (AsmCore.leBytes32 v)).read base .w32 =
      some (.int .w32 v) := by
  have h := BufCell.read_init_w32 base .discarded (AsmCore.leBytes32 v) 0
    (by simp [AsmCore.leBytes32]) (by simp [AsmCore.leBytes32])
  simpa [BitVec.add_zero, ProofLib.X86.V4.word32OfBytesLE_leBytes32] using h

private theorem buf_read_s3_8 (base : BitVec 64) (v : BitVec 8) :
    (BufCell.init base .discarded [v]).read base .w8 =
      some (.int .w8 v) := by
  have h := BufCell.read_init_w8 base .discarded [v] 0 (by simp) (by simp)
  simpa [BitVec.add_zero] using h

private theorem buf_read_s3_off4 (base : BitVec 64) :
    (BufCell.init base .discarded (AsmCore.leBytes16 0x0140#16)).read base .w16 =
      some (.int .w16 0x0140#16) := by
  have h := BufCell.read_init_w16 base .discarded (AsmCore.leBytes16 0x0140#16) 0
    (by decide) (by decide)
  simpa [BitVec.add_zero] using h

private abbrev avx2LoopConsts : List Val :=
  [ .v128 decMaskHiElf, .v128 decLutHi, .v128 decMask0F, .v128 decLutLo
  , .v128 decMask2F, .v128 decLutRoll, .v128 decMul1, .v128 decMul2
  , .v128 decShufMaskAvx2Elf, .v128 (avx2DecPackPermIdxElf.extractLsb' 0 128), .v128 0#128
  , .v128 decMaskHiElf, .v128 decLutHi, .v128 decMask0F, .v128 decLutLo
  , .v128 decMask2F, .v128 decLutRoll, .v128 decMul1, .v128 decMul2
  , .v128 decShufMaskAvx2Elf, .v128 (avx2DecPackPermIdxElf.extractLsb' 128 128), .v128 0#128 ]

private abbrev avx2LoopMidArgs (xLo xHi : BitVec 128) : List Val :=
  [ .v128 decMaskHiElf, .v128 decLutHi, .v128 decMask0F, .v128 decLutLo
  , .v128 decMask2F, .v128 decLutRoll, .v128 decMul1, .v128 decMul2
  , .v128 decShufMaskAvx2Elf, .v128 (avx2DecPackPermIdxElf.extractLsb' 0 128), .v128 0#128
  , .v128 xLo, .v128 (X86.computeSseShift (.psrl .d32) xLo 4 &&& decMaskHiElf)
  , .v128 decMaskHiElf, .v128 decLutHi, .v128 decMask0F, .v128 decLutLo
  , .v128 decMask2F, .v128 decLutRoll, .v128 decMul1, .v128 decMul2
  , .v128 decShufMaskAvx2Elf, .v128 (avx2DecPackPermIdxElf.extractLsb' 128 128), .v128 0#128
  , .v128 xHi, .v128 (X86.computeSseShift (.psrl .d32) xHi 4 &&& decMaskHiElf) ]

local macro "b_enter_loop" : tactic =>
  `(tactic| (
    b_enter
    try dsimp only [ProofLib.V4.L2.Fact.resolveAliasAux, List.length, Nat.add_zero, Nat.reduceAdd]
    try buf_pure
    avx2_raw))

private theorem step_avx2_B19
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs5 outPfx outPfx5 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat iters : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen5 : outBs5.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid5 : decodeValidQuads (srcBytes.take (off + 160)) = some outPfx5)
    (hPLen5 : outPfx5.length = outPfx.length + 120)
    (hPfx5 : outBs5.take outPfx5.length = outPfx5)
    (hItersPos : 0 < iters)
    (hInv : off + iters * 256 + r14Nat % 256 + 13 ≤ srcBytes.length)
    (hOk5 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 160 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 160))) = 0#256)
    (hNext : ∀ (outBs8 outPfx8 : List (BitVec 8)),
      0 < iters - 1 →
      outBs8.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take (off + 256)) = some outPfx8 →
      outBs8.take outPfx8.length = outPfx8 →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        13
        ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
         , .int .w64 (srcPtr + BitVec.ofNat 64 (off + 256)), .int .w64 (ab 0 + 168#64)
         , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
         , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx8.length)
         , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
         , .int .w64 (BitVec.ofNat 64 (iters - 1)) ] ++ avx2LoopConsts)
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs8 outlenInit)
        x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      19
      ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
       , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
       , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
       , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
       , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
       , .int .w64 (BitVec.ofNat 64 iters) ] ++
       avx2LoopMidArgs (AsmCore.word128OfBytesLE srcBytes (off + 160))
                       (AsmCore.word128OfBytesLE srcBytes (off + 160 + 16)))
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs5 outlenInit)
      x86BufRaw := by
  b_mem
  have hOutB5 := outBs_le_2p64 hSrcLt hOutLen5
  have hAdv5 := avx2_chunk_advance (by omega : off + 160 + 45 ≤ srcBytes.length) hValid5 hOutLen5 hPfx5 hOk5
  rcases hAdv5 with ⟨hOutRange5, hOutLen6, outPfx6, hValid6, hPLen6, hPfx6⟩
  -- B19: Chunk 5 store (+120) + Chunk 6 validate (off + 192)
  b_enter_loop
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr outBs5 outPfx5.length _ hOutB5 (by omega))
  b_mem; buf_pure
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr _ (outPfx5.length + 16) _
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB5)
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
  b_mem; buf_pure
  simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
    blendps_trunc8_0_eq_c0, trunc8_12_eq]
  generalize hOut6Eq : updateBytes (updateBytes outBs5 _ _) _ _ = outBs6 at hOutLen6 hPfx6 ⊢
  clear hOut6Eq
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 192)
      (buf_read_src_w128 srcPtr srcBytes (off + 192) (by omega) (by omega))
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_read_src_w128 srcPtr srcBytes (off + 192 + 16) (by omega) (by omega))
  buf_pure; avx2_raw
  rw [append128_and_append128]
  by_cases hOk6 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 192 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 192))) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk6]) ?_
    have hOutB6 := outBs_le_2p64 hSrcLt hOutLen6
    have hValid6' : decodeValidQuads (srcBytes.take (off + 192)) = some outPfx6 := by
      simpa [Nat.add_assoc] using hValid6
    have hAdv6 := avx2_chunk_advance (by omega : off + 192 + 45 ≤ srcBytes.length) hValid6' hOutLen6 hPfx6 hOk6
    rcases hAdv6 with ⟨hOutRange6, hOutLen7, outPfx7, hValid7, hPLen7, hPfx7⟩
    -- B20: Chunk 6 store (+144) + Chunk 7 validate (off + 224)
    b_enter_loop
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr outBs6 outPfx6.length _ hOutB6 (by omega))
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr _ (outPfx6.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB6)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    generalize hOut7Eq : updateBytes (updateBytes outBs6 _ _) _ _ = outBs7 at hOutLen7 hPfx7 ⊢
    clear hOut7Eq
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 224)
        (buf_read_src_w128 srcPtr srcBytes (off + 224) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 224 + 16) (by omega) (by omega))
    buf_pure; avx2_raw
    rw [append128_and_append128]
    by_cases hOk7 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 224 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 224))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk7]) ?_
      have hOutB7 := outBs_le_2p64 hSrcLt hOutLen7
      have hValid7' : decodeValidQuads (srcBytes.take (off + 224)) = some outPfx7 := by
        simpa [Nat.add_assoc] using hValid7
      have hAdv7 := avx2_chunk_advance (by omega : off + 224 + 45 ≤ srcBytes.length) hValid7' hOutLen7 hPfx7 hOk7
      rcases hAdv7 with ⟨hOutRange7, hOutLen8, outPfx8, hValid8, hPLen8, hPfx8⟩
      -- B21: Chunk 7 store (+168) + advance (+256/+192, iters - 1) → B13 / B22
      b_enter_loop
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr outBs7 outPfx7.length _ hOutB7 (by omega))
      b_mem; buf_pure
      buf_store 1
      · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
          (buf_write_out_w128 outPtr _ (outPfx7.length + 16) _
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB7)
            (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
      b_mem; buf_pure
      simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
        blendps_trunc8_0_eq_c0, trunc8_12_eq]
      generalize hOut8Eq : updateBytes (updateBytes outBs7 _ _) _ _ = outBs8 at hOutLen8 hPfx8 ⊢
      clear hOut8Eq
      have hSubI : BitVec.ofNat 64 iters + 0xffffffffffffffff#64 = BitVec.ofNat 64 (iters - 1) :=
        bv64_sub_ofNat_1 hItersPos (by omega)
      have hValid8' : decodeValidQuads (srcBytes.take (off + 256)) = some outPfx8 := by
        simpa [Nat.add_assoc] using hValid8
      rw [hSubI, bv64_add_ofNat_add srcPtr off 256, bv64_add_ofNat_add outPtr outPfx.length 192,
        show outPfx.length + 192 = outPfx8.length by omega]
      refine (Nat.eq_or_lt_of_le (show 1 ≤ iters by omega)).elim (fun hOne => ?_) (fun hGt1 => ?_)
      · have hZ : BitVec.ofNat 64 (iters - 1) = 0#64 := by rw [show iters - 1 = 0 by omega]
        refine b_if_false (by simp only [bne_iff_ne, ne_eq, hZ, not_true_eq_false, not_false_eq_true]) ?_
        exact step_avx2_B22 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs8 outPfx8
          outlenInit flags64 carry64 (off + 256) r14Nat hSrcLt hPad hOutLen8 hFl hValid8' hPfx8 (by omega)
      · have hNZ : BitVec.ofNat 64 (iters - 1) ≠ 0#64 := bv64_ofNat_ne_zero (by omega) (by omega)
        refine b_if_true (by simp only [bne_iff_ne, ne_eq, hNZ, not_false_eq_true]) ?_
        exact hNext outBs8 outPfx8 (by omega) hOutLen8 hValid8' hPfx8
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk7, not_false_eq_true]) ?_
      exact step_avx2_bail_B70 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs7 outPfx outPfx7
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen7 (by omega) hFl
        (by simpa [Nat.add_assoc] using hValid7) (by omega) hPfx7
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk6, not_false_eq_true]) ?_
    exact step_avx2_bail_B68 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs6 outPfx outPfx6
      outlenInit flags64 carry64 off hSrcLt hPad hOutLen6 (by omega) hFl
      (by simpa [Nat.add_assoc] using hValid6) (by omega) hPfx6

private theorem step_avx2_B17
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs3 outPfx outPfx3 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat iters : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen3 : outBs3.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid3 : decodeValidQuads (srcBytes.take (off + 96)) = some outPfx3)
    (hPLen3 : outPfx3.length = outPfx.length + 72)
    (hPfx3 : outBs3.take outPfx3.length = outPfx3)
    (hItersPos : 0 < iters)
    (hInv : off + iters * 256 + r14Nat % 256 + 13 ≤ srcBytes.length)
    (hOk3 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96))) = 0#256)
    (hNext : ∀ (outBs8 outPfx8 : List (BitVec 8)),
      0 < iters - 1 →
      outBs8.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take (off + 256)) = some outPfx8 →
      outBs8.take outPfx8.length = outPfx8 →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        13
        ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
         , .int .w64 (srcPtr + BitVec.ofNat 64 (off + 256)), .int .w64 (ab 0 + 168#64)
         , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
         , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx8.length)
         , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
         , .int .w64 (BitVec.ofNat 64 (iters - 1)) ] ++ avx2LoopConsts)
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs8 outlenInit)
        x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      17
      ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
       , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
       , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
       , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
       , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
       , .int .w64 (BitVec.ofNat 64 iters) ] ++
       avx2LoopMidArgs (AsmCore.word128OfBytesLE srcBytes (off + 96))
                       (AsmCore.word128OfBytesLE srcBytes (off + 96 + 16)))
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs3 outlenInit)
      x86BufRaw := by
  b_mem
  have hOutB3 := outBs_le_2p64 hSrcLt hOutLen3
  have hAdv3 := avx2_chunk_advance (by omega : off + 96 + 45 ≤ srcBytes.length) hValid3 hOutLen3 hPfx3 hOk3
  rcases hAdv3 with ⟨hOutRange3, hOutLen4, outPfx4, hValid4, hPLen4, hPfx4⟩
  -- B17: Chunk 3 store (+72) + Chunk 4 validate (off + 128)
  b_enter_loop
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr outBs3 outPfx3.length _ hOutB3 (by omega))
  b_mem; buf_pure
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr _ (outPfx3.length + 16) _
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB3)
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
  b_mem; buf_pure
  simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
    blendps_trunc8_0_eq_c0, trunc8_12_eq]
  generalize hOut4Eq : updateBytes (updateBytes outBs3 _ _) _ _ = outBs4 at hOutLen4 hPfx4 ⊢
  clear hOut4Eq
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 128)
      (buf_read_src_w128 srcPtr srcBytes (off + 128) (by omega) (by omega))
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_read_src_w128 srcPtr srcBytes (off + 128 + 16) (by omega) (by omega))
  buf_pure; avx2_raw
  rw [append128_and_append128]
  by_cases hOk4 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 128 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 128))) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk4]) ?_
    have hOutB4 := outBs_le_2p64 hSrcLt hOutLen4
    have hValid4' : decodeValidQuads (srcBytes.take (off + 128)) = some outPfx4 := by
      simpa [Nat.add_assoc] using hValid4
    have hAdv4 := avx2_chunk_advance (by omega : off + 128 + 45 ≤ srcBytes.length) hValid4' hOutLen4 hPfx4 hOk4
    rcases hAdv4 with ⟨hOutRange4, hOutLen5, outPfx5, hValid5, hPLen5, hPfx5⟩
    -- B18: Chunk 4 store (+96) + Chunk 5 validate (off + 160)
    b_enter_loop
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr outBs4 outPfx4.length _ hOutB4 (by omega))
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr _ (outPfx4.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB4)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    generalize hOut5Eq : updateBytes (updateBytes outBs4 _ _) _ _ = outBs5 at hOutLen5 hPfx5 ⊢
    clear hOut5Eq
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 160)
        (buf_read_src_w128 srcPtr srcBytes (off + 160) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 160 + 16) (by omega) (by omega))
    buf_pure; avx2_raw
    rw [append128_and_append128]
    by_cases hOk5 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 160 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 160))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk5]) ?_
      exact step_avx2_B19 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs5 outPfx outPfx5
        outlenInit flags64 carry64 off r14Nat iters hSrcLt hPad hOutLen5 hFl
        (by simpa [Nat.add_assoc] using hValid5) (by omega) hPfx5 hItersPos hInv hOk5 hNext
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk5, not_false_eq_true]) ?_
      exact step_avx2_bail_B67 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs5 outPfx outPfx5
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen5 (by omega) hFl
        (by simpa [Nat.add_assoc] using hValid5) (by omega) hPfx5
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk4, not_false_eq_true]) ?_
    exact step_avx2_bail_B65 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs4 outPfx outPfx4
      outlenInit flags64 carry64 off hSrcLt hPad hOutLen4 (by omega) hFl
      (by simpa [Nat.add_assoc] using hValid4) (by omega) hPfx4

private theorem step_avx2_B15
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad outBs1 outPfx outPfx1 : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (off r14Nat iters : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen1 : outBs1.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hValid1 : decodeValidQuads (srcBytes.take (off + 32)) = some outPfx1)
    (hPLen1 : outPfx1.length = outPfx.length + 24)
    (hPfx1 : outBs1.take outPfx1.length = outPfx1)
    (hItersPos : 0 < iters)
    (hInv : off + iters * 256 + r14Nat % 256 + 13 ≤ srcBytes.length)
    (hOk1 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32))) = 0#256)
    (hNext : ∀ (outBs8 outPfx8 : List (BitVec 8)),
      0 < iters - 1 →
      outBs8.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take (off + 256)) = some outPfx8 →
      outBs8.take outPfx8.length = outPfx8 →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        13
        ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
         , .int .w64 (srcPtr + BitVec.ofNat 64 (off + 256)), .int .w64 (ab 0 + 168#64)
         , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
         , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx8.length)
         , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
         , .int .w64 (BitVec.ofNat 64 (iters - 1)) ] ++ avx2LoopConsts)
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs8 outlenInit)
        x86BufRaw) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      15
      ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
       , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
       , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
       , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
       , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
       , .int .w64 (BitVec.ofNat 64 iters) ] ++
       avx2LoopMidArgs (AsmCore.word128OfBytesLE srcBytes (off + 32))
                       (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)))
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outlenInit)
      x86BufRaw := by
  b_mem
  have hOutB1 := outBs_le_2p64 hSrcLt hOutLen1
  have hAdv1 := avx2_chunk_advance (by omega : off + 32 + 45 ≤ srcBytes.length) hValid1 hOutLen1 hPfx1 hOk1
  rcases hAdv1 with ⟨hOutRange1, hOutLen2, outPfx2, hValid2, hPLen2, hPfx2⟩
  -- B15: Chunk 1 store (+24) + Chunk 2 validate (off + 64)
  b_enter_loop
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr outBs1 outPfx1.length _ hOutB1 (by omega))
  b_mem; buf_pure
  buf_store 1
  · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_write_out_w128 outPtr _ (outPfx1.length + 16) _
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB1)
        (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
  b_mem; buf_pure
  simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
    blendps_trunc8_0_eq_c0, trunc8_12_eq]
  generalize hOut2Eq : updateBytes (updateBytes outBs1 _ _) _ _ = outBs2 at hOutLen2 hPfx2 ⊢
  clear hOut2Eq
  buf_load 5
  · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 64)
      (buf_read_src_w128 srcPtr srcBytes (off + 64) (by omega) (by omega))
  buf_pure
  buf_load 5
  · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
      (buf_read_src_w128 srcPtr srcBytes (off + 64 + 16) (by omega) (by omega))
  buf_pure; avx2_raw
  rw [append128_and_append128]
  by_cases hOk2 :
      (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 64 + 16)) ++
       decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 64))) = 0#256
  · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk2]) ?_
    have hOutB2 := outBs_le_2p64 hSrcLt hOutLen2
    have hValid2' : decodeValidQuads (srcBytes.take (off + 64)) = some outPfx2 := by
      simpa [Nat.add_assoc] using hValid2
    have hAdv2 := avx2_chunk_advance (by omega : off + 64 + 45 ≤ srcBytes.length) hValid2' hOutLen2 hPfx2 hOk2
    rcases hAdv2 with ⟨hOutRange2, hOutLen3, outPfx3, hValid3, hPLen3, hPfx3⟩
    -- B16: Chunk 2 store (+48) + Chunk 3 validate (off + 96)
    b_enter_loop
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr outBs2 outPfx2.length _ hOutB2 (by omega))
    b_mem; buf_pure
    buf_store 1
    · exact buf_write_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_write_out_w128 outPtr _ (outPfx2.length + 16) _
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB2)
          (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
    b_mem; buf_pure
    simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
      blendps_trunc8_0_eq_c0, trunc8_12_eq]
    generalize hOut3Eq : updateBytes (updateBytes outBs2 _ _) _ _ = outBs3 at hOutLen3 hPfx3 ⊢
    clear hOut3Eq
    buf_load 5
    · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 96)
        (buf_read_src_w128 srcPtr srcBytes (off + 96) (by omega) (by omega))
    buf_pure
    buf_load 5
    · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
        (buf_read_src_w128 srcPtr srcBytes (off + 96 + 16) (by omega) (by omega))
    buf_pure; avx2_raw
    rw [append128_and_append128]
    by_cases hOk3 :
        (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96 + 16)) ++
         decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 96))) = 0#256
    · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk3]) ?_
      exact step_avx2_B17 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs3 outPfx outPfx3
        outlenInit flags64 carry64 off r14Nat iters hSrcLt hPad hOutLen3 hFl
        (by simpa [Nat.add_assoc] using hValid3) (by omega) hPfx3 hItersPos hInv hOk3 hNext
    · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk3, not_false_eq_true]) ?_
      exact step_avx2_bail_B63 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs3 outPfx outPfx3
        outlenInit flags64 carry64 off hSrcLt hPad hOutLen3 (by omega) hFl
        (by simpa [Nat.add_assoc] using hValid3) (by omega) hPfx3
  · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk2, not_false_eq_true]) ?_
    exact step_avx2_bail_B61 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs2 outPfx outPfx2
      outlenInit flags64 carry64 off hSrcLt hPad hOutLen2 (by omega) hFl
      (by simpa [Nat.add_assoc] using hValid2) (by omega) hPfx2

private theorem step_avx2_B13
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (r14Nat : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hFl : flags64.truncate 32 = 0#32)
    (iters : Nat) :
    ∀ (off : Nat) (outBs outPfx : List (BitVec 8)),
      0 < iters →
      outBs.length = decodedBufCap srcBytes.length →
      decodeValidQuads (srcBytes.take off) = some outPfx →
      outBs.take outPfx.length = outPfx →
      off + iters * 256 + r14Nat % 256 + 13 ≤ srcBytes.length →
      BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
        (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
        13
        ([ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
         , .int .w64 (srcPtr + BitVec.ofNat 64 off), .int .w64 (ab 0 + 168#64)
         , .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
         , .int .w64 (statePtr + 9#64), .int .w64 (outPtr + BitVec.ofNat 64 outPfx.length)
         , .int .w64 carry64, .int .w64 (BitVec.ofNat 64 r14Nat)
         , .int .w64 (BitVec.ofNat 64 iters) ] ++ avx2LoopConsts)
        (initRegs avx2DecPlan)
        (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outlenInit)
        x86BufRaw := by
  induction iters with
  | zero => intro _ _ _ hPos; omega
  | succ k ih =>
      intro off outBs outPfx hItersPos hOutLen hValid hPfx hInv
      b_mem; b_enter; buf_pure
      have hOutB := outBs_le_2p64 hSrcLt hOutLen
      -- B13: Chunk 0 validate (off + 0)
      buf_load 5
      · exact buf_read_src_w128 srcPtr srcBytes off (by omega) (by omega)
      buf_pure
      buf_load 5
      · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 16)
          (buf_read_src_w128 srcPtr srcBytes (off + 16) (by omega) (by omega))
      buf_pure; avx2_raw
      rw [append128_and_append128]
      by_cases hOk0 :
          (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 16)) ++
           decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes off)) = 0#256
      · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0]) ?_
        have hAdv0 := avx2_chunk_advance (by omega : off + 45 ≤ srcBytes.length) hValid hOutLen hPfx hOk0
        rcases hAdv0 with ⟨hOutRange0, hOutLen1, outPfx1, hValid1, hPLen1, hPfx1⟩
        -- B14: Chunk 0 store (+0) + Chunk 1 validate (off + 32)
        b_enter_loop
        buf_store 1
        · exact buf_write_out_w128 outPtr outBs outPfx.length _ hOutB (by omega)
        b_mem; buf_pure
        buf_store 1
        · exact buf_write_at_of_eq (bv64_add_ofNat_add outPtr outPfx.length 16)
            (buf_write_out_w128 outPtr _ (outPfx.length + 16) _
              (by rw [updateBytes_length _ _ _ (by simp []; omega)]; exact hOutB)
              (by rw [updateBytes_length _ _ _ (by simp []; omega)]; omega))
        b_mem; buf_pure
        simp only [decTranslate128_norm, decReshuffle128_eq_direct, append_extractLsb'_128_0,
          blendps_trunc8_0_eq_c0, trunc8_12_eq]
        generalize hOut1Eq : updateBytes (updateBytes outBs _ _) _ _ = outBs1 at hOutLen1 hPfx1 ⊢
        clear hOut1Eq
        buf_load 5
        · exact buf_read_at_of_eq (bv64_add_ofNat_add srcPtr off 32)
            (buf_read_src_w128 srcPtr srcBytes (off + 32) (by omega) (by omega))
        buf_pure
        buf_load 5
        · exact buf_read_at_of_eq (by (repeat rw [bv64_add_ofNat_add]); try exact bv64_add_ofNat_eq (by omega))
            (buf_read_src_w128 srcPtr srcBytes (off + 32 + 16) (by omega) (by omega))
        buf_pure; avx2_raw
        rw [append128_and_append128]
        by_cases hOk1 :
            (decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32 + 16)) ++
             decValidMask128 decMaskHiElf decMask0F (AsmCore.word128OfBytesLE srcBytes (off + 32))) = 0#256
        · refine b_if_true (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1]) ?_
          exact step_avx2_B15 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outPfx outPfx1
            outlenInit flags64 carry64 off r14Nat (k + 1) hSrcLt hPad hOutLen1 hFl hValid1 hPLen1 hPfx1
            hItersPos hInv hOk1 (fun outBs8 outPfx8 hKPos hL8 hV8 hP8 =>
              ih (off + 256) outBs8 outPfx8 hKPos hL8 hV8 hP8 (by omega))
        · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk1, not_false_eq_true]) ?_
          exact step_avx2_bail_B59 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs1 outPfx outPfx1
            outlenInit flags64 carry64 off hSrcLt hPad hOutLen1 (by omega) hFl hValid1 hPLen1 hPfx1
      · refine b_if_false (by simp only [decValidMask128_eq_direct, beq_iff_eq, hOk0, not_false_eq_true]) ?_
        exact step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outBs outPfx outlenInit
          flags64 carry64 off hSrcLt hPad hOutLen (by omega) hFl hValid hPfx

private theorem step_avx2_B12
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (flags64 carry64 : BitVec 64) (r14Nat iters : Nat)
    (hSrcLt : srcBytes.length < 2 ^ 61) (hPad : statePad.length = 3)
    (hOutLen : outInit.length = decodedBufCap srcBytes.length)
    (hFl : flags64.truncate 32 = 0#32)
    (hItersPos : 0 < iters)
    (hInv : iters * 256 + r14Nat % 256 + 13 ≤ srcBytes.length) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes (decodedBufCap srcBytes.length))
      12
      [ .int .w64 flags64, .int .w64 outPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 (ab 0 + 168#64), .int .w64 srcPtr, .int .w64 statePtr, .int .w64 outlenPtr
      , .int .w64 (statePtr + 9#64), .int .w64 carry64
      , .int .w64 (BitVec.ofNat 64 r14Nat), .int .w64 (BitVec.ofNat 64 iters) ]
      (initRegs avx2DecPlan)
      (workMem pl ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outInit outlenInit)
      x86BufRaw := by
  b_mem; b_enter; buf_pure
  -- ymm0 = decMaskHiElf (cst4_offc, cell 11)
  buf_load 11
  · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_cst4_32 _ 0x0f2f2f2f#32)
  buf_pure
  refine raw_step_120 rfl ?_; rw [packLanes_cst4_offc]; buf_pure
  -- ymm1 = decLutHi (cst32_off0, cell 16)
  refine buf_step_assert_align (by dsimp only [avx2DecSymAddr]; exact hAlign.off0) ?_
  avx2_ro_load 16; avx2_ro_load 16
  -- ymm2 = decMask0F (s3_off2, cell 13)
  buf_load 13
  · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_s3_8 _ 0x0f#8)
  buf_pure
  refine raw_step_118 rfl ?_; rw [packLanes_s3_off2]; buf_pure
  -- ymm3 = decLutLo (cst32_off80, cell 19)
  refine buf_step_assert_align (by dsimp only [avx2DecSymAddr]; exact hAlign.off80) ?_
  avx2_ro_load 19; avx2_ro_load 19
  -- ymm4 = decMask2F (s3_off3, cell 14)
  buf_load 14
  · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_s3_8 _ 0x2f#8)
  buf_pure
  refine raw_step_118 rfl ?_; rw [packLanes_s3_off3]; buf_pure
  -- ymm5 = decLutRoll (cst32_offa0, cell 20)
  refine buf_step_assert_align (by dsimp only [avx2DecSymAddr]; exact hAlign.offa0) ?_
  avx2_ro_load 20; avx2_ro_load 20
  -- ymm6 = decMul1 (s3_off4, cell 15)
  buf_load 15
  · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_s3_off4 _)
  buf_pure
  refine raw_step_119 rfl ?_; rw [packLanes_s3_off4]; buf_pure
  -- ymm7 = decMul2 (cst4_off10, cell 12)
  buf_load 12
  · exact buf_read_at_of_eq (by dsimp only [avx2DecSymAddr]; rfl) (buf_read_cst4_32 _ 0x00011000#32)
  buf_pure
  refine raw_step_120 rfl ?_; rw [packLanes_cst4_off10]; buf_pure
  -- ymm8 = decShufMaskAvx2Elf (cst32_off1a0, cell 24)
  refine buf_step_assert_align (by dsimp only [avx2DecSymAddr]; exact hAlign.off1a0) ?_
  avx2_ro_load 24; avx2_ro_load 24
  -- ymm9 = avx2DecPackPermIdxElf (cst32_off100, cell 23)
  refine buf_step_assert_align (by dsimp only [avx2DecSymAddr]; exact hAlign.off100) ?_
  avx2_ro_load 23; avx2_ro_load 23
  simpa [BitVec.add_zero, initRegs, avx2DecPlan, avx2LoopConsts] using
    step_avx2_B13 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes statePad outlenInit
      flags64 carry64 r14Nat hSrcLt hPad hFl iters 0 outInit [] hItersPos hOutLen rfl rfl (by omega)

private theorem buf_step_term_switch0 {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {env : List Val} {regs : RegEnv} {m : BufMem}
    {arms : List (BlockId × List VarId)} {b0 : BlockId}
    {argVars : List VarId} {rest : List (BlockId × List VarId)} {vs : List Val}
    {QS : StepOutcome → BufMem → Prop}
    (hArms : arms = (b0, argVars) :: rest)
    (hIdx : (envGet env 0).asNat = 0)
    (hVs : envGetList env argVars = vs)
    (hQ : QS (.jump b0 vs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs
      (fun e r => evalPromotedTerm (.switch 0 arms) e r)) QS x86BufRaw := by
  subst hArms
  simp only [evalPromotedOps, evalPromotedTerm, hIdx, List.getElem?_cons_zero, hVs]
  exact BufFuncMReaches.ret hQ

private theorem avx2Decode_bufReaches
    (pl : LinkPlacement) (hAlign : Avx2Align pl) (ab : AllocaId → BitVec 64)
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (arg5 : Val)
    (hSrcLt : srcBytes.length < 2 ^ 61)
    (hOutLen : outInit.length = decodedBufCap srcBytes.length)
    (hPadLen : statePad.length = 3) :
    BufReaches avx2DecPfn (avx2DecSymAddr pl) ab 0#64
      (avx2DecStop pl ab statePtr srcPtr outPtr outlenPtr srcBytes outInit.length)
      0
      [ .int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
      , .int .w64 outPtr, .int .w64 outlenPtr, arg5 ]
      (initRegs avx2DecPlan)
      ([ .init statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad)
       , .init outPtr .full outInit
       , .init outlenPtr .full (AsmCore.leBytes64 outlenInit)
       , .uninit (ab 0 + 124#64) 2
       , .uninit (ab 0 + 126#64) 1
       , .init srcPtr .discarded srcBytes ] ++ roMem pl)
      x86BufRaw := by
  rcases statePad with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> simp at hPadLen
  have hStLen : (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]).length = 12 := by
    simp [base64StateBytes]
  rw [hOutLen]
  b_enter; buf_pure
  -- Load bytes (0#32), flags (0#32), carry (0#8), padHi (p2), store padHi to cell 4, load padLo, store padLo to cell 3
  buf_load 0
  · exact buf_read_at_of_eq (by rw [BitVec.add_zero])
      (BufCell.read_init_w32 statePtr .full _ 0 (by omega) (by omega))
  buf_pure
  buf_load 0
  · exact BufCell.read_init_w32 statePtr .full _ 4 (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact BufCell.read_init_w8 statePtr .full _ 8 (by omega) (by omega)
  buf_pure
  buf_load 0
  · exact BufCell.read_init_w8 statePtr .full _ 11 (by omega) (by omega)
  buf_pure
  buf_store 4
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_uninit_zero_eq (ab 0 + 126#64) .w8 _)
  b_mem; buf_pure
  buf_load 0
  · exact BufCell.read_init_w16 statePtr .full _ 9 (by omega) (by omega)
  buf_pure
  buf_store 3
  · exact buf_write_at_of_eq (by bv_omega)
      (BufCell.write_uninit_zero_eq (ab 0 + 124#64) .w16 _)
  b_mem; buf_pure
  -- Simplify all constant reads from `base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]`
  have hBytes0 : AsmCore.word32OfBytesLE (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) 0 = 0#32 := by
    simp [base64StateBytes, AsmCore.word32OfBytesLE, AsmCore.leBytes32]
  have hFlags0 : AsmCore.word32OfBytesLE (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) 4 = 0#32 := by
    simp [base64StateBytes, AsmCore.word32OfBytesLE, AsmCore.leBytes32]
  have hCarry0 : (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])[8]'(by omega) = 0#8 := by
    simp [base64StateBytes, AsmCore.leBytes32]
  have hPad2 : (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2])[11]'(by omega) = p2 := by
    simp [base64StateBytes, AsmCore.leBytes32]
  have hPadLo : Val.encodeLE .w16 (.int .w16 (AsmCore.word16OfBytesLE (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) 9)) = [p0, p1] := by
    have h16 : AsmCore.word16OfBytesLE (base64StateBytes 0#32 0#32 0#8 [p0, p1, p2]) 9 =
        AsmCore.word16OfBytesLE [p0, p1] 0 := by
      simp [base64StateBytes, AsmCore.leBytes32, AsmCore.word16OfBytesLE]
    rw [h16]; exact leBytes16_word16_pair p0 p1
  have hPadHi : Val.encodeLE .w8 (.int .w8 p2) = [p2] := rfl
  rw [hBytes0, hFlags0, hCarry0, hPad2, hPadLo, hPadHi]
  refine b_if_true (by simp) ?_
  -- B2: r9 = statePtr + 9#64, bytes > 3 → false → B3
  b_enter; buf_pure
  refine b_if_false (by decide) ?_
  -- B3: switch on bytes = 0 → arm 0 = B4
  b_enter; buf_pure
  refine buf_step_term_switch0 rfl rfl rfl ?_
  simp only [envGetList, List.map, envGet, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  -- B4: len ≥ 45 → B11 else B5
  b_enter; buf_pure
  have hCmp45 : (45#64).ule (BitVec.ofNat 64 srcBytes.length) = decide (45 ≤ srcBytes.length) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : srcBytes.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 45 < 2 ^ 64)]
  by_cases hGe45 : 45 ≤ srcBytes.length
  · refine b_if_true (by simp only [hCmp45, decide_eq_true hGe45]) ?_
    -- B11: r14 = len - 13, r15 = r14 >>> 8
    b_enter; buf_pure
    have hSub13 : BitVec.ofNat 64 srcBytes.length + 0xfffffffffffffff3#64 =
        BitVec.ofNat 64 (srcBytes.length - 13) :=
      bv64_sub_ofNat_k (n := srcBytes.length) (k := 13) (by omega) (by omega)
    rw [hSub13, evalBinOp_lshr_ofNat (k := 8#8) (by omega) (by decide)]
    rw [show (2 ^ (8#8).toNat : Nat) = 256 from rfl]
    by_cases hIters0 : (srcBytes.length - 13) / 256 = 0
    · have hZ : BitVec.ofNat 64 ((srcBytes.length - 13) / 256) = 0#64 := by rw [hIters0]
      refine b_if_true (by simp only [beq_iff_eq, hZ]) ?_
      simpa [BitVec.add_zero, initRegs, avx2DecPlan] using
        step_avx2_B22 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes [p0, p1, p2] outInit []
          outlenInit 0#64 0#64 0 (srcBytes.length - 13) hSrcLt rfl hOutLen rfl rfl rfl (by omega)
    · have hNZ : BitVec.ofNat 64 ((srcBytes.length - 13) / 256) ≠ 0#64 :=
        bv64_ofNat_ne_zero (by omega) (by omega)
      refine b_if_false (by simp only [beq_iff_eq, hNZ, not_false_eq_true]) ?_
      simpa [initRegs, avx2DecPlan] using
        step_avx2_B12 pl hAlign ab statePtr srcPtr outPtr outlenPtr srcBytes outInit [p0, p1, p2]
          outlenInit 0#64 0#64 (srcBytes.length - 13) ((srcBytes.length - 13) / 256)
          hSrcLt rfl hOutLen rfl (by omega) (by omega)
  · refine b_if_false (by simp only [hCmp45, decide_eq_false hGe45]; decide) ?_
    simpa [BitVec.add_zero, initRegs, avx2DecPlan] using
      step_from_B5 pl ab statePtr srcPtr outPtr outlenPtr srcBytes [p0, p1, p2] outInit []
        outlenInit 0#64 0#64 0 hSrcLt rfl hOutLen (by omega) rfl rfl rfl

private theorem interpBufMem_x86_append (m1 m2 : BufMem) :
    interpBufMem x86V4Arch.logic (m1 ++ m2) =
      (interpBufMem x86V4Arch.logic m1 ∗ interpBufMem x86V4Arch.logic m2) := by
  induction m1 with
  | nil =>
      simp only [List.nil_append, interpBufMem]
      change interpBufMem x86V4Arch.logic m2 = (X86.emp ∗ interpBufMem x86V4Arch.logic m2)
      sep_perm
  | cons c rest ih =>
      simp only [List.cons_append, interpBufMem, ih]
      change (interpBufCell x86V4Arch.logic c ∗ (interpBufMem x86V4Arch.logic rest ∗ interpBufMem x86V4Arch.logic m2)) =
        ((interpBufCell x86V4Arch.logic c ∗ interpBufMem x86V4Arch.logic rest) ∗ interpBufMem x86V4Arch.logic m2)
      sep_perm

private theorem planKeptRes_avx2Dec (ab : AllocaId → BitVec 64) :
    planKeptRes x86V4Arch.logic avx2DecFn.allocas avx2DecPlan ab =
      (X86.ptsToUninit (ab 0 + 124#64) 2 ∗ X86.ptsToUninit (ab 0 + 126#64) 1) := by
  have hAllocas : avx2DecFn.allocas = [{ size := 128, align := 8 }] := rfl
  rw [hAllocas]
  simp only [planKeptRes, allSlotPartitions, avx2DecPlan, List.zipIdx, List.map,
    buildSlotPartition, collectSlotPieces, List.foldr, Option.getD]
  change ((X86.ptsToUninit (ab 0 + 124#64) 2 ∗ (X86.ptsToUninit (ab 0 + 126#64) 1 ∗ X86.emp)) ∗ X86.emp) = _
  sep_perm

/-- Placement-generic `FnSpecAt` proof for `base64_stream_decode_avx2` (`aklomp/base64` v0.6.0,
    x86-64 AVX2) under `StreamContract.streamDecodeFnSpec` whenever `c.avx2Enabled = true`. -/
public theorem base64_stream_decode_avx2_fnSpecAt
    {runCfg : X86.RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {c : X86.CpuProfile}
    (statePtr srcPtr outPtr outlenPtr : BitVec 64)
    (srcBytes outInit statePad : List (BitVec 8)) (outlenInit : BitVec 64)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hAvx2 : c.avx2Enabled = true)
    (hCode : ctx ⊢ CodeAtomLoaded base64_stream_decode_avx2Atom pl)
    (hJumpTable : ctx ⊢ RODataAtomLoaded avx2_base64_stream_decode_avx2Atom pl)
    (hRodataS3 : ctx ⊢ RODataAtomLoaded avx2_rodata_s3Atom pl)
    (hCst4OffC : ctx ⊢ RODataAtomLoaded cst4_offcAtom pl)
    (hCst4Off10 : ctx ⊢ RODataAtomLoaded cst4_off10Atom pl)
    (hCst32Off0 : ctx ⊢ RODataAtomLoaded cst32_off0Atom pl)
    (hCst32Off20 : ctx ⊢ RODataAtomLoaded cst32_off20Atom pl)
    (hCst32Off60 : ctx ⊢ RODataAtomLoaded cst32_off60Atom pl)
    (hCst32Off80 : ctx ⊢ RODataAtomLoaded cst32_off80Atom pl)
    (hCst32OffA0 : ctx ⊢ RODataAtomLoaded cst32_offa0Atom pl)
    (hCst32OffC0 : ctx ⊢ RODataAtomLoaded cst32_offc0Atom pl)
    (hCst32OffE0 : ctx ⊢ RODataAtomLoaded cst32_offe0Atom pl)
    (hCst32Off100 : ctx ⊢ RODataAtomLoaded cst32_off100Atom pl)
    (hCst32Off1A0 : ctx ⊢ RODataAtomLoaded cst32_off1a0Atom pl)
    (hCst32Off1E0 : ctx ⊢ RODataAtomLoaded cst32_off1e0Atom pl)
    (hDec8 : ctx ⊢ RODataAtomLoaded base64_table_dec_8bitAtom pl)
    (hDec32D0 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d0Atom pl)
    (hDec32D1 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d1Atom pl)
    (hDec32D2 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d2Atom pl)
    (hDec32D3 : ctx ⊢ RODataAtomLoaded base64_table_dec_32bit_d3Atom pl)
    (hSymDec8 : pl.symAddr "base64_table_dec_8bit" = pl.atomAddr base64_table_dec_8bitAtom.id)
    (hSymDec32D0 : pl.symAddr "base64_table_dec_32bit_d0" = pl.atomAddr base64_table_dec_32bit_d0Atom.id)
    (hSymDec32D1 : pl.symAddr "base64_table_dec_32bit_d1" = pl.atomAddr base64_table_dec_32bit_d1Atom.id)
    (hSymDec32D2 : pl.symAddr "base64_table_dec_32bit_d2" = pl.atomAddr base64_table_dec_32bit_d2Atom.id)
    (hSymDec32D3 : pl.symAddr "base64_table_dec_32bit_d3" = pl.atomAddr base64_table_dec_32bit_d3Atom.id) :
    FnSpecAt runCfg (pl.atomAddr base64_stream_decode_avx2Atom.id) ctx
      (streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit) := by
  have hCert : LowerCert runCfg (pl.atomAddr base64_stream_decode_avx2Atom.id) (ctx ∗ X86.cpuOwn c)
      (avx2DecEnvCtx pl) base64Sysv6CC 176 .erased none
      base64_stream_decode_avx2Cert.toMidFn.abPred avx2DecFn :=
    base64_stream_decode_avx2LowerCert
      (avx2Dec_envExtOk hNoExt hAvx2 hCode hJumpTable hSymDec8 hSymDec32D0 hSymDec32D1 hSymDec32D2 hSymDec32D3)
  have hRo : ctx ⊢ interpBufMem x86V4Arch.logic (roMem pl) :=
    ctx_entails_roMem hRodataS3 hCst4OffC hCst4Off10 hCst32Off0 hCst32Off20 hCst32Off60
      hCst32Off80 hCst32OffA0 hCst32OffC0 hCst32OffE0 hCst32Off100 hCst32Off1A0 hCst32Off1E0
      hDec8 hDec32D0 hDec32D1 hDec32D2 hDec32D3
  have hAlignCtx : ctx ⊢ ⌜Avx2Align pl⌝ :=
    ctx_entails_avx2Align hCst32Off0 hCst32Off80 hCst32OffA0 hCst32Off100 hCst32Off1A0
  have hRoAlign : ctx ⊢ (⌜Avx2Align pl⌝ ∗ interpBufMem x86V4Arch.logic (roMem pl)) :=
    pers_sepConj_pair hAlignCtx hRo
  intro rb retAddr cap hsp hdf hcap
  dsimp only [streamDecodeFnSpec]
  obtain ⟨ab, _, hReach⟩ := hCert rb retAddr cap
    ((streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit).spec.post
      (readCallConvArgs base64Sysv6CC rb))
    ((streamDecodeFnSpec c statePtr srcPtr outPtr outlenPtr srcBytes outInit statePad outlenInit).spec.post
      (readCallConvArgs base64Sysv6CC rb))
    hsp hdf hcap
  dsimp only [streamDecodeFnSpec] at hReach
  refine X86.Reaches.conseq ?_ (fun pc' => X86.sepConj_mono_right _ (X86.sepExists_mono fun rb' =>
    X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepOr_elim X86.Entails.rfl X86.Entails.rfl)))))) hReach
  -- Duplicate `ctx` and `X86.cpuOwn c` so `ctx ∗ X86.cpuOwn c` stays on the left and feeds `wpFnTerm`
  have hDupCtx : ctx = (ctx ∗ ctx) := X86.pers_dup ctx
  have hDupCpu : X86.cpuOwn c = (X86.cpuOwn c ∗ X86.cpuOwn c) := X86.pers_dup (X86.cpuOwn c)
  have hPull :
      (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
            [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 outPtr, .int .w64 outlenPtr] ∧
          srcBytes.length < 2 ^ 61 ∧ outInit.length = decodedBufCap srcBytes.length ∧ statePad.length = 3⌝ ∗
        X86.cpuOwn c ∗
        X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        X86.ptsTo outPtr .full outInit ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit))) ⊢
      ((ctx ∗ X86.cpuOwn c) ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗ X86.regsOwn rb ∗
       X86.retSlot (rb.readReg64 .rsp) retAddr ∗ X86.stackBytes (rb.readReg64 .rsp) cap ∗
       (⌜(readCallConvArgs base64Sysv6CC rb).take 5 =
            [.int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length),
             .int .w64 outPtr, .int .w64 outlenPtr] ∧
          srcBytes.length < 2 ^ 61 ∧ outInit.length = decodedBufCap srcBytes.length ∧ statePad.length = 3⌝ ∗
        ctx ∗ X86.cpuOwn c ∗
        X86.ptsTo statePtr .full (base64StateBytes 0#32 0#32 0#8 statePad) ∗
        X86.ptsTo srcPtr .discarded srcBytes ∗
        X86.ptsTo outPtr .full outInit ∗
        X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenInit))) := by
    calc _ = (ctx ∗ X86.cpuOwn c ∗ _) := by sep_perm
         _ = ((ctx ∗ ctx) ∗ (X86.cpuOwn c ∗ X86.cpuOwn c) ∗ _) := by rw [← hDupCtx, ← hDupCpu]
         _ ⊢ _ := by sep_perm
  refine X86.Entails.trans hPull
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_))))))
  refine X86.pure_sepConj_elim_left fun ⟨hArgs5, hSrcLt, hOutLen, hPadLen⟩ => ?_
  have hArgsEq :
      readCallConvArgs base64Sysv6CC rb =
        [ .int .w64 statePtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 srcBytes.length)
        , .int .w64 outPtr, .int .w64 outlenPtr, .int .w64 (rb.readReg64 .r9) ] := by
    have hRaw : readCallConvArgs base64Sysv6CC rb =
        [ .int .w64 (rb.readReg64 .rdi), .int .w64 (rb.readReg64 .rsi), .int .w64 (rb.readReg64 .rdx)
        , .int .w64 (rb.readReg64 .rcx), .int .w64 (rb.readReg64 .r8), .int .w64 (rb.readReg64 .r9) ] := rfl
    rw [hRaw] at hArgs5 ⊢
    simp only [List.take] at hArgs5
    injection hArgs5 with h0 h1234
    injection h1234 with h1 h234
    injection h234 with h2 h34
    injection h34 with h3 h4
    injection h4 with h4' _
    simp only [h0, h1, h2, h3, h4']
  rw [hArgsEq]
  refine X86.Entails.trans (X86.sepConj_mono_left _ hRoAlign) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hAlign => ?_
  refine X86.sepImp_intro ?_
  refine X86.Entails.trans ?_ (uninitBupd_intro x86V4Arch.logic _)
  rw [← boundedAllocas_eq_midAllocaRes avx2DecFn.allocas ab]
  refine wpFnTerm_of_wpPromotedBlock x86V4Arch (avx2DecEnvCtx pl) (mkCallCfg none) ab
    (fun o _ => runCfg.onExit o) avx2DecFn avx2DecPlan avx2DecPlan_valid _ _ _ _ ?_
  have hReachBuf := avx2Decode_bufReaches pl hAlign ab statePtr srcPtr outPtr outlenPtr
    srcBytes outInit statePad outlenInit (.int .w64 (rb.readReg64 .r9)) hSrcLt hOutLen hPadLen
  haveI : BufRawSound x86BufRaw x86V4Arch (mkCallCfg none) :=
    instBufRawSoundOfArch x86V4Arch (mkCallCfg none)
  refine X86.Entails.trans ?_
    (wpPromotedBlock_of_bufReaches x86V4Arch (avx2DecEnvCtx pl) (mkCallCfg none) ab
      (fun o _ => runCfg.onExit o)
      ((instHasSyscallFrameX86 .erased).frame_l (mkCallCfg none) (fun o _ => runCfg.onExit o))
      avx2DecFn avx2DecPlan avx2DecPlan_valid _ _ _ (X86.cpuOwn c) hReachBuf ?_ ?_)
  · rw [planKeptRes_avx2Dec, interpBufMem_x86_append]
    simp only [interpBufMem_x86_init, interpBufMem_x86_uninit, interpBufMem_x86_nil]
    change (_ ∗ _) ⊢ ((_ ∗ _) ∗ X86.cpuOwn c)
    sep_perm
  · intro _ _ _ _ hStop; cases hStop
  · intro vals nrs m' hStop
    match vals, hStop with
    | [.int .w64 r0], hStop =>
        rcases hStop with ⟨bytesAfter, flagsAfter, carryAfter, padAfter, outAfter, outlenAfter,
          pLo, pHi, hPadAfter, hPLo, hPHi, hm', hDec⟩
        subst hm'
        rw [planKeptRes_avx2Dec, interpBufMem_x86_append]
        simp only [interpBufMem_x86_init, interpBufMem_x86_nil]
        have hUnLo : X86.ptsTo (ab 0 + 124#64) .full pLo ⊢ |==> X86.ptsToUninit (ab 0 + 124#64) 2 := by
          rw [← hPLo]; exact X86.ptsTo_to_uninit _ _
        have hUnHi : X86.ptsTo (ab 0 + 126#64) .full pHi ⊢ |==> X86.ptsToUninit (ab 0 + 126#64) 1 := by
          rw [← hPHi]; exact X86.ptsTo_to_uninit _ _
        have hKeep : (X86.ptsTo (ab 0 + 124#64) .full pLo ∗ X86.ptsTo (ab 0 + 126#64) .full pHi) ⊢
            |==> (X86.ptsToUninit (ab 0 + 124#64) 2 ∗ X86.ptsToUninit (ab 0 + 126#64) 1) :=
          X86.Entails.trans (X86.sepConj_mono hUnLo hUnHi)
            (X86.Entails.trans (X86.bupd_frame_r _ _)
              (X86.Entails.trans (X86.bupd_mono (X86.bupd_frame_l _ _)) (X86.bupd_idemp _)))
        change ((_ ∗ _) ∗ X86.cpuOwn c) ⊢ |==> (_ ∗ _)
        refine X86.Entails.trans (X86.sepConj_mono_left _ (X86.sepConj_elim_left _ _)) ?_
        refine X86.Entails.trans ?_
          (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono X86.Entails.rfl))
        refine X86.Entails.trans (by sep_perm :
          (X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter padAfter) ∗
            X86.ptsTo outPtr .full outAfter ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter) ∗
            X86.ptsTo (ab 0 + 124#64) .full pLo ∗
            X86.ptsTo (ab 0 + 126#64) .full pHi ∗
            X86.ptsTo srcPtr .discarded srcBytes ∗ X86.emp) ∗ X86.cpuOwn c ⊢
          ((X86.ptsTo (ab 0 + 124#64) .full pLo ∗ X86.ptsTo (ab 0 + 126#64) .full pHi) ∗
           (X86.cpuOwn c ∗ X86.ptsTo srcPtr .discarded srcBytes ∗
            X86.ptsTo statePtr .full (base64StateBytes bytesAfter flagsAfter carryAfter padAfter) ∗
            X86.ptsTo outPtr .full outAfter ∗
            X86.ptsTo outlenPtr .full (AsmCore.leBytes64 outlenAfter)))) ?_
        refine X86.sepConj_mono hKeep ?_
        refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
        cases hD : decode srcBytes with
        | some decoded =>
            rw [hD] at hDec
            rcases hDec with ⟨hRet1, hBytes0, hOutLen', hTake, hOutlen⟩
            subst hBytes0; subst hOutlen
            have hSplit : outAfter = decoded ++ outAfter.drop decoded.length := by
              calc outAfter = outAfter.take decoded.length ++ outAfter.drop decoded.length :=
                    (List.take_append_drop _ _).symm
                _ = decoded ++ outAfter.drop decoded.length := by rw [hTake]
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ r0)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ flagsAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ carryAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ padAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ (outAfter.drop decoded.length))
            refine X86.pure_sepConj_intro_left
              ⟨rfl, hRet1, hPadAfter, by simp [hOutLen']⟩ ?_
            rw [← hSplit]
            exact X86.Entails.rfl
        | none =>
            rw [hD] at hDec
            rcases hDec with ⟨hFail, hOutLen'⟩
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ r0)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ bytesAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ flagsAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ carryAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ padAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ outAfter)
            refine X86.Entails.trans ?_ (X86.sepExists_intro _ outlenAfter)
            exact X86.pure_sepConj_intro_left ⟨rfl, hFail, hPadAfter, hOutLen'⟩ X86.Entails.rfl

end CaseStudies.Base64SimdX86.Proofs
