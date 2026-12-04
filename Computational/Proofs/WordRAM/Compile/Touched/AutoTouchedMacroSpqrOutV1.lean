/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit -- proof-setup: allow-public-import

/-!
# Shared SPQR Split-Out Invariants & Stage 1 (`buildOptV1Code`) Touched-Address Proof

Shared `AutoTouchedMacroCfg` (`cfgCheck_mono`) + `MonoPT` infrastructure (`OCeil`, `BaseInv`,
`cfgBase_mono`, `shiftCode_noJump`, bit-copy/clamped-slice primitives) and the Stage 1
(`buildOptV1Code`) touched-address proof consumed by `AutoTouchedMacroSpqrOut` under ceiling
`OCeil hpDyn t0 c = hpDyn + 20000 + (c.time - t0)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOutV1

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Run (mem_support_obind runIn_out runIn_sub InR)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_cons execs_nil execs_append
  execs_time)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF
  u1 u2 u3 u4 u5 rdCode wrCode stepCode bodyCode copyLoop copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecord (lebLenCode lebLenBody)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SliceRef SliceChain FlatPqState
  FlatSpqrSlots FlatPqState.Valid FlatVn.Valid FlatChain.Valid FlatLink.Valid FlatDir.Valid
  FlatV1.Valid slotsToFlat readLinkAt readDirAt rSpqrOk SpqrParseMPost spqrMDecode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitPure (spqrMDecode_some)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (rHpBase spqrV1ListCost)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateSplitOut (
  sRem sCur sPtsFwd sPolFwd sDecFwd sPtsSum sPolSum sDecSum sAuthL sUcL sEncL sDecL sChkL
  sTmp0 sTmp1 sTmp2 sTmp3 sTmp4 sDirPtr sDirCtr sDirNxt sEntHdr sEntTl sEntCnt sEntRem
  sLnkHdr sLnkTl sLnkIdx sSide sSndOpt sRes
  ldScr stScr ldSlotHi ldSlotLo spqrOutNone initSomeCode mask64XACode addMod64Code
  revSlowInner revSlowCode revNodeBody revAndSumLoop rev3Body rev3Loop revAll3Code
  u64FldLenCode bytesFldLenCode add5BytesLenBody add5BytesLenLoop
  calcAuthAndUcLenCode calcEncDecLenCode calcChkBody calcChkLoop calcChkLenCode
  openV1OutCode closeBytesBlobCode emitCByteWriteArm emitCByteReg emitCLit
  emitCVarStep emitCVarBody emitCVarLoop emitCVar emitCU64RegTag emitCSubHdr
  emitCFramedPrep emitCFramedBytes emitCSliceUncond emitUc5BytesBody emitUc5BytesLoop
  emitV1OuterHdr emitV1UcCode repActiveProbe emitCRepBody emitCRepLoop emitCRepSlices
  loadDecKeyByte emitPhaseScBody emitPhaseScLoop emitPhaseRepBody emitPhaseRepLoop
  emitEncDecPhaseBody emitEncDecPhaseLoop emitV1EncDecCode
  v1NonZeroArm v1EmptyArm v1NoneArm buildOptV1Code
  initBitRegsCode allocWordBlobCode allocClampedSliceCode buildOptParamsCode buildOptVnCode
  rd36FastCode packBE32Code packLE32Code bv256Body bv256Loop prevEntryBody prevEntryLoop
  buildOptDirCode linkSideBody linkSideLoop linksOuterBody linksOuterLoop buildOptChCode
  finishOutCode spqrOutSome spqrSplitOut spqrOutBound spqrSplitOutLen spqrSplitOut_some_det)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitX)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched TouchedBelow
  InstrTouchedBelow InstrsTouchedBelow isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  blockAt_of_eq blockAt_iteCode_parts runIn_branch_inv isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll progPreserves execs_preserves)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  MonoPT.len_eq MonoPT.off_eq MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.iteLe
  MonoPT.whileLoopLe MonoPT.toExitsTouched_of_detB_time MonoInv.nil MonoInv.simple MonoInv.seq
  MonoInv.iteCodeLe MonoInv.iteCodeCondLe MonoInv.rawWhileLe MonoInv.rawWhileCondLe
  blockAt_rawWhile_parts)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode
  shiftCode_nil shiftCode_cons shiftCode_append shiftCode_length shiftCode_iteCode
  CfgSpec CfgInv cfgCheck cfgCheck_mono)

/-! ## §1. Core Invariants, Shift Lemmas, and `AutoTouchedMacroCfg` Wrappers -/

section Core

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem mul_div_le_self {k w dt : Nat} (hk : k ≤ 64) (hw : 64 ≤ w) :
    k * dt / w ≤ dt :=
  Nat.div_le_of_le_mul (Nat.mul_le_mul_right dt (Nat.le_trans hk hw))

theorem div_add_le {a b w : Nat} (hw : 0 < w) :
    (a + b) / w ≤ a / w + b / w + 1 := by
  rw [Nat.add_div hw]; split_ifs <;> omega

theorem blockAt_reassoc {o : Nat} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o a) (heq : a = b) : BlockAt p o b := heq ▸ h

theorem mseq {o o2 la lb : Nat} {P Q R : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hA : MonoPT (spec := spec) w M p o la P (fun c c' => Q c' ∧ B c ≤ B c') B)
    (hB : MonoPT (spec := spec) w M p o2 lb Q (fun c c' => R c' ∧ B c ≤ B c') B)
    (ho2 : o + la = o2 := by omega) :
    MonoPT (spec := spec) w M p o (la + lb) P (fun c c' => R c' ∧ B c ≤ B c') B :=
  MonoPT.seq hA hB ho2 (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h1 h2 => ⟨h2.1, le_trans h1.2 h2.2⟩)

@[expose] def isNoJump {r : Nat} : RAMInstr r → Bool
  | .jump _ | .branch _ _ => false
  | _ => true

theorem shiftCode_noJump {r : Nat} (δ : Nat) (cs : List (RAMInstr r))
    (h : cs.all isNoJump = true := by decide) :
    shiftCode δ cs = cs := by
  induction cs with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases i <;> simp only [isNoJump, shiftCode_cons, shiftInstr, Bool.false_eq_true, false_and] at h ⊢
    all_goals first | exact h.elim | exact congrArg _ (ih h.2)

theorem shiftCode_ldScr (δ s : Nat) (r : Fin numRegs) : shiftCode δ (ldScr s r) = ldScr s r := by
  simp only [ldScr, shiftCode_cons, shiftCode_nil, shiftInstr]

theorem shiftCode_stScr (δ s : Nat) (r : Fin numRegs) : shiftCode δ (stScr s r) = stScr s r := by
  simp only [stScr, shiftCode_cons, shiftCode_nil, shiftInstr]

theorem shiftCode_ldSlotLo (δ s : Nat) (r : Fin numRegs) : shiftCode δ (ldSlotLo s r) = ldSlotLo s r := by
  simp only [ldSlotLo, shiftCode_cons, shiftCode_nil, shiftInstr]

private theorem shiftCode_ldSlotHi (δ s : Nat) (r : Fin numRegs) : shiftCode δ (ldSlotHi s r) = ldSlotHi s r := by
  simp only [ldSlotHi, shiftCode_cons, shiftCode_nil, shiftInstr]

private theorem shiftCode_mask64 (δ : Nat) : shiftCode δ mask64XACode = mask64XACode :=
  shiftCode_noJump δ _ (by decide)

theorem shiftCode_allocWordBlob (δ k : Nat) : shiftCode δ (allocWordBlobCode k) = allocWordBlobCode k := by
  simp only [allocWordBlobCode, shiftCode_cons, shiftCode_nil, shiftInstr]

private theorem shiftCode_lebLen (δ o : Nat) :
    shiftCode δ (lebLenCode o) = lebLenCode (δ + o) := by
  simp only [lebLenCode, Templates.EncodeSessionRecord.lebLenLoop, lebLenBody,
    shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, Nat.add_assoc]

private theorem shiftCode_addMod64 (δ o : Nat) :
    shiftCode δ (addMod64Code o) = addMod64Code (δ + o) := by
  simp only [addMod64Code, shiftCode_cons, shiftCode_append, shiftCode_nil, shiftCode_iteCode,
    shiftInstr, Nat.add_assoc]

private theorem shiftCode_u64FldLen (δ o : Nat) :
    shiftCode δ (u64FldLenCode o) = u64FldLenCode (δ + o) := by
  simp only [u64FldLenCode, shiftCode_cons, shiftCode_append, shiftCode_nil, shiftCode_iteCode,
    shiftCode_lebLen, shiftInstr, Nat.add_assoc]

private theorem shiftCode_bytesFldLen (δ o : Nat) :
    shiftCode δ (bytesFldLenCode o) = bytesFldLenCode (δ + o) := by
  simp only [bytesFldLenCode, shiftCode_cons, shiftCode_append, shiftCode_nil, shiftCode_iteCode,
    shiftCode_noJump δ mask64XACode, shiftCode_lebLen, shiftInstr, Nat.add_assoc]

private theorem shiftCode_calcEncDecLen (δ o : Nat) :
    shiftCode δ (calcEncDecLenCode o) = calcEncDecLenCode (δ + o) := by
  simp only [calcEncDecLenCode, shiftCode_append, shiftCode_cons, shiftCode_nil,
    shiftCode_u64FldLen, shiftInstr, Nat.add_assoc]
  rw [shiftCode_noJump δ (ldSlotHi 96 xA), shiftCode_noJump δ (ldScr sPtsSum u1),
    shiftCode_noJump δ (ldScr sPolSum u1), shiftCode_noJump δ (stScr sEncL u3),
    shiftCode_noJump δ (ldSlotHi 100 xA), shiftCode_noJump δ (stScr sDecL u3),
    shiftCode_noJump δ (ldSlotHi 101 xA), shiftCode_noJump δ (ldScr sDecL u1),
    shiftCode_noJump δ (ldScr sDecSum u1), shiftCode_noJump δ (ldSlotHi 103 u1)]

private theorem shiftCode_emitCByteReg (δ o : Nat) :
    shiftCode δ (emitCByteReg o) = emitCByteReg (δ + o) := by
  simp only [emitCByteReg, shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode,
    shiftCode_noJump δ emitCByteWriteArm, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCLit (δ tagVal o : Nat) :
    shiftCode δ (emitCLit tagVal o) = emitCLit tagVal (δ + o) := by
  simp only [emitCLit, shiftCode_append, shiftCode_cons, shiftCode_nil,
    shiftCode_emitCByteReg, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCVar (δ o : Nat) :
    shiftCode δ (emitCVar o) = emitCVar (δ + o) := by
  simp only [emitCVar, emitCVarLoop, emitCVarBody, shiftCode_append, shiftCode_cons, shiftCode_nil,
    shiftCode_noJump δ emitCVarStep, shiftCode_emitCByteReg, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCU64RegTag (δ o : Nat) :
    shiftCode δ (emitCU64RegTag o) = emitCU64RegTag (δ + o) := by
  simp only [emitCU64RegTag, shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode,
    shiftCode_emitCByteReg, shiftCode_emitCVar, shiftInstr, Nat.add_assoc]

private theorem shiftCode_emitCSubHdr (δ tagVal sLen o : Nat) :
    shiftCode δ (emitCSubHdr tagVal sLen o) = emitCSubHdr tagVal sLen (δ + o) := by
  simp only [emitCSubHdr, shiftCode_append, shiftCode_emitCLit, shiftCode_emitCVar,
    shiftCode_ldScr, shiftCode_noJump δ mask64XACode, Nat.add_assoc]

private theorem shiftCode_emitV1OuterHdr (δ o : Nat) :
    shiftCode δ (emitV1OuterHdr o) = emitV1OuterHdr (δ + o) := by
  simp only [emitV1OuterHdr, shiftCode_append, shiftCode_cons, shiftCode_nil,
    shiftCode_ldSlotHi, shiftCode_ldScr, shiftCode_emitCByteReg, shiftCode_emitCVar,
    shiftInstr, Nat.add_assoc]

theorem shiftCode_buildOptParams (δ slotPres o : Nat) :
    shiftCode δ (buildOptParamsCode slotPres o) = buildOptParamsCode slotPres (δ + o) := by
  simp only [buildOptParamsCode, shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode,
    shiftCode_ldSlotLo, shiftCode_stScr, shiftCode_ldScr, shiftCode_noJump δ (allocWordBlobCode 32),
    shiftInstr, Nat.add_assoc]

@[expose] def OCeil (hpDyn t0 : Nat) (c : RAMCfg numRegs) : Nat :=
  hpDyn + 20000 + (c.time - t0)

theorem oCeil_goto (hpDyn t0 : Nat) (c : RAMCfg numRegs) (pc' : Nat) :
    OCeil hpDyn t0 c ≤ OCeil hpDyn t0 (goto c pc') := by
  simp only [OCeil, goto]; omega

@[expose] def BaseInv (hp hpDyn fp t0 : Nat) (m_in : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  t0 ≤ c.time ∧
  c.data.regs regFp = fp ∧
  c.data.regs xF = hp + 128 ∧
  c.data.mem (hp + 128 + sRes) = hpDyn ∧
  (∀ z, z < hp + 128 → c.data.mem z = m_in z) ∧
  hpDyn + 5 ≤ c.data.regs regHp ∧
  c.data.regs regHp ≤ hpDyn + 200 + (c.time - t0)

theorem baseInv_goto {hp hpDyn fp t0 : Nat} {m_in : Nat → Nat} {c : RAMCfg numRegs}
    (pc' : Nat) (h : BaseInv hp hpDyn fp t0 m_in c) :
    BaseInv hp hpDyn fp t0 m_in (goto c pc') :=
  ⟨by have := h.1; simp only [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   by have := h.2.2.2.2.2.2; simp only [goto]; omega⟩

@[expose] def SlotsOK (m : Nat → Nat) (hp x n : Nat) : Prop :=
  m hp = x + 1 ∧
  m (hp + 2) + m (hp + 3) ≤ n ∧
  m (hp + 13) + m (hp + 14) ≤ n ∧
  m (hp + 19) ≤ 4 ∧
  (∀ k, k < 5 → m (hp + 85 + 2 * k) + m (hp + 86 + 2 * k) ≤ n) ∧
  ∀ i s : Nat, i < 4 → s < 2 →
    m (hp + (20 + 12 * i + 6 * s) + 2) + m (hp + (20 + 12 * i + 6 * s) + 3) ≤ n ∧
    m (hp + (20 + 12 * i + 6 * s) + 4) + m (hp + (20 + 12 * i + 6 * s) + 5) ≤ n

theorem slotsOK_of_flat {m : Nat → Nat} {hp hpDyn x n : Nat} {st : FlatPqState}
    (hSl : FlatSpqrSlots m hp hpDyn x st) (hV : st.Valid n) : SlotsOK m hp x n := by
  obtain ⟨h0, _, _, _, hst, _⟩ := hSl; subst hst
  simp only [FlatPqState.Valid, slotsToFlat, FlatVn.Valid, FlatChain.Valid, FlatLink.Valid,
    FlatDir.Valid, FlatV1.Valid, readLinkAt, readDirAt, SliceRef.Valid] at hV
  obtain ⟨⟨_, hA, _⟩, ⟨_, _, _, hR, _, _, _, hL, l0, l1, l2, l3⟩,
    ⟨_, _, _, _, _, _, hAR, hAM, hb3, hb4, hb5, _⟩⟩ := hV
  refine ⟨h0, hA, hR, hL, fun k hk => ?_, fun i s hi hs => ?_⟩
  · interval_cases k <;> simp only [Nat.reduceAdd, Nat.reduceMul, Nat.add_assoc] <;> omega
  · simp only [Nat.add_assoc, Nat.reduceAdd] at l0 l1 l2 l3 ⊢
    interval_cases i <;> interval_cases s <;> simp only [Nat.reduceAdd, Nat.reduceMul] <;> omega

theorem v1_hA {m0 m_in : Nat → Nat} {hb0 hp x : Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (h0 : m_in hp = x + 1) :
    m_in hp + 9 * bs.length / w + 1 ≤ hp := by
  have hb := Computational.Proofs.WordRAM.Compile.Templates.BytesOps.enc_len bs
  obtain ⟨_, _, hxhp, _⟩ := hBlob
  have hwf := Computational.Proofs.WordRAM.Compile.Templates.BlobCopy.wordsFor_eq
    (w := w) (L := 9 * bs.length + 1) (by omega) (by omega)
  rw [hb, hwf, Nat.add_sub_cancel] at hxhp; omega

inductive ChainOK (lo hi n : Nat) (m : Nat → Nat) : Nat → Prop where
  | nil : ChainOK lo hi n m 0
  | cons {ptr : Nat} : lo ≤ ptr → ptr + 2 < hi → m ptr ≤ n →
      ChainOK lo hi n m (m (ptr + 2)) → ChainOK lo hi n m ptr

theorem chainOK_of_sliceChain {lo hi n ptr : Nat} {m : Nat → Nat} {l : List SliceRef}
    (hc : SliceChain m lo hi ptr l) (hv : ∀ s ∈ l, s.Valid n) : ChainOK lo hi n m ptr := by
  induction l generalizing ptr with
  | nil => rw [hc]; exact .nil
  | cons s rest ih =>
    obtain ⟨h1, h2, h3, _, h5⟩ := hc; have hsv := hv s (.head _)
    exact .cons h1 h2 (by unfold SliceRef.Valid at hsv; omega) (ih h5 fun x hx => hv x (.tail _ hx))

private theorem chainOK_frame {lo hi n ptr : Nat} {m1 m2 : Nat → Nat}
    (h : ChainOK lo hi n m1 ptr) (hf : ∀ z, lo ≤ z → z < hi → m2 z = m1 z) :
    ChainOK lo hi n m2 ptr := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih =>
    refine .cons h1 h2 (by rw [hf _ h1 (by omega)]; exact h3) ?_
    rw [hf _ (by omega) (by omega)]; exact ih

theorem chainOK_mono_lo {lo1 lo2 hi n ptr : Nat} {m : Nat → Nat}
    (h : ChainOK lo2 hi n m ptr) (hle : lo1 ≤ lo2) : ChainOK lo1 hi n m ptr := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons (by omega) h2 h3 ih

private theorem chainOK_mono_hi {lo hi1 hi2 n ptr : Nat} {m : Nat → Nat}
    (h : ChainOK lo hi1 n m ptr) (hle : hi1 ≤ hi2) : ChainOK lo hi2 n m ptr := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons h1 (by omega) h3 ih

private theorem branchExit_mono {o la : Nat} (cnd : RAMCond numRegs)
    {Pre : RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B : RAMCfg numRegs → Nat} {body : List (RAMInstr numRegs)}
    (hb : BlockAt p o (.branch cnd (o + 1 + la) :: body)) (hlen : body.length = la)
    (hPre_goto : ∀ c pc', Pre c → Pre (goto c pc'))
    (hSkip : ∀ c, Pre c → condHolds c cnd = true → Post c (goto c (o + 1 + la)))
    (hPost_gotoL : ∀ c c' pc₁, Post (goto c pc₁) c' → Post c c')
    (hBody : BlockAt p (o + 1) body →
      MonoPT (spec := spec) w M p (o + 1) la
        (fun c => Pre c ∧ condHolds c cnd = false) Post B) :
    MonoPT (spec := spec) w M p o (1 + la) Pre Post B := by
  have hbr : p[o]? = some (.branch cnd (o + 1 + la)) := by simpa using hb 0 (by simp)
  have hbB : BlockAt p (o + 1) body := fun k hk => by
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using hb (k + 1) (by simp; omega)
  have hStep := hBody hbB
  intro T c c' hpc hPre hc'
  have hR : InR o (o + (1 + la)) c.pc := by simp only [InR]; omega
  obtain ⟨_, _, hrun⟩ := runIn_branch_inv hR (hpc ▸ hbr) hc'
  by_cases hcnd : condHolds c cnd = true
  · rw [ite_eq_left hcnd] at hrun
    rw [runIn_out w M p o (o + (1 + la)) _ _ (by simp only [InR, goto]; omega)] at hrun
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hrun
    rcases hrun with rfl
    exact ⟨by simp [goto]; omega, by rw [hpc]; exact hSkip c hPre hcnd, TouchedBelow.goto_self _ c _⟩
  · have hcf : condHolds c cnd = false := Bool.eq_false_iff.mpr hcnd
    rw [ite_eq_right hcnd] at hrun
    rw [runIn_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + la) _ ⟨by omega, by omega⟩ _] at hrun
    obtain ⟨c1, hc1, hc2⟩ := mem_support_obind hrun
    obtain ⟨hpc1, hPost1, ht1⟩ := hStep _ (goto c (c.pc + 1)) c1 (by simp [goto, hpc])
      ⟨hPre_goto c _ hPre, by cases cnd <;> simp only [condHolds, goto] at hcf ⊢ <;> exact hcf⟩ hc1
    rw [runIn_out w M p o (o + (1 + la)) _ c1 (by simp only [InR]; omega)] at hc2
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc2
    rcases hc2 with rfl
    exact ⟨by omega, hPost_gotoL c c' _ hPost1, TouchedBelow.goto_left.1 ht1⟩

@[expose] def fRdAll : Int → Bool := fun off => decide (-128 ≤ off ∧ off ≤ 31)
@[expose] def fWrAll : Int → Bool := fun off => decide (0 ≤ off ∧ off < 31)
private def fWrNoFwd : Int → Bool := fun off =>
  decide (0 ≤ off ∧ off < 31 ∧ off ≠ 2 ∧ off ≠ 3 ∧ off ≠ 4)
private def fWrNoFwdCur : Int → Bool := fun off =>
  decide (0 ≤ off ∧ off < 31 ∧ off ≠ 1 ∧ off ≠ 2 ∧ off ≠ 3 ∧ off ≠ 4)
private def fWrNone : Int → Bool := fun _ => false

/-- `CfgSpec` for `BaseInv` blocks (frame `xF - 128..+31`, bump heap `regHp`, result ptr at `sRes`). -/
@[expose] def baseCfgSpec (keep : Fin numRegs → Bool) (allowFWr : Int → Bool) : CfgSpec numRegs :=
  { fReg := xF, hReg := regHp, wReg := xW, dReg := xD, pReg := xP
    useH := true, useP := false, minNeg := 128, maxH := 16, maxR := 4
    initHSlack := 20, maxHSlack := 60, rateH := 1
    resSlot := some (sRes : Int), keep := keep, allowFRd := fRdAll, allowFWr := allowFWr }

/-- Reflective CFG wrapper for `BaseInv ∧ Ex`: handles arbitrary nested `iteCode` / `while` /
scratch / bump-allocation / result-struct writes in one `by decide`! -/
theorem cfgBase_mono {hp hpDyn fp t0 o len : Nat} {m_in : Nat → Nat}
    {Ex : RAMCfg numRegs → Prop} (keep : Fin numRegs → Bool) (allowFWr : Int → Bool)
    (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (h256 : hp + 256 ≤ hpDyn) (hfp : keep regFp = true := by decide)
    (hchk : cfgCheck (baseCfgSpec keep allowFWr) code0 = true := by decide)
    (hfw : ∀ off : Int, allowFWr off = true → 0 ≤ off ∧ off < 31)
    (hEx : ∀ c c', BaseInv hp hpDyn fp t0 m_in c → Ex c → c.time ≤ c'.time →
      c.data.regs regHp ≤ c'.data.regs regHp →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) →
      (∀ z, (z < hp + 128 ∨ z = hp + 128 + sRes ∨ (hp + 160 ≤ z ∧ z < hpDyn) ∨
        (hpDyn + 5 ≤ z ∧ z < c.data.regs regHp) ∨
        (∃ s : Nat, s < 31 ∧ allowFWr (s : Int) = false ∧ z = hp + 128 + s)) →
        c'.data.mem z = c.data.mem z) → Ex c') :
    MonoInv (spec := spec) w M p o len (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ Ex c)
      (OCeil hpDyn t0) := by
  intro T c0 c' hpc0 ⟨hB0, hE0⟩ hc'
  let S := baseCfgSpec keep allowFWr
  let KM (z : Nat) : Prop := z < hp + 128 ∨ z = hp + 128 + sRes ∨
    (hp + 160 ≤ z ∧ z < hpDyn) ∨ (hpDyn + 5 ≤ z ∧ z < c0.data.regs regHp) ∨
    (∃ s : Nat, s < 31 ∧ allowFWr (s : Int) = false ∧ z = hp + 128 + s)
  have hCfg := cfgCheck_mono (spec := spec) (w := w) (M := M) S code0 (hp + 128)
    (c0.data.regs regHp) (hpDyn + 180) hpDyn 0 0 t0 KM c0.data.mem (OCeil hpDyn t0) hb hlen hchk
    (by simp only [S, baseCfgSpec]; omega) (fun c1 c2 h => by simp only [OCeil]; omega)
    (fun rs hrs a ha => by
      simp only [S, baseCfgSpec, Option.some.injEq] at hrs; subst hrs
      exact Or.inr (Or.inl (by unfold sRes at ha ⊢; omega)))
    (fun off hoff _ a ha hkm => by
      obtain ⟨h0, h31⟩ := hfw off hoff
      rcases hkm with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨s, _, hs, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · omega
      · have : off = (s : Int) := by omega
        subst this; simp only [S, baseCfgSpec] at hoff; rw [hs] at hoff; cases hoff)
    (fun _ z hz hkm => by
      have hge := hB0.2.2.2.2.2.1
      rcases hkm with h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨s, hs, _, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · omega
      · omega)
    (fun off hoff hkm => by
      simp only [S, baseCfgSpec] at hoff
      rcases hkm with h1 | h2 | ⟨_, h3⟩ | ⟨h4, _⟩ | ⟨s, hs, _, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · omega
      · omega)
    (fun h => by simp [S, baseCfgSpec] at h)
    (fun off hoff _ a ha c _ => by
      have hbd : -128 ≤ off ∧ off ≤ 31 := by
        rcases hoff with h1 | h2
        · simp only [S, baseCfgSpec, fRdAll, decide_eq_true_eq] at h1; exact h1
        · have := hfw off h2; omega
      simp only [OCeil]; omega)
    (fun _ c _ => by simp only [S, baseCfgSpec, OCeil]; omega)
    (fun c _ => by simp only [S, baseCfgSpec, OCeil]; omega)
    (fun h => by simp [S, baseCfgSpec] at h)
  have hI0 : CfgInv S w (hp + 128) (c0.data.regs regHp) (hpDyn + 180) hpDyn 0 0 t0 KM c0.data.mem c0 :=
    ⟨hB0.1, hB0.2.2.1, fun _ => ⟨le_rfl, by simp only [S, baseCfgSpec]; have := hB0.2.2.2.2.2.2; omega⟩,
     fun h => by simp [S, baseCfgSpec] at h, fun _ h => by simp [S, baseCfgSpec] at h,
     fun rs hrs a ha => by
       simp only [S, baseCfgSpec, Option.some.injEq] at hrs; subst hrs
       have : a = hp + 128 + sRes := by unfold sRes at ha ⊢; omega
       rw [this]; exact hB0.2.2.2.1,
     fun _ _ => rfl⟩
  obtain ⟨hpc', ⟨hIf, ht', hkr, hh', _, hB'⟩, htb⟩ := hCfg T c0 c' hpc0 hI0 hc'
  have hkm' := hIf.2.2.2.2.2.2
  have hBase' : BaseInv hp hpDyn fp t0 m_in c' :=
    ⟨hIf.1, (hkr regFp hfp).trans hB0.2.1, hIf.2.1,
     (hkm' _ (Or.inr (Or.inl rfl))).trans hB0.2.2.2.1,
     fun z hz => (hkm' z (Or.inl hz)).trans (hB0.2.2.2.2.1 z hz),
     le_trans hB0.2.2.2.2.2.1 (hh' rfl),
     by have := (hIf.2.2.1 rfl).2; simp only [S, baseCfgSpec] at this; omega⟩
  exact ⟨hpc', ⟨⟨hBase', hEx c0 c' hB0 hE0 ht' (hh' rfl) hkr hkm'⟩, hB'⟩, htb⟩

theorem noMem_mono {o len : Nat} (keep : Fin numRegs → Bool)
    (is : List (RAMInstr numRegs)) {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves keep is = true := by decide)
    (hInv : ∀ c c', Inv c → c'.time = c.time + is.length → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → Inv c')
    (hB : ∀ c c', c'.time = c.time + is.length → c'.data.mem = c.data.mem →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) → B c ≤ B c') :
    MonoInv (spec := spec) w M p o len Inv B :=
  MonoInv.simple is hb hlen (isSimpleAll_of_noMemSimpleAll hnm) fun c _ hI _ =>
    ⟨hInv c _ hI (execs_time is c) (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves keep is c hkp),
     hB c _ (execs_time is c) (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves keep is c hkp),
     noMemSimpleAll_instrsTouchedBelow _ hnm c⟩

/-! ## §2. Bit-Copy & Clamped Slice Primitives -/

theorem wrCode_mono {o : Nat} {Inv : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o wrCode)
    (hB : ∀ c, Inv c → c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 < B c)
    (hInv : ∀ c c', Inv c → c'.time = c.time + 14 →
      (∀ z, z < c.data.regs xD → c'.data.mem z = c.data.mem z) →
      (∀ r : Fin numRegs, r ≠ u1 → r ≠ u2 → r ≠ u3 → r ≠ u4 → r ≠ u5 → c'.data.regs r = c.data.regs r) →
      Inv c')
    (hBm : ∀ c, B c ≤ B (execs wrCode c)) :
    MonoInv (spec := spec) w M p o 14 Inv B :=
  MonoInv.simple wrCode hb rfl (by decide) fun c _ hI _ => by
    have hz := Nat.zero_le (c.data.regs xP / c.data.regs xW)
    refine ⟨hInv c _ hI (execs_time wrCode c) (fun z hz' => by
        simp +decide only [wrCode, execs_cons, execs_nil, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)])
      (fun r h1 h2 h3 h4 h5 => by
        simp only [wrCode, execs_cons, execs_nil, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, h1, h2, h3, h4, h5, ite_false]),
      hBm c, ?_⟩
    have hlt := Nat.lt_of_lt_of_le (hB c hI) (hBm c)
    set Bw := B (execs wrCode c)
    simp +decide only [wrCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
      RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true]
    omega

private theorem copyLoop_mono {hp hpDyn t0 t_open x n d0 o : Nat}
    {Ex : RAMCfg numRegs → Prop} (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn)
    (hA : (x + 1) + 9 * n / w + 1 ≤ hp) (htop : t0 ≤ t_open)
    (hd0 : d0 ≤ hpDyn + 201 + (t_open - t0)) (hb : BlockAt p o (copyLoop o))
    (hEx_g : ∀ c pc', Ex c → Ex (goto c pc'))
    (hEx : ∀ c c', Ex c → c.time ≤ c'.time → (∀ z, z < d0 → c'.data.mem z = c.data.mem z) →
      (∀ r : Fin numRegs, r ≠ u1 → r ≠ u2 → r ≠ u3 → r ≠ u4 → r ≠ u5 → r ≠ xP → r ≠ xS →
        c'.data.regs r = c.data.regs r) → Ex c') :
    MonoInv (spec := spec) w M p o 38
      (fun c => t_open ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xD = d0 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
        c.data.regs xP ≤ 32 * (c.time - t_open) ∧ Ex c)
      (OCeil hpDyn t0) := by
  let Inv (c : RAMCfg numRegs) : Prop :=
    t_open ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧ c.data.regs xD = d0 ∧
    c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧ c.data.regs xP ≤ 32 * (c.time - t_open) ∧ Ex c
  refine MonoInv.rawWhileLe (Inv := Inv) hb (lb := 36) (by simp) (by omega)
    (fun c pc' ⟨ht, hW, hxA, hxD, hxS, hxP, hE⟩ =>
      ⟨by simp only [goto]; omega, hW, hxA, hxD, by simp only [goto]; omega,
       by simp only [goto]; omega, hEx_g c pc' hE⟩)
    (oCeil_goto hpDyn t0) fun hbB => ?_
  have hbB' := blockAt_reassoc hbB (b := rdCode ++ (wrCode ++ stepCode))
    (by simp only [bodyCode, List.append_assoc])
  obtain ⟨hbR, hbWS⟩ := blockAt_split_wp 19 hbB' rfl
  obtain ⟨hbW, hbS⟩ := blockAt_split_wp 14 hbWS rfl
  have sR : MonoInv (spec := spec) w M p (o + 1) 19 Inv (OCeil hpDyn t0) :=
    MonoInv.simple rdCode hbR rfl (by decide) fun c _ ⟨ht, hW, hxA, hxD, hxS, hxP, hE⟩ _ => by
      have hw0 : 0 < w := by omega
      have hdivS : c.data.regs xS / w ≤ 9 * n / w + 11252 + (c.time - t0) := by
        have h1 : c.data.regs xS / w ≤ (9 * n + (720000 + 36 * (c.time - t0))) / w :=
          Nat.div_le_div_right (by omega)
        have h2 := div_add_le (a := 9 * n) (b := 720000 + 36 * (c.time - t0)) hw0
        have h3 := div_add_le (a := 720000) (b := 36 * (c.time - t0)) hw0
        have h4 : 720000 / w ≤ 720000 / 64 := Nat.div_le_div_left hw (by decide)
        have h5 : 36 * (c.time - t0) / w ≤ c.time - t0 := mul_div_le_self (by decide) hw
        omega
      refine ⟨⟨by simp only [execs_time]; omega, by det_simp [rdCode, hW], by det_simp [rdCode, hxA],
          by det_simp [rdCode, hxD], by det_simp [rdCode]; omega, by det_simp [rdCode]; omega,
          hEx c _ hE (by simp only [execs_time]; omega) (fun z _ => by det_simp [rdCode])
            (fun r h1 h2 h3 h4 h5 _ _ => by
              simp only [rdCode, execs_cons, execs_nil, exec, MainSecurity.RAMData.set,
                Function.update_apply, h1, h2, h3, h4, h5, ite_false])⟩,
        by simp only [OCeil, execs_time]; omega, ?_⟩
      simp +decide only [rdCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval,
        Function.update_apply, ite_true, ite_false, true_and, and_true, hW, hxA, OCeil, execs_time]
      omega
  have sW : MonoInv (spec := spec) w M p (o + 1 + 19) 14 Inv (OCeil hpDyn t0) :=
    wrCode_mono hbW
      (fun c ⟨ht, hW, _, hxD, _, hxP, _⟩ => by
        have hdiv : c.data.regs xP / w ≤ c.time - t_open :=
          Nat.le_trans (Nat.div_le_div_right hxP) (mul_div_le_self (by decide) hw)
        rw [hxD, hW]; simp only [OCeil]; omega)
      (fun c c' ⟨ht, hW, hxA, hxD, hxS, hxP, hE⟩ htm hm hr =>
        ⟨by omega, (hr xW (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
         (hr xA (by decide) (by decide) (by decide) (by decide) (by decide)).trans hxA,
         (hr xD (by decide) (by decide) (by decide) (by decide) (by decide)).trans hxD,
         by rw [hr xS (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
         by rw [hr xP (by decide) (by decide) (by decide) (by decide) (by decide)]; omega,
         hEx c c' hE (by omega) (fun z hz => hm z (hxD.symm ▸ hz))
           fun r h1 h2 h3 h4 h5 _ _ => hr r h1 h2 h3 h4 h5⟩)
      (fun c => by simp only [OCeil, execs_time]; omega)
  have sS : MonoInv (spec := spec) w M p (o + 1 + 19 + 14) 3 Inv (OCeil hpDyn t0) :=
    MonoInv.simple stepCode hbS rfl (by decide) fun c _ ⟨ht, hW, hxA, hxD, hxS, hxP, hE⟩ _ =>
      ⟨⟨by simp only [execs_time]; omega, by det_simp [stepCode, hW], by det_simp [stepCode, hxA],
        by det_simp [stepCode, hxD], by det_simp [stepCode]; omega, by det_simp [stepCode]; omega,
        hEx c _ hE (by simp only [execs_time]; omega) (fun z _ => by det_simp [stepCode])
          (fun r _ _ _ _ h5 hP hS => by
            simp only [stepCode, execs_cons, execs_nil, exec, MainSecurity.RAMData.set,
              Function.update_apply, h5, hP, hS, ite_false])⟩,
       by simp only [OCeil, execs_time]; omega, by det_simp [stepCode]⟩
  exact (sR.seq sW (by omega)).seq sS (by omega)

theorem allocClamped_mono {hp hpDyn fp t0 o x n capVal : Nat} {m_in : Nat → Nat}
    {Ex : RAMCfg numRegs → Prop} (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn)
    (h0 : m_in hp = x + 1) (hA : m_in hp + 9 * n / w + 1 ≤ hp)
    (hb : BlockAt p o (allocClampedSliceCode capVal o))
    (hEx_g : ∀ c pc', Ex c → Ex (goto c pc'))
    (hEx : ∀ c c', BaseInv hp hpDyn fp t0 m_in c → Ex c → c.time ≤ c'.time →
      c.data.regs regHp ≤ c'.data.regs regHp →
      (∀ z, z < c.data.regs regHp → c'.data.mem z = c.data.mem z) →
      (∀ r : Fin numRegs, r = regFp ∨ r = xF ∨ r = xW ∨ r = xB → c'.data.regs r = c.data.regs r) →
      Ex c') :
    MonoPT (spec := spec) w M p o 61
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs xW = w ∧
        c.data.regs xS ≤ n + 80000 ∧ Ex c)
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ Ex c') ∧
        OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) := by
  have hb' : BlockAt p o ((ldSlotLo 0 xA ++
      [.const u1 capVal, .bin .sub u2 xE u1, .bin .sub u3 xE u2,
       .const u4 9, .bin .mul xS xS u4, .bin .mul u3 u3 u4, .bin .add xE xS u3,
       .const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP]) ++
      (copyLoop (o + 16) ++ closeBytesBlobCode)) := by
    simpa only [allocClampedSliceCode, List.append_assoc] using hb
  obtain ⟨hb1, hbr1⟩ := blockAt_split_wp 16 hb' rfl
  obtain ⟨hb2, hb3⟩ := blockAt_split_wp 38 hbr1 (by simp [copyLoop_length])
  intro T c0 c' hpc0 ⟨hB0, hW0, hxS0, hE0⟩ hc'
  set d0 := c0.data.regs regHp + 1; set t_open := c0.time + 16
  have hB0_ge := hB0.2.2.2.2.2.1; have hB0_le := hB0.2.2.2.2.2.2
  have s1 : MonoPT (spec := spec) w M p o 16 (fun c => c0 = c)
      (fun c c1 => (t_open ≤ c1.time ∧ c1.data.regs xW = w ∧ c1.data.regs xA = x + 1 ∧
        c1.data.regs xD = d0 ∧ c1.data.regs xS ≤ 9 * n + 720000 + 36 * (c1.time - t0) ∧
        c1.data.regs xP ≤ 32 * (c1.time - t_open) ∧
        (BaseInv hp hpDyn fp t0 m_in c1 ∧ c1.data.regs regHp + 1 = d0 ∧ Ex c1)) ∧
        OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c1) (OCeil hpDyn t0) :=
    MonoPT.simple _ hb1 rfl fun c _ hEq _ => by
      rcases hEq with rfl
      let cs1 := ldSlotLo 0 xA ++
        [.const u1 capVal, .bin .sub u2 xE u1, .bin .sub u3 xE u2,
         .const u4 9, .bin .mul xS xS u4, .bin .mul u3 u3 u4, .bin .add xE xS u3,
         .const u4 1, .bin .add xD regHp u4, .const xP 0, .store xD xP]
      have hlo0 : c0.data.mem hp = x + 1 := (hB0.2.2.2.2.1 hp (by omega)).trans h0
      have hm_eq : ∀ z, z < d0 → (execs cs1 c0).data.mem z = c0.data.mem z := fun z hz => by
        dsimp only [cs1]; det_simp [ldSlotLo, hB0.2.2.1]; rw [ite_eq_right (by omega)]
      refine ⟨⟨⟨by rw [execs_time]; have : cs1.length = 16 := rfl; change t_open ≤ c0.time + cs1.length; omega, by det_simp [ldSlotLo, hW0],
        by det_simp [ldSlotLo, hB0.2.2.1]; rw [show hp + 128 - 64 - 64 = hp by omega]; exact hlo0,
        by det_simp [ldSlotLo]; omega, by det_simp [ldSlotLo]; omega, by det_simp [ldSlotLo]; omega,
        ⟨⟨by have := hB0.1; simp only [execs_time]; omega, by det_simp [ldSlotLo, hB0.2.1],
          by det_simp [ldSlotLo, hB0.2.2.1],
          by rw [hm_eq _ (by unfold sRes; omega)]; exact hB0.2.2.2.1,
          fun z hz => by rw [hm_eq z (by omega)]; exact hB0.2.2.2.2.1 z hz,
          by det_simp [ldSlotLo]; exact hB0_ge, by have := hB0.1; det_simp [ldSlotLo]; omega⟩,
         by det_simp [ldSlotLo]; omega,
         hEx c0 _ hB0 hE0 (by simp only [execs_time]; omega) (by det_simp [ldSlotLo]; omega)
           (fun z hz => hm_eq z (by omega))
           (fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> det_simp [ldSlotLo])⟩⟩,
        by simp only [OCeil, execs_time]; omega⟩, ?_⟩
      simp +decide only [ldSlotLo, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hB0.2.2.1, OCeil, execs_time,
        List.length_cons, List.length_nil]
      have := hB0.1; omega
  have s2 := copyLoop_mono (spec := spec) (w := w) (M := M) (hp := hp) (hpDyn := hpDyn)
    (t0 := t0) (t_open := t_open) (x := x) (n := n) (d0 := d0)
    (Ex := fun c => BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs regHp + 1 = d0 ∧ Ex c)
    hw h256 (h0 ▸ hA) (by have := hB0.1; omega) (by have := hB0.1; omega) hb2
    (fun c pc' ⟨hB, hD, hE⟩ => ⟨baseInv_goto pc' hB, hD, hEx_g c pc' hE⟩)
    (fun c c' ⟨hB, hD, hE⟩ ht hm hr =>
      ⟨⟨by have := hB.1; omega, (hr regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.2.1,
        (hr xF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.2.2.1,
        (hm _ (by unfold sRes; have := hB.2.2.2.2.2.1; omega)).trans hB.2.2.2.1,
        fun z hz => (hm z (by have := hB.2.2.2.2.2.1; omega)).trans (hB.2.2.2.2.1 z hz),
        by rw [hr regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hB.2.2.2.2.2.1,
        by rw [hr regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; have := hB.2.2.2.2.2.2; omega⟩,
       by rw [hr regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hD,
       hEx c c' hB hE ht (by rw [hr regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
         (fun z hz => hm z (by omega))
         (fun r hrr => by
           rcases hrr with rfl | rfl | rfl | rfl <;>
             exact hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))⟩)
  have s3 : MonoPT (spec := spec) w M p (o + 16 + 38) 7
      (fun c => t_open ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xA = x + 1 ∧
        c.data.regs xD = d0 ∧ c.data.regs xS ≤ 9 * n + 720000 + 36 * (c.time - t0) ∧
        c.data.regs xP ≤ 32 * (c.time - t_open) ∧
        (BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs regHp + 1 = d0 ∧ Ex c))
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ c'.data.regs xW = w ∧ Ex c') ∧
        OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
    MonoPT.simple closeBytesBlobCode hb3 rfl fun c _ ⟨ht, hW, _, hxD, _, hxP, ⟨hB, hD, hE⟩⟩ _ => by
      have hdiv : c.data.regs xP / w ≤ c.time - t_open :=
        Nat.le_trans (Nat.div_le_div_right hxP) (mul_div_le_self (by decide) hw)
      have hm_eq : ∀ z, z < c.data.regs regHp → (execs closeBytesBlobCode c).data.mem z = c.data.mem z :=
        fun z hz => by det_simp [closeBytesBlobCode, hxD]; rw [ite_eq_right (by omega)]
      refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega,
          by det_simp [closeBytesBlobCode, hB.2.1], by det_simp [closeBytesBlobCode, hB.2.2.1],
          (hm_eq _ (by unfold sRes; have := hB.2.2.2.2.2.1; omega)).trans hB.2.2.2.1,
          fun z hz => (hm_eq z (by have := hB.2.2.2.2.2.1; omega)).trans (hB.2.2.2.2.1 z hz),
          by det_simp [closeBytesBlobCode, hxD, hW]; have := Nat.zero_le (c.data.regs xP / w); have := hD; have := hB.2.2.2.2.2.1; omega,
          by det_simp [closeBytesBlobCode, hxD, hW]; have := hD; have := hB0.1; omega⟩,
        by det_simp [closeBytesBlobCode, hW],
        hEx c _ hB hE (by simp only [execs_time]; omega)
          (by det_simp [closeBytesBlobCode, hxD, hW]; have := Nat.zero_le (c.data.regs xP / w); have := hD; omega) hm_eq
          (fun r hr => by rcases hr with rfl | rfl | rfl | rfl <;> det_simp [closeBytesBlobCode])⟩,
        by simp only [OCeil, execs_time]; omega⟩, ?_⟩
      simp +decide only [closeBytesBlobCode, InstrsTouchedBelow, InstrTouchedBelow, exec,
        set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
        hxD, OCeil, execs_time]; omega
  exact ((mseq (mseq s1 s2) s3).len_eq (len' := 61) rfl) T c0 c' hpc0 rfl hc'

end Core

/-! ## §3. Stage 1 (`buildOptV1Code`): `revAll3`, `calcLens`, `emitV1Body`, `buildOptV1` -/

section StageV1

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private def RevChainsOK (hp hpDyn n : Nat) (c : RAMCfg numRegs) (cnt : Nat) : Prop :=
  ∀ k, k < cnt → ChainOK (hpDyn + 5) (c.data.regs regHp) n c.data.mem (c.data.mem (hp + 128 + sPtsFwd + k))

/-- Stage 1a (`revAll3Code`, `85` instrs): reverses the 3 `ChainOK` lists into `[hpDyn+5, regHp)`. -/
private theorem revAll3_mono {hp hpDyn fp t0 n o : Nat} {m_in : Nat → Nat}
    (h256 : hp + 256 ≤ hpDyn)
    (hC0 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 97)))
    (hC1 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 98)))
    (hC2 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 102)))
    (hb : BlockAt p o (revAll3Code o)) :
    MonoPT (spec := spec) w M p o 85
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ RevChainsOK hp hpDyn n c' 3) ∧
        OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) := by
  have hb' : BlockAt p o ((ldSlotHi 97 u1 ++ stScr sTmp0 u1 ++ ldSlotHi 98 u1 ++ stScr sTmp1 u1 ++
      ldSlotHi 102 u1 ++ stScr sTmp2 u1 ++ [.const u2 0] ++ stScr sCur u2 ++ [.const u4 3]) ++
      rev3Loop (o + 23)) := by simpa only [revAll3Code, List.append_assoc] using hb
  obtain ⟨hbInit, hbLoop⟩ := blockAt_split_wp 23 hb' rfl
  let InChains (c : RAMCfg numRegs) : Prop :=
    (∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z) ∧
    (∀ k, k < 3 → ChainOK (hp + 160) hpDyn n m_in (c.data.mem (hp + 128 + sTmp0 + k)))
  let LInv (c : RAMCfg numRegs) : Prop :=
    BaseInv hp hpDyn fp t0 m_in c ∧ InChains c ∧
    c.data.mem (hp + 128 + sCur) ≤ 3 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sCur) ∧
    c.data.regs u4 = 3 ∧ RevChainsOK hp hpDyn n c (c.data.mem (hp + 128 + sCur))
  have sInit : MonoPT (spec := spec) w M p o 23
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => LInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
    MonoPT.simple _ hbInit rfl fun c _ ⟨hB, hmIn⟩ _ => by
      let cs0 := ldSlotHi 97 u1 ++ stScr sTmp0 u1 ++ ldSlotHi 98 u1 ++ stScr sTmp1 u1 ++
        ldSlotHi 102 u1 ++ stScr sTmp2 u1 ++ [.const u2 0] ++ stScr sCur u2 ++ [.const u4 3]
      have hxf := hB.2.2.1
      have h97 : c.data.mem (hp + 97) = m_in (hp + 97) := hB.2.2.2.2.1 _ (by omega)
      have h98 : c.data.mem (hp + 98) = m_in (hp + 98) := hB.2.2.2.2.1 _ (by omega)
      have h102 : c.data.mem (hp + 102) = m_in (hp + 102) := hB.2.2.2.2.1 _ (by omega)
      have hm_eq : (execs cs0 c).data.mem =
          Function.update (Function.update (Function.update (Function.update c.data.mem
            (hp + 128 + sTmp0) (m_in (hp + 97))) (hp + 128 + sTmp1) (m_in (hp + 98)))
            (hp + 128 + sTmp2) (m_in (hp + 102))) (hp + 128 + sCur) 0 := by
        dsimp only [cs0]
        det_simp [ldSlotHi, stScr, sTmp0, sTmp1, sTmp2, sCur, hxf]
        have ha : hp + 128 - 31 = hp + 97 := by omega
        have hb : hp + 128 - 30 = hp + 98 := by omega
        have hc : hp + 128 - 26 = hp + 102 := by omega
        rw [ha, hb, hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), h97, h98, h102]
      have hne : ∀ z, z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → z ≠ hp + 128 + sTmp2 →
          z ≠ hp + 128 + sCur → (execs cs0 c).data.mem z = c.data.mem z := fun z h1 h2 h3 h4 => by
        rw [hm_eq, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
          Function.update_of_ne h1]
      refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldSlotHi, stScr, hB.2.1],
          by det_simp [ldSlotHi, stScr, hxf],
          (hne _ (by unfold sRes sTmp0; omega) (by unfold sRes sTmp1; omega)
            (by unfold sRes sTmp2; omega) (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
          fun z hz => (hne z (by unfold sTmp0; omega) (by unfold sTmp1; omega)
            (by unfold sTmp2; omega) (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
          by det_simp [ldSlotHi, stScr]; exact hB.2.2.2.2.2.1,
          by det_simp [ldSlotHi, stScr]; have := hB.2.2.2.2.2.2; omega⟩,
        ⟨fun z h1 h2 => (hne z (by unfold sTmp0; omega) (by unfold sTmp1; omega)
            (by unfold sTmp2; omega) (by unfold sCur; omega)).trans (hmIn z h1 h2),
         fun k hk => by
           change ChainOK (hp + 160) hpDyn n m_in ((execs cs0 c).data.mem (hp + 128 + sTmp0 + k))
           rw [hm_eq]; interval_cases k
           · rw [show hp + 128 + sTmp0 + 0 = hp + 128 + sTmp0 by omega,
               Function.update_of_ne (by unfold sTmp0 sCur; omega), Function.update_of_ne (by unfold sTmp0 sTmp2; omega),
               Function.update_of_ne (by unfold sTmp0 sTmp1; omega), Function.update_self]; exact hC0
           · rw [Function.update_of_ne (by unfold sTmp0 sCur; omega), Function.update_of_ne (by unfold sTmp0 sTmp2; omega),
               show hp + 128 + sTmp0 + 1 = hp + 128 + sTmp1 by unfold sTmp0 sTmp1; omega, Function.update_self]; exact hC1
           · rw [Function.update_of_ne (by unfold sTmp0 sCur; omega),
               show hp + 128 + sTmp0 + 2 = hp + 128 + sTmp2 by unfold sTmp0 sTmp2; omega, Function.update_self]; exact hC2⟩,
        by change (execs cs0 c).data.mem _ ≤ 3; rw [hm_eq, Function.update_self]; decide,
        by change _ = (execs cs0 c).data.mem _; rw [hm_eq, Function.update_self]; det_simp [ldSlotHi, stScr],
        by det_simp [ldSlotHi, stScr],
        fun k hk => by change k < (execs cs0 c).data.mem _ at hk; rw [hm_eq, Function.update_self] at hk; omega⟩,
        by simp only [OCeil, execs_time]; omega⟩, ?_⟩
      simp +decide only [ldSlotHi, stScr, sTmp0, sTmp1, sTmp2, sCur, List.cons_append, List.nil_append,
        InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
        Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time]
      have := hB.1; omega
  obtain ⟨hbr3, hbB3, hj3⟩ := blockAt_rawWhile_parts (lb := 60) hbLoop (by simp) (by omega)
  have sBody3 : MonoPT (spec := spec) w M p (o + 23 + 1) 60
      (fun c => LInv c ∧ condHolds c (.eq u2 u4) = false)
      (fun c c' => LInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
    have hbB3' := blockAt_reassoc hbB3 (b :=
      (ldScr sCur u2 ++ [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
        .const u4 0, .const u5 1, .const xW 2, .const xMask 3,
        .const xB 64, .bin .add xB xB xB, .const xD 0, .const xP 0]) ++
      (revAndSumLoop (o + 23 + 1 + 15) ++
       (ldScr sCur u2 ++
        [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
         .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP,
         .const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 3])))
      (by simp only [rev3Body, List.append_assoc, Nat.add_assoc])
    obtain ⟨hbP, hbr⟩ := blockAt_split_wp 15 hbB3' rfl
    obtain ⟨hbInner, hbPost⟩ := blockAt_split_wp 28 hbr (by simp)
    let IInv (c : RAMCfg numRegs) : Prop :=
      BaseInv hp hpDyn fp t0 m_in c ∧ InChains c ∧ c.data.mem (hp + 128 + sCur) < 3 ∧
      RevChainsOK hp hpDyn n c (c.data.mem (hp + 128 + sCur)) ∧
      c.data.regs u4 = 0 ∧ c.data.regs u5 = 1 ∧ c.data.regs xW = 2 ∧ c.data.regs xMask = 3 ∧
      ChainOK (hp + 160) hpDyn n m_in (c.data.regs xA) ∧
      ChainOK (hpDyn + 5) (c.data.regs regHp) n c.data.mem (c.data.regs xD)
    have sp1 : MonoPT (spec := spec) w M p (o + 23 + 1) 15
        (fun c => LInv c ∧ condHolds c (.eq u2 u4) = false)
        (fun c c' => IInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ hbP rfl fun c _ ⟨⟨hB, hIC, hsc, hu2, hu4, hRC⟩, hcnd⟩ _ => by
        have hlt : c.data.mem (hp + 128 + sCur) < 3 := by
          simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
        have hxf := hB.2.2.1
        refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega,
            by det_simp [ldScr, hB.2.1], by det_simp [ldScr, hxf],
            by det_simp [ldScr]; exact hB.2.2.2.1,
            fun z hz => by det_simp [ldScr]; exact hB.2.2.2.2.1 z hz,
            by det_simp [ldScr]; exact hB.2.2.2.2.2.1,
            by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
          ⟨fun z h1 h2 => by det_simp [ldScr]; exact hIC.1 z h1 h2,
           fun k hk => by det_simp [ldScr]; exact hIC.2 k hk⟩,
          by det_simp [ldScr]; exact hlt,
          fun k hk => by
            simp +decide only [ldScr, List.cons_append, List.nil_append, execs_cons, execs_nil,
              exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false] at hk ⊢
            exact hRC k hk,
          by det_simp [ldScr], by det_simp [ldScr], by det_simp [ldScr], by det_simp [ldScr],
          by det_simp [ldScr, sCur, sTmp0, hxf]
             rw [show hp + 128 + (13 + c.data.mem (hp + 128 + 1)) = hp + 128 + sTmp0 + c.data.mem (hp + 128 + sCur) by unfold sTmp0 sCur; omega]
             exact hIC.2 _ hlt,
          by det_simp [ldScr]; exact .nil⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [ldScr, sCur, sTmp0, List.cons_append, List.nil_append,
          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
          List.length_cons, List.length_nil]
        unfold sCur at hlt; have := hB.1; omega
    have sp2 : MonoInv (spec := spec) w M p (o + 23 + 1 + 15) 28 IInv (OCeil hpDyn t0) :=
      MonoInv.rawWhileCondLe hbInner (lb := 26) (by simp) (by omega)
        (fun c pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩) (oCeil_goto hpDyn t0) fun hbNB => by
        have hbNB' := blockAt_reassoc hbNB (b :=
          [.load u1 xA, .bin .add u3 xA u5, .load u2 u3, .bin .add u3 xA xW, .load xA u3,
           .store regHp u1, .bin .add u3 regHp u5, .store u3 u2, .bin .add u3 regHp xW, .store u3 xD,
           .copy xD regHp, .bin .add regHp regHp xMask, .bin .add xP xP u2, .bin .add xP xP xW] ++
          (.branch (.lt u2 xB) (o + 23 + 1 + 15 + 1 + 26) :: revSlowCode (o + 23 + 1 + 15 + 1 + 15)))
          (by simp only [revNodeBody, List.cons_append, List.nil_append])
        obtain ⟨hb14, hbBr⟩ := blockAt_split_wp 14 hbNB' rfl
        have s14 : MonoPT (spec := spec) w M p (o + 23 + 1 + 15 + 1) 14
            (fun c => IInv c ∧ condHolds c (.eq xA u4) = false)
            (fun c c' => IInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ hb14 rfl fun c _ ⟨⟨hB, hIC, hsc, hRC, hu4, hu5, hxW, hxM, hcA, hcD⟩, hcnd⟩ _ => by
            have hne0 : c.data.regs xA ≠ 0 := by
              simp only [condHolds, decide_eq_false_iff_not, hu4] at hcnd; exact hcnd
            generalize hxa : c.data.regs xA = ptr at hne0 hcA
            cases hcA with
            | nil => exact absurd rfl hne0
            | cons hp1 hp2 hp3 hcNxt =>
              let cs14 : List (RAMInstr numRegs) :=
                [.load u1 xA, .bin .add u3 xA u5, .load u2 u3, .bin .add u3 xA xW, .load xA u3,
                 .store regHp u1, .bin .add u3 regHp u5, .store u3 u2, .bin .add u3 regHp xW, .store u3 xD,
                 .copy xD regHp, .bin .add regHp regHp xMask, .bin .add xP xP u2, .bin .add xP xP xW]
              set rhp := c.data.regs regHp
              have hge := hB.2.2.2.2.2.1; have hle := hB.2.2.2.2.2.2
              have hm_eq : (execs cs14 c).data.mem =
                  Function.update (Function.update (Function.update c.data.mem rhp (c.data.mem ptr))
                    (rhp + 1) (c.data.mem (ptr + 1))) (rhp + 2) (c.data.regs xD) := by
                dsimp only [cs14]; det_simp [hu5, hxW, rhp, hxa]
              have hlt_m : ∀ z, z < rhp → (execs cs14 c).data.mem z = c.data.mem z := fun z hz => by
                rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                  Function.update_of_ne (by omega)]
              have hxA_eq : (execs cs14 c).data.regs xA = m_in (ptr + 2) := by
                dsimp only [cs14]; det_simp [hu5, hxW, hxa]; exact hIC.1 _ (by omega) (by omega)
              have hr_eq : (execs cs14 c).data.regs regHp = rhp + 3 := by dsimp only [cs14]; det_simp [hxM, rhp]
              refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega,
                  by det_simp [hB.2.1], by det_simp [hB.2.2.1],
                  (hlt_m _ (by unfold sRes; omega)).trans hB.2.2.2.1,
                  fun z hz => (hlt_m z (by omega)).trans (hB.2.2.2.2.1 z hz),
                  by rw [hr_eq]; omega, by rw [hr_eq, execs_time]; have : cs14.length = 14 := rfl; have := hB.1; change rhp + 3 ≤ hpDyn + 200 + (c.time + cs14.length - t0); omega⟩,
                ⟨fun z h1 h2 => (hlt_m z (by omega)).trans (hIC.1 z h1 h2),
                 fun k hk => by rw [hlt_m _ (by unfold sTmp0; omega)]; exact hIC.2 k hk⟩,
                by rw [hlt_m _ (by unfold sCur; omega)]; exact hsc,
                fun k hk => by
                  rw [hlt_m _ (by unfold sCur; omega)] at hk
                  rw [hr_eq, hlt_m _ (by unfold sPtsFwd; omega)]
                  exact chainOK_mono_hi (chainOK_frame (hRC k hk) fun z _ hz => hlt_m z hz) (by omega),
                by det_simp [hu4], by det_simp [hu5], by det_simp [hxW], by det_simp [hxM],
                hxA_eq ▸ hcNxt,
                by have hxD_eq : (execs cs14 c).data.regs xD = rhp := by dsimp only [cs14]; det_simp [rhp]
                   change ChainOK (hpDyn + 5) ((execs cs14 c).data.regs regHp) n (execs cs14 c).data.mem ((execs cs14 c).data.regs xD)
                   rw [hr_eq, hxD_eq]
                   refine .cons hge (by omega) ?_ ?_
                   · rw [hm_eq, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                       Function.update_self, hIC.1 _ hp1 (by omega)]; exact hp3
                   · rw [show (execs cs14 c).data.mem (rhp + 2) = c.data.regs xD by rw [hm_eq, Function.update_self]]
                     exact chainOK_mono_hi (chainOK_frame hcD fun z _ hz => hlt_m z hz) (by omega)⟩,
                by simp only [OCeil, execs_time]; omega⟩, ?_⟩
              simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem,
                RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true,
                hu5, hxW, hxa, OCeil, execs_time, List.length_cons, List.length_nil]
              omega
        have s12 : MonoInv (spec := spec) w M p (o + 23 + 1 + 15 + 1 + 14) 12 IInv (OCeil hpDyn t0) :=
          branchExit_mono (.lt u2 xB) (la := 11) hbBr (by simp)
            (fun c pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩)
            (fun c ⟨hB, hr⟩ _ => ⟨⟨baseInv_goto _ hB, hr⟩, oCeil_goto hpDyn t0 c _⟩)
            (fun c c' pc₁ ⟨hI, hle⟩ => ⟨hI, le_trans (oCeil_goto hpDyn t0 c pc₁) hle⟩) fun hbSl => by
            obtain ⟨hbS1, hbS2⟩ := blockAt_split_wp 7 hbSl rfl
            let keepS : Fin numRegs → Bool := fun i => decide (i ≠ u1 ∧ i ≠ u3 ∧ i ≠ xS ∧ i ≠ xE ∧ i ≠ xP)
            have mkS : ∀ {o' l : Nat} (is : List (RAMInstr numRegs)), BlockAt p o' is → is.length = l →
                isNoMemSimpleAll is = true → progPreserves keepS is = true →
                MonoInv (spec := spec) w M p o' l IInv (OCeil hpDyn t0) := fun is hbi hl hnm hkp =>
              noMem_mono keepS is hbi hl hnm hkp
                (fun c c' ⟨hB, hIC, hsc, hRC, hu4, hu5, hxW, hxM, hcA, hcD⟩ ht hm hr =>
                  ⟨⟨by have := hB.1; omega, (hr regFp (by decide)).trans hB.2.1,
                    (hr xF (by decide)).trans hB.2.2.1, by rw [hm]; exact hB.2.2.2.1,
                    fun z hz => by rw [hm]; exact hB.2.2.2.2.1 z hz,
                    by rw [hr regHp (by decide)]; exact hB.2.2.2.2.2.1,
                    by rw [hr regHp (by decide)]; have := hB.2.2.2.2.2.2; omega⟩,
                   ⟨fun z h1 h2 => by rw [hm]; exact hIC.1 z h1 h2,
                    fun k hk => by rw [hm]; exact hIC.2 k hk⟩,
                   by rw [hm]; exact hsc,
                   fun k hk => by rw [hm, hr regHp (by decide)]; exact hRC k (by rw [← hm]; exact hk),
                   (hr u4 (by decide)).trans hu4, (hr u5 (by decide)).trans hu5,
                   (hr xW (by decide)).trans hxW, (hr xMask (by decide)).trans hxM,
                   by rw [hr xA (by decide)]; exact hcA,
                   by rw [hm, hr regHp (by decide), hr xD (by decide)]; exact hcD⟩)
                (fun _ _ ht _ _ => by simp only [OCeil]; omega)
            have hbS2' : BlockAt p (o + 23 + 1 + 15 + 1 + 14 + 1 + 7)
                (.branch (.eq xS u4) (o + 23 + 1 + 15 + 1 + 14 + 1 + 7 + 4) ::
                 ([.bin .add xP xP u5, .bin .shiftRight xS xS xE] ++ [.jump (o + 23 + 1 + 15 + 1 + 14 + 1 + 7)])) := by
              have := blockAt_reassoc (b := .branch (.eq xS u4) (o + 23 + 1 + 15 + 1 + 14 + 1 + 7 + 4) ::
                  ([.bin .add xP xP u5, .bin .shiftRight xS xS xE] ++ [.jump (o + 23 + 1 + 15 + 1 + 14 + 1 + 7)]))
                (blockAt_of_eq (o + 23 + 1 + 15 + 1 + 14 + 1 + 7) hbS2 (by omega))
                (by simp only [revSlowInner, List.cons_append, List.nil_append, Nat.add_assoc])
              exact this
            exact ((mkS (l := 7) _ hbS1 rfl (by decide) (by decide)).seq
              (MonoInv.rawWhileLe (Inv := IInv) hbS2' (lb := 2) rfl (by omega)
                (fun c pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩) (oCeil_goto hpDyn t0)
                fun hbB2 => mkS (l := 2) _ hbB2 rfl (by decide) (by decide)) (by omega)).mono
              (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
        exact mseq s14 s12
    have sp3 : MonoPT (spec := spec) w M p (o + 23 + 1 + 15 + 28) 17 IInv
        (fun c c' => LInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ hbPost rfl fun c _ ⟨hB, hIC, hsc, hRC, _, _, _, _, _, hcD⟩ _ => by
        let csP := ldScr sCur u2 ++
          [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xD,
           .const u5 sPtsSum, .bin .add u5 u5 u2, .bin .add u5 xF u5, .store u5 xP,
           .const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 3]
        have hxf := hB.2.2.1; set cur := c.data.mem (hp + 128 + sCur)
        have hm_eq : (execs csP c).data.mem =
            Function.update (Function.update (Function.update c.data.mem (hp + 128 + sPtsFwd + cur) (c.data.regs xD))
              (hp + 128 + sPtsSum + cur) (c.data.regs xP)) (hp + 128 + sCur) (cur + 1) := by
          dsimp only [csP]; det_simp [ldScr, stScr, sCur, sPtsFwd, sPtsSum, hxf, cur]
          have h1 : hp + 128 + (2 + cur) = hp + 128 + 2 + cur := by omega
          have h2 : hp + 128 + (5 + cur) = hp + 128 + 5 + cur := by omega
          rw [h1, h2]
        have hne : ∀ z, z ≠ hp + 128 + sPtsFwd + cur → z ≠ hp + 128 + sPtsSum + cur →
            z ≠ hp + 128 + sCur → (execs csP c).data.mem z = c.data.mem z := fun z h1 h2 h3 => by
          rw [hm_eq, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
        have hcur' : (execs csP c).data.mem (hp + 128 + sCur) = cur + 1 := by
          rw [hm_eq, Function.update_self]
        refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega,
            by det_simp [ldScr, stScr, hB.2.1], by det_simp [ldScr, stScr, hxf],
            (hne _ (by unfold sRes sPtsFwd; omega) (by unfold sRes sPtsSum; omega) (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
            fun z hz => (hne z (by unfold sPtsFwd; omega) (by unfold sPtsSum; omega) (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
            by det_simp [ldScr, stScr]; exact hB.2.2.2.2.2.1,
            by det_simp [ldScr, stScr]; have := hB.2.2.2.2.2.2; omega⟩,
          ⟨fun z h1 h2 => (hne z (by unfold sPtsFwd; omega) (by unfold sPtsSum; omega) (by unfold sCur; omega)).trans (hIC.1 z h1 h2),
           fun k hk => by rw [hne _ (by unfold sTmp0 sPtsFwd; omega) (by unfold sTmp0 sPtsSum; omega) (by unfold sTmp0 sCur; omega)]; exact hIC.2 k hk⟩,
          by change (execs csP c).data.mem _ ≤ 3; rw [hcur']; omega,
          by change _ = (execs csP c).data.mem _; rw [hcur']; det_simp [ldScr, stScr, sCur, hxf, cur],
          by det_simp [ldScr, stScr],
          fun k hk => by
            change k < (execs csP c).data.mem _ at hk; rw [hcur'] at hk
            change ChainOK (hpDyn + 5) ((execs csP c).data.regs regHp) n (execs csP c).data.mem ((execs csP c).data.mem _)
            have hrHp : (execs csP c).data.regs regHp = c.data.regs regHp := by dsimp only [csP]; det_simp [ldScr, stScr]
            rw [hrHp]
            have hfr : ∀ z, hpDyn + 5 ≤ z → z < c.data.regs regHp → (execs csP c).data.mem z = c.data.mem z :=
              fun z h1 _ => hne z (by unfold sPtsFwd; omega) (by unfold sPtsSum; omega) (by unfold sCur; omega)
            by_cases hkc : k = cur
            · subst hkc
              rw [show (execs csP c).data.mem (hp + 128 + sPtsFwd + cur) = c.data.regs xD by
                rw [hm_eq, Function.update_of_ne (by unfold sPtsFwd sCur; omega),
                  Function.update_of_ne (by unfold sPtsFwd sPtsSum; omega), Function.update_self]]
              exact chainOK_frame hcD hfr
            · rw [hne _ (by omega) (by unfold sPtsFwd sPtsSum; omega) (by unfold sPtsFwd sCur; omega)]
              exact chainOK_frame (hRC k (by omega)) hfr⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        have hcur_lt : c.data.mem (hp + 128 + 1) < 3 := hsc
        simp +decide only [ldScr, stScr, sCur, sPtsFwd, sPtsSum, List.cons_append, List.nil_append,
          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
          List.length_cons, List.length_nil]
        have := hB.1; omega
    exact mseq (mseq sp1 sp2) sp3
  have sLp : MonoPT (spec := spec) w M p (o + 23) 62 LInv
      (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ RevChainsOK hp hpDyn n c' 3) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) :=
    (MonoPT.whileLoopLe (Inv := LInv) (B := OCeil hpDyn t0) (.eq u2 u4) hbr3 hj3
      (fun c pc' ⟨hB, hr⟩ => ⟨baseInv_goto pc' hB, hr⟩) (oCeil_goto hpDyn t0) sBody3).mono
      (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hB, _, _, hu2, hu4, hRC⟩, hle, hcnd⟩ => by
        simp only [condHolds, decide_eq_true_eq, hu2, hu4] at hcnd
        exact ⟨⟨hB, hcnd ▸ hRC⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
  exact (mseq sInit sLp).len_eq (len' := 85) rfl

/-- Stage 1b (`calcAuthAndUcLenCode` + `calcEncDecLenCode` + `calcChkLenCode`, `323` instrs),
discharged almost entirely by `cfgBase_mono` (`AutoTouchedMacroCfg`). -/
private theorem calcLens_mono {hp hpDyn fp t0 o n : Nat} {m_in : Nat → Nat}
    (h256 : hp + 256 ≤ hpDyn)
    (hb1 : BlockAt p o (calcAuthAndUcLenCode o))
    (hb2 : BlockAt p (o + 130) (calcEncDecLenCode (o + 130)))
    (hb3 : BlockAt p (o + 217) (calcChkLenCode (o + 217))) :
    MonoInv (spec := spec) w M p o 323
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ RevChainsOK hp hpDyn n c 3) (OCeil hpDyn t0) := by
  let Inv (c : RAMCfg numRegs) : Prop := BaseInv hp hpDyn fp t0 m_in c ∧ RevChainsOK hp hpDyn n c 3
  have hInv_g : ∀ c pc', Inv c → Inv (goto c pc') := fun c pc' ⟨hB, hR⟩ => ⟨baseInv_goto pc' hB, hR⟩
  have hCfg : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec (fun i => decide (i = regFp)) fWrNoFwd) code0 = true →
      MonoInv (spec := spec) w M p o' l Inv (OCeil hpDyn t0) := fun code0 hbi hl hchk =>
    cfgBase_mono (fun i => decide (i = regFp)) fWrNoFwd code0 hbi hl h256 (by decide) hchk
      (fun _ h => by simp [fWrNoFwd] at h; omega) fun c c' _ hR _ hhlo _ hm k hk => by
        have hfk : fWrNoFwd ((sPtsFwd + k : Nat) : Int) = false := by unfold sPtsFwd fWrNoFwd; interval_cases k <;> decide
        rw [hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨sPtsFwd + k, by unfold sPtsFwd; omega, hfk, by omega⟩))))]
        exact chainOK_mono_hi (chainOK_frame (hR k hk) fun z h1 h2 => hm z (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))) hhlo
  have hCfgCur : ∀ (P : Nat → Prop) {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec (fun i => decide (i = regFp)) fWrNoFwdCur) code0 = true →
      MonoInv (spec := spec) w M p o' l (fun c => Inv c ∧ P (c.data.mem (hp + 128 + sCur))) (OCeil hpDyn t0) :=
    fun P {o' l} code0 hbi hl hchk =>
    (cfgBase_mono (Ex := fun c => RevChainsOK hp hpDyn n c 3 ∧ P (c.data.mem (hp + 128 + sCur)))
      (fun i => decide (i = regFp)) fWrNoFwdCur code0 hbi hl h256 (by decide) hchk
      (fun _ h => by simp [fWrNoFwdCur] at h; omega) fun c c' _ ⟨hR, hP⟩ _ hhlo _ hm =>
        ⟨fun k hk => by
          have hfk : fWrNoFwdCur ((sPtsFwd + k : Nat) : Int) = false := by unfold sPtsFwd fWrNoFwdCur; interval_cases k <;> decide
          rw [hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨sPtsFwd + k, by unfold sPtsFwd; omega, hfk, by omega⟩))))]
          exact chainOK_mono_hi (chainOK_frame (hR k hk) fun z h1 h2 => hm z (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))) hhlo,
         by rw [hm _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨sCur, by unfold sCur; omega, by unfold sCur fWrNoFwdCur; decide, by omega⟩))))]; exact hP⟩).mono
      (fun _ _ ⟨⟨hB, hR⟩, hP⟩ => ⟨hB, hR, hP⟩)
      (fun _ _ _ _ _ ⟨⟨hB, hR, hP⟩, hle⟩ => ⟨⟨⟨hB, hR⟩, hP⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
  -- `calcAuthAndUcLenCode` (130)
  have sA : MonoInv (spec := spec) w M p o 130 Inv (OCeil hpDyn t0) := by
    let pA0 := ([.const u1 0] ++ stScr sAuthL u1 ++ ldSlotHi 83 xA) ++ u64FldLenCode 7
    let sA0 := (ldSlotHi 84 xA ++ [.const u1 0]) ++
      iteCode (.eq xA u1)
        (ldScr sAuthL xA ++ [.copy xS xA] ++ mask64XACode ++ lebLenCode 15 ++
         [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] ++ ldScr sUcL u1 ++ [.bin .add u1 u1 u3] ++ stScr sUcL u1)
        [] 4
    have hb1' : BlockAt p o (shiftCode o pA0 ++
        ((stScr sUcL u3 ++ [.const u2 0] ++ stScr sCur u2 ++ [.const u4 5]) ++
         (add5BytesLenLoop (o + 31) ++ shiftCode (o + 94) sA0))) := by
      have hp : shiftCode o pA0 = ([.const u1 0] ++ stScr sAuthL u1 ++ ldSlotHi 83 xA) ++ u64FldLenCode (o + 7) := by
        dsimp only [pA0]; simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftInstr,
          shiftCode_noJump o (stScr sAuthL u1), shiftCode_noJump o (ldSlotHi 83 xA), shiftCode_u64FldLen]
      have hs : shiftCode (o + 94) sA0 = (ldSlotHi 84 xA ++ [.const u1 0]) ++
          iteCode (.eq xA u1)
            (ldScr sAuthL xA ++ [.copy xS xA] ++ mask64XACode ++ lebLenCode (o + 109) ++
             [.const u4 1, .bin .add u3 u3 u4, .bin .add u3 u3 xS] ++ ldScr sUcL u1 ++ [.bin .add u1 u1 u3] ++ stScr sUcL u1)
            [] (o + 98) := by
        dsimp only [sA0]; simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode,
          shiftInstr, shiftCode_noJump (o + 94) (ldSlotHi 84 xA), shiftCode_noJump (o + 94) (ldScr sAuthL xA),
          shiftCode_noJump (o + 94) mask64XACode, shiftCode_lebLen, shiftCode_noJump (o + 94) (ldScr sUcL u1),
          shiftCode_noJump (o + 94) (stScr sUcL u1), Nat.add_assoc]
      rw [hp, hs]; simpa only [calcAuthAndUcLenCode, List.append_assoc] using hb1
    obtain ⟨a1, ar1⟩ := blockAt_split_wp 23 hb1' (by simp [pA0])
    obtain ⟨a3, ar2⟩ := blockAt_split_wp 8 ar1 rfl
    obtain ⟨a4, a5⟩ := blockAt_split_wp 63 ar2 (by simp)
    let A5Inv (c : RAMCfg numRegs) : Prop :=
      Inv c ∧ c.data.mem (hp + 128 + sCur) ≤ 5 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sCur) ∧ c.data.regs u4 = 5
    have s3 : MonoPT (spec := spec) w M p (o + 23) 8 Inv
        (fun c c' => A5Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ a3 rfl fun c _ ⟨hB, hR⟩ _ => by
        let cs3 := stScr sUcL u3 ++ [.const u2 0] ++ stScr sCur u2 ++ [.const u4 5]
        have hxf := hB.2.2.1
        have hne : ∀ z, z ≠ hp + 128 + sUcL → z ≠ hp + 128 + sCur → (execs cs3 c).data.mem z = c.data.mem z :=
          fun z h1 h2 => by dsimp only [cs3]; det_simp [stScr, sUcL, sCur, hxf]; rw [ite_eq_right h2, ite_eq_right h1]
        refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [stScr, hB.2.1],
            by det_simp [stScr, hxf], (hne _ (by unfold sRes sUcL; omega) (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
            fun z hz => (hne z (by unfold sUcL; omega) (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
            by det_simp [stScr]; exact hB.2.2.2.2.2.1, by det_simp [stScr]; have := hB.2.2.2.2.2.2; omega⟩,
          fun k hk => by
            change ChainOK (hpDyn + 5) ((execs cs3 c).data.regs regHp) n (execs cs3 c).data.mem ((execs cs3 c).data.mem _)
            have hrHp : (execs cs3 c).data.regs regHp = c.data.regs regHp := by dsimp only [cs3]; det_simp [stScr]
            rw [hrHp, hne _ (by unfold sPtsFwd sUcL; omega) (by unfold sPtsFwd sCur; omega)]
            exact chainOK_frame (hR k hk) fun z h1 _ => hne z (by unfold sUcL; omega) (by unfold sCur; omega)⟩,
          by det_simp [stScr, sUcL, sCur, hxf], by det_simp [stScr, sUcL, sCur, hxf], by det_simp [stScr]⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [stScr, sUcL, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply,
          ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
        have := hB.1; omega
    have s4 : MonoPT (spec := spec) w M p (o + 23 + 8) 63 A5Inv
        (fun c c' => Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoInv.rawWhileCondLe (Inv := A5Inv) a4 (lb := 61) (by simp) (by omega)
        (fun c pc' ⟨hI, hr⟩ => ⟨hInv_g c pc' hI, hr⟩) (oCeil_goto hpDyn t0) fun hbB => by
        let midA0 := bytesFldLenCode 0 ++ (ldScr sCur u2 ++ [.const u4 2]) ++
          iteCode (.lt u2 u4) (ldScr sUcL u1 ++ [.bin .add u1 u1 u3] ++ stScr sUcL u1)
            (ldScr sAuthL u1 ++ [.bin .add u1 u1 u3] ++ stScr sAuthL u1) 28
        have hbB' : BlockAt p (o + 23 + 8 + 1)
            ((ldScr sCur u2 ++ [.bin .add u3 u2 u2, .const u4 42, .bin .sub u3 u4 u3, .bin .sub u5 xF u3, .load xA u5]) ++
             (shiftCode (o + 23 + 8 + 1 + 8) midA0 ++
              (ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 5]))) := by
          have hm : shiftCode (o + 23 + 8 + 1 + 8) midA0 = bytesFldLenCode (o + 31 + 1 + 8) ++
              (ldScr sCur u2 ++ [.const u4 2]) ++
              iteCode (.lt u2 u4) (ldScr sUcL u1 ++ [.bin .add u1 u1 u3] ++ stScr sUcL u1)
                (ldScr sAuthL u1 ++ [.bin .add u1 u1 u3] ++ stScr sAuthL u1) (o + 31 + 1 + 36) := by
            dsimp only [midA0]
            simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode, shiftInstr,
              shiftCode_bytesFldLen, shiftCode_noJump _ (ldScr sCur u2),
              shiftCode_noJump _ (ldScr sUcL u1), shiftCode_noJump _ (stScr sUcL u1),
              shiftCode_noJump _ (ldScr sAuthL u1), shiftCode_noJump _ (stScr sAuthL u1), Nat.add_assoc]
          rw [hm]; simpa only [add5BytesLenBody, List.append_assoc, Nat.add_assoc] using hbB
        obtain ⟨b1, br1⟩ := blockAt_split_wp 8 hbB' rfl
        obtain ⟨b2, b3⟩ := blockAt_split_wp 44 br1 (by simp [midA0])
        let S5 (c : RAMCfg numRegs) : Prop := Inv c ∧ c.data.mem (hp + 128 + sCur) < 5
        have sb1 : MonoPT (spec := spec) w M p _ 8 (fun c => A5Inv c ∧ condHolds c (.eq u2 u4) = false)
            (fun c c' => S5 c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ b1 rfl fun c _ ⟨⟨⟨hB, hR⟩, _, hu2, hu4⟩, hcnd⟩ _ => by
            have hlt : c.data.mem (hp + 128 + sCur) < 5 := by simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
            have hxf := hB.2.2.1
            refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
                by det_simp [ldScr, hxf], by det_simp [ldScr]; exact hB.2.2.2.1,
                fun z hz => by det_simp [ldScr]; exact hB.2.2.2.2.1 z hz,
                by det_simp [ldScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
              fun k hk => by det_simp [ldScr]; exact hR k hk⟩, by det_simp [ldScr]; exact hlt⟩,
              by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hB.1; omega
        have sb3 : MonoPT (spec := spec) w M p _ 9 S5 (fun c c' => A5Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ b3 rfl fun c _ ⟨⟨hB, hR⟩, hlt⟩ _ => by
            let cs5 := ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 5]
            have hxf := hB.2.2.1
            have hne : ∀ z, z ≠ hp + 128 + sCur → (execs cs5 c).data.mem z = c.data.mem z :=
              fun z hz => by dsimp only [cs5]; det_simp [ldScr, stScr, sCur, hxf]; rw [ite_eq_right hz]
            refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
                by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
                fun z hz => (hne z (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
                by det_simp [ldScr, stScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr, stScr]; have := hB.2.2.2.2.2.2; omega⟩,
              fun k hk => by
                change ChainOK (hpDyn + 5) ((execs cs5 c).data.regs regHp) n (execs cs5 c).data.mem ((execs cs5 c).data.mem _)
                have hrHp : (execs cs5 c).data.regs regHp = c.data.regs regHp := by dsimp only [cs5]; det_simp [ldScr, stScr]
                rw [hrHp, hne _ (by unfold sPtsFwd sCur; omega)]
                exact chainOK_frame (hR k hk) fun z h1 _ => hne z (by unfold sCur; omega)⟩,
              by det_simp [ldScr, stScr, sCur, hxf]; unfold sCur at hlt; omega, by det_simp [ldScr, stScr, sCur, hxf],
              by det_simp [ldScr, stScr]⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, stScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hB.1; omega
        exact (mseq (mseq sb1 (hCfgCur (· < 5) (l := 44) midA0 b2 (by simp [midA0]) (by decide))) sb3).len_eq rfl).mono
        (fun _ _ h => h) (fun _ _ _ _ _ ⟨hA, hle⟩ => ⟨hA.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
    exact (mseq (mseq (mseq (hCfg (l := 23) pA0 a1 (by simp [pA0]) (by decide)) s3) s4)
      (hCfg (l := 36) sA0 (blockAt_of_eq _ a5 (by omega)) (by simp [sA0]) (by decide))).len_eq (len' := 130) rfl
  -- `calcEncDecLenCode` (87): ONE single `cfgCheck`!
  have sB : MonoInv (spec := spec) w M p (o + 130) 87 Inv (OCeil hpDyn t0) :=
    hCfg (l := 87) (calcEncDecLenCode 0)
      (by simpa only [shiftCode_calcEncDecLen, Nat.add_zero] using hb2) (by simp) (by decide)
  -- `calcChkLenCode` (106)
  have sC : MonoInv (spec := spec) w M p (o + 217) 106 Inv (OCeil hpDyn t0) := by
    let pC0 := ([.const u1 0] ++ stScr sChkL u1 ++ ldSlotHi 82 u1 ++ stScr sTmp0 u1 ++
      ldSlotHi 95 u1 ++ stScr sTmp1 u1 ++ ldSlotHi 99 u1 ++ stScr sTmp2 u1)
    have hb3' : BlockAt p (o + 217) (shiftCode (o + 217) pC0 ++
        (([.const u2 0] ++ stScr sCur u2 ++ [.const u4 3]) ++ calcChkLoop (o + 217 + 27))) := by
      rw [shiftCode_noJump (o + 217) pC0 (by decide)]
      simpa only [calcChkLenCode, pC0, List.append_assoc] using hb3
    obtain ⟨c1, cr1⟩ := blockAt_split_wp 22 hb3' rfl
    obtain ⟨c2, c3⟩ := blockAt_split_wp 5 cr1 rfl
    let C3Inv (c : RAMCfg numRegs) : Prop :=
      Inv c ∧ c.data.mem (hp + 128 + sCur) ≤ 3 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sCur) ∧ c.data.regs u4 = 3
    have sc2 : MonoPT (spec := spec) w M p (o + 217 + 22) 5 Inv
        (fun c c' => C3Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ c2 rfl fun c _ ⟨hB, hR⟩ _ => by
        let cs2 := [.const u2 0] ++ stScr sCur u2 ++ [.const u4 3]
        have hxf := hB.2.2.1
        have hne : ∀ z, z ≠ hp + 128 + sCur → (execs cs2 c).data.mem z = c.data.mem z :=
          fun z hz => by dsimp only [cs2]; det_simp [stScr, sCur, hxf]; rw [ite_eq_right hz]
        refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [stScr, hB.2.1],
            by det_simp [stScr, hxf], (hne _ (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
            fun z hz => (hne z (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
            by det_simp [stScr]; exact hB.2.2.2.2.2.1, by det_simp [stScr]; have := hB.2.2.2.2.2.2; omega⟩,
          fun k hk => by
            change ChainOK (hpDyn + 5) ((execs cs2 c).data.regs regHp) n (execs cs2 c).data.mem ((execs cs2 c).data.mem _)
            have hrHp : (execs cs2 c).data.regs regHp = c.data.regs regHp := by dsimp only [cs2]; det_simp [stScr]
            rw [hrHp, hne _ (by unfold sPtsFwd sCur; omega)]
            exact chainOK_frame (hR k hk) fun z h1 _ => hne z (by unfold sCur; omega)⟩,
          by det_simp [stScr, sCur, hxf], by det_simp [stScr, sCur, hxf], by det_simp [stScr]⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [stScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, Function.update_apply,
          ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time]
        have := hB.1; omega
    have sc3 : MonoPT (spec := spec) w M p (o + 217 + 22 + 5) 79 C3Inv
        (fun c c' => Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoInv.rawWhileCondLe (Inv := C3Inv) (blockAt_of_eq _ c3 (by omega)) (lb := 77) (by simp) (by omega)
        (fun c pc' ⟨hI, hr⟩ => ⟨hInv_g c pc' hI, hr⟩) (oCeil_goto hpDyn t0) fun hbB => by
        let S3 (c : RAMCfg numRegs) : Prop := Inv c ∧ c.data.mem (hp + 128 + sCur) < 3
        have hbB' := blockAt_reassoc hbB (b :=
          (ldScr sCur u2 ++ [.const u5 sTmp0, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5, .const u1 0]) ++
          (iteCode (.eq xA u1)
            (ldScr sCur u2 ++ [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5] ++
             mask64XACode ++ [.copy xE xA] ++ lebLenCode (o + 217 + 27 + 1 + 23) ++
             [.const u4 1, .bin .add xA u3 u4, .copy xS xE] ++ addMod64Code (o + 217 + 27 + 1 + 36) ++
             [.copy xS xA] ++ ldScr sChkL xA ++ addMod64Code (o + 217 + 27 + 1 + 52) ++ stScr sChkL xA)
            [] (o + 217 + 27 + 1 + 8) ++
           (ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 3])))
          (by simp only [calcChkBody, List.append_assoc])
        obtain ⟨b1, br1⟩ := blockAt_split_wp 8 hbB' rfl
        obtain ⟨b2, b3⟩ := blockAt_split_wp 60 br1 (by simp)
        have sb1 : MonoPT (spec := spec) w M p _ 8 (fun c => C3Inv c ∧ condHolds c (.eq u2 u4) = false)
            (fun c c' => S3 c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ b1 rfl fun c _ ⟨⟨⟨hB, hR⟩, _, hu2, hu4⟩, hcnd⟩ _ => by
            have hlt : c.data.mem (hp + 128 + sCur) < 3 := by simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
            have hxf := hB.2.2.1
            refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
                by det_simp [ldScr, hxf], by det_simp [ldScr]; exact hB.2.2.2.1,
                fun z hz => by det_simp [ldScr]; exact hB.2.2.2.2.1 z hz,
                by det_simp [ldScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
              fun k hk => by det_simp [ldScr]; exact hR k hk⟩, by det_simp [ldScr]; exact hlt⟩,
              by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, sCur, sTmp0, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            unfold sCur at hlt; have := hB.1; omega
        have sb2 : MonoInv (spec := spec) w M p _ 60 S3 (OCeil hpDyn t0) :=
          MonoInv.iteCodeLe b2 (le := 58) (lt := 0) (by simp) rfl
            (fun c pc' ⟨hI, hlt⟩ => ⟨hInv_g c pc' hI, hlt⟩) (oCeil_goto hpDyn t0)
            (fun hbE => by
              let tailC0 : List (RAMInstr numRegs) := mask64XACode ++ [.copy xE xA] ++ lebLenCode 7 ++
                [.const u4 1, .bin .add xA u3 u4, .copy xS xE] ++ addMod64Code 20 ++
                [.copy xS xA] ++ ldScr sChkL xA ++ addMod64Code 36 ++ stScr sChkL xA
              have hbE' : BlockAt p (o + 217 + 27 + 1 + 8 + 1)
                  ((ldScr sCur u2 ++ [.const u5 sUcL, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5]) ++
                  shiftCode (o + 217 + 27 + 1 + 8 + 1 + 7) tailC0) := by
                have ht : shiftCode (o + 217 + 27 + 1 + 8 + 1 + 7) tailC0 =
                    mask64XACode ++ [.copy xE xA] ++ lebLenCode (o + 217 + 27 + 1 + 23) ++
                    [.const u4 1, .bin .add xA u3 u4, .copy xS xE] ++ addMod64Code (o + 217 + 27 + 1 + 36) ++
                    [.copy xS xA] ++ ldScr sChkL xA ++ addMod64Code (o + 217 + 27 + 1 + 52) ++ stScr sChkL xA := by
                  dsimp only [tailC0]
                  simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftInstr,
                    shiftCode_mask64, shiftCode_lebLen, shiftCode_addMod64,
                    shiftCode_ldScr, shiftCode_stScr, Nat.add_assoc]
                rw [ht]; simpa only [List.append_assoc, Nat.add_assoc] using hbE
              obtain ⟨e1, e2⟩ := blockAt_split_wp 7 hbE' rfl
              have se1 : MonoInv (spec := spec) w M p _ 7 S3 (OCeil hpDyn t0) :=
                MonoInv.simple _ e1 rfl (by decide) fun c _ ⟨⟨hB, hR⟩, hlt⟩ _ => by
                  have hxf := hB.2.2.1
                  refine ⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, hB.2.1],
                      by det_simp [ldScr, hxf], by det_simp [ldScr]; exact hB.2.2.2.1,
                      fun z hz => by det_simp [ldScr]; exact hB.2.2.2.2.1 z hz,
                      by det_simp [ldScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr]; have := hB.2.2.2.2.2.2; omega⟩,
                    fun k hk => by det_simp [ldScr]; exact hR k hk⟩, by det_simp [ldScr]; exact hlt⟩,
                    by simp only [OCeil, execs_time]; omega, ?_⟩
                  simp +decide only [ldScr, sCur, sUcL, List.cons_append, List.nil_append, InstrsTouchedBelow,
                    InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                    true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                  unfold sCur at hlt; have := hB.1; omega
              exact (se1.seq (hCfgCur (· < 3) (l := 51) tailC0 (blockAt_of_eq _ e2 (by omega)) (by decide) (by decide)) (by omega)).len_eq rfl)
            (fun _ => MonoInv.nil _ _ (OCeil hpDyn t0))
        have sb3 : MonoPT (spec := spec) w M p _ 9 S3 (fun c c' => C3Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ b3 rfl fun c _ ⟨⟨hB, hR⟩, hlt⟩ _ => by
            let cs3 := ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 3]
            have hxf := hB.2.2.1
            have hne : ∀ z, z ≠ hp + 128 + sCur → (execs cs3 c).data.mem z = c.data.mem z :=
              fun z hz => by dsimp only [cs3]; det_simp [ldScr, stScr, sCur, hxf]; rw [ite_eq_right hz]
            refine ⟨⟨⟨⟨⟨by have := hB.1; simp only [execs_time]; omega, by det_simp [ldScr, stScr, hB.2.1],
                by det_simp [ldScr, stScr, hxf], (hne _ (by unfold sRes sCur; omega)).trans hB.2.2.2.1,
                fun z hz => (hne z (by unfold sCur; omega)).trans (hB.2.2.2.2.1 z hz),
                by det_simp [ldScr, stScr]; exact hB.2.2.2.2.2.1, by det_simp [ldScr, stScr]; have := hB.2.2.2.2.2.2; omega⟩,
              fun k hk => by
                change ChainOK (hpDyn + 5) ((execs cs3 c).data.regs regHp) n (execs cs3 c).data.mem ((execs cs3 c).data.mem _)
                have hrHp : (execs cs3 c).data.regs regHp = c.data.regs regHp := by dsimp only [cs3]; det_simp [ldScr, stScr]
                rw [hrHp, hne _ (by unfold sPtsFwd sCur; omega)]
                exact chainOK_frame (hR k hk) fun z h1 _ => hne z (by unfold sCur; omega)⟩,
              by det_simp [ldScr, stScr, sCur, hxf]; unfold sCur at hlt; omega, by det_simp [ldScr, stScr, sCur, hxf],
              by det_simp [ldScr, stScr]⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, stScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hB.1; omega
        exact (mseq (mseq sb1 sb2) sb3).len_eq rfl).mono
        (fun _ _ h => h) (fun _ _ _ _ _ ⟨hC, hle⟩ => ⟨hC.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
    exact (mseq (mseq (hCfg (l := 22) pC0 c1 rfl (by decide)) sc2) sc3).len_eq (len' := 106) rfl
  exact ((sA.seq sB (by omega)).seq sC (by omega)).len_eq (len' := 323) rfl

private def EmitInv (w hp hpDyn fp t0 t_open hp_rev n : Nat) (m_in : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  BaseInv hp hpDyn fp t0 m_in c ∧
  t_open ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD = hp_rev + 2 ∧
  c.data.regs regHp = hp_rev ∧ c.data.regs xP ≤ 32 * (c.time - t_open) ∧
  RevChainsOK hp hpDyn n c 3

private theorem emitInv_goto {w hp hpDyn fp t0 t_open hp_rev n : Nat} {m_in : Nat → Nat}
    {c : RAMCfg numRegs} (pc' : Nat) (h : EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c) :
    EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in (goto c pc') :=
  ⟨baseInv_goto pc' h.1, by have := h.2.1; simp only [goto]; omega, h.2.2.1, h.2.2.2.1,
   h.2.2.2.2.1, by have := h.2.2.2.2.2.1; simp only [goto]; omega, h.2.2.2.2.2.2⟩

private def emitCfgSpec (keep : Fin numRegs → Bool) (allowFWr : Int → Bool) : CfgSpec numRegs :=
  { fReg := xF, hReg := regHp, wReg := xW, dReg := xD, pReg := xP
    useH := false, useP := true, minNeg := 128, maxH := 0, maxR := 0, maxS := 2
    initHSlack := 0, maxHSlack := 0, rateH := 0, rateP := 32
    resSlot := none, keep := keep, allowFRd := fRdAll, allowFWr := allowFWr }

/-- Reflective CFG wrapper for `EmitInv ∧ Ex`: discharges `emitCByteReg`, `emitCVar`,
`emitCU64RegTag`, `emitCSubHdr`, `emitV1OuterHdr`, `emitV1UcCode` header, `emitEncDecPhaseBody`
headers/trailers in one `by decide` each! -/
private theorem cfgEmit_mono {hp hpDyn fp t0 t_open hp_rev n o len : Nat} {m_in : Nat → Nat}
    {Ex : RAMCfg numRegs → Prop} (keep : Fin numRegs → Bool) (allowFWr : Int → Bool)
    (code0 : List (RAMInstr numRegs))
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (htop : t0 ≤ t_open)
    (hrev_lo : hpDyn + 5 ≤ hp_rev) (hrev : hp_rev + 3 ≤ hpDyn + 200 + (t_open - t0))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len)
    (hfp : keep regFp = true := by decide) (hhp : keep regHp = true := by decide)
    (hchk : cfgCheck (emitCfgSpec keep allowFWr) code0 = true := by decide)
    (hfw : ∀ off : Int, allowFWr off = true → 0 ≤ off ∧ off < 31 ∧ off ≠ 2 ∧ off ≠ 3 ∧ off ≠ 4)
    (hEx : ∀ c c', EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c → Ex c → c.time ≤ c'.time →
      (∀ i, keep i = true → c'.data.regs i = c.data.regs i) →
      (∀ z, (z < hp + 128 ∨ z = hp + 128 + sRes ∨ (hpDyn + 5 ≤ z ∧ z < hp_rev) ∨
        (∃ s : Nat, s < 31 ∧ allowFWr (s : Int) = false ∧ z = hp + 128 + s)) →
        c'.data.mem z = c.data.mem z) → Ex c') :
    MonoInv (spec := spec) w M p o len (fun c => EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c ∧ Ex c)
      (OCeil hpDyn t0) := by
  intro T c0 c' hpc0 ⟨hE0, hX0⟩ hc'
  let S := emitCfgSpec keep allowFWr
  let KM (z : Nat) : Prop := z < hp + 128 ∨ z = hp + 128 + sRes ∨
    (hpDyn + 5 ≤ z ∧ z < hp_rev) ∨
    (∃ s : Nat, s < 31 ∧ allowFWr (s : Int) = false ∧ z = hp + 128 + s)
  have hCfg := cfgCheck_mono (spec := spec) (w := w) (M := M) S code0 (hp + 128)
    0 0 (hp_rev + 2) (hp_rev + 2) 0 t_open KM c0.data.mem (OCeil hpDyn t0) hb hlen hchk
    (by simp only [S, emitCfgSpec]; omega) (fun c1 c2 h => by simp only [OCeil]; omega)
    (fun _ h => by simp [S, emitCfgSpec] at h)
    (fun off hoff _ a ha hkm => by
      obtain ⟨h0, h31, _, _, _⟩ := hfw off hoff
      rcases hkm with h1 | h2 | ⟨h3, _⟩ | ⟨s, _, hs, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · have : off = (s : Int) := by omega
        subst this; simp only [S, emitCfgSpec] at hoff; rw [hs] at hoff; cases hoff)
    (fun h => by simp [S, emitCfgSpec] at h)
    (fun off hoff hkm => by
      simp only [S, emitCfgSpec] at hoff
      rcases hkm with h1 | h2 | ⟨_, h3⟩ | ⟨s, hs, _, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · omega)
    (fun _ z hz hkm => by
      rcases hkm with h1 | h2 | ⟨_, h3⟩ | ⟨s, hs, _, h5⟩
      · omega
      · unfold sRes at h2; omega
      · omega
      · omega)
    (fun off hoff _ a ha c _ => by
      have hbd : -128 ≤ off ∧ off ≤ 31 := by
        rcases hoff with h1 | h2
        · simp only [S, emitCfgSpec, fRdAll, decide_eq_true_eq] at h1; exact h1
        · have := hfw off h2; omega
      simp only [OCeil]; omega)
    (fun h => by simp [S, emitCfgSpec] at h)
    (fun c hc => by simp only [S, emitCfgSpec, OCeil]; omega)
    (fun _ c hc => by
      simp only [S, emitCfgSpec, OCeil]
      have hdiv : (0 + 32 * (c.time - t_open)) / w ≤ c.time - t_open := by
        rw [Nat.zero_add]; exact mul_div_le_self (by decide) hw
      omega)
  have hI0 : CfgInv S w (hp + 128) 0 0 (hp_rev + 2) (hp_rev + 2) 0 t_open KM c0.data.mem c0 :=
    ⟨hE0.2.1, hE0.1.2.2.1, fun h => by simp [S, emitCfgSpec] at h,
     fun _ => ⟨hE0.2.2.1, hE0.2.2.2.1, by simp only [S, emitCfgSpec, Nat.zero_add]; exact hE0.2.2.2.2.2.1⟩,
     fun _ h => by simp [S, emitCfgSpec] at h, fun _ h => by simp [S, emitCfgSpec] at h, fun _ _ => rfl⟩
  obtain ⟨hpc', ⟨hIf, ht', hkr, _, _, hB'⟩, htb⟩ := hCfg T c0 c' hpc0 hI0 hc'
  have hkm' := hIf.2.2.2.2.2.2
  have hHp' : c'.data.regs regHp = hp_rev := (hkr regHp hhp).trans hE0.2.2.2.2.1
  have hP' := hIf.2.2.2.1 rfl
  have hEmit' : EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c' :=
    ⟨⟨by have := hE0.1.1; omega, (hkr regFp hfp).trans hE0.1.2.1, hIf.2.1,
      (hkm' _ (Or.inr (Or.inl rfl))).trans hE0.1.2.2.2.1,
      fun z hz => (hkm' z (Or.inl hz)).trans (hE0.1.2.2.2.2.1 z hz),
      by rw [hHp']; exact hrev_lo, by rw [hHp']; have := hIf.1; omega⟩,
     hIf.1, hP'.1, hP'.2.1, hHp', by simp only [S, emitCfgSpec, Nat.zero_add] at hP'; exact hP'.2.2,
     fun k hk => by
       have hfk : allowFWr ((sPtsFwd + k : Nat) : Int) = false := by
         by_contra hne
         have htr : allowFWr ((sPtsFwd + k : Nat) : Int) = true := by
           cases h : allowFWr ((sPtsFwd + k : Nat) : Int) <;> simp_all
         have := hfw _ htr; unfold sPtsFwd at this; omega
       rw [hHp', hkm' _ (Or.inr (Or.inr (Or.inr ⟨sPtsFwd + k, by unfold sPtsFwd; omega, hfk, by omega⟩)))]
       exact chainOK_frame (hE0.2.2.2.2.1 ▸ hE0.2.2.2.2.2.2 k hk) fun z h1 h2 => hkm' z (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
  exact ⟨hpc', ⟨⟨hEmit', hEx c0 c' hE0 hX0 ht' hkr hkm'⟩, hB'⟩, htb⟩

private theorem emitInv_of_mem {w hp hpDyn fp t0 t_open hp_rev n : Nat} {m_in : Nat → Nat}
    {c c' : RAMCfg numRegs} (h : EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c)
    (ht : c.time ≤ c'.time) (hFp : c'.data.regs regFp = c.data.regs regFp)
    (hF : c'.data.regs xF = c.data.regs xF) (hW : c'.data.regs xW = c.data.regs xW)
    (hD : c'.data.regs xD = c.data.regs xD) (hHp : c'.data.regs regHp = c.data.regs regHp)
    (hP : c'.data.regs xP ≤ 32 * (c'.time - t_open))
    (hm : ∀ z, z < hp + 128 ∨ z = hp + 128 + sRes ∨ (hpDyn + 5 ≤ z ∧ z < hp_rev) ∨
      z = hp + 128 + 2 ∨ z = hp + 128 + 3 ∨ z = hp + 128 + 4 → c'.data.mem z = c.data.mem z) :
    EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c' :=
  ⟨⟨by have := h.1.1; omega, hFp.trans h.1.2.1, hF.trans h.1.2.2.1,
    (hm _ (Or.inr (Or.inl rfl))).trans h.1.2.2.2.1,
    fun z hz => (hm z (Or.inl hz)).trans (h.1.2.2.2.2.1 z hz),
    by rw [hHp]; exact h.1.2.2.2.2.2.1, by rw [hHp]; have := h.1.2.2.2.2.2.2; omega⟩,
   by have := h.2.1; omega, hW.trans h.2.2.1, hD.trans h.2.2.2.1, hHp.trans h.2.2.2.2.1, hP,
   fun k hk => by
     have hmk : c'.data.mem (hp + 128 + sPtsFwd + k) = c.data.mem (hp + 128 + sPtsFwd + k) :=
       hm _ (by unfold sPtsFwd; interval_cases k <;> omega)
     rw [hHp, h.2.2.2.2.1, hmk]
     exact chainOK_frame (h.2.2.2.2.1 ▸ h.2.2.2.2.2.2 k hk) fun z h1 h2 => hm z (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩

/-- Shared `emitCSliceUncond` (`133` instrs) under `EmitInv ∧ sTmp0 ≤ n ∧ Ex`. -/
private theorem emitCSlice_mono {hp hpDyn fp t0 t_open hp_rev x n o : Nat} {m_in : Nat → Nat}
    {Ex : RAMCfg numRegs → Prop} (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn)
    (h0 : m_in hp = x + 1) (hA : m_in hp + 9 * n / w + 1 ≤ hp) (htop : t0 ≤ t_open)
    (hrev_lo : hpDyn + 5 ≤ hp_rev) (hrev : hp_rev + 3 ≤ hpDyn + 200 + (t_open - t0))
    (hb : BlockAt p o (emitCSliceUncond o))
    (hEx_g : ∀ c pc', Ex c → Ex (goto c pc'))
    (hEx : ∀ c c', Ex c →
      (∀ z, (z < hp + 128 ∨ z = hp + 128 + sRes ∨ (hpDyn + 5 ≤ z ∧ z < hp_rev) ∨
        (∃ s : Nat, s < 31 ∧ s ≠ 0 ∧ z = hp + 128 + s)) → c'.data.mem z = c.data.mem z) → Ex c') :
    MonoPT (spec := spec) w M p o 133
      (fun c => EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c ∧ c.data.mem (hp + 128 + sTmp0) ≤ n ∧ Ex c)
      (fun c c' => (EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c' ∧ Ex c') ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) := by
  let EInv := EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in
  let fWr0 : Int → Bool := fun off => decide (off = 0)
  let pre0 := emitCByteReg 0 ++ ldScr sTmp1 xA ++ mask64XACode ++ emitCVar 34
  have hb' : BlockAt p o (shiftCode o pre0 ++
      ((ldSlotLo 0 xA ++ ldScr sTmp0 xS ++ [.const u4 9, .bin .mul xS xS u4] ++ ldScr sTmp1 xE ++ emitCFramedPrep) ++
       copyLoop (o + 95))) := by
    have hp' : shiftCode o pre0 = emitCByteReg o ++ ldScr sTmp1 xA ++ mask64XACode ++ emitCVar (o + 34) := by
      dsimp only [pre0]
      simp only [shiftCode_append, shiftCode_emitCByteReg, shiftCode_noJump o (ldScr sTmp1 xA),
        shiftCode_noJump o mask64XACode, shiftCode_emitCVar, Nat.add_zero]
    rw [hp']; simpa only [emitCSliceUncond, emitCFramedBytes, List.append_assoc] using hb
  obtain ⟨h1, hr1⟩ := blockAt_split_wp 74 hb' (by simp [pre0])
  obtain ⟨h2, h3⟩ := blockAt_split_wp 21 hr1 rfl
  have s1 : MonoInv (spec := spec) w M p o 74 (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp0) ≤ n ∧ Ex c) (OCeil hpDyn t0) :=
    cfgEmit_mono (fun i => decide (i = regFp ∨ i = regHp)) fWr0 pre0 hw h256 htop hrev_lo hrev
      h1 (by simp [pre0]) (by decide) (by decide) (by decide) (fun _ h => by simp [fWr0] at h; omega)
      fun c c' _ ⟨ht0, hX⟩ _ _ hm =>
        ⟨by rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sTmp0, by unfold sTmp0; omega, by unfold sTmp0 fWr0; decide, by omega⟩)))]; exact ht0,
         hEx c c' hX fun z hz => hm z (by
           rcases hz with h1 | h2 | h3 | ⟨s, hs, hne, h4⟩
           · exact Or.inl h1
           · exact Or.inr (Or.inl h2)
           · exact Or.inr (Or.inr (Or.inl h3))
           · exact Or.inr (Or.inr (Or.inr ⟨s, hs, by simp [fWr0, hne], h4⟩)))⟩
  let MidEx (c : RAMCfg numRegs) : Prop :=
    BaseInv hp hpDyn fp t0 m_in c ∧ c.data.regs regHp = hp_rev ∧ RevChainsOK hp hpDyn n c 3 ∧ Ex c
  have s2 : MonoPT (spec := spec) w M p (o + 74) 21
      (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp0) ≤ n ∧ Ex c)
      (fun c c' => (t_open ≤ c'.time ∧ c'.data.regs xW = w ∧ c'.data.regs xA = x + 1 ∧
        c'.data.regs xD = hp_rev + 2 ∧ c'.data.regs xS ≤ 9 * n + 720000 + 36 * (c'.time - t0) ∧
        c'.data.regs xP ≤ 32 * (c'.time - t_open) ∧ MidEx c') ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) :=
    MonoPT.simple _ h2 rfl fun c _ ⟨hE, ht0, hX⟩ _ => by
      let cs2 := ldSlotLo 0 xA ++ ldScr sTmp0 xS ++ [.const u4 9, .bin .mul xS xS u4] ++ ldScr sTmp1 xE ++ emitCFramedPrep
      have hxf := hE.1.2.2.1; have hlo0 : c.data.mem hp = x + 1 := (hE.1.2.2.2.2.1 hp (by omega)).trans h0
      have hne : ∀ z, z ≠ hp + 128 → (execs cs2 c).data.mem z = c.data.mem z := fun z hz => by
        dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep, hxf]; rw [ite_eq_right hz]
      have hE' : EInv (execs cs2 c) :=
        emitInv_of_mem hE (by simp only [execs_time]; omega)
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep])
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep])
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep])
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep])
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep])
          (by dsimp only [cs2]; det_simp [ldSlotLo, ldScr, emitCFramedPrep]; have := hE.2.2.2.2.2.1; omega)
          (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); omega)))
      refine ⟨⟨⟨hE'.2.1, hE'.2.2.1,
        by det_simp [ldSlotLo, ldScr, emitCFramedPrep, hxf]; rw [show hp + 128 - 64 - 64 = hp by omega]; exact hlo0,
        hE'.2.2.2.1,
        by det_simp [ldSlotLo, ldScr, emitCFramedPrep, sTmp0, hxf]; unfold sTmp0 at ht0; omega,
        hE'.2.2.2.2.2.1,
        ⟨hE'.1, hE'.2.2.2.2.1, hE'.2.2.2.2.2.2,
         hEx c _ hX fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | ⟨s, _, hne0, h4⟩ <;> ((try unfold sRes at *); omega))⟩⟩,
        by simp only [OCeil, execs_time]; omega⟩, ?_⟩
      simp +decide only [ldSlotLo, ldScr, emitCFramedPrep, sTmp0, sTmp1, List.cons_append, List.nil_append,
        InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
      have := hE.1.1; omega
  have s3 := copyLoop_mono (spec := spec) (w := w) (M := M) (hp := hp) (hpDyn := hpDyn)
    (t0 := t0) (t_open := t_open) (x := x) (n := n) (d0 := hp_rev + 2) (Ex := MidEx)
    hw h256 (h0 ▸ hA) htop (by omega) (blockAt_of_eq _ h3 (by omega))
    (fun c pc' ⟨hB, hH, hR, hX⟩ => ⟨baseInv_goto pc' hB, hH, hR, hEx_g c pc' hX⟩)
    (fun c c' ⟨hB, hH, hR, hX⟩ ht hm hr =>
      have hHp' : c'.data.regs regHp = hp_rev :=
        (hr regHp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hH
      have hB' : BaseInv hp hpDyn fp t0 m_in c' :=
        ⟨by have := hB.1; omega,
         (hr regFp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.2.1,
         (hr xF (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.2.2.1,
         (hm _ (by unfold sRes; omega)).trans hB.2.2.2.1,
         fun z hz => (hm z (by omega)).trans (hB.2.2.2.2.1 z hz),
         by rw [hHp']; exact hrev_lo, by rw [hHp']; have := hB.2.2.2.2.2.2; rw [hH] at this; omega⟩
      have hR' : RevChainsOK hp hpDyn n c' 3 := fun k hk => by
        rw [hHp', hm _ (by unfold sPtsFwd; omega)]
        exact chainOK_frame (hH ▸ hR k hk) fun z _ hz => hm z (by omega)
      ⟨hB', hHp', hR',
       hEx c c' hX fun z hz => hm z (by rcases hz with h1 | h2 | ⟨_, h3⟩ | ⟨s, hs, _, h4⟩ <;> ((try unfold sRes at *); omega))⟩)
  exact (mseq (mseq s1 s2) (s3.mono (fun _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨ht, hW, _, hxD, _, hxP, ⟨hB, hH, hR, hX⟩⟩, h2⟩ =>
      ⟨⟨⟨hB, ht, hW, hxD, hH, hxP, hR⟩, hX⟩, h2⟩)
    (fun _ _ _ _ _ _ => le_rfl))).len_eq (len' := 133) rfl

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2000 in
/-- Stage 1c (`emitV1OuterHdr` + `emitV1UcCode` + `emitV1EncDecCode`, `1,050` instrs),
powered by `cfgEmit_mono` and `emitCSlice_mono`. -/
private theorem emitV1Body_mono {hp hpDyn fp t0 t_open hp_rev x n o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hSl : SlotsOK m_in hp x n)
    (hA : m_in hp + 9 * n / w + 1 ≤ hp) (htop : t0 ≤ t_open)
    (hrev_lo : hpDyn + 5 ≤ hp_rev) (hrev : hp_rev + 3 ≤ hpDyn + 200 + (t_open - t0))
    (hb1 : BlockAt p o (emitV1OuterHdr o))
    (hb2 : BlockAt p (o + 75) (emitV1UcCode (o + 75)))
    (hb3 : BlockAt p (o + 491) (emitV1EncDecCode (o + 491))) :
    MonoInv (spec := spec) w M p o 1050 (EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in)
      (OCeil hpDyn t0) := by
  let EInv := EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in
  let keepE : Fin numRegs → Bool := fun i => decide (i = regFp ∨ i = regHp)
  have hEmitCfg : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (emitCfgSpec keepE fWrNoFwd) code0 = true →
      MonoInv (spec := spec) w M p o' l EInv (OCeil hpDyn t0) := fun code0 hbi hl hchk =>
    (cfgEmit_mono (Ex := fun _ => True) keepE fWrNoFwd code0 hw h256 htop hrev_lo hrev
      hbi hl (by decide) (by decide) hchk (fun _ h => by simp [fWrNoFwd] at h; omega)
      (fun _ _ _ _ _ _ _ => trivial)).mono
      (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ ⟨⟨h, _⟩, hle⟩ => ⟨h, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
  -- 1. `emitV1OuterHdr` (75): ONE `cfgEmit_mono` call!
  have sHdr : MonoInv (spec := spec) w M p o 75 EInv (OCeil hpDyn t0) :=
    hEmitCfg (l := 75) (emitV1OuterHdr 0)
      (by simpa only [shiftCode_emitV1OuterHdr, Nat.add_zero] using hb1) (by simp) (by decide)
  -- 2. `emitV1UcCode` (416)
  have sUc : MonoInv (spec := spec) w M p (o + 75) 416 EInv (OCeil hpDyn t0) := by
    have hb2' := blockAt_reassoc hb2 (b := (ldSlotHi 82 xA ++ [.const u1 0]) ++
        iteCode (.eq xA u1)
          (emitCSubHdr 0x0a sUcL (o + 75 + 5) ++ ldSlotHi 83 xA ++ [.const xE 0x08] ++
           emitCU64RegTag (o + 75 + 84) ++ ldSlotHi 84 xA ++ [.const u1 0] ++
           iteCode (.eq xA u1) (emitCSubHdr 0x12 sAuthL (o + 75 + 157) ++ [.const u2 0] ++ stScr sCur u2)
             ([.const u2 2] ++ stScr sCur u2) (o + 75 + 156) ++
           [.const u4 5] ++ emitUc5BytesLoop (o + 75 + 242))
          [] (o + 75 + 4))
      (by simp only [emitV1UcCode, List.append_assoc])
    obtain ⟨u1b, u2b⟩ := blockAt_split_wp 4 hb2' rfl
    have su1 : MonoInv (spec := spec) w M p (o + 75) 4 EInv (OCeil hpDyn t0) :=
      hEmitCfg (l := 4) (ldSlotHi 82 xA ++ [.const u1 0])
        (by rw [shiftCode_noJump _ _ (by decide)]; exact u1b) rfl (by decide)
    have su2 : MonoInv (spec := spec) w M p (o + 75 + 4) 412 EInv (OCeil hpDyn t0) :=
      MonoInv.iteCodeLe u2b (le := 410) (lt := 0) (by simp) rfl (fun _ pc' h => emitInv_goto pc' h) (oCeil_goto hpDyn t0)
        (fun hbArm => by
          let ucPre0 := emitCSubHdr 0x0a sUcL 0 ++ ldSlotHi 83 xA ++ [.const xE 0x08] ++
            emitCU64RegTag 79 ++ ldSlotHi 84 xA ++ [.const u1 0]
          have hbArm' : BlockAt p (o + 75 + 5) (shiftCode (o + 75 + 5) ucPre0 ++
              (iteCode (.eq xA u1) (emitCSubHdr 0x12 sAuthL (o + 75 + 157) ++ [.const u2 0] ++ stScr sCur u2)
                 ([.const u2 2] ++ stScr sCur u2) (o + 75 + 156) ++
               ([.const u4 5] ++ emitUc5BytesLoop (o + 75 + 242)))) := by
            have hp' : shiftCode (o + 75 + 5) ucPre0 = emitCSubHdr 0x0a sUcL (o + 75 + 5) ++ ldSlotHi 83 xA ++
                [.const xE 0x08] ++ emitCU64RegTag (o + 75 + 84) ++ ldSlotHi 84 xA ++ [.const u1 0] := by
              dsimp only [ucPre0]
              simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftInstr, shiftCode_emitCSubHdr,
                shiftCode_emitCU64RegTag, shiftCode_noJump _ (ldSlotHi 83 xA),
                shiftCode_noJump _ (ldSlotHi 84 xA), Nat.add_zero, Nat.add_assoc]
            rw [hp']; simpa only [List.append_assoc, Nat.add_assoc] using hbArm
          obtain ⟨a1, ar1⟩ := blockAt_split_wp 151 hbArm' (by simp [ucPre0])
          obtain ⟨a2, ar2⟩ := blockAt_split_wp 85 ar1 (by simp)
          obtain ⟨a3, a4⟩ := blockAt_split_wp 1 ar2 rfl
          let U5Inv (c : RAMCfg numRegs) : Prop :=
            EInv c ∧ c.data.mem (hp + 128 + sCur) ≤ 5 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sCur) ∧ c.data.regs u4 = 5
          let U5Pre (c : RAMCfg numRegs) : Prop :=
            EInv c ∧ c.data.mem (hp + 128 + sCur) ≤ 5 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sCur)
          have sa2 : MonoPT (spec := spec) w M p (o + 75 + 5 + 151) 85 EInv
              (fun c c' => U5Pre c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
            obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts a2
            have hle : (emitCSubHdr 0x12 sAuthL (o + 75 + 157) ++ ([.const u2 0] : List (RAMInstr numRegs)) ++ stScr sCur u2).length = 79 := by simp
            have hlt : (([.const u2 2] : List (RAMInstr numRegs)) ++ stScr sCur u2).length = 4 := rfl
            rw [hle] at hbr hj hbT; rw [hlt] at hj
            have hbE' := blockAt_reassoc hbE (b := shiftCode (o + 75 + 5 + 151 + 1) (emitCSubHdr 0x12 sAuthL 0) ++
                ([.const u2 0] ++ stScr sCur u2))
              (by rw [shiftCode_emitCSubHdr, Nat.add_zero]; simp only [List.append_assoc])
            obtain ⟨e1, e2⟩ := blockAt_split_wp 75 hbE' (by simp)
            have mkSetCur : ∀ {o' : Nat} (k : Nat), k ≤ 5 → BlockAt p o' ([.const u2 k] ++ stScr sCur u2) →
                MonoPT (spec := spec) w M p o' 4 EInv (fun c c' => U5Pre c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              fun k hk hbi => MonoPT.simple _ hbi rfl fun c _ hE _ => by
                let cs := [.const u2 k] ++ stScr sCur u2
                have hxf := hE.1.2.2.1
                have hne : ∀ z, z ≠ hp + 128 + sCur → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                  dsimp only [cs]; det_simp [stScr, sCur, hxf]; rw [ite_eq_right hz]
                refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr])
                    (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
                    (by det_simp [stScr]; have := hE.2.2.2.2.2.1; omega)
                    (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sCur; omega))),
                  by det_simp [stScr, sCur, hxf]; exact hk, by det_simp [stScr, sCur, hxf]⟩,
                  by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                simp +decide only [stScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                  exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                  true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                have := hE.1.1; omega
            exact (MonoPT.iteLe (Pre := EInv) (Post := fun c c' => U5Pre c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
              (B := OCeil hpDyn t0) (.eq xA u1) hbr hj (fun _ pc' h => emitInv_goto pc' h)
              (fun c c' p1 p2 ⟨⟨hE, hr⟩, hB⟩ => ⟨⟨emitInv_goto p2 hE, hr⟩, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hB (oCeil_goto hpDyn t0 c' p2))⟩)
              (fun c c' p1 ⟨hP, hB⟩ => ⟨hP, le_trans (oCeil_goto hpDyn t0 c p1) hB⟩) (oCeil_goto hpDyn t0)
              ((mseq (hEmitCfg (l := 75) (emitCSubHdr 0x12 sAuthL 0) e1 (by simp) (by decide))
                (mkSetCur 0 (by decide) e2)).mono
                (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
              ((mkSetCur 2 (by decide) hbT).mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
          have sa3 : MonoPT (spec := spec) w M p (o + 75 + 5 + 151 + 85) 1 U5Pre
              (fun c c' => U5Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
            MonoPT.simple _ a3 rfl fun c _ ⟨hE, hc, hu2⟩ _ =>
              ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp []) (by det_simp [])
                  (by det_simp []) (by det_simp []) (by det_simp []) (by det_simp []; have := hE.2.2.2.2.2.1; omega)
                  (fun _ _ => by det_simp []), by det_simp [hc], by det_simp [hu2], by det_simp []⟩,
                by simp only [OCeil, execs_time]; omega⟩, by det_simp []⟩
          have sa4 : MonoPT (spec := spec) w M p (o + 75 + 5 + 151 + 85 + 1) 173 U5Inv
              (fun c c' => EInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
            (MonoInv.rawWhileCondLe (Inv := U5Inv) (blockAt_of_eq _ a4 (by omega)) (lb := 171) (by simp) (by omega)
              (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩) (oCeil_goto hpDyn t0) fun hbB => by
              have hbB' := blockAt_reassoc hbB (b :=
                (ldScr sCur u2 ++ [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
                  .bin .sub u5 xF u4, .load u1 u5, .const u4 1, .bin .add u5 u5 u4, .load xA u5] ++
                 stScr sTmp0 u1 ++ stScr sTmp1 xA ++ [.const u1 0]) ++
                (iteCode (.eq xA u1)
                  ((ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4,
                     .const u4 2, .bin .add xE xE u4]) ++ emitCSliceUncond (o + 75 + 242 + 1 + 28))
                  [] (o + 75 + 242 + 1 + 18) ++
                 (ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 5])))
                (by simp only [emitUc5BytesBody, List.append_assoc, Nat.add_assoc])
              obtain ⟨b1, br1⟩ := blockAt_split_wp 18 hbB' rfl
              obtain ⟨b2, b3⟩ := blockAt_split_wp 144 br1 (by simp)
              let S5 (c : RAMCfg numRegs) : Prop :=
                EInv c ∧ c.data.mem (hp + 128 + sCur) < 5 ∧ c.data.mem (hp + 128 + sTmp0) ≤ n
              have sb1 : MonoPT (spec := spec) w M p _ 18 (fun c => U5Inv c ∧ condHolds c (.eq u2 u4) = false)
                  (fun c c' => S5 c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                MonoPT.simple _ b1 rfl fun c _ ⟨⟨hE, _, hu2, hu4⟩, hcnd⟩ _ => by
                  have hlt : c.data.mem (hp + 128 + sCur) < 5 := by simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
                  let cs1 := ldScr sCur u2 ++ [.bin .add u3 u2 u2, .const u4 43, .bin .sub u4 u4 u3,
                    .bin .sub u5 xF u4, .load u1 u5, .const u4 1, .bin .add u5 u5 u4, .load xA u5] ++
                    stScr sTmp0 u1 ++ stScr sTmp1 xA ++ [.const u1 0]
                  have hxf := hE.1.2.2.1; set cur := c.data.mem (hp + 128 + sCur)
                  have h85 : c.data.mem (hp + 85 + 2 * cur) = m_in (hp + 85 + 2 * cur) := hE.1.2.2.2.2.1 _ (by omega)
                  have hbd : m_in (hp + 85 + 2 * cur) ≤ n := by have := hSl.2.2.2.2.1 cur hlt; omega
                  have hm_eq : (execs cs1 c).data.mem =
                      Function.update (Function.update c.data.mem (hp + 128 + sTmp0) (m_in (hp + 85 + 2 * cur)))
                        (hp + 128 + sTmp1) (c.data.mem (hp + 85 + 2 * cur + 1)) := by
                    dsimp only [cs1]; det_simp [ldScr, stScr, sCur, sTmp0, sTmp1, hxf, cur]
                    have ha : hp + 128 - (43 - (cur + cur)) = hp + 85 + 2 * cur := by omega
                    rw [ha, h85]
                  have hne : ∀ z, z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 → (execs cs1 c).data.mem z = c.data.mem z :=
                    fun z h1 h2 => by rw [hm_eq, Function.update_of_ne h2, Function.update_of_ne h1]
                  refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                      (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                      (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                      (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp0; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp1; omega))),
                    by rw [hne _ (by unfold sCur sTmp0; omega) (by unfold sCur sTmp1; omega)]; exact hlt,
                    by change (execs cs1 c).data.mem _ ≤ n; rw [hm_eq, Function.update_of_ne (by unfold sTmp0 sTmp1; omega),
                        Function.update_self]; exact hbd⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                  simp +decide only [ldScr, stScr, sCur, sTmp0, sTmp1, List.cons_append, List.nil_append,
                    InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                    Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                    List.length_cons, List.length_nil]
                  have := hE.1.1; omega
              have sb2 : MonoPT (spec := spec) w M p (o + 75 + 242 + 1 + 18) 144 S5
                  (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sCur) < 5) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
                obtain ⟨hbr, hbE, hj, _⟩ := blockAt_iteCode_parts (blockAt_of_eq _ b2 (by omega))
                have hle : ((ldScr sCur u2 ++ ([.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4,
                  .const u4 2, .bin .add xE xE u4] : List (RAMInstr numRegs))) ++ emitCSliceUncond (o + 75 + 242 + 1 + 28)).length = 142 := by simp
                rw [hle] at hbr hj
                obtain ⟨e1, e2⟩ := blockAt_split_wp 9 hbE rfl
                have se1 : MonoInv (spec := spec) w M p _ 9 S5 (OCeil hpDyn t0) :=
                  (cfgEmit_mono (Ex := fun c => c.data.mem (hp + 128 + sCur) < 5 ∧ c.data.mem (hp + 128 + sTmp0) ≤ n)
                    keepE fWrNone (ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u4 u2, .const u4 8, .bin .mul xE u2 u4,
                      .const u4 2, .bin .add xE xE u4])
                    hw h256 htop hrev_lo hrev (by rw [shiftCode_noJump _ _ (by decide)]; exact e1) rfl (by decide) (by decide) (by decide)
                    (fun _ h => by cases h)
                    fun c c' _ ⟨hc, ht0⟩ _ _ hm =>
                      ⟨by rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sCur, by unfold sCur; omega, rfl, by omega⟩)))]; exact hc,
                       by rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sTmp0, by unfold sTmp0; omega, rfl, by omega⟩)))]; exact ht0⟩).mono
                    (fun _ _ ⟨hE, hc, ht0⟩ => ⟨hE, hc, ht0⟩)
                    (fun _ _ _ _ _ ⟨⟨hE, hc, ht0⟩, hle⟩ => ⟨⟨hE, hc, ht0⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
                have se2 := emitCSlice_mono (spec := spec) (w := w) (M := M) (fp := fp) (Ex := fun c => c.data.mem (hp + 128 + sCur) < 5) hw h256 hSl.1 hA htop
                  hrev_lo hrev (blockAt_of_eq _ e2 (by omega)) (fun _ _ h => h)
                  (fun c c' hc hm => by
                    rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sCur, by unfold sCur; omega, by unfold sCur; omega, by omega⟩)))]; exact hc)
                exact (MonoPT.iteLe (Pre := S5)
                  (Post := fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sCur) < 5) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
                  (B := OCeil hpDyn t0) (.eq xA u1) hbr hj (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩)
                  (fun c c' p1 p2 ⟨⟨hE, hc⟩, hB⟩ => ⟨⟨emitInv_goto p2 hE, hc⟩, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hB (oCeil_goto hpDyn t0 c' p2))⟩)
                  (fun c c' p1 ⟨hP, hB⟩ => ⟨hP, le_trans (oCeil_goto hpDyn t0 c p1) hB⟩) (oCeil_goto hpDyn t0)
                  ((mseq se1 (se2.mono (fun _ _ ⟨hE, hc, ht0⟩ => ⟨hE, ht0, hc⟩)
                    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).mono
                    (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
                  ((MonoInv.nil _ (fun c => EInv c ∧ c.data.mem (hp + 128 + sCur) < 5) (OCeil hpDyn t0)).mono
                    (fun _ _ ⟨⟨hE, hc, _⟩, _⟩ => ⟨hE, hc⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
              have sb3 : MonoPT (spec := spec) w M p _ 9 (fun c => EInv c ∧ c.data.mem (hp + 128 + sCur) < 5)
                  (fun c c' => U5Inv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                MonoPT.simple _ b3 rfl fun c _ ⟨hE, hlt⟩ _ => by
                  let cs3 := ldScr sCur u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sCur u2 ++ [.const u4 5]
                  have hxf := hE.1.2.2.1
                  have hne : ∀ z, z ≠ hp + 128 + sCur → (execs cs3 c).data.mem z = c.data.mem z := fun z hz => by
                    dsimp only [cs3]; det_simp [ldScr, stScr, sCur, hxf]; rw [ite_eq_right hz]
                  refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                      (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                      (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                      (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sCur; omega))),
                    by det_simp [ldScr, stScr, sCur, hxf]; unfold sCur at hlt; omega, by det_simp [ldScr, stScr, sCur, hxf],
                    by det_simp [ldScr, stScr]⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                  simp +decide only [ldScr, stScr, sCur, List.cons_append, List.nil_append, InstrsTouchedBelow,
                    InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                    true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                  have := hE.1.1; omega
              exact (mseq (mseq sb1 sb2) sb3).len_eq rfl).mono
              (fun _ _ h => h) (fun _ _ _ _ _ ⟨hU, hle⟩ => ⟨hU.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
          have hucPreLen : ucPre0.length = 151 := by decide
          exact (mseq (mseq (mseq (hEmitCfg (l := 151) ucPre0 a1 hucPreLen (by decide)) sa2) sa3) sa4).len_eq (len' := 410) rfl)
        (fun _ => MonoInv.nil _ _ (OCeil hpDyn t0))
    exact (su1.seq su2 (by omega)).len_eq (len' := 416) rfl
  -- 3. `emitV1EncDecCode` (559)
  have sED : MonoInv (spec := spec) w M p (o + 491) 559 EInv (OCeil hpDyn t0) := by
    have hb3' := blockAt_reassoc hb3 (b := ([.const u2 0] ++ stScr sTmp4 u2 ++ [.const u4 2]) ++ emitEncDecPhaseLoop (o + 491 + 5))
      (by simp only [emitV1EncDecCode, List.append_assoc])
    obtain ⟨ed1, ed2⟩ := blockAt_split_wp 5 hb3' rfl
    let EDInv (c : RAMCfg numRegs) : Prop :=
      EInv c ∧ c.data.mem (hp + 128 + sTmp4) ≤ 2 ∧ c.data.regs u2 = c.data.mem (hp + 128 + sTmp4) ∧ c.data.regs u4 = 2
    have sed1 : MonoPT (spec := spec) w M p (o + 491) 5 EInv
        (fun c c' => EDInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      MonoPT.simple _ ed1 rfl fun c _ hE _ => by
        let cs1 := [.const u2 0] ++ stScr sTmp4 u2 ++ [.const u4 2]
        have hxf := hE.1.2.2.1
        have hne : ∀ z, z ≠ hp + 128 + sTmp4 → (execs cs1 c).data.mem z = c.data.mem z := fun z hz => by
          dsimp only [cs1]; det_simp [stScr, sTmp4, hxf]; rw [ite_eq_right hz]
        refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr])
            (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
            (by det_simp [stScr]; have := hE.2.2.2.2.2.1; omega)
            (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp4; omega))),
          by det_simp [stScr, sTmp4, hxf], by det_simp [stScr, sTmp4, hxf], by det_simp [stScr]⟩,
          by simp only [OCeil, execs_time]; omega⟩, ?_⟩
        simp +decide only [stScr, sTmp4, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
          exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
          true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
        have := hE.1.1; omega
    have sed2 : MonoPT (spec := spec) w M p (o + 491 + 5) 554 EDInv
        (fun c c' => EInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoInv.rawWhileCondLe (Inv := EDInv) ed2 (lb := 552) (by simp) (by omega)
        (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩) (oCeil_goto hpDyn t0) fun hbB => by
        let PhInv (c : RAMCfg numRegs) : Prop :=
          EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2 ∧
          (c.data.mem (hp + 128 + sSndOpt) = 28 ∨ c.data.mem (hp + 128 + sSndOpt) = 32) ∧
          c.data.mem (hp + 128 + sSide) ≤ 2 ∧
          c.data.mem (hp + 128 + sLnkIdx) ≤ c.data.mem (hp + 128 + sLnkTl) ∧
          c.data.mem (hp + 128 + sLnkTl) ≤ 3
        let fWrNoPhase : Int → Bool := fun off =>
          decide (0 ≤ off ∧ off < 31 ∧ off ≠ 2 ∧ off ≠ 3 ∧ off ≠ 4 ∧
            off ≠ 17 ∧ off ≠ 27 ∧ off ≠ 28 ∧ off ≠ 29 ∧ off ≠ 30)
        have hPhCfg : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
            BlockAt p o' (shiftCode o' code0) → code0.length = l →
            cfgCheck (emitCfgSpec keepE fWrNoPhase) code0 = true →
            MonoInv (spec := spec) w M p o' l PhInv (OCeil hpDyn t0) := fun code0 hbi hl hchk =>
          (cfgEmit_mono (Ex := fun c => c.data.mem (hp + 128 + sTmp4) < 2 ∧
              (c.data.mem (hp + 128 + sSndOpt) = 28 ∨ c.data.mem (hp + 128 + sSndOpt) = 32) ∧
              c.data.mem (hp + 128 + sSide) ≤ 2 ∧
              c.data.mem (hp + 128 + sLnkIdx) ≤ c.data.mem (hp + 128 + sLnkTl) ∧
              c.data.mem (hp + 128 + sLnkTl) ≤ 3)
            keepE fWrNoPhase code0 hw h256 htop hrev_lo hrev hbi hl (by decide) (by decide) hchk
            (fun _ h => by simp [fWrNoPhase] at h; omega)
            fun c c' _ ⟨h1, h2, h3, h4, h5⟩ _ _ hm =>
              have hms : ∀ s : Nat, s < 31 → fWrNoPhase (s : Int) = false → c'.data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
                fun s hs hf => hm _ (Or.inr (Or.inr (Or.inr ⟨s, hs, hf, rfl⟩)))
              ⟨by rw [hms sTmp4 (by unfold sTmp4; omega) (by unfold sTmp4 fWrNoPhase; decide)]; exact h1,
               by rw [hms sSndOpt (by unfold sSndOpt; omega) (by unfold sSndOpt fWrNoPhase; decide)]; exact h2,
               by rw [hms sSide (by unfold sSide; omega) (by unfold sSide fWrNoPhase; decide)]; exact h3,
               by rw [hms sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx fWrNoPhase; decide),
                      hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrNoPhase; decide)]; exact h4,
               by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl fWrNoPhase; decide)]; exact h5⟩).mono
            (fun _ _ ⟨hE, hr⟩ => ⟨hE, hr⟩) (fun _ _ _ _ _ ⟨⟨hE, hr⟩, hle⟩ => ⟨⟨hE, hr⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
        let oB := o + 491 + 5 + 1
        have hbB' := blockAt_reassoc hbB (b :=
          ((ldScr sTmp4 u1 ++ [.const u4 0]) ++
           (iteCode (.eq u1 u4)
             (ldSlotHi 99 xA ++ loadDecKeyByte ++ ldScr sDecL u3 ++ stScr sTmp0 u3 ++
              [.const u2 28] ++ stScr sSndOpt u2 ++ [.const u2 2] ++ stScr sSide u2 ++ stScr sLnkIdx u2 ++
              [.const u2 3] ++ stScr sLnkTl u2)
             (ldSlotHi 95 xA ++ [.const xE 18] ++ ldScr sEncL u3 ++ stScr sTmp0 u3 ++
              [.const u2 32] ++ stScr sSndOpt u2 ++ [.const u2 1] ++ stScr sSide u2 ++
              [.const u2 0] ++ stScr sLnkIdx u2 ++ [.const u2 2] ++ stScr sLnkTl u2)
             (oB + 4) ++ [.const u1 0])) ++
          (iteCode (.eq xA u1)
            ((emitCByteReg (oB + 81) ++ ldScr sTmp0 xA ++ mask64XACode ++ emitCVar (oB + 115)) ++
             (([.const u2 0] ++ stScr sTmp3 u2 ++ ldScr sSide u4) ++
              (emitPhaseScLoop (oB + 162) ++
               ((ldScr sLnkIdx u2 ++ stScr sTmp3 u2 ++ ldScr sLnkTl u4 ++ stScr sSide u4) ++
                (emitPhaseRepLoop (oB + 267) ++
                 (ldScr sTmp4 u1 ++ [.const u4 0] ++
                  iteCode (.eq u1 u4)
                    (ldSlotHi 103 xA ++ [.const u1 0] ++
                      iteCode (.eq xA u1) (emitCLit 0x20 (oB + 488) ++ emitCLit 0x01 (oB + 514)) [] (oB + 487))
                    [] (oB + 482)))))))
            [] (oB + 80) ++
           (ldScr sTmp4 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp4 u2 ++ [.const u4 2])))
          (by simp only [emitEncDecPhaseBody, oB, List.append_assoc, Nat.add_assoc])
        obtain ⟨b1, br1⟩ := blockAt_split_wp 80 hbB' (by simp)
        obtain ⟨b2, b3⟩ := blockAt_split_wp 463 br1 (by simp)
        -- Step 1 (`80` instrs): selects enc vs dec phase parameters -> `PhInv`
        have sb1 : MonoPT (spec := spec) w M p oB 80 (fun c => EDInv c ∧ condHolds c (.eq u2 u4) = false)
            (fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
          obtain ⟨p1, pr1⟩ := blockAt_split_wp 4 b1 rfl
          obtain ⟨p2, p3⟩ := blockAt_split_wp 75 pr1 (by simp)
          obtain ⟨hbr, hbE, hj, hbT⟩ := blockAt_iteCode_parts p2
          have hle : (ldSlotHi 99 xA ++ loadDecKeyByte ++ ldScr sDecL u3 ++ stScr sTmp0 u3 ++
            ([.const u2 28] : List (RAMInstr numRegs)) ++ stScr sSndOpt u2 ++ ([.const u2 2] : List (RAMInstr numRegs)) ++ stScr sSide u2 ++ stScr sLnkIdx u2 ++
            ([.const u2 3] : List (RAMInstr numRegs)) ++ stScr sLnkTl u2).length = 47 := rfl
          have hlt : (ldSlotHi 95 xA ++ ([.const xE 18] : List (RAMInstr numRegs)) ++ ldScr sEncL u3 ++ stScr sTmp0 u3 ++
            ([.const u2 32] : List (RAMInstr numRegs)) ++ stScr sSndOpt u2 ++ ([.const u2 1] : List (RAMInstr numRegs)) ++ stScr sSide u2 ++
            ([.const u2 0] : List (RAMInstr numRegs)) ++ stScr sLnkIdx u2 ++ ([.const u2 2] : List (RAMInstr numRegs)) ++ stScr sLnkTl u2).length = 26 := rfl
          rw [hle] at hbr hj hbT; rw [hlt] at hj
          have sp1 : MonoPT (spec := spec) w M p oB 4 (fun c => EDInv c ∧ condHolds c (.eq u2 u4) = false)
              (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp4) < 2) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
            MonoPT.simple _ p1 rfl fun c _ ⟨⟨hE, _, hu2, hu4⟩, hcnd⟩ _ => by
              have hlt' : c.data.mem (hp + 128 + sTmp4) < 2 := by simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
              have hxf := hE.1.2.2.1
              refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr])
                  (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
                  (by det_simp [ldScr]; have := hE.2.2.2.2.2.1; omega) (fun _ _ => by det_simp [ldScr]),
                by det_simp [ldScr]; exact hlt'⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
              simp +decide only [ldScr, sTmp4, List.cons_append, List.nil_append, InstrsTouchedBelow, InstrTouchedBelow,
                exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
              have := hE.1.1; omega
          have mkArm : ∀ {o' l1 : Nat} (pre : List (RAMInstr numRegs)) (vSnd vSide vIdx vTl : Nat),
              BlockAt p o' (pre ++ ([.const u2 vSnd] ++ stScr sSndOpt u2 ++ [.const u2 vSide] ++ stScr sSide u2 ++
                (if vSide = vIdx then stScr sLnkIdx u2 else [.const u2 vIdx] ++ stScr sLnkIdx u2) ++
                [.const u2 vTl] ++ stScr sLnkTl u2)) →
              pre.length = l1 →
              pre.all isNoJump = true →
              cfgCheck (emitCfgSpec keepE fWrNoPhase) pre = true →
              (vSnd = 28 ∨ vSnd = 32) → vSide ≤ 2 → vIdx ≤ vTl → vTl ≤ 3 →
              MonoPT (spec := spec) w M p o' (l1 + (if vSide = vIdx then 15 else 16))
                (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2)
                (fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
            intro o' l1 pre vSnd vSide vIdx vTl hbi hl1 hnj hchk hvs hsd hix htl
            obtain ⟨a1, a2⟩ := blockAt_split_wp l1 hbi hl1
            have sa1 : MonoInv (spec := spec) w M p o' l1 (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2) (OCeil hpDyn t0) :=
              (cfgEmit_mono (Ex := fun c => c.data.mem (hp + 128 + sTmp4) < 2) keepE fWrNoPhase pre
                hw h256 htop hrev_lo hrev (by rw [shiftCode_noJump o' pre hnj]; exact a1) hl1 (by decide) (by decide) hchk
                (fun _ h => by simp [fWrNoPhase] at h; omega)
                fun c c' _ hlt _ _ hm => by
                  rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sTmp4, by unfold sTmp4; omega, by unfold sTmp4 fWrNoPhase; decide, by omega⟩)))]; exact hlt).mono
                (fun _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
            have sa2 : MonoPT (spec := spec) w M p (o' + l1) (if vSide = vIdx then 15 else 16)
                (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2)
                (fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
              split_ifs at a2 ⊢ with heq
              · subst heq
                exact MonoPT.simple _ a2 rfl fun c _ ⟨hE, hlt⟩ _ => by
                  let cs := [.const u2 vSnd] ++ stScr sSndOpt u2 ++ [.const u2 vSide] ++ stScr sSide u2 ++
                    stScr sLnkIdx u2 ++ [.const u2 vTl] ++ stScr sLnkTl u2
                  have hxf := hE.1.2.2.1
                  have hne : ∀ z, z ≠ hp + 128 + sSndOpt → z ≠ hp + 128 + sSide → z ≠ hp + 128 + sLnkIdx →
                      z ≠ hp + 128 + sLnkTl → (execs cs c).data.mem z = c.data.mem z := fun z h1 h2 h3 h4 => by
                    dsimp only [cs]; det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                    rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
                  refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr])
                      (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
                      (by det_simp [stScr]; have := hE.2.2.2.2.2.1; omega)
                      (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sSndOpt; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sSide; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sLnkIdx; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sLnkTl; omega))),
                    by rw [hne _ (by unfold sTmp4 sSndOpt; omega) (by unfold sTmp4 sSide; omega)
                         (by unfold sTmp4 sLnkIdx; omega) (by unfold sTmp4 sLnkTl; omega)]; exact hlt,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 30 ≠ hp + 128 + 27 by omega, show hp + 128 + 30 ≠ hp + 128 + 28 by omega,
                         show hp + 128 + 30 ≠ hp + 128 + 29 by omega, ↓reduceIte]; exact hvs,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 29 ≠ hp + 128 + 27 by omega, show hp + 128 + 29 ≠ hp + 128 + 28 by omega, ↓reduceIte]; exact hsd,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 28 ≠ hp + 128 + 27 by omega, ↓reduceIte]; exact hix,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]; exact htl⟩,
                    by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                  simp +decide only [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, List.cons_append, List.nil_append,
                    InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                    Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                    List.length_cons, List.length_nil]
                  have := hE.1.1; omega
              · exact MonoPT.simple _ a2 rfl fun c _ ⟨hE, hlt⟩ _ => by
                  let cs := [.const u2 vSnd] ++ stScr sSndOpt u2 ++ [.const u2 vSide] ++ stScr sSide u2 ++
                    ([.const u2 vIdx] ++ stScr sLnkIdx u2) ++ [.const u2 vTl] ++ stScr sLnkTl u2
                  have hxf := hE.1.2.2.1
                  have hne : ∀ z, z ≠ hp + 128 + sSndOpt → z ≠ hp + 128 + sSide → z ≠ hp + 128 + sLnkIdx →
                      z ≠ hp + 128 + sLnkTl → (execs cs c).data.mem z = c.data.mem z := fun z h1 h2 h3 h4 => by
                    dsimp only [cs]; det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                    rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
                  refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [stScr]) (by det_simp [stScr])
                      (by det_simp [stScr]) (by det_simp [stScr]) (by det_simp [stScr])
                      (by det_simp [stScr]; have := hE.2.2.2.2.2.1; omega)
                      (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sSndOpt; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sSide; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sLnkIdx; omega))
                        (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sLnkTl; omega))),
                    by rw [hne _ (by unfold sTmp4 sSndOpt; omega) (by unfold sTmp4 sSide; omega)
                         (by unfold sTmp4 sLnkIdx; omega) (by unfold sTmp4 sLnkTl; omega)]; exact hlt,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 30 ≠ hp + 128 + 27 by omega, show hp + 128 + 30 ≠ hp + 128 + 28 by omega,
                         show hp + 128 + 30 ≠ hp + 128 + 29 by omega, ↓reduceIte]; exact hvs,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 29 ≠ hp + 128 + 27 by omega, show hp + 128 + 29 ≠ hp + 128 + 28 by omega, ↓reduceIte]; exact hsd,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]
                       simp only [show hp + 128 + 28 ≠ hp + 128 + 27 by omega, ↓reduceIte]; exact hix,
                    by det_simp [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, hxf]; exact htl⟩,
                    by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                  simp +decide only [stScr, sSndOpt, sSide, sLnkIdx, sLnkTl, List.cons_append, List.nil_append,
                    InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                    Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                    List.length_cons, List.length_nil]
                  have := hE.1.1; omega
            exact mseq sa1 sa2
          have sp2 : MonoPT (spec := spec) w M p (oB + 4) 75
              (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2)
              (fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
            (MonoPT.iteLe (Pre := fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2)
              (Post := fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (B := OCeil hpDyn t0)
              (.eq u1 u4) hbr hj (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩)
              (fun c c' p1 p2 ⟨⟨hE, hr⟩, hB⟩ => ⟨⟨emitInv_goto p2 hE, hr⟩, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hB (oCeil_goto hpDyn t0 c' p2))⟩)
              (fun c c' p1 ⟨hP, hB⟩ => ⟨hP, le_trans (oCeil_goto hpDyn t0 c p1) hB⟩) (oCeil_goto hpDyn t0)
              ((mkArm (l1 := 32) (ldSlotHi 99 xA ++ loadDecKeyByte ++ ldScr sDecL u3 ++ stScr sTmp0 u3) 28 2 2 3
                (blockAt_reassoc hbE (by simp only [↓reduceIte, List.append_assoc])) rfl (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) (by decide)).mono
                (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
              ((mkArm (l1 := 10) (ldSlotHi 95 xA ++ [.const xE 18] ++ ldScr sEncL u3 ++ stScr sTmp0 u3) 32 1 0 2
                (blockAt_reassoc hbT (by simp only [show ¬ (1 = 0) by decide, ↓reduceIte, List.append_assoc])) rfl (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) (by decide)).mono
                (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
          have sp3 : MonoInv (spec := spec) w M p (oB + 4 + 75) 1 PhInv (OCeil hpDyn t0) :=
            hPhCfg (l := 1) [.const u1 0] (by rw [shiftCode_noJump _ _ (by decide)]; exact p3) rfl (by decide)
          exact (mseq (mseq sp1 sp2) sp3).len_eq rfl
        -- Step 2 (`463` instrs): outer `iteCode` emitting header, scalar loop, rep loop, optional bool
        have sb2 : MonoPT (spec := spec) w M p (oB + 80) 463 PhInv
            (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp4) < 2) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
            (OCeil hpDyn t0) := by
          obtain ⟨hbr2, hbArm, hj2, _⟩ := blockAt_iteCode_parts b2
          have hle2 : ((emitCByteReg (oB + 81) ++ ldScr sTmp0 xA ++ mask64XACode ++ emitCVar (oB + 115)) ++
            ((([.const u2 0] : List (RAMInstr numRegs)) ++ stScr sTmp3 u2 ++ ldScr sSide u4) ++
             (emitPhaseScLoop (oB + 162) ++
              ((ldScr sLnkIdx u2 ++ stScr sTmp3 u2 ++ ldScr sLnkTl u4 ++ stScr sSide u4) ++
               (emitPhaseRepLoop (oB + 267) ++
                (ldScr sTmp4 u1 ++ ([.const u4 0] : List (RAMInstr numRegs)) ++
                 iteCode (.eq u1 u4)
                   (ldSlotHi 103 xA ++ ([.const u1 0] : List (RAMInstr numRegs)) ++
                     iteCode (.eq xA u1) (emitCLit 0x20 (oB + 488) ++ emitCLit 0x01 (oB + 514)) [] (oB + 487))
                   [] (oB + 482))))))).length = 461 := by simp
          rw [hle2] at hbr2 hj2
          have sArm2 : MonoPT (spec := spec) w M p (oB + 80 + 1) 461 PhInv
              (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp4) < 2) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
              (OCeil hpDyn t0) := by
            let pre0 := emitCByteReg 0 ++ ldScr sTmp0 xA ++ mask64XACode ++ emitCVar 34
            let post0 := ldScr sTmp4 u1 ++ [.const u4 0] ++
              iteCode (.eq u1 u4)
                (ldSlotHi 103 xA ++ [.const u1 0] ++
                  iteCode (.eq xA u1) (emitCLit 0x20 10 ++ emitCLit 0x01 36) [] 9)
                [] 4
            obtain ⟨k1, kr1⟩ := blockAt_split_wp 74 hbArm (by simp)
            obtain ⟨k2, kr2⟩ := blockAt_split_wp 7 kr1 rfl
            obtain ⟨k3, kr3⟩ := blockAt_split_wp 93 kr2 (by simp)
            obtain ⟨k4, kr4⟩ := blockAt_split_wp 12 kr3 rfl
            obtain ⟨k5, k6⟩ := blockAt_split_wp 211 kr4 (by simp)
            have sk1 : MonoInv (spec := spec) w M p _ 74 PhInv (OCeil hpDyn t0) :=
              hPhCfg (l := 74) pre0 (by
                have hp' : shiftCode (oB + 81) pre0 = emitCByteReg (oB + 81) ++ ldScr sTmp0 xA ++ mask64XACode ++ emitCVar (oB + 115) := by
                  dsimp only [pre0]
                  simp only [shiftCode_append, shiftCode_emitCByteReg, shiftCode_noJump _ (ldScr sTmp0 xA),
                    shiftCode_noJump _ mask64XACode, shiftCode_emitCVar, Nat.add_zero, Nat.add_assoc]
                rw [hp']; exact blockAt_of_eq _ k1 (by omega)) (by simp [pre0]) (by decide)
            -- Scalar loop (`emitPhaseScLoop`, `93` instrs)
            let ScInv (c : RAMCfg numRegs) : Prop :=
              PhInv c ∧ c.data.mem (hp + 128 + sTmp3) ≤ c.data.mem (hp + 128 + sSide) ∧
              c.data.regs u2 = c.data.mem (hp + 128 + sTmp3) ∧ c.data.regs u4 = c.data.mem (hp + 128 + sSide)
            have sk2 : MonoPT (spec := spec) w M p _ 7 PhInv
                (fun c c' => ScInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              MonoPT.simple _ k2 rfl fun c _ ⟨hE, h4, hSnd, hSd, hIx, hTl⟩ _ => by
                let cs := [.const u2 0] ++ stScr sTmp3 u2 ++ ldScr sSide u4
                have hxf := hE.1.2.2.1
                have hne : ∀ z, z ≠ hp + 128 + sTmp3 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                  dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; rw [ite_eq_right hz]
                have hSideEq : (execs cs c).data.mem (hp + 128 + sSide) = c.data.mem (hp + 128 + sSide) :=
                  hne _ (by unfold sSide sTmp3; omega)
                refine ⟨⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                    (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                    (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                    (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp3; omega))),
                  by rw [hne _ (by unfold sTmp4 sTmp3; omega)]; exact h4,
                  by rw [hne _ (by unfold sSndOpt sTmp3; omega)]; exact hSnd,
                  by rw [hSideEq]; exact hSd,
                  by rw [hne _ (by unfold sLnkIdx sTmp3; omega), hne _ (by unfold sLnkTl sTmp3; omega)]; exact hIx,
                  by rw [hne _ (by unfold sLnkTl sTmp3; omega)]; exact hTl⟩,
                  by change (execs cs c).data.mem (hp + 128 + sTmp3) ≤ (execs cs c).data.mem (hp + 128 + sSide)
                     rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; omega,
                  by det_simp [ldScr, stScr, sTmp3, hxf],
                  by change (execs cs c).data.regs u4 = (execs cs c).data.mem (hp + 128 + sSide)
                     rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sSide, sTmp3, hxf]; rw [ite_eq_right (by omega)]⟩,
                  by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                simp +decide only [ldScr, stScr, sTmp3, sSide, List.cons_append, List.nil_append, InstrsTouchedBelow,
                  InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                  true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                have := hE.1.1; omega
            have sk3 : MonoPT (spec := spec) w M p _ 93 ScInv
                (fun c c' => PhInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              (MonoInv.rawWhileCondLe (Inv := ScInv) (blockAt_of_eq _ k3 (by omega)) (lb := 91) (by simp) (by omega)
                (fun _ pc' ⟨⟨hE, hr⟩, hr2⟩ => ⟨⟨emitInv_goto pc' hE, hr⟩, hr2⟩) (oCeil_goto hpDyn t0) fun hbSB => by
                have hbSB' := blockAt_reassoc hbSB (b :=
                  (ldScr sTmp3 u2 ++ ldScr sSndOpt u3 ++
                    [.bin .sub u3 u3 u2, .bin .sub u5 xF u3, .load xA u5, .const u4 8, .bin .mul xE u2 u4, .bin .add xE xE u4]) ++
                  (shiftCode (oB + 162 + 1 + 12) (emitCU64RegTag 0) ++
                   (ldScr sTmp3 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp3 u2 ++ ldScr sSide u4)))
                  (by rw [shiftCode_emitCU64RegTag, Nat.add_zero]; simp only [emitPhaseScBody, List.append_assoc, Nat.add_assoc])
                obtain ⟨sc1, scr1⟩ := blockAt_split_wp 12 hbSB' rfl
                obtain ⟨sc2, sc3⟩ := blockAt_split_wp 68 scr1 (by simp)
                let ScM (c : RAMCfg numRegs) : Prop := PhInv c ∧ c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide)
                have ssc1 : MonoPT (spec := spec) w M p _ 12 (fun c => ScInv c ∧ condHolds c (.eq u2 u4) = false)
                    (fun c c' => ScM c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ sc1 rfl fun c _ ⟨⟨⟨hE, h4, hSnd, hSd, hIx, hTl⟩, hle, hu2, hu4⟩, hcnd⟩ _ => by
                    have hlt : c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide) := by
                      simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
                    have hxf := hE.1.2.2.1
                    refine ⟨⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr]) (by det_simp [ldScr])
                        (by det_simp [ldScr]) (by det_simp [ldScr]) (by det_simp [ldScr])
                        (by det_simp [ldScr]; have := hE.2.2.2.2.2.1; omega) (fun _ _ => by det_simp [ldScr]),
                      by det_simp [ldScr]; exact h4, by det_simp [ldScr]; exact hSnd,
                      by det_simp [ldScr]; exact hSd, by det_simp [ldScr]; exact hIx, by det_simp [ldScr]; exact hTl⟩,
                      by det_simp [ldScr]; exact hlt⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, sTmp3, sSndOpt, List.cons_append, List.nil_append, InstrsTouchedBelow,
                      InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                      true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                    have := hE.1.1; omega
                let fWr0 : Int → Bool := fun off => decide (off = 0)
                have ssc2 : MonoInv (spec := spec) w M p _ 68 ScM (OCeil hpDyn t0) :=
                  (cfgEmit_mono (Ex := fun c => (c.data.mem (hp + 128 + sTmp4) < 2 ∧
                      (c.data.mem (hp + 128 + sSndOpt) = 28 ∨ c.data.mem (hp + 128 + sSndOpt) = 32) ∧
                      c.data.mem (hp + 128 + sSide) ≤ 2 ∧
                      c.data.mem (hp + 128 + sLnkIdx) ≤ c.data.mem (hp + 128 + sLnkTl) ∧
                      c.data.mem (hp + 128 + sLnkTl) ≤ 3) ∧
                      c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide))
                    keepE fWr0 (emitCU64RegTag 0) hw h256 htop hrev_lo hrev sc2 (by simp) (by decide) (by decide) (by decide)
                    (fun _ h => by simp [fWr0] at h; omega)
                    fun c c' _ ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ _ _ hm =>
                      have hms : ∀ s : Nat, s < 31 → s ≠ 0 → c'.data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
                        fun s hs hne => hm _ (Or.inr (Or.inr (Or.inr ⟨s, hs, by simp [fWr0, hne], rfl⟩)))
                      ⟨⟨by rw [hms sTmp4 (by unfold sTmp4; omega) (by unfold sTmp4; omega)]; exact h1,
                        by rw [hms sSndOpt (by unfold sSndOpt; omega) (by unfold sSndOpt; omega)]; exact h2,
                        by rw [hms sSide (by unfold sSide; omega) (by unfold sSide; omega)]; exact h3,
                        by rw [hms sLnkIdx (by unfold sLnkIdx; omega) (by unfold sLnkIdx; omega),
                               hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl; omega)]; exact h4,
                        by rw [hms sLnkTl (by unfold sLnkTl; omega) (by unfold sLnkTl; omega)]; exact h5⟩,
                       by rw [hms sTmp3 (by unfold sTmp3; omega) (by unfold sTmp3; omega),
                              hms sSide (by unfold sSide; omega) (by unfold sSide; omega)]; exact h6⟩).mono
                    (fun _ _ ⟨⟨hE, hr⟩, h6⟩ => ⟨hE, hr, h6⟩)
                    (fun _ _ _ _ _ ⟨⟨hE, hr, h6⟩, hle⟩ => ⟨⟨⟨hE, hr⟩, h6⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
                have ssc3 : MonoPT (spec := spec) w M p _ 11 ScM
                    (fun c c' => ScInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ sc3 rfl fun c _ ⟨⟨hE, h4, hSnd, hSd, hIx, hTl⟩, hlt⟩ _ => by
                    let cs := ldScr sTmp3 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp3 u2 ++ ldScr sSide u4
                    have hxf := hE.1.2.2.1
                    have hne : ∀ z, z ≠ hp + 128 + sTmp3 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                      dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; rw [ite_eq_right hz]
                    have hSideEq : (execs cs c).data.mem (hp + 128 + sSide) = c.data.mem (hp + 128 + sSide) :=
                      hne _ (by unfold sSide sTmp3; omega)
                    refine ⟨⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                        (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                        (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                        (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp3; omega))),
                      by rw [hne _ (by unfold sTmp4 sTmp3; omega)]; exact h4,
                      by rw [hne _ (by unfold sSndOpt sTmp3; omega)]; exact hSnd,
                      by rw [hSideEq]; exact hSd,
                      by rw [hne _ (by unfold sLnkIdx sTmp3; omega), hne _ (by unfold sLnkTl sTmp3; omega)]; exact hIx,
                      by rw [hne _ (by unfold sLnkTl sTmp3; omega)]; exact hTl⟩,
                      by change (execs cs c).data.mem (hp + 128 + sTmp3) ≤ (execs cs c).data.mem (hp + 128 + sSide)
                         rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; unfold sTmp3 at hlt; omega,
                      by det_simp [ldScr, stScr, sTmp3, hxf],
                      by change (execs cs c).data.regs u4 = (execs cs c).data.mem (hp + 128 + sSide)
                         rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sSide, sTmp3, hxf]; rw [ite_eq_right (by omega)]⟩,
                      by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, stScr, sTmp3, sSide, List.cons_append, List.nil_append, InstrsTouchedBelow,
                      InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                      true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                    have := hE.1.1; omega
                exact (mseq (mseq ssc1 ssc2) ssc3).len_eq rfl).mono
                (fun _ _ h => h) (fun _ _ _ _ _ ⟨hS, hle⟩ => ⟨hS.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
            -- Repeated slices loop (`emitPhaseRepLoop`, `211` instrs)
            let RpInv (c : RAMCfg numRegs) : Prop :=
              EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2 ∧
              c.data.mem (hp + 128 + sTmp3) ≤ c.data.mem (hp + 128 + sSide) ∧
              c.data.mem (hp + 128 + sSide) ≤ 3 ∧
              c.data.regs u2 = c.data.mem (hp + 128 + sTmp3) ∧ c.data.regs u4 = c.data.mem (hp + 128 + sSide)
            have sk4 : MonoPT (spec := spec) w M p _ 12 PhInv
                (fun c c' => RpInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              MonoPT.simple _ k4 rfl fun c _ ⟨hE, h4, _, _, hIx, hTl⟩ _ => by
                let cs := ldScr sLnkIdx u2 ++ stScr sTmp3 u2 ++ ldScr sLnkTl u4 ++ stScr sSide u4
                have hxf := hE.1.2.2.1
                have hm_eq : (execs cs c).data.mem =
                    Function.update (Function.update c.data.mem (hp + 128 + sTmp3) (c.data.mem (hp + 128 + sLnkIdx)))
                      (hp + 128 + sSide) (c.data.mem (hp + 128 + sLnkTl)) := by
                  dsimp only [cs]; det_simp [ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hxf]
                  rw [ite_eq_right (by omega)]
                have hne : ∀ z, z ≠ hp + 128 + sTmp3 → z ≠ hp + 128 + sSide → (execs cs c).data.mem z = c.data.mem z :=
                  fun z h1 h2 => by rw [hm_eq, Function.update_of_ne h2, Function.update_of_ne h1]
                refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                    (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                    (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                    (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp3; omega))
                      (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sSide; omega))),
                  by rw [hne _ (by unfold sTmp4 sTmp3; omega) (by unfold sTmp4 sSide; omega)]; exact h4,
                  by change (execs cs c).data.mem _ ≤ (execs cs c).data.mem _
                     rw [hm_eq, Function.update_self, Function.update_of_ne (by unfold sTmp3 sSide; omega), Function.update_self]; exact hIx,
                  by change (execs cs c).data.mem _ ≤ 3; rw [hm_eq, Function.update_self]; exact hTl,
                  by change _ = (execs cs c).data.mem _
                     rw [hm_eq, Function.update_of_ne (by unfold sTmp3 sSide; omega), Function.update_self]
                     det_simp [ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hxf],
                  by change _ = (execs cs c).data.mem _; rw [hm_eq, Function.update_self]
                     det_simp [ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, hxf]; rw [ite_eq_right (by omega)]⟩,
                  by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                simp +decide only [ldScr, stScr, sLnkIdx, sTmp3, sLnkTl, sSide, List.cons_append, List.nil_append,
                  InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                  Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                  List.length_cons, List.length_nil]
                have := hE.1.1; omega
            have sk5 : MonoPT (spec := spec) w M p _ 211 RpInv
                (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp4) < 2) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
              (MonoInv.rawWhileCondLe (Inv := RpInv) (blockAt_of_eq _ k5 (by omega)) (lb := 209) (by simp) (by omega)
                (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩) (oCeil_goto hpDyn t0) fun hbRB => by
                have hbRB' := blockAt_reassoc hbRB (b :=
                  (ldScr sTmp3 u2 ++ [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
                    .const u4 1, .bin .sub u3 u4 u2, .bin .sub u3 u4 u3, .const u4 8, .bin .mul u3 u3 u4,
                    .const xE 18, .bin .add xE xE u3] ++ stScr sCur xA ++ stScr sTmp2 xE ++ repActiveProbe) ++
                  (emitCRepLoop (oB + 267 + 1 + 14 + 17) ++
                   (ldScr sTmp3 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp3 u2 ++ ldScr sSide u4)))
                  (by simp only [emitPhaseRepBody, emitCRepSlices, List.append_assoc, Nat.add_assoc])
                obtain ⟨r1, rr1⟩ := blockAt_split_wp 31 hbRB' rfl
                obtain ⟨r2, r3⟩ := blockAt_split_wp 167 rr1 (by simp)
                let CRInv (c : RAMCfg numRegs) : Prop :=
                  EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2 ∧
                  c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide) ∧
                  c.data.mem (hp + 128 + sSide) ≤ 3 ∧
                  ChainOK (hpDyn + 5) hp_rev n c.data.mem (c.data.mem (hp + 128 + sCur)) ∧
                  (c.data.regs u3 ≠ c.data.regs u4 → c.data.mem (hp + 128 + sCur) ≠ 0)
                have sr1 : MonoPT (spec := spec) w M p _ 31 (fun c => RpInv c ∧ condHolds c (.eq u2 u4) = false)
                    (fun c c' => CRInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ r1 rfl fun c _ ⟨⟨hE, h4, _, hSd3, hu2, hu4⟩, hcnd⟩ _ => by
                    have hlt : c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide) := by
                      simp only [condHolds, decide_eq_false_iff_not, hu2, hu4] at hcnd; omega
                    let cs := ldScr sTmp3 u2 ++ [.const u5 sPtsFwd, .bin .add u5 u5 u2, .bin .add u5 xF u5, .load xA u5,
                      .const u4 1, .bin .sub u3 u4 u2, .bin .sub u3 u4 u3, .const u4 8, .bin .mul u3 u3 u4,
                      .const xE 18, .bin .add xE xE u3] ++ stScr sCur xA ++ stScr sTmp2 xE ++ repActiveProbe
                    have hxf := hE.1.2.2.1; set idx := c.data.mem (hp + 128 + sTmp3)
                    have hcur_eq : (execs cs c).data.mem (hp + 128 + sCur) = c.data.mem (hp + 128 + sPtsFwd + idx) := by
                      dsimp only [cs]; det_simp [ldScr, stScr, repActiveProbe, sTmp3, sPtsFwd, sCur, sTmp2, hxf, idx]
                      rw [ite_eq_right (by omega), show hp + 128 + (2 + idx) = hp + 128 + 2 + idx by omega]
                    have hne : ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sTmp2 → (execs cs c).data.mem z = c.data.mem z :=
                      fun z h1 h2 => by
                        dsimp only [cs]; det_simp [ldScr, stScr, repActiveProbe, sCur, sTmp2, hxf]
                        rw [ite_eq_right h2, ite_eq_right h1]
                    refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr, repActiveProbe])
                        (by det_simp [ldScr, stScr, repActiveProbe]) (by det_simp [ldScr, stScr, repActiveProbe])
                        (by det_simp [ldScr, stScr, repActiveProbe]) (by det_simp [ldScr, stScr, repActiveProbe])
                        (by det_simp [ldScr, stScr, repActiveProbe]; have := hE.2.2.2.2.2.1; omega)
                        (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sCur; omega))
                          (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp2; omega))),
                      by rw [hne _ (by unfold sTmp4 sCur; omega) (by unfold sTmp4 sTmp2; omega)]; exact h4,
                      by rw [hne _ (by unfold sTmp3 sCur; omega) (by unfold sTmp3 sTmp2; omega),
                             hne _ (by unfold sSide sCur; omega) (by unfold sSide sTmp2; omega)]; exact hlt,
                      by rw [hne _ (by unfold sSide sCur; omega) (by unfold sSide sTmp2; omega)]; exact hSd3,
                      by rw [hcur_eq]; exact chainOK_frame (hE.2.2.2.2.1 ▸ hE.2.2.2.2.2.2 idx (by omega))
                           fun z h1 _ => hne z (by unfold sCur; omega) (by unfold sTmp2; omega),
                      fun hne0 h0 => by
                        simp +decide only [ldScr, stScr, repActiveProbe, sTmp3, sPtsFwd, sCur, sTmp2, hxf,
                          List.cons_append, List.nil_append, execs_cons, execs_nil, exec, set_regs, set_mem,
                          RAMBinOp.eval, Function.update_apply, ite_true, ite_false] at hne0 h0
                        rw [h0] at hne0; simp at hne0⟩,
                      by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, stScr, repActiveProbe, sTmp3, sPtsFwd, sCur, sTmp2, List.cons_append,
                      List.nil_append, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                      Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time,
                      List.length_cons, List.length_nil]
                    dsimp only [idx] at hlt; unfold sTmp3 sSide at hlt; unfold sSide at hSd3; have := hE.1.1; omega
                have sr2 : MonoInv (spec := spec) w M p _ 167 CRInv (OCeil hpDyn t0) :=
                  MonoInv.rawWhileCondLe (Inv := CRInv) r2 (lb := 165) (by simp) (by omega)
                    (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩) (oCeil_goto hpDyn t0) fun hbCB => by
                    have hbCB' := blockAt_reassoc hbCB (b :=
                      (ldScr sCur u2 ++ [.load u1 u2, .const u4 1, .bin .add u3 u2 u4, .load xA u3,
                        .bin .add u3 u3 u4, .load u3 u3] ++ stScr sCur u3 ++ stScr sTmp0 u1 ++ stScr sTmp1 xA ++ ldScr sTmp2 xE) ++
                      (emitCSliceUncond (oB + 267 + 1 + 14 + 17 + 1 + 21) ++ repActiveProbe))
                      (by simp only [emitCRepBody, List.append_assoc, Nat.add_assoc])
                    obtain ⟨c1, cr1⟩ := blockAt_split_wp 21 hbCB' rfl
                    obtain ⟨c2, c3⟩ := blockAt_split_wp 133 cr1 (by simp)
                    let CRM (c : RAMCfg numRegs) : Prop :=
                      c.data.mem (hp + 128 + sTmp4) < 2 ∧
                      c.data.mem (hp + 128 + sTmp3) < c.data.mem (hp + 128 + sSide) ∧
                      c.data.mem (hp + 128 + sSide) ≤ 3 ∧
                      ChainOK (hpDyn + 5) hp_rev n c.data.mem (c.data.mem (hp + 128 + sCur))
                    have sc1 : MonoPT (spec := spec) w M p _ 21 (fun c => CRInv c ∧ condHolds c (.eq u3 u4) = false)
                        (fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp0) ≤ n ∧ CRM c') ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                      MonoPT.simple _ c1 rfl fun c _ ⟨⟨hE, h4, hlt, hSd3, hcCur, hnz⟩, hcnd⟩ _ => by
                        have hne0 : c.data.mem (hp + 128 + sCur) ≠ 0 := hnz (by simp only [condHolds, decide_eq_false_iff_not] at hcnd; exact hcnd)
                        generalize hcp : c.data.mem (hp + 128 + sCur) = ptr at hne0 hcCur
                        cases hcCur with
                        | nil => exact absurd rfl hne0
                        | cons hp1 hp2 hp3 hcNxt =>
                          let cs := ldScr sCur u2 ++ [.load u1 u2, .const u4 1, .bin .add u3 u2 u4, .load xA u3,
                            .bin .add u3 u3 u4, .load u3 u3] ++ stScr sCur u3 ++ stScr sTmp0 u1 ++ stScr sTmp1 xA ++ ldScr sTmp2 xE
                          have hxf := hE.1.2.2.1
                          have hm_eq : (execs cs c).data.mem =
                              Function.update (Function.update (Function.update c.data.mem (hp + 128 + sCur) (c.data.mem (ptr + 2)))
                                (hp + 128 + sTmp0) (c.data.mem ptr)) (hp + 128 + sTmp1) (c.data.mem (ptr + 1)) := by
                            dsimp only [cs]; det_simp [ldScr, stScr, sCur, sTmp0, sTmp1, sTmp2, hxf, hcp]
                          have hne : ∀ z, z ≠ hp + 128 + sCur → z ≠ hp + 128 + sTmp0 → z ≠ hp + 128 + sTmp1 →
                              (execs cs c).data.mem z = c.data.mem z := fun z h1 h2 h3 => by
                            rw [hm_eq, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
                          refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                              (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                              (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                              (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sCur; omega))
                                (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp0; omega))
                                (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp1; omega))),
                            by change (execs cs c).data.mem _ ≤ n; rw [hm_eq, Function.update_of_ne (by unfold sTmp0 sTmp1; omega),
                                 Function.update_self]; exact hp3,
                            by rw [hne _ (by unfold sTmp4 sCur; omega) (by unfold sTmp4 sTmp0; omega) (by unfold sTmp4 sTmp1; omega)]; exact h4,
                            by rw [hne _ (by unfold sTmp3 sCur; omega) (by unfold sTmp3 sTmp0; omega) (by unfold sTmp3 sTmp1; omega),
                                   hne _ (by unfold sSide sCur; omega) (by unfold sSide sTmp0; omega) (by unfold sSide sTmp1; omega)]; exact hlt,
                            by rw [hne _ (by unfold sSide sCur; omega) (by unfold sSide sTmp0; omega) (by unfold sSide sTmp1; omega)]; exact hSd3,
                            by change ChainOK _ _ _ (execs cs c).data.mem ((execs cs c).data.mem (hp + 128 + sCur))
                               rw [show (execs cs c).data.mem (hp + 128 + sCur) = c.data.mem (ptr + 2) by
                                 rw [hm_eq, Function.update_of_ne (by unfold sCur sTmp1; omega),
                                     Function.update_of_ne (by unfold sCur sTmp0; omega), Function.update_self]]
                               exact chainOK_frame hcNxt fun z h1 _ => hne z (by unfold sCur; omega) (by unfold sTmp0; omega) (by unfold sTmp1; omega)⟩,
                            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                          simp +decide only [ldScr, stScr, sCur, sTmp0, sTmp1, sTmp2, List.cons_append, List.nil_append,
                            InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval,
                            Function.update_apply, ite_true, ite_false, true_and, and_true, hxf, hcp, OCeil, execs_time,
                            List.length_cons, List.length_nil]
                          have := hE.1.1; have := hE.2.1; omega
                    have sc2 := emitCSlice_mono (spec := spec) (w := w) (M := M) (fp := fp) (Ex := CRM) hw h256 hSl.1 hA htop hrev_lo hrev
                      (blockAt_of_eq _ c2 (by omega)) (fun _ _ h => h)
                      fun c c' ⟨h4, hlt, hSd3, hcCur⟩ hm =>
                        have hms : ∀ s : Nat, s < 31 → s ≠ 0 → c'.data.mem (hp + 128 + s) = c.data.mem (hp + 128 + s) :=
                          fun s hs hne => hm _ (Or.inr (Or.inr (Or.inr ⟨s, hs, hne, rfl⟩)))
                        ⟨by rw [hms sTmp4 (by unfold sTmp4; omega) (by unfold sTmp4; omega)]; exact h4,
                         by rw [hms sTmp3 (by unfold sTmp3; omega) (by unfold sTmp3; omega),
                                hms sSide (by unfold sSide; omega) (by unfold sSide; omega)]; exact hlt,
                         by rw [hms sSide (by unfold sSide; omega) (by unfold sSide; omega)]; exact hSd3,
                         by rw [hms sCur (by unfold sCur; omega) (by unfold sCur; omega)]
                            exact chainOK_frame hcCur fun z h1 h2 => hm z (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))⟩
                    have sc3 : MonoPT (spec := spec) w M p _ 11 (fun c => EInv c ∧ CRM c)
                        (fun c c' => CRInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                      MonoPT.simple _ c3 rfl fun c _ ⟨hE, h4, hlt, hSd3, hcCur⟩ _ => by
                        have hxf := hE.1.2.2.1
                        refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [repActiveProbe, ldScr])
                            (by det_simp [repActiveProbe, ldScr]) (by det_simp [repActiveProbe, ldScr])
                            (by det_simp [repActiveProbe, ldScr]) (by det_simp [repActiveProbe, ldScr])
                            (by det_simp [repActiveProbe, ldScr]; have := hE.2.2.2.2.2.1; omega)
                            (fun _ _ => by det_simp [repActiveProbe, ldScr]),
                          by det_simp [repActiveProbe, ldScr]; exact h4, by det_simp [repActiveProbe, ldScr]; exact hlt,
                          by det_simp [repActiveProbe, ldScr]; exact hSd3, by det_simp [repActiveProbe, ldScr]; exact hcCur,
                          fun hne0 h0 => by
                            simp +decide only [repActiveProbe, ldScr, sCur, hxf, List.cons_append, List.nil_append,
                              execs_cons, execs_nil, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply,
                              ite_true, ite_false] at hne0 h0
                            rw [h0] at hne0; simp at hne0⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                        simp +decide only [repActiveProbe, ldScr, sCur, List.cons_append, List.nil_append,
                          InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs, RAMBinOp.eval, Function.update_apply,
                          ite_true, ite_false, true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                        have := hE.1.1; omega
                    exact (mseq (mseq sc1 sc2) sc3).len_eq rfl
                have sr3 : MonoPT (spec := spec) w M p _ 11 CRInv
                    (fun c c' => RpInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
                  MonoPT.simple _ r3 rfl fun c _ ⟨hE, h4, hlt, hSd3, _, _⟩ _ => by
                    let cs := ldScr sTmp3 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp3 u2 ++ ldScr sSide u4
                    have hxf := hE.1.2.2.1
                    have hne : ∀ z, z ≠ hp + 128 + sTmp3 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
                      dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; rw [ite_eq_right hz]
                    have hSideEq : (execs cs c).data.mem (hp + 128 + sSide) = c.data.mem (hp + 128 + sSide) :=
                      hne _ (by unfold sSide sTmp3; omega)
                    refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                        (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                        (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                        (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp3; omega))),
                      by rw [hne _ (by unfold sTmp4 sTmp3; omega)]; exact h4,
                      by change (execs cs c).data.mem (hp + 128 + sTmp3) ≤ (execs cs c).data.mem (hp + 128 + sSide)
                         rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sTmp3, hxf]; unfold sTmp3 at hlt; omega,
                      by rw [hSideEq]; exact hSd3,
                      by det_simp [ldScr, stScr, sTmp3, hxf],
                      by change (execs cs c).data.regs u4 = (execs cs c).data.mem (hp + 128 + sSide)
                         rw [hSideEq]; dsimp only [cs]; det_simp [ldScr, stScr, sSide, sTmp3, hxf]; rw [ite_eq_right (by omega)]⟩,
                      by simp only [OCeil, execs_time]; omega⟩, ?_⟩
                    simp +decide only [ldScr, stScr, sTmp3, sSide, List.cons_append, List.nil_append, InstrsTouchedBelow,
                      InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
                      true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
                    have := hE.1.1; omega
                exact (mseq (mseq sr1 sr2) sr3).len_eq rfl).mono
                (fun _ _ h => h) (fun _ _ _ _ _ ⟨⟨hE, h4, _⟩, hle⟩ => ⟨⟨hE, h4⟩, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
              -- Trailer (`64` instrs): ONE `cfgEmit_mono` call!
            have sk6 : MonoInv (spec := spec) w M p _ 64 (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2) (OCeil hpDyn t0) :=
              cfgEmit_mono (Ex := fun c => c.data.mem (hp + 128 + sTmp4) < 2) keepE fWrNoPhase post0
                hw h256 htop hrev_lo hrev
                (by
                  have hp' : shiftCode (oB + 478) post0 = ldScr sTmp4 u1 ++ [.const u4 0] ++
                      iteCode (.eq u1 u4) (ldSlotHi 103 xA ++ [.const u1 0] ++
                        iteCode (.eq xA u1) (emitCLit 0x20 (oB + 488) ++ emitCLit 0x01 (oB + 514)) [] (oB + 487)) [] (oB + 482) := by
                    dsimp only [post0]
                    simp only [shiftCode_append, shiftCode_cons, shiftCode_nil, shiftCode_iteCode, shiftInstr,
                      shiftCode_noJump _ (ldScr sTmp4 u1), shiftCode_noJump _ (ldSlotHi 103 xA),
                      shiftCode_emitCLit, Nat.add_assoc]
                  rw [hp']; exact blockAt_of_eq _ k6 (by omega)) (by simp [post0]) (by decide) (by decide) (by decide)
                (fun _ h => by simp [fWrNoPhase] at h; omega)
                fun c c' _ h4 _ _ hm => by
                  rw [hm _ (Or.inr (Or.inr (Or.inr ⟨sTmp4, by unfold sTmp4; omega, by unfold sTmp4 fWrNoPhase; decide, by omega⟩)))]; exact h4
            exact (mseq (mseq (mseq (mseq (mseq sk1 sk2) sk3) sk4) sk5) sk6).len_eq rfl
          exact (MonoPT.iteLe (Pre := PhInv)
            (Post := fun c c' => (EInv c' ∧ c'.data.mem (hp + 128 + sTmp4) < 2) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
            (B := OCeil hpDyn t0) (.eq xA u1) hbr2 hj2 (fun _ pc' ⟨hE, hr⟩ => ⟨emitInv_goto pc' hE, hr⟩)
            (fun c c' p1 p2 ⟨⟨hE, h4⟩, hB⟩ => ⟨⟨emitInv_goto p2 hE, h4⟩, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hB (oCeil_goto hpDyn t0 c' p2))⟩)
            (fun c c' p1 ⟨hP, hB⟩ => ⟨hP, le_trans (oCeil_goto hpDyn t0 c p1) hB⟩) (oCeil_goto hpDyn t0)
            (sArm2.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
            ((MonoInv.nil _ (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2) (OCeil hpDyn t0)).mono
              (fun _ _ ⟨⟨hE, h4, _⟩, _⟩ => ⟨hE, h4⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
        have sb3 : MonoPT (spec := spec) w M p _ 9 (fun c => EInv c ∧ c.data.mem (hp + 128 + sTmp4) < 2)
            (fun c c' => EDInv c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
          MonoPT.simple _ b3 rfl fun c _ ⟨hE, h4⟩ _ => by
            let cs := ldScr sTmp4 u2 ++ [.const u4 1, .bin .add u2 u2 u4] ++ stScr sTmp4 u2 ++ [.const u4 2]
            have hxf := hE.1.2.2.1
            have hne : ∀ z, z ≠ hp + 128 + sTmp4 → (execs cs c).data.mem z = c.data.mem z := fun z hz => by
              dsimp only [cs]; det_simp [ldScr, stScr, sTmp4, hxf]; rw [ite_eq_right hz]
            refine ⟨⟨⟨emitInv_of_mem hE (by simp only [execs_time]; omega) (by det_simp [ldScr, stScr])
                (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr])
                (by det_simp [ldScr, stScr]) (by det_simp [ldScr, stScr]; have := hE.2.2.2.2.2.1; omega)
                (fun z hz => hne z (by rcases hz with h1 | h2 | ⟨h3, _⟩ | h4 | h5 | h6 <;> ((try unfold sRes at *); unfold sTmp4; omega))),
              by det_simp [ldScr, stScr, sTmp4, hxf]; unfold sTmp4 at h4; omega,
              by det_simp [ldScr, stScr, sTmp4, hxf],
              by det_simp [ldScr, stScr]⟩, by simp only [OCeil, execs_time]; omega⟩, ?_⟩
            simp +decide only [ldScr, stScr, sTmp4, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
              true_and, and_true, hxf, OCeil, execs_time, List.length_cons, List.length_nil]
            have := hE.1.1; omega
        exact (mseq (mseq sb1 sb2) sb3).len_eq rfl).mono
        (fun _ _ h => h) (fun _ _ _ _ _ ⟨hED, hle⟩ => ⟨hED.1, hle⟩) (fun _ _ _ _ _ _ => le_rfl)
    exact (mseq sed1 sed2).len_eq (len' := 559) rfl
  exact ((sHdr.seq sUc (by omega)).seq sED (by omega)).len_eq (len' := 1050) rfl

/-- Full Stage 1 (`buildOptV1Code`, `1,523` instrs). -/
theorem buildOptV1_mono {hp hpDyn fp t0 x n o : Nat} {m_in : Nat → Nat}
    (hw : 64 ≤ w) (h256 : hp + 256 ≤ hpDyn) (hSl : SlotsOK m_in hp x n)
    (hA : m_in hp + 9 * n / w + 1 ≤ hp)
    (hC0 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 97)))
    (hC1 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 98)))
    (hC2 : ChainOK (hp + 160) hpDyn n m_in (m_in (hp + 102)))
    (hb : BlockAt p o (buildOptV1Code w o)) :
    MonoPT (spec := spec) w M p o 1523
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c')
      (OCeil hpDyn t0) := by
  let keepB : Fin numRegs → Bool := fun i => decide (i = regFp)
  have hCfgB : ∀ {o' l : Nat} (code0 : List (RAMInstr numRegs)),
      BlockAt p o' (shiftCode o' code0) → code0.length = l →
      cfgCheck (baseCfgSpec keepB fWrAll) code0 = true →
      MonoInv (spec := spec) w M p o' l (fun c => BaseInv hp hpDyn fp t0 m_in c ∧
        ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z) (OCeil hpDyn t0) := fun code0 hbi hl hchk =>
    cfgBase_mono keepB fWrAll code0 hbi hl h256 (by decide) hchk (fun _ h => by simp [fWrAll] at h; omega)
      fun _ _ _ hIn _ _ _ hm z h1 h2 => (hm z (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))).trans (hIn z h1 h2)
  have hb' := blockAt_reassoc hb (b := (ldSlotHi 80 xA ++ [.const u1 0]) ++
      iteCode (.eq xA u1)
        ((ldSlotHi 81 xA ++ [.const u1 0]) ++ iteCode (.eq xA u1) (v1NonZeroArm w (o + 10)) v1EmptyArm (o + 9))
        v1NoneArm (o + 4))
    (by simp only [buildOptV1Code, List.append_assoc])
  obtain ⟨v1, v2⟩ := blockAt_split_wp 4 hb' rfl
  obtain ⟨hbr1, hbE1, hj1, hbT1⟩ := blockAt_iteCode_parts v2
  have hle1 : ((ldSlotHi 81 xA ++ ([.const u1 0] : List (RAMInstr numRegs))) ++ iteCode (.eq xA u1) (v1NonZeroArm w (o + 10)) v1EmptyArm (o + 9)).length = 1510 := by simp
  have hlt1 : v1NoneArm.length = 7 := rfl
  rw [hle1] at hbr1 hj1 hbT1; rw [hlt1] at hj1
  obtain ⟨e1, e2⟩ := blockAt_split_wp 4 hbE1 rfl
  obtain ⟨hbr2, hbE2, hj2, hbT2⟩ := blockAt_iteCode_parts e2
  have hle2 : (v1NonZeroArm w (o + 10)).length = 1490 := by simp
  have hlt2 : v1EmptyArm.length = 14 := rfl
  rw [hle2] at hbr2 hj2 hbT2; rw [hlt2] at hj2
  have sNZ : MonoPT (spec := spec) w M p (o + 4 + 1 + 4 + 1) 1490
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
    have hNZ' := blockAt_reassoc hbE2 (b := revAll3Code (o + 10) ++ (calcAuthAndUcLenCode (o + 10 + 85) ++
        (calcEncDecLenCode (o + 10 + 215) ++ (calcChkLenCode (o + 10 + 302) ++
         (openV1OutCode w ++ (emitV1OuterHdr (o + 10 + 433) ++ (emitV1UcCode (o + 10 + 508) ++
          (emitV1EncDecCode (o + 10 + 924) ++ closeBytesBlobCode))))))))
      (by simp only [v1NonZeroArm, List.append_assoc])
    obtain ⟨n1, nr1⟩ := blockAt_split_wp 85 hNZ' (by simp)
    obtain ⟨n2, nr2⟩ := blockAt_split_wp 130 nr1 (by simp)
    obtain ⟨n3, nr3⟩ := blockAt_split_wp 87 nr2 (by simp)
    obtain ⟨n4, nr4⟩ := blockAt_split_wp 106 nr3 (by simp)
    obtain ⟨n5, nr5⟩ := blockAt_split_wp 25 nr4 rfl
    obtain ⟨n6, nr6⟩ := blockAt_split_wp 75 nr5 (by simp)
    obtain ⟨n7, nr7⟩ := blockAt_split_wp 416 nr6 (by simp)
    obtain ⟨n8, n9⟩ := blockAt_split_wp 559 nr7 (by simp)
    have s12 : MonoPT (spec := spec) w M p (o + 10) 408
        (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
        (fun c c' => (BaseInv hp hpDyn fp t0 m_in c' ∧ RevChainsOK hp hpDyn n c' 3) ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
      (MonoPT.seq (revAll3_mono h256 hC0 hC1 hC2 (blockAt_of_eq _ n1 (by omega)))
        (calcLens_mono h256 (blockAt_of_eq _ n2 (by omega)) (blockAt_of_eq _ n3 (by omega)) (blockAt_of_eq _ n4 (by omega)))
        (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
        (fun _ _ _ _ _ h1 h2 => ⟨h2.1, le_trans h1.2 h2.2⟩)).len_eq rfl
    have sRest : MonoPT (spec := spec) w M p (o + 10 + 408) 1082
        (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ RevChainsOK hp hpDyn n c 3)
        (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) := by
      intro T c1 c' hpc1 ⟨hB1, hR1⟩ hc'
      set hp_rev := c1.data.regs regHp; set t_open := c1.time + 25
      have hOpen : MonoPT (spec := spec) w M p (o + 10 + 408) 25 (fun c => c1 = c)
          (fun c c2 => EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in c2 ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c2) (OCeil hpDyn t0) :=
        MonoPT.simple (openV1OutCode w) (blockAt_of_eq _ n5 (by omega)) rfl fun c _ hEq _ => by
          rcases hEq with rfl
          have hxf := hB1.2.2.1; have hge := hB1.2.2.2.2.2.1; have hle := hB1.2.2.2.2.2.2
          have hres := hB1.2.2.2.1
          have hm_eq : ∀ z, z ≠ hpDyn + 1 → z ≠ hp_rev → z ≠ hp_rev + 2 → z ≠ hp + 128 →
              (execs (openV1OutCode w) c1).data.mem z = c1.data.mem z := fun z h1 h2 h3 h4 => by
            det_simp [openV1OutCode, ldScr, sRes, hxf, hres, hp_rev]
            rw [ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
          refine ⟨⟨⟨⟨by have := hB1.1; simp only [execs_time]; omega, by det_simp [openV1OutCode, ldScr, hB1.2.1],
              by det_simp [openV1OutCode, ldScr, hxf],
              (hm_eq _ (by unfold sRes; omega) (by unfold sRes; omega) (by unfold sRes; omega) (by unfold sRes; omega)).trans hres,
              fun z hz => (hm_eq z (by omega) (by omega) (by omega) (by omega)).trans (hB1.2.2.2.2.1 z hz),
              by det_simp [openV1OutCode, ldScr]; exact hge,
              by det_simp [openV1OutCode, ldScr]; omega⟩,
            by rw [execs_time]; change t_open ≤ c1.time + 25; omega,
            by det_simp [openV1OutCode, ldScr], by det_simp [openV1OutCode, ldScr, hp_rev],
            by det_simp [openV1OutCode, ldScr, hp_rev], by det_simp [openV1OutCode, ldScr]; exact Nat.zero_le _,
            fun k hk => by
              change ChainOK (hpDyn + 5) ((execs (openV1OutCode w) c1).data.regs regHp) n
                (execs (openV1OutCode w) c1).data.mem ((execs (openV1OutCode w) c1).data.mem _)
              have hrHp : (execs (openV1OutCode w) c1).data.regs regHp = hp_rev := by det_simp [openV1OutCode, ldScr, hp_rev]
              rw [hrHp, hm_eq _ (by unfold sPtsFwd; omega) (by unfold sPtsFwd; omega) (by unfold sPtsFwd; omega) (by unfold sPtsFwd; omega)]
              exact chainOK_frame (hR1 k hk) fun z _ hz => hm_eq z (by omega) (by omega) (by omega) (by omega)⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          simp +decide only [openV1OutCode, ldScr, sRes, List.cons_append, List.nil_append, InstrsTouchedBelow,
            InstrTouchedBelow, exec, set_regs, set_mem, RAMBinOp.eval, Function.update_apply, ite_true, ite_false,
            true_and, and_true, hxf, hres, OCeil, execs_time]
          have := hB1.1; omega
      have hto_eq : t_open = c1.time + 25 := rfl
      have hhr_eq : hp_rev = c1.data.regs regHp := rfl
      have hBody := emitV1Body_mono (spec := spec) (w := w) (M := M) (fp := fp) (t0 := t0) (t_open := t_open) (hp_rev := hp_rev)
        hw h256 hSl hA (by have := hB1.1; omega) hB1.2.2.2.2.2.1 (by have := hB1.1; have := hB1.2.2.2.2.2.2; omega)
        (blockAt_of_eq _ n6 (by omega)) (blockAt_of_eq _ n7 (by omega)) (blockAt_of_eq _ n8 (by omega))
      have hClose : MonoPT (spec := spec) w M p (o + 10 + 408 + 25 + 1050) 7
          (EmitInv w hp hpDyn fp t0 t_open hp_rev n m_in)
          (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
        MonoPT.simple closeBytesBlobCode (blockAt_of_eq _ n9 (by omega)) rfl fun c _ hE _ => by
          have hdiv : c.data.regs xP / w ≤ c.time - t_open :=
            Nat.le_trans (Nat.div_le_div_right hE.2.2.2.2.2.1) (mul_div_le_self (by decide) hw)
          have hm_eq : ∀ z, z < hp_rev + 1 → (execs closeBytesBlobCode c).data.mem z = c.data.mem z := fun z hz => by
            det_simp [closeBytesBlobCode, hE.2.2.2.1]; rw [ite_eq_right (by omega)]
          refine ⟨⟨⟨by have := hE.1.1; simp only [execs_time]; omega,
            by det_simp [closeBytesBlobCode, hE.1.2.1], by det_simp [closeBytesBlobCode, hE.1.2.2.1],
            (hm_eq _ (by unfold sRes; have := hB1.2.2.2.2.2.1; omega)).trans hE.1.2.2.2.1,
            fun z hz => (hm_eq z (by have := hB1.2.2.2.2.2.1; omega)).trans (hE.1.2.2.2.2.1 z hz),
            by det_simp [closeBytesBlobCode, hE.2.2.2.1, hE.2.2.1]; have := hB1.2.2.2.2.2.1; have _ := Nat.zero_le (c.data.regs xP / w); omega,
            by det_simp [closeBytesBlobCode, hE.2.2.2.1, hE.2.2.1]; have := hB1.1; have := hB1.2.2.2.2.2.2; have := hE.2.1; omega⟩,
            by simp only [OCeil, execs_time]; omega⟩, ?_⟩
          simp +decide only [closeBytesBlobCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
            RAMBinOp.eval, Function.update_apply, ite_true, ite_false, true_and, and_true, hE.2.2.2.1,
            OCeil, execs_time]
          have := hB1.1; have := hB1.2.2.2.2.2.2; have := hE.2.1; omega
      exact ((mseq (mseq hOpen hBody) hClose).len_eq rfl) T c1 c' hpc1 rfl hc'
    exact (mseq s12 sRest).off_eq (by omega) |>.len_eq rfl
  have sI2 : MonoPT (spec := spec) w M p (o + 4 + 1 + 4) 1506
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
    (MonoPT.iteLe (Pre := fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (Post := fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (B := OCeil hpDyn t0)
      (.eq xA u1) hbr2 hj2 (fun _ pc' ⟨hB, hI⟩ => ⟨baseInv_goto pc' hB, hI⟩)
      (fun c c' p1 p2 ⟨hB, hle⟩ => ⟨baseInv_goto p2 hB, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hle (oCeil_goto hpDyn t0 c' p2))⟩)
      (fun c c' p1 ⟨hB, hle⟩ => ⟨hB, le_trans (oCeil_goto hpDyn t0 c p1) hle⟩) (oCeil_goto hpDyn t0)
      (sNZ.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
      ((hCfgB (l := 14) v1EmptyArm (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT2) rfl (by decide)).mono
        (fun _ _ h => h.1) (fun _ _ _ _ _ ⟨⟨hB, _⟩, hle⟩ => ⟨hB, hle⟩) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
  have sI1 : MonoPT (spec := spec) w M p (o + 4) 1519
      (fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (OCeil hpDyn t0) :=
    (MonoPT.iteLe (Pre := fun c => BaseInv hp hpDyn fp t0 m_in c ∧ ∀ z, hp + 160 ≤ z → z < hpDyn → c.data.mem z = m_in z)
      (Post := fun c c' => BaseInv hp hpDyn fp t0 m_in c' ∧ OCeil hpDyn t0 c ≤ OCeil hpDyn t0 c') (B := OCeil hpDyn t0)
      (.eq xA u1) hbr1 hj1 (fun _ pc' ⟨hB, hI⟩ => ⟨baseInv_goto pc' hB, hI⟩)
      (fun c c' p1 p2 ⟨hB, hle⟩ => ⟨baseInv_goto p2 hB, le_trans (oCeil_goto hpDyn t0 c p1) (le_trans hle (oCeil_goto hpDyn t0 c' p2))⟩)
      (fun c c' p1 ⟨hB, hle⟩ => ⟨hB, le_trans (oCeil_goto hpDyn t0 c p1) hle⟩) (oCeil_goto hpDyn t0)
      ((mseq (hCfgB (l := 4) (ldSlotHi 81 xA ++ [.const u1 0]) (by rw [shiftCode_noJump _ _ (by decide)]; exact e1) rfl (by decide)) sI2).mono
        (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
      ((hCfgB (l := 7) v1NoneArm (by rw [shiftCode_noJump _ _ (by decide)]; exact hbT1) rfl (by decide)).mono
        (fun _ _ h => h.1) (fun _ _ _ _ _ ⟨⟨hB, _⟩, hle⟩ => ⟨hB, hle⟩) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
  exact (mseq (hCfgB (l := 4) (ldSlotHi 80 xA ++ [.const u1 0]) (by rw [shiftCode_noJump _ _ (by decide)]; exact v1) rfl (by decide)) sI1).len_eq (len' := 1523) rfl

end StageV1

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrOutV1
