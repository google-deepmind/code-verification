/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.Basic  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineVarintOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for varint & wire-assembly inline ops (`VarintAndWrap`)

Compact `AutoTouchedMacroStream` + `AutoTouchedMacroCfg` + `AutoTouchedMacroMono` proofs for:
* `InlineVarintOps` (`atomicVarintTbl_OKT`);
* `InlineWrapWhisper` (`atomicWrapWhisperTbl_OKT`);
* `InlineSpqrAssemble` (`atomicSpqrAssembleTbl_OKT`);
* `InlineWrapPreKey` (`atomicWrapPreKeyTbl_OKT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.VarintAndWrap

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps)
open CryptoGames.LibsignalSessionApi.Prost (varint)
open CryptoVerification.E2E (ofU8)
open CryptoVerification.LibsignalSpqrV1 (MAX_VARINT_BYTES_LEN encodeVarintLoop)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_append execs_cons execs_nil
  execs_time)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_ofU8)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (blob_word)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS xB xF u1 u2 u3
  u4 u5 rdCode wrCode copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode tailCode)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (closeCode)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg litCode ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vExtra openCode cbodyCode cntLoop
  allocCode fieldCode advCode ebodyCode emitLoop varFin varFin_det)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (castNat VarSpec codeVar gen_varint
  varOp atomicVarintTbl)
open Computational.Proofs.WordRAM.Compile.Templates.WrapWhisper (proWrap midWrap wrapFin wrap_det)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (WrapSpec codeWrap gen_wrap wrapOp
  atomicWrapWhisperTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx capK fits_capK)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode spqrPro1 spqrPro2
  spqrPro sfxArm varPre p0End p1End lastIte varMid varPost varArm dispIte wrStep wrTail spqrBody
  spqrLoop spqrClose spqrFin spqrExtra spqr_det)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (castB3 SpqrSpec codeSpqr gen_spqr
  spqrOp atomicSpqrAssembleTbl encodeVarintLoop_facts encodeVarintLoop_u32_facts)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (step1 emptyPreKey guardPre
  walkOpkOpt someOpkArm segOpk walkEk segEk walkIk segIk walkInner segInner walkRegId segRegId
  walkSpk segSpk walkPqspk segPqspk walkKemCt segKemCt nonEmptyPreKey wrapPreKeyFin
  wrapPreKeyExtra ptrV ptrQ ptrH0 ptrInner ptrIk ptrH1 ptrEk ptrH2 ptrSpk ptrH3 ptrOpkOpt
  ptrH4 ptrPqspk ptrKem PreKeyLayout wrapPreKey_det
  openOut_length step0_length maskLoad32_length emit1_length emit2_length emit3_length
  emit4_length emitVar_length walkOpkOpt_length someOpkArm_length segOpk_length walkEk_length
  segEk_length walkIk_length segIk_length walkInner_length lenBlob_length segInner_length
  walkRegId_length segRegId_length walkSpk_length segSpk_length walkPqspk_length segPqspk_length
  walkKemCt_length segKemCt_length nonEmptyPreKey_length emptyPreKey_length)
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (preKeyCap codeWrapPreKey gen_wrapPreKey
  wrapPreKeyOp atomicWrapPreKeyTbl prost_varint_facts prost_varint_len_u32)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  instrsTouchedBelow_append BlockExitsTouched GenOKT GenOKT.of_genOK genTouched_un InlineOp.OKT
  InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv (closeCode_isSimpleAll
  closeCode_instrsTouchedBelow rdCode_tch)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  blockAt_iteCode_parts execs_preserves execs_noStore noMemSimpleAll_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  MonoPT.len_eq MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.nil MonoPT.iteLe
  MonoPT.toExitsTouched_of_detB_time MonoInv.simple MonoInv.iteCodeLe MonoInv.rawWhileLe)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr
  shiftCode_cons shiftCode_append CfgSpec cfgCheck_mono)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream (BStream bStream_mono
  bStream_goto bStream_lt shiftCode_of_simple mscrK_lt SInv sInv_goto SPT sSeq sSeqL sWhenNe
  sCfg0Keep_mono sPres sEmit1 sEmit2 sEmit3 sEmit4 sEmitVar sCopyLoop sStep0 walkSeq sWalk
  sMask32 sLenBlob sCopyAll sCopyPad sSetupCode sFinCode sCloseClamp)

private abbrev B16 (hp t0 : Nat) : RAMCfg numRegs → Nat := BStream hp 0 t0
private abbrev WInv (w fp hp t0 : Nat) (m0 : Nat → Nat) : RAMCfg numRegs → Prop :=
  SInv w fp hp 0 t0 m0 0 Fin.elim0

/-! ## 1. `Templates.Varint` & `InlineVarintOps` -/

section VarintSection

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem varFin_exitsTouched (dst oF : Nat) (hblk : BlockAt p oF (varFin w dst oF))
    (fp hp hb0 n N : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 16 ≤ w)
    (hn0 : m0 (fp + (dst + 1)) = n) (hn : Fits w n) (hN1 : 1 ≤ N)
    (hN0 : n / 128 ^ (N - 1) < 128) (hNS : ∀ i, i + 1 < N → 128 ≤ n / 128 ^ i)
    (hdst : fp + dst + 2 ≤ hb0) (hbh : hb0 ≤ hp) (hfit : Fits w (hp + vExtra N)) :
    BlockExitsTouched (spec := spec) w M p oF 56 (ProPre fp hp m0 q0 f0)
      (fun _ => hp + vExtra N) := by
  intro T c0 c' hpc0 hP0 hc'
  set t0 := c0.time
  obtain ⟨_, hDet⟩ := varFin_det (spec := spec) (M := M) dst oF hblk fp hp hb0 n N m0 q0 f0
    hw hn0 hn hN1 hN0 hNS hdst hbh hfit
  have hOpen := hblk.left
  have hCnt : BlockAt p (oF + 9) (cntLoop (oF + 9)) := hblk.right.left
  have hAlloc : BlockAt p (oF + 13) (allocCode w) := by simpa [cntLoop, cbodyCode, Nat.add_assoc] using hblk.right.right.left
  have hEmit : BlockAt p (oF + 25) (emitLoop (oF + 25)) := by simpa [cntLoop, cbodyCode, allocCode, Nat.add_assoc] using hblk.right.right.right.left
  have hClose : BlockAt p (oF + 53) (closeCode dst) := by
    simpa [cntLoop, cbodyCode, allocCode, emitLoop, ebodyCode, fieldCode, wrCode, advCode, Nat.add_assoc] using hblk.right.right.right.right
  let PreCnt (c : RAMCfg numRegs) : Prop :=
    t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xB = 1
  have s1 : MonoPT (spec := spec) w M p oF 9 (fun c => c = c0)
      (fun c c1 => PreCnt c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (openCode dst) hOpen rfl fun c _ hEq _ => by
      subst hEq; have hF := hP0.2.1; have hH := hP0.2.2.1
      have hBle := bStream_mono hp 0 t0 c (execs (openCode dst) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨by rw [execs_time]; omega, by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (openCode dst) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [openCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hF]; omega).len_eq rfl
  let CSpec : CfgSpec numRegs :=
    { fReg := regFp, hReg := regHp, wReg := xW, dReg := xD, pReg := xP,
      useH := false, useP := false, keep := fun i => decide (i = regFp ∨ i = regHp ∨ i = xB),
      allowFRd := fun _ => false, allowFWr := fun _ => false }
  have s2 : MonoInv (spec := spec) w M p (oF + 9) 4 PreCnt (B16 hp t0) :=
    (cfgCheck_mono CSpec (cntLoop 0) fp 0 0 hp 0 0 t0 (fun _ => False) m0 (B16 hp t0)
      (by simpa [cntLoop, cbodyCode, shiftCode_cons, shiftCode_append, shiftInstr] using hCnt)
      rfl (by decide) (Nat.zero_le _) (bStream_mono hp 0 t0) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) (fun _ _ h => h) (fun h => by cases h)
      (fun _ h => by rcases h with h | h <;> cases h) (fun h => by cases h)
      (fun c _ => by dsimp only [CSpec, B16, BStream]; omega) (fun h => by cases h)).mono
      (fun _ _ ⟨ht, hF, _, _⟩ => ⟨ht, hF, (fun h => by cases h), (fun h => by cases h),
        (fun _ h => by cases h), (fun _ h => by cases h), fun _ h => h.elim⟩)
      (fun _ _ _ hI _ ⟨hC, _, hk, _, _, hB⟩ =>
        ⟨⟨hC.1, hC.2.1, (hk regHp (by decide)).trans hI.2.2.1, (hk xB (by decide)).trans hI.2.2.2⟩, hB⟩)
      (fun _ _ _ _ _ _ => le_rfl)
  let ESpec : CfgSpec numRegs :=
    { fReg := regFp, hReg := regHp, wReg := xW, dReg := xD, pReg := xP,
      useH := false, useP := true, rateP := 9, maxS := 1, keep := fun i => decide (i = regFp),
      allowFRd := fun _ => false, allowFWr := fun _ => false }
  have s4 : MonoPT (spec := spec) w M p (oF + 25) 28
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs xW = w ∧
        c.data.regs xD = hp + 1 ∧ c.data.regs xP ≤ 9 * (c.time - t0))
      (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs regFp = fp) ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (cfgCheck_mono ESpec (emitLoop 0) fp 0 0 hp (hp + 1) 0 t0 (fun _ => False) m0 (B16 hp t0)
      (by simpa [emitLoop, ebodyCode, shiftCode_cons, shiftCode_append, shiftInstr,
        shiftCode_of_simple (oF + 25) fieldCode rfl, shiftCode_of_simple (oF + 25) wrCode rfl,
        shiftCode_of_simple (oF + 25) advCode rfl] using hEmit)
      rfl (by decide) (Nat.zero_le _) (bStream_mono hp 0 t0) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun h => by cases h) (fun _ _ h => h) (fun _ _ _ h => h)
      (fun _ h => by rcases h with h | h <;> cases h) (fun h => by cases h)
      (fun c _ => by dsimp only [ESpec, B16, BStream]; omega) (fun _ c _ => bStream_lt (k := 0) hw c)).mono
      (fun _ _ ⟨ht, hF, hW, hD, hP⟩ =>
        ⟨ht, hF, (fun h => by cases h), (fun _ => ⟨hW, hD, by simpa using hP⟩),
         (fun _ h => by cases h), (fun _ h => by cases h), fun _ h => h.elim⟩)
      (fun _ _ _ _ _ ⟨hC, _, _, _, _, hB⟩ => ⟨⟨hC.1, hC.2.1⟩, hB⟩) (fun _ _ _ _ _ _ => le_rfl)
  have s3' : MonoPT (spec := spec) w M p (oF + 13) 12 PreCnt
      (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs regFp = fp ∧ c1.data.regs xW = w ∧
        c1.data.regs xD = hp + 1 ∧ c1.data.regs xP ≤ 9 * (c1.time - t0)) ∧ B16 hp t0 c ≤ B16 hp t0 c1)
      (B16 hp t0) :=
    (MonoPT.simple (allocCode w) hAlloc rfl fun c _ ⟨ht, hF, hH, hB1⟩ _ => by
      have hBle := bStream_mono hp 0 t0 c (execs (allocCode w) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨by rw [execs_time]; omega, by simp +decide [allocCode, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [allocCode, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [allocCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH, hB1],
        by simp +decide [allocCode, execs_cons, execs_nil, exec, set_regs]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (allocCode w) c); have hB1' : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [allocCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hH, hB1]
      exact ⟨by omega, by omega⟩).len_eq rfl
  have s5 : MonoPT (spec := spec) w M p (oF + 53) 3
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp)
      (fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (closeCode dst) hClose (closeCode_isSimpleAll dst) fun c _ ⟨_, hF⟩ _ =>
      ⟨bStream_mono hp 0 t0 _ _ (by simp only [execs_time]; omega),
       closeCode_instrsTouchedBelow (by rw [hF]; dsimp only [B16, BStream]; omega)⟩).len_eq rfl
  have hMono := (MonoPT.seq (sSeq (sSeq (sSeq s1 s2) s3') s4) s5 (by omega)
    (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ ProPre fp hp m0 q0 f0 c)
    (B0 := fun _ => hp + vExtra N)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [t0, B16, BStream, vExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

end VarintSection

section VarintOKT

variable {S : Sig} {O : Ops S}

private theorem repr_cast_nat_var {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} (h : ta = .nat) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ (x = castNat h v ∧ Fits w (castNat h v)) := by cases h; rfl

theorem gen_varint_OKT {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (hw : 16 ≤ w) (o : O.Op) (sp : VarSpec enc o) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeVar w ga la) (la + 56) (opReq ra)
      (fun ρ => Xa ρ + vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) (Expr.op o a) := by
  refine GenOKT.of_genOK (gen_varint hw o sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => varFin w dst oF) 56
    (fun ρ => vExtra (sp.len (castNat sp.hdom (a.eval ρ)))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨hx, hfn⟩ := (repr_cast_nat_var sp.hdom (a.eval ρ) _).mp hR
  obtain ⟨h1, h2, h3⟩ := sp.facts (castNat sp.hdom (a.eval ρ))
  exact varFin_exitsTouched (spec := spec) dst (oP + la) hblk
    (c.data.regs regFp) (c.data.regs regHp) hb (castNat sp.hdom (a.eval ρ))
    (sp.len (castNat sp.hdom (a.eval ρ))) c.data.mem c.queries (c.data.regs xF)
    hw hx hfn h1 h2 h3 (by omega) hbh hfit T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

theorem varOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : VarSpec enc o) : InlineOp.OKT w enc B (varOp w sp) :=
  fun _ _ a ga la ra Xa hA => gen_varint_OKT hw o sp a ga la ra Xa hA

theorem atomicVarintTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicVarintTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicVarintTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact varOp_OKT w B hw _

end VarintOKT

/-! ## 2. `Templates.WrapWhisper` & `InlineWrapWhisper` -/

section WrapWhisperSection

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem wrapFin_exitsTouched (dst o C : Nat) (c8 : BitVec 8)
    (hb : BlockAt p o (wrapFin w C c8 dst o))
    (fp hp hb0 v : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (xs : List (BitVec 8))
    (hw : 16 ≤ w) (hv : m0 (fp + (dst + 1)) = v)
    (hblob : BlobAt w m0 hb0 hp v (BitCodec.encode xs))
    (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfL : Fits w (9 * xs.length + 10)) (hfC : Fits w C)
    (hfh : Fits w (hp + (9 * xs.length + 9) / w + 1 + 1)) :
    BlockExitsTouched (spec := spec) w M p o 85 (ProPre fp hp m0 q0 f0)
      (fun _ => hp + bx xs.length) := by
  intro T c0 c' hpc0 hP0 hc'
  set t0 := c0.time
  obtain ⟨_, _, hvh⟩ := blob_facts (by omega) hblob
  have hz := Nat.zero_le (9 * xs.length / w)
  obtain ⟨_, hDet⟩ := wrap_det (spec := spec) (M := M) dst o C c8 hb fp hp hb0 v m0 q0 f0 xs
    hw hv hblob hdst hhb hfL hfC hfh
  have hbP : BlockAt p o (proWrap dst C) := hb.left.left.left
  have hbS : BlockAt p (o + 19) (setupCode w) := hb.left.left.right
  have hbM : BlockAt p (o + 32) (midWrap c8 (o + 32)) := by
    simpa [proWrap, ldArg, setupCode, Nat.add_assoc] using hb.left.right
  have hbT : BlockAt p (o + 37) (tailCode (o + 37) dst) := by
    simpa [proWrap, ldArg, setupCode, midWrap, iteCode, litCode, Nat.add_assoc] using hb.right
  have sP : MonoPT (spec := spec) w M p o 19 (fun c => c = c0)
      (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs xA = v + 1 ∧ c1.data.regs xS = 0 ∧ ∀ y < hp, c1.data.mem y = m0 y) ∧
        B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (proWrap dst C) hbP rfl fun c _ hEq _ => by
      subst hEq; have hF := hP0.2.1; have hH := hP0.2.2.1; have hm := hP0.2.2.2.1
      have hBle := bStream_mono hp 0 t0 c (execs (proWrap dst C) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨by rw [execs_time]; omega, by simp +decide [proWrap, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [proWrap, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [proWrap, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm, hv],
        by simp +decide [proWrap, ldArg, execs_cons, execs_nil, exec, set_regs],
        fun y _ => by rw [execs_noStore (proWrap dst C) c rfl, hm]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (proWrap dst C) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [proWrap, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hm, hv]
      exact ⟨by omega, by omega⟩).len_eq rfl
  let MInv (c : RAMCfg numRegs) : Prop :=
    WInv w fp hp t0 m0 c ∧ c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)
  have sS : MonoPT (spec := spec) w M p (o + 19) 13
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = v + 1 ∧ c.data.regs xS = 0 ∧ ∀ y < hp, c.data.mem y = m0 y)
      (fun c c1 => (MInv c1 ∧ t0 + 1 ≤ c1.time) ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (sSetupCode (k := 0) (k0 := 0) (s := Fin.elim0) hbS).mono
      (fun _ _ ⟨ht, hF, hH, _, _, hm⟩ => ⟨ht, hF, hH, fun a ha => by rw [hm a (by omega), mscrK_lt (by omega)]⟩)
      (fun _ _ _ ⟨ht, _, _, hA, hS, _⟩ _ ⟨hW, hA', hS', _, ht13, hB⟩ =>
        ⟨⟨⟨hW, by rw [hA', hA]; omega, by rw [hS', hS]; omega⟩, by omega⟩, hB⟩)
      (fun _ _ _ _ _ _ => le_rfl)
  have sM : MonoInv (spec := spec) w M p (o + 32) 5 (fun c => MInv c ∧ t0 + 1 ≤ c.time) (B16 hp t0) :=
    MonoInv.iteCodeLe hbM (le := 3) (lt := 0) rfl rfl
      (fun _ pc' ⟨⟨hW, hA, hS⟩, ht1⟩ => ⟨⟨sInv_goto pc' hW, hA, by simp only [goto]; omega⟩, by simp only [goto]; omega⟩)
      (bStream_goto hp 0 t0)
      (fun hbL => MonoInv.simple (litCode (1 + 2 * c8.toNat)) hbL rfl rfl fun c _ ⟨⟨hW, hA, hS⟩, ht1⟩ _ => by
        have htm : (execs (litCode (1 + 2 * c8.toNat)) c).time = c.time + 3 := rfl
        have hBle := bStream_mono hp 0 t0 c (execs (litCode (1 + 2 * c8.toNat)) c) (by omega)
        have hpr := execs_preserves (fun i : Fin numRegs =>
          decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xA ∨ i = xS)) (litCode (1 + 2 * c8.toNat)) c rfl
        refine ⟨⟨⟨⟨by have := hW.1; omega, (hpr regFp (by decide)).trans hW.2.1,
          (hpr regHp (by decide)).trans hW.2.2.1, (hpr xW (by decide)).trans hW.2.2.2.1,
          (hpr xD (by decide)).trans hW.2.2.2.2.1,
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs]; omega,
          fun y hy => by
            simp +decide only [litCode, execs_cons, execs_nil, exec, set_regs, set_mem,
              Function.update_apply, ite_false, hW.2.2.2.2.1]
            rw [ite_eq_right (by omega)]; exact hW.2.2.2.2.2.2.1 y hy,
          fun j => j.elim0⟩,
          by rw [hpr xA (by decide)]; exact hA,
          by rw [hpr xS (by decide), htm]; omega⟩, by omega⟩, hBle, ?_⟩
        set B1 := B16 hp t0 (execs (litCode (1 + 2 * c8.toNat)) c)
        have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
        simp +decide only [litCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          Function.update_apply, ite_false, true_and, and_true, hW.2.2.2.2.1]; omega)
      (fun _ => (MonoPT.nil _ _ _).mono (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨hEq, h⟩ => by subst hEq; exact ⟨h, le_rfl⟩) (fun _ _ _ _ _ _ => le_rfl))
  have sC := (sCopyLoop (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0) hw hbT.left).mono
    (Pre' := fun c => MInv c ∧ t0 + 1 ≤ c.time) (fun _ _ h => h.1) (fun _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ => le_rfl)
  have sF := (sFinCode (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 0) (t0 := t0) dst (by omega)
    (by simpa [copyLoop_length] using hbT.right)).mono
    (Pre' := MInv) (fun _ _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
  have hMono := (MonoPT.seq (sSeq (sSeq (sSeq sP sS) sM) sC) sF (by omega)
    (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ ProPre fp hp m0 q0 f0 c)
    (B0 := fun _ => hp + bx xs.length)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [t0, B16, BStream, bx] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

end WrapWhisperSection

section WrapWhisperOKT

variable {S : Sig} {O : Ops S}

private theorem repr_cast_base_wrap {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base} (h : ta = .base b) (v : ta.denote)
    (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      (0 < x ∧ Fits w (enc b (castDomBase h v)).length ∧
        BlobAt w mem hb hp x (enc b (castDomBase h v))) := by cases h; rfl

theorem gen_wrap_OKT {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {Γ : List (Ty S)} (hw : 16 ≤ w) (sp : WrapSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeWrap w sp.k sp.c8 ga la) (la + 85) (opReq ra)
      (fun ρ => Xa ρ + bx (sp.bl (castDomBase sp.hdom (a.eval ρ))).length) (Expr.op o a) := by
  refine GenOKT.of_genOK (gen_wrap hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => wrapFin w (capK w sp.k) sp.c8 dst oF) 85
    (fun ρ => bx (sp.bl (castDomBase sp.hdom (a.eval ρ))).length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨_, _, hblob⟩ := (repr_cast_base_wrap sp.hdom (a.eval ρ) _).mp hR
  rw [sp.enc_eq] at hblob
  set xs := sp.bl (castDomBase sp.hdom (a.eval ρ))
  have hd := Nat.div_le_self (9 * xs.length + 9) w
  exact wrapFin_exitsTouched (spec := spec) dst (oP + la) (capK w sp.k) sp.c8 hblk
    (c.data.regs regFp) (c.data.regs regHp) hb (c.data.mem (c.data.regs regFp + (dst + 1)))
    c.data.mem c.queries (c.data.regs xF) xs hw rfl hblob (by omega) hbh
    (fits_mono hfit (by unfold bx; omega)) fits_capK (fits_mono hfit (by unfold bx; omega))
    T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

theorem wrapOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : WrapSpec enc o) : InlineOp.OKT w enc B (wrapOp w sp) :=
  fun _ _ a ga la ra Xa hA => gen_wrap_OKT hw sp a ga la ra Xa hA

theorem atomicWrapWhisperTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWrapWhisperTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicWrapWhisperTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact wrapOp_OKT w B hw _

end WrapWhisperOKT

/-! ## 3. `Templates.SpqrAssemble` & `InlineSpqrAssemble` -/

section SpqrSection

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem spqrFin_exitsTouched (dst o : Nat) (hb : BlockAt p o (spqrFin w dst o))
    (fp hp hb0 v v2 pEp pIdx pSfx : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (ep : BitVec 64) (idx : BitVec 32) (sfx : List (BitVec 8)) (hw : 64 ≤ w)
    (hv : m0 (fp + (dst + 1)) = v) (hv2 : m0 (v + 1) = v2)
    (hpEp : m0 v = pEp) (hpIdx : m0 v2 = pIdx) (hpSfx : m0 (v2 + 1) = pSfx)
    (hvp : v + 2 ≤ hp) (hv2p : v2 + 2 ≤ hp) (hEpP : pEp + 2 ≤ hp) (hIdxP : pIdx + 2 ≤ hp)
    (hrEp : ep.toNat = m0 (pEp + 1) % 2 ^ 64) (hrIdx : idx.toNat = m0 (pIdx + 1) % 2 ^ 32)
    (hbSfx : BlobAt w m0 hb0 hp pSfx (BitCodec.encode sfx))
    (hdst : fp + (dst + 1) < hb0) (hhb : hb0 ≤ hp)
    (hfSfx : Fits w (9 * sfx.length + 1)) (hfit : Fits w (hp + spqrExtra)) :
    BlockExitsTouched (spec := spec) w M p o 111 (ProPre fp hp m0 q0 f0)
      (fun _ => hp + spqrExtra) := by
  intro T c0 c' hpc0 hP0 hc'
  set t0 := c0.time
  have hw16 : 16 ≤ w := by omega
  obtain ⟨_, _, hsfxH⟩ := blob_facts (by omega) hbSfx
  have hzSfx := Nat.zero_le (9 * sfx.length / w)
  obtain ⟨hN1, hb1, h10, h1S⟩ := encodeVarintLoop_facts ep
  obtain ⟨hN2, hb2, h20, h2S⟩ := encodeVarintLoop_u32_facts idx
  obtain ⟨_, hDet⟩ := spqr_det (spec := spec) (M := M) dst o hb fp hp hb0 v v2 pEp pIdx pSfx
    m0 q0 f0 ep idx (encodeVarintLoop MAX_VARINT_BYTES_LEN ep)
    (encodeVarintLoop MAX_VARINT_BYTES_LEN (idx.zeroExtend 64)) sfx hw
    hv hv2 hpEp hpIdx hpSfx hvp hv2p hEpP hIdxP hrEp hrIdx hbSfx hdst hhb hfSfx hfit
    hN1 hb1 h10 h1S hN2 hb2 h20 h2S
  have hbP1 : BlockAt p o (spqrPro1 dst) := hb.left.left.left
  have hbP2 : BlockAt p (o + 22) (spqrPro2 w) := by simpa [spqrPro1, ldArg] using hb.left.left.right
  have hbL : BlockAt p (o + 41) (spqrLoop (o + 41)) := by simpa [spqrPro, spqrPro1, ldArg, spqrPro2] using hb.left.right
  have hbC : BlockAt p (o + 102) (spqrClose dst) := by
    simpa [spqrPro, spqrPro1, ldArg, spqrPro2, spqrLoop, spqrBody, dispIte, iteCode, sfxArm, rdCode,
      varArm, varPre, varMid, lastIte, p0End, p1End, varPost, wrTail, wrCode, wrStep, Nat.add_assoc] using hb.right
  let SpTail (c : RAMCfg numRegs) : Prop :=
    (c.data.regs xF = 0 → c.data.regs xA = pSfx + 1 ∧ c.data.regs xS ≤ 9 * (c.time - t0)) ∧
    (c.data.regs xF ≠ 0 → c.data.regs xS = pSfx + 1)
  let PreWr (c : RAMCfg numRegs) : Prop := WInv w fp hp t0 m0 c ∧ SpTail c
  let SpInv (c : RAMCfg numRegs) : Prop := PreWr c ∧ c.data.regs u4 = 0
  have preWr_goto : ∀ c pc', PreWr c → PreWr (goto c pc') := fun c pc' ⟨hW, h0, hne⟩ =>
    ⟨sInv_goto pc' hW, fun hf => ⟨(h0 hf).1, by have := (h0 hf).2; simp only [goto]; omega⟩, hne⟩
  have spInv_goto : ∀ c pc', SpInv c → SpInv (goto c pc') := fun c pc' ⟨hP, hu4⟩ => ⟨preWr_goto c pc' hP, hu4⟩
  have sP1 : MonoPT (spec := spec) w M p o 22 (fun c => c = c0)
      (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs regFp = fp ∧ c1.data.regs regHp = hp ∧
        c1.data.regs u1 = v2 + 1 ∧ c1.data.regs u5 = 1 ∧ c1.data.regs xF ≠ 0 ∧ c1.data.mem = m0) ∧
        B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (spqrPro1 dst) hbP1 rfl fun c _ hEq _ => by
      subst hEq; have hF := hP0.2.1; have hH := hP0.2.2.1; have hm := hP0.2.2.2.1
      have hBle := bStream_mono hp 0 t0 c (execs (spqrPro1 dst) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨by rw [execs_time]; omega, by simp +decide [spqrPro1, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [spqrPro1, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [spqrPro1, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm, hv, hv2],
        by simp +decide [spqrPro1, ldArg, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [spqrPro1, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs],
        by rw [execs_noStore (spqrPro1 dst) c rfl, hm]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (spqrPro1 dst) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [spqrPro1, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hm, hv, hv2, hpEp, hpIdx]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩).len_eq rfl
  have sP2 : MonoPT (spec := spec) w M p (o + 22) 19
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs u1 = v2 + 1 ∧ c.data.regs u5 = 1 ∧ c.data.regs xF ≠ 0 ∧ c.data.mem = m0)
      (fun c c1 => SpInv c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (spqrPro2 w) hbP2 rfl fun c _ ⟨ht, hF, hH, hu1, hu5, hxf, hm⟩ _ => by
      have hBle := bStream_mono hp 0 t0 c (execs (spqrPro2 w) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨⟨⟨by rw [execs_time]; omega, by simp +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [spqrPro2, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH, hu5],
        by simp +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs]; omega,
        fun y hy => by
          simp +decide only [spqrPro2, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            set_mem, Function.update_apply, ite_true, ite_false, hH, hu5, hm]
          rw [ite_eq_right (by omega)],
        fun j => j.elim0⟩,
        fun h0 => absurd (by simpa +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs] using h0) hxf,
        fun _ => by simp +decide [spqrPro2, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hu1, hu5, hm, hpSfx]⟩,
        by simp +decide [spqrPro2, execs_cons, execs_nil, exec, set_regs]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (spqrPro2 w) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [spqrPro2, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, true_and, and_true,
        hH, hu1, hu5, hm, hpSfx]
      exact ⟨by omega, by omega, by omega⟩).len_eq rfl
  have sLoop : MonoInv (spec := spec) w M p (o + 41) 61 SpInv (B16 hp t0) :=
    MonoInv.rawWhileLe hbL (lb := 59) rfl rfl spInv_goto (bStream_goto hp 0 t0) fun hbB => by
      obtain ⟨hbD, hbW⟩ := blockAt_split_wp 40 hbB (by simp [dispIte, iteCode, sfxArm, varArm, varPre, varMid, lastIte, p0End, p1End, varPost])
      have sSfx : MonoPT (spec := spec) w M p (o + 41 + 1 + 1) 21
          (fun c => SpInv c ∧ condHolds c (.lt u4 xF) = false)
          (fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
        (sPres (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
          (P := fun c => SpTail c ∧ c.data.regs u4 = 0 ∧ condHolds c (.lt u4 xF) = false) (Q := SpTail)
          sfxArm (blockAt_iteCode_parts hbD).2.1 rfl rfl rfl rfl
          (fun c hW ⟨⟨h0, _⟩, hu4, hcnd⟩ => by
            have hxf0 : c.data.regs xF = 0 := by simp [condHolds, hu4] at hcnd; omega
            obtain ⟨hA, hS⟩ := h0 hxf0
            have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xA ∨ i = xS ∨ i = xF)) rdCode c rfl
            have heq : execs sfxArm c = execs [.const u5 9, .bin .add xS xS u5] (execs rdCode c) := execs_append rdCode _ c
            have htm : (execs sfxArm c).time = c.time + 21 := rfl
            have ht := hW.1
            exact ⟨fun _ => ⟨by rw [heq]; simp +decide [execs_cons, execs_nil, exec, set_regs, hkp xA (by decide), hA],
              by rw [htm, heq]; simp +decide [execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hkp xS (by decide)]; omega⟩,
              fun hne => absurd (by rw [heq]; simp +decide [execs_cons, execs_nil, exec, set_regs, hkp xF (by decide), hxf0]) hne⟩)
          (fun c hW ⟨⟨h0, _⟩, hu4, hcnd⟩ => by
            have hxf0 : c.data.regs xF = 0 := by simp [condHolds, hu4] at hcnd; omega
            obtain ⟨hA, hS⟩ := h0 hxf0
            have hlen : sfxArm.length = 21 := rfl
            have ht := hW.1
            unfold sfxArm; rw [instrsTouchedBelow_append]
            refine ⟨(rdCode_tch (B0 := B16 hp t0 (execs sfxArm c)) (c := c) (by
              rw [hW.2.2.2.1, hA]; have := Nat.div_le_div_left hw16 (by omega : 0 < 16) (a := c.data.regs xS)
              dsimp only [B16, BStream]; rw [execs_time, hlen]; omega)).1, noMemSimpleAll_instrsTouchedBelow _ rfl _⟩)).mono
          (fun _ _ ⟨⟨⟨hW, hT⟩, hu4⟩, hcnd⟩ => ⟨hW, hT, hu4, hcnd⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
      have sVar : MonoPT (spec := spec) w M p (o + 41 + 1 + 21 + 2) 17
          (fun c => SpInv c ∧ condHolds c (.lt u4 xF) = true)
          (fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) := by
        have hbV : BlockAt p (o + 65) (varArm (o + 65)) := by
          simpa [dispIte, sfxArm, rdCode, Nat.add_assoc] using (blockAt_iteCode_parts hbD).2.2.2
        obtain ⟨hbV0, hbVp⟩ := blockAt_split_wp 15 hbV (by simp [varPre, varMid, iteCode, lastIte, p0End, p1End])
        obtain ⟨hbV1, hbVm⟩ := blockAt_split_wp 4 hbV0 rfl
        have hPre := (sPres (spec := spec) (w := w) (M := M) (len := 4) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
          (P := fun c => SpTail c ∧ c.data.regs u4 = 0 ∧ condHolds c (.lt u4 xF) = true)
          (Q := fun c => c.data.regs xS = pSfx + 1 ∧ c.data.regs xF ≠ 0 ∧ c.data.regs u5 = 1)
          varPre hbV1 rfl rfl rfl rfl
          (fun c _ ⟨⟨_, hne⟩, hu4, hcnd⟩ =>
            have hxfne : c.data.regs xF ≠ 0 := by simp [condHolds, hu4] at hcnd; omega
            ⟨by simp +decide [varPre, execs_cons, execs_nil, exec, set_regs, hne hxfne],
             by simp +decide [varPre, execs_cons, execs_nil, exec, set_regs]; exact hxfne,
             by simp +decide [varPre, execs_cons, execs_nil, exec, set_regs]⟩)
          (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)).mono
          (Pre' := fun c => SpInv c ∧ condHolds c (.lt u4 xF) = true)
          (fun _ _ ⟨⟨⟨hW, hT⟩, hu4⟩, hcnd⟩ => ⟨hW, hT, hu4, hcnd⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
        have hbVm' : BlockAt p (o + 69) (varMid (o + 69)) := by simpa [Nat.add_assoc] using hbVm
        have hMid : MonoPT (spec := spec) w M p (o + 69) 11
            (fun c => WInv w fp hp t0 m0 c ∧ c.data.regs xS = pSfx + 1 ∧ c.data.regs xF ≠ 0 ∧ c.data.regs u5 = 1)
            (fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
          MonoPT.iteLe (le := 1) (lt := 8) (Post := fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1)
            (.eq xA u4) (blockAt_iteCode_parts hbVm').1
            (by simpa [varMid, lastIte, iteCode, p0End, p1End] using (blockAt_iteCode_parts hbVm').2.2.1)
            (fun _ pc' ⟨hW, hS, hF, hu5⟩ => ⟨sInv_goto pc' hW, hS, hF, hu5⟩)
            (fun _ _ _ pc₂ ⟨hP, hB⟩ => ⟨preWr_goto _ pc₂ hP, le_trans (bStream_goto hp 0 t0 _ _) (le_trans hB (bStream_goto hp 0 t0 _ _))⟩)
            (fun _ _ _ ⟨hP, hB⟩ => ⟨hP, le_trans (bStream_goto hp 0 t0 _ _) hB⟩) (bStream_goto hp 0 t0)
            ((sPres (spec := spec) (w := w) (M := M) (len := 1) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
              (P := fun c => c.data.regs xS = pSfx + 1 ∧ c.data.regs xF ≠ 0) (Q := SpTail)
              [.bin .add u3 u3 u1] (blockAt_iteCode_parts hbVm').2.1 rfl rfl rfl rfl
              (fun _ _ ⟨hS, hxf⟩ =>
                ⟨fun h0 => absurd (by simpa +decide [execs_cons, execs_nil, exec, set_regs] using h0) hxf,
                 fun _ => by simp +decide [execs_cons, execs_nil, exec, set_regs, hS]⟩)
              (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)).mono
              (fun _ _ ⟨⟨hW, hS, hxf, _⟩, _⟩ => ⟨hW, hS, hxf⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
            (by
              have hbL' : BlockAt p (o + 69 + 1 + 2) (lastIte (o + 69 + 1 + 2)) := by
                simpa [varMid, Nat.add_assoc] using (blockAt_iteCode_parts hbVm').2.2.2
              exact MonoPT.iteLe (le := 3) (lt := 3) (Post := fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1)
                (.eq xF u5) (by simpa [p0End] using (blockAt_iteCode_parts hbL').1)
                (by simpa [p0End, p1End] using (blockAt_iteCode_parts hbL').2.2.1)
                (fun _ pc' ⟨⟨hW, hS, hxf, hu5⟩, hcnd⟩ => ⟨⟨sInv_goto pc' hW, hS, hxf, hu5⟩, hcnd⟩)
                (fun _ _ _ pc₂ ⟨hP, hB⟩ => ⟨preWr_goto _ pc₂ hP, le_trans (bStream_goto hp 0 t0 _ _) (le_trans hB (bStream_goto hp 0 t0 _ _))⟩)
                (fun _ _ _ ⟨hP, hB⟩ => ⟨hP, le_trans (bStream_goto hp 0 t0 _ _) hB⟩) (bStream_goto hp 0 t0)
                ((sPres (spec := spec) (w := w) (M := M) (len := 3) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
                  (P := fun c => c.data.regs xS = pSfx + 1 ∧ c.data.regs u5 = 1) (Q := SpTail)
                  p0End (blockAt_iteCode_parts hbL').2.1 rfl rfl rfl rfl
                  (fun _ _ ⟨hS, hu5⟩ =>
                    ⟨fun h0 => by simp +decide [p0End, execs_cons, execs_nil, exec, set_regs, hu5] at h0,
                     fun _ => by simp +decide [p0End, execs_cons, execs_nil, exec, set_regs, hS]⟩)
                  (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)).mono
                  (fun _ _ ⟨⟨⟨hW, hS, _, hu5⟩, _⟩, _⟩ => ⟨hW, hS, hu5⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
                ((sPres (spec := spec) (w := w) (M := M) (len := 3) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
                  (P := fun c => c.data.regs xS = pSfx + 1) (Q := SpTail)
                  p1End (by simpa [lastIte, p0End, Nat.add_assoc] using (blockAt_iteCode_parts hbL').2.2.2) rfl rfl rfl rfl
                  (fun _ _ hS =>
                    ⟨fun _ => ⟨by simp +decide [p1End, execs_cons, execs_nil, exec, set_regs, hS],
                      by simp +decide [p1End, execs_cons, execs_nil, exec, set_regs]⟩,
                     fun hne => absurd (by simp +decide [p1End, execs_cons, execs_nil, exec, set_regs]) hne⟩)
                  (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)).mono
                  (fun _ _ ⟨⟨⟨hW, hS, _, _⟩, _⟩, _⟩ => ⟨hW, hS⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)))
        have hPost := sPres (spec := spec) (w := w) (M := M) (len := 2) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0) (P := SpTail) (Q := SpTail)
          varPost (by simpa [Nat.add_assoc] using hbVp) rfl rfl rfl rfl
          (fun c _ ⟨h0, hne⟩ =>
            have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xA ∨ i = xS ∨ i = xF)) varPost c rfl
            ⟨fun hf => have hf' := (hkp xF (by decide)).symm.trans hf;
              ⟨(hkp xA (by decide)).trans (h0 hf').1, by rw [hkp xS (by decide), execs_time]; have := (h0 hf').2; omega⟩,
             fun hf => (hkp xS (by decide)).trans (hne (by rwa [← hkp xF (by decide)]))⟩)
          (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
        exact sSeqL (sSeq hPre hMid (by omega)) hPost (by omega) rfl
      have sDisp : MonoPT (spec := spec) w M p (o + 41 + 1) 40 SpInv
          (fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
        MonoPT.iteLe (Post := fun c c1 => PreWr c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1)
          (.lt u4 xF) (blockAt_iteCode_parts hbD).1 (blockAt_iteCode_parts hbD).2.2.1
          spInv_goto
          (fun _ _ _ pc₂ ⟨hP, hB⟩ => ⟨preWr_goto _ pc₂ hP, le_trans (bStream_goto hp 0 t0 _ _) (le_trans hB (bStream_goto hp 0 t0 _ _))⟩)
          (fun _ _ _ ⟨hP, hB⟩ => ⟨hP, le_trans (bStream_goto hp 0 t0 _ _) hB⟩) (bStream_goto hp 0 t0)
          sSfx sVar
      have hbW' : BlockAt p (o + 41 + 1 + 40) (wrCode ++ wrStep) := hbW
      obtain ⟨hbWr, hbWs⟩ := blockAt_split_wp 14 hbW' rfl
      have sWr : MonoInv (spec := spec) w M p (o + 41 + 1 + 40) 14 PreWr (B16 hp t0) :=
        (sCfg0Keep_mono (k := 0) (k0 := 0) (s := Fin.elim0) (fun i => decide (i = xA ∨ i = xS ∨ i = xF)) wrCode hw16
          (by rwa [shiftCode_of_simple _ _ rfl]) rfl (by decide)).mono
          (fun _ _ h => h.1)
          (fun _ _ _ ⟨_, h0, hne⟩ _ ⟨hW', htm, hk, hB⟩ =>
            ⟨⟨hW', fun hf => have hf' := (hk xF (by decide)).symm.trans hf;
                ⟨(hk xA (by decide)).trans (h0 hf').1, by rw [hk xS (by decide)]; have := (h0 hf').2; omega⟩,
              fun hf => (hk xS (by decide)).trans (hne (by rwa [← hk xF (by decide)]))⟩, hB⟩)
          (fun _ _ _ _ _ _ => le_rfl)
      have sWs : MonoPT (spec := spec) w M p (o + 41 + 1 + 40 + 14) 5 PreWr
          (fun c c1 => SpInv c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
        (MonoPT.simple wrStep hbWs rfl fun c _ ⟨hW, h0, hne⟩ _ => by
          have htm : (execs wrStep c).time = c.time + 5 := rfl
          have ht := hW.1; have hP := hW.2.2.2.2.2.1
          have hpr := execs_preserves (fun i : Fin numRegs =>
            decide (i = regFp ∨ i = regHp ∨ i = xW ∨ i = xD ∨ i = xA ∨ i = xS ∨ i = xF)) wrStep c rfl
          refine ⟨⟨⟨⟨⟨by omega, (hpr regFp (by decide)).trans hW.2.1,
            (hpr regHp (by decide)).trans hW.2.2.1, (hpr xW (by decide)).trans hW.2.2.2.1,
            (hpr xD (by decide)).trans hW.2.2.2.2.1,
            by rw [htm]; simp +decide [wrStep, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs]; omega,
            fun y hy => by rw [execs_noStore wrStep c rfl]; exact hW.2.2.2.2.2.2.1 y hy,
            fun j => j.elim0⟩,
            fun hf => have hf' := (hpr xF (by decide)).symm.trans hf;
              ⟨(hpr xA (by decide)).trans (h0 hf').1, by rw [hpr xS (by decide), htm]; have := (h0 hf').2; omega⟩,
            fun hf => (hpr xS (by decide)).trans (hne (by rwa [← hpr xF (by decide)]))⟩,
            by simp +decide [wrStep, execs_cons, execs_nil, exec, set_regs]⟩,
            bStream_mono hp 0 t0 _ _ (by omega)⟩, noMemSimpleAll_instrsTouchedBelow _ rfl c⟩).len_eq rfl
      exact sSeqL (sSeq sDisp sWr) sWs
  have sClose : MonoPT (spec := spec) w M p (o + 102) 9 SpInv
      (fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (spqrClose dst) hbC rfl fun c _ ⟨⟨hW, _⟩, _⟩ _ => by
      have hBle := bStream_mono hp 0 t0 c (execs (spqrClose dst) c) (by rw [execs_time]; omega)
      set B1 := B16 hp t0 (execs (spqrClose dst) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      refine ⟨hBle, ?_⟩
      simp +decide only [spqrClose, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hW.2.1, hW.2.2.1]
      exact ⟨by omega, by omega⟩).len_eq rfl
  have hMono := (MonoPT.seq (sSeq (sSeq sP1 sP2) sLoop) sClose (by omega)
    (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ ProPre fp hp m0 q0 f0 c)
    (B0 := fun _ => hp + spqrExtra)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [t0, B16, BStream, spqrExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

end SpqrSection

section SpqrOKT

variable {S : Sig} {O : Ops S}

private theorem repr_cast_b3_spqr {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ b₃ : S.Base}
    (h : ta = .prod (.base b₁) (.prod (.base b₂) (.base b₃))) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔
      Repr w enc hb hp mem (.prod (.base b₁) (.prod (.base b₂) (.base b₃))) (castB3 h v) x := by
  cases h; rfl

theorem gen_spqr_OKT {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} {Γ : List (Ty S)} (hw : 64 ≤ w) (sp : SpqrSpec enc o)
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a) :
    GenOKT w M enc B (codeSpqr w ga la) (la + 111) (opReq ra)
      (fun ρ => Xa ρ + spqrExtra) (Expr.op o a) := by
  refine GenOKT.of_genOK (gen_spqr hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => spqrFin w dst oF) 111
    (fun _ => spqrExtra) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨-, -, hvp, hRepEp, -, -, hv2p, hRepIdx, -, hfSfx, hbSfx⟩ :=
    (repr_cast_b3_spqr sp.hdom (a.eval ρ) _).mp hR
  set u := castB3 sp.hdom (a.eval ρ)
  obtain ⟨hEpP, hrEp⟩ := blob_word (by decide) hw (sp.enc₁ u.1) hRepEp
  obtain ⟨hIdxP, hrIdx⟩ := blob_word (by decide) (by omega : 32 ≤ w) (sp.enc₂ u.2.1) hRepIdx
  rw [sp.enc₃ u.2.2, enc_len] at hfSfx; rw [sp.enc₃ u.2.2] at hbSfx
  exact spqrFin_exitsTouched (spec := spec) dst (oP + la) hblk
    (c.data.regs regFp) (c.data.regs regHp) hb
    (c.data.mem (c.data.regs regFp + (dst + 1)))
    (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1))
    (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))))
    (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)))
    (c.data.mem (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1) + 1))
    c.data.mem c.queries (c.data.regs xF) (sp.epOf u.1) (sp.idxOf u.2.1) (sp.sfxOf u.2.2) hw
    rfl rfl rfl rfl rfl hvp hv2p hEpP hIdxP hrEp hrIdx hbSfx (by omega) hbh hfSfx hfit
    T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

theorem spqrOp_OKT (w B : Nat) (hw : 64 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : SpqrSpec enc o) : InlineOp.OKT w enc B (spqrOp w sp) :=
  fun _ _ a ga la ra Xa hA => gen_spqr_OKT hw sp a ga la ra Xa hA

theorem atomicSpqrAssembleTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrAssembleTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicSpqrAssembleTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact spqrOp_OKT w B hw _

end SpqrOKT

/-! ## 4. `Templates.WrapPreKey` & `InlineWrapPreKey` -/

section WrapPreKeySection

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem wrapPreKeyFin_exitsTouched (C dst o : Nat)
    (hb : BlockAt p o (wrapPreKeyFin w C dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (regId spkId pqspkId : Nat) (opkId? : Option Nat)
    (ik ek kem inner : List (BitVec 8)) (hw : 64 ≤ w)
    (L : PreKeyLayout w fp hp hb0 dst m0 regId spkId pqspkId opkId? ik ek kem inner)
    (hfC : Fits w C) (hfit : Fits w (hp + wrapPreKeyExtra inner.length))
    (hreg : regId < 2 ^ 32) (hspk : spkId < 2 ^ 32) (hpq : pqspkId < 2 ^ 32)
    (hopk : ∀ u, opkId? = some u → u < 2 ^ 32) :
    BlockExitsTouched (spec := spec) w M p o 1060 (ProPre fp hp m0 q0 f0)
      (fun _ => hp + wrapPreKeyExtra inner.length) := by
  intro T c0 c' hpc0 hP0 hc'
  set t0 := c0.time
  have hw16 : 16 ≤ w := by omega
  have hw0 : 0 < w := by omega
  obtain ⟨_, hDet⟩ := wrapPreKey_det (spec := spec) (M := M) C dst o hb fp hp hb0 m0 q0 f0
    regId spkId pqspkId opkId? ik ek kem inner varint (varint inner.length) (varint regId)
    (varint spkId) (varint pqspkId) hw L hfC hfit
    (fun u hu => ⟨(prost_varint_facts u).1, prost_varint_len_u32 (hopk u hu)⟩)
    (prost_varint_facts inner.length)
    ⟨(prost_varint_facts regId).1, prost_varint_len_u32 hreg⟩
    ⟨(prost_varint_facts spkId).1, prost_varint_len_u32 hspk⟩
    ⟨(prost_varint_facts pqspkId).1, prost_varint_len_u32 hpq⟩
  have hst : fp + (dst + 1) < hp := by have := L.hdst; have := L.hhb; omega
  have hv1 : ptrV m0 fp dst + 1 < hp := L.hv; have hq1 : ptrQ m0 fp dst + 1 < hp := L.hq
  have hh0 : ptrH0 m0 fp dst + 1 < hp := L.hh0; have hh1 : ptrH1 m0 fp dst + 1 < hp := L.hh1
  have hh2 : ptrH2 m0 fp dst + 1 < hp := L.hh2; have hh3 : ptrH3 m0 fp dst + 1 < hp := L.hh3
  have hh4 : ptrH4 m0 fp dst + 1 < hp := L.hh4
  have hIn_lt : ptrInner m0 fp dst < hp := by obtain ⟨_, _, h⟩ := blob_facts hw0 L.bInner; have := Nat.zero_le (9 * inner.length / w); omega
  have hEk_lt : ptrEk m0 fp dst < hp := by obtain ⟨_, _, h⟩ := blob_facts hw0 L.bEk; have := Nat.zero_le (9 * ek.length / w); omega
  have hIk_lt : ptrIk m0 fp dst < hp := by obtain ⟨_, _, h⟩ := blob_facts hw0 L.bIk; have := Nat.zero_le (9 * ik.length / w); omega
  have hKem_lt : ptrKem m0 fp dst < hp := by obtain ⟨_, _, h⟩ := blob_facts hw0 L.bKem; have := Nat.zero_le (9 * kem.length / w); omega
  dsimp only [ptrV, ptrQ, ptrH0, ptrH1, ptrH2, ptrH3, ptrH4, ptrInner, ptrEk, ptrIk, ptrKem] at hv1 hq1 hh0 hh1 hh2 hh3 hh4 hIn_lt hEk_lt hIk_lt hKem_lt
  obtain ⟨hbG, hbI⟩ := blockAt_split_wp 11 hb rfl
  let PreNE (c : RAMCfg numRegs) : Prop :=
    t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ ∀ y < hp, c.data.mem y = m0 y
  have sGuard : MonoPT (spec := spec) w M p o 11 (fun c => c = c0)
      (fun c c1 => PreNE c1 ∧ B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
    (MonoPT.simple (guardPre dst) hbG rfl fun c _ hEq _ => by
      subst hEq; have hF := hP0.2.1; have hH := hP0.2.2.1; have hm := hP0.2.2.2.1
      have hBle := bStream_mono hp 0 t0 c (execs (guardPre dst) c) (by rw [execs_time]; omega)
      refine ⟨⟨⟨by rw [execs_time]; omega, by simp +decide [guardPre, ldArg, step1, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [guardPre, ldArg, step1, execs_cons, execs_nil, exec, set_regs, hH],
        fun y _ => by rw [execs_noStore (guardPre dst) c rfl, hm]⟩, hBle⟩, ?_⟩
      set B1 := B16 hp t0 (execs (guardPre dst) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
      simp +decide only [guardPre, ldArg, step1, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hm]
      exact ⟨by omega, by omega, by omega, by omega⟩).len_eq rfl
  have sIte : MonoPT (spec := spec) w M p (o + 11) 1049 PreNE
      (fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) := by
    obtain ⟨hbr, hbNE, hj, hbEmp⟩ := blockAt_iteCode_parts hbI
    have hNE : MonoPT (spec := spec) w M p (o + 11 + 1) 1038 PreNE
        (fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) := by
      have hbNE' : BlockAt p (o + 12) (nonEmptyPreKey w C dst (o + 12)) := by simpa [Nat.add_assoc] using hbNE
      dsimp only [nonEmptyPreKey] at hbNE'
      obtain ⟨h9, hb10⟩ := blockAt_split_wp 1011 hbNE' (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length, segRegId_length, segSpk_length, segPqspk_length, segKemCt_length])
      obtain ⟨h8, hb9⟩ := blockAt_split_wp 815 h9 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length, segRegId_length, segSpk_length, segPqspk_length])
      obtain ⟨h7, hb8⟩ := blockAt_split_wp 732 h8 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length, segRegId_length, segSpk_length])
      obtain ⟨h6, hb7⟩ := blockAt_split_wp 655 h7 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length, segRegId_length])
      obtain ⟨h5, hb6⟩ := blockAt_split_wp 588 h6 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length, segInner_length])
      obtain ⟨h4, hb5⟩ := blockAt_split_wp 465 h5 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length, segIk_length])
      obtain ⟨h3, hb4⟩ := blockAt_split_wp 307 h4 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length, segEk_length])
      obtain ⟨h2, hb3⟩ := blockAt_split_wp 146 h3 (by simp only [List.length_append, openOut_length, emit2_length, segOpk_length])
      obtain ⟨h1, hb2⟩ := blockAt_split_wp 62 h2 (by simp only [List.length_append, openOut_length, emit2_length])
      obtain ⟨hb0, hb1⟩ := blockAt_split_wp 14 h1 (openOut_length w)
      have s0 : SPT (spec := spec) w M p hp 0 t0 (o + 12) 14 PreNE (WInv w fp hp t0 m0) := by
        obtain ⟨h0a, h0b⟩ := blockAt_split_wp 1 hb0 rfl
        have sa : MonoInv (spec := spec) w M p (o + 12) 1 PreNE (B16 hp t0) :=
          MonoInv.simple [.const u3 0] h0a rfl rfl fun c _ ⟨ht, hF, hH, hm⟩ _ =>
            ⟨⟨by simp; omega, by simp +decide [execs_cons, execs_nil, exec, set_regs, hF],
              by simp +decide [execs_cons, execs_nil, exec, set_regs, hH], hm⟩,
             bStream_mono hp 0 t0 _ _ (by simp), noMemSimpleAll_instrsTouchedBelow _ rfl c⟩
        exact sSeqL sa ((sSetupCode (k := 0) (k0 := 0) (s := Fin.elim0) h0b).mono
          (fun _ _ ⟨ht, hF, hH, hm⟩ => ⟨ht, hF, hH, fun a ha => by rw [hm a (by omega), mscrK_lt (by omega)]⟩)
          (fun _ _ _ _ _ h => ⟨h.1, h.2.2.2.2.2⟩) (fun _ _ _ _ _ _ => le_rfl))
      have s1 := sEmit2 (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0) 3#8 0x44#8 hw16 (by simpa [Nat.add_assoc] using hb1)
      have s2 : SPT (spec := spec) w M p hp 0 t0 (o + 74) 84 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segOpk] at hb2; obtain ⟨hbW, hbIt⟩ := blockAt_split_wp 18 hb2 (walkOpkOpt_length dst)
        have hbW' : BlockAt p (o + 74) ((ldArg dst ++ walkSeq [true, false, true, true, true, false]) ++ [.const u4 0]) := by
          simpa only [walkOpkOpt, walkSeq, List.append_assoc, List.append_nil, Nat.add_assoc] using hbW
        obtain ⟨hbWa, hbWb⟩ := blockAt_split_wp 17 hbW' rfl
        have sw := sSeq (sWalk (spec := spec) (w := w) (M := M) (k := 0) (k0 := 0) (s := Fin.elim0) 17 dst [true, false, true, true, true, false] hst
            ⟨hv1, by omega, hh0, hh1, hh2, by omega, trivial⟩ hbWa)
          (sPres (spec := spec) (w := w) (M := M) (len := 1) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0)
            (P := fun c => c.data.regs u1 = ptrOpkOpt m0 fp dst)
            (Q := fun c => c.data.regs u1 = ptrOpkOpt m0 fp dst ∧ c.data.regs u4 = 0)
            [.const u4 0] hbWb rfl rfl rfl rfl
            (fun _ _ hu1 => ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1],
              by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
            (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c))
        have sit : SPT (spec := spec) w M p hp 0 t0 (o + 92) 66
            (fun c => WInv w fp hp t0 m0 c ∧ c.data.regs u1 = ptrOpkOpt m0 fp dst ∧ c.data.regs u4 = 0)
            (WInv w fp hp t0 m0) :=
          sWhenNe (by simpa only [Nat.add_assoc] using hbIt) (someOpkArm_length (o + 93))
            (fun _ pc' ⟨hW, h1, h4⟩ => ⟨sInv_goto pc' hW, h1, h4⟩)
            (fun _ pc' hW => sInv_goto pc' hW) (fun _ h _ => h.1) fun hbS => by
              intro T1 c1 c2 hpc1 ⟨⟨hW, hu1, hu4⟩, hne⟩ hc2
              have hne' : ptrOpkOpt m0 fp dst ≠ 0 := by rwa [hu1, hu4] at hne
              cases hOpt : opkId? with
              | none => exact absurd (L.opkNone hOpt) hne'
              | some u =>
                obtain ⟨_, hCell, hpId, _⟩ := L.opkSome u hOpt
                dsimp only [someOpkArm] at hbS
                obtain ⟨hbSa, hbEV⟩ := blockAt_split_wp 32 hbS (by simp [step0_length, maskLoad32_length, emit1_length])
                obtain ⟨hbSb, hbE1⟩ := blockAt_split_wp 8 hbSa rfl
                obtain ⟨hbS0, hbM⟩ := blockAt_split_wp 1 hbSb rfl
                exact (sSeqL (sSeq (sSeq (sStep0 hCell hbS0) (sMask32 hpId hbM)) (sEmit1 0x08#8 hw16 hbE1))
                  (sEmitVar hw16 (by simpa [Nat.add_assoc] using hbEV)) rfl rfl)
                  T1 c1 c2 hpc1 ⟨hW, hu1⟩ hc2
        exact sSeqL sw sit
      have s3 : SPT (spec := spec) w M p hp 0 t0 (o + 158) 161 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segEk] at hb3; obtain ⟨hb3a, hbCP⟩ := blockAt_split_wp 83 hb3 (by simp [emit3_length, walkEk_length])
        obtain ⟨hbE3, hbW⟩ := blockAt_split_wp 72 hb3a (emit3_length _ _ _)
        exact sSeqL (sSeq (sEmit3 0x12#8 0x21#8 0x05#8 hw16 hbE3)
          (sWalk 11 dst [true, false, true, false] hst ⟨hv1, by omega, hh0, by omega, trivial⟩
            (by simpa [walkEk, walkSeq, List.append_assoc, Nat.add_assoc] using hbW)))
          (sCopyPad 32 1 hw16 hEk_lt (by simpa [Nat.add_assoc] using hbCP))
      have s4 : SPT (spec := spec) w M p hp 0 t0 (o + 319) 158 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segIk] at hb4; obtain ⟨hb4a, hbCP⟩ := blockAt_split_wp 80 hb4 (by simp [emit3_length, walkIk_length])
        obtain ⟨hbE3, hbW⟩ := blockAt_split_wp 72 hb4a (emit3_length _ _ _)
        exact sSeqL (sSeq (sEmit3 0x1a#8 0x21#8 0x05#8 hw16 hbE3)
          (sWalk 8 dst [true, false, false] hst ⟨hv1, by omega, by omega, trivial⟩
            (by simpa [walkIk, walkSeq, List.append_assoc, Nat.add_assoc] using hbW)))
          (sCopyPad 32 1 hw16 hIk_lt (by simpa [Nat.add_assoc] using hbCP))
      have s5 : SPT (spec := spec) w M p hp 0 t0 (o + 477) 123 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segInner] at hb5
        obtain ⟨hb5d, hbCA⟩ := blockAt_split_wp 79 hb5 (by simp [emit1_length, walkInner_length, lenBlob_length, emitVar_length])
        obtain ⟨hb5c, hbW2⟩ := blockAt_split_wp 70 hb5d (by simp [emit1_length, walkInner_length, lenBlob_length, emitVar_length])
        obtain ⟨hb5b, hbEV⟩ := blockAt_split_wp 38 hb5c (by simp [emit1_length, walkInner_length, lenBlob_length])
        obtain ⟨hbE1, hbWL⟩ := blockAt_split_wp 24 hb5b (emit1_length _)
        obtain ⟨hbW1, hbLB⟩ := blockAt_split_wp 9 hbWL (walkInner_length dst)
        exact sSeqL (sSeq (sSeq (sSeq (sEmit1 0x22#8 hw16 hbE1)
          (sSeq (sWalk 9 dst [true, true] hst ⟨hv1, hq1, trivial⟩ (by simpa [walkInner, walkSeq, List.append_assoc, Nat.add_assoc] using hbW1))
            (sLenBlob hIn_lt (by simpa [Nat.add_assoc] using hbLB))))
          (sEmitVar hw16 (by simpa [Nat.add_assoc] using hbEV)))
          (sWalk 9 dst [true, true] hst ⟨hv1, hq1, trivial⟩ (by simpa [walkInner, walkSeq, List.append_assoc, Nat.add_assoc] using hbW2)))
          (sCopyAll hw16 hIn_lt (by simpa [Nat.add_assoc] using hbCA))
      have s6 : SPT (spec := spec) w M p hp 0 t0 (o + 600) 67 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segRegId] at hb6; obtain ⟨hb6a, hbEV⟩ := blockAt_split_wp 35 hb6 (by simp [emit1_length, walkRegId_length])
        obtain ⟨hbE1, hbW⟩ := blockAt_split_wp 24 hb6a (emit1_length _)
        dsimp only [walkRegId] at hbW; obtain ⟨hbW0, hbM⟩ := blockAt_split_wp 4 hbW rfl
        exact sSeqL (sSeq (sEmit1 0x28#8 hw16 hbE1)
          (sSeq (sWalk 4 dst [false] hst ⟨by omega, trivial⟩ (by simpa [walkSeq, List.append_assoc, Nat.add_assoc] using hbW0))
            (sMask32 L.pReg (by simpa [Nat.add_assoc] using hbM))))
          (sEmitVar hw16 (by simpa [Nat.add_assoc] using hbEV))
      have s7 : SPT (spec := spec) w M p hp 0 t0 (o + 667) 77 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segSpk] at hb7; obtain ⟨hb7a, hbEV⟩ := blockAt_split_wp 45 hb7 (by simp [emit1_length, walkSpk_length])
        obtain ⟨hbE1, hbW⟩ := blockAt_split_wp 24 hb7a (emit1_length _)
        dsimp only [walkSpk] at hbW; obtain ⟨hbW0, hbM⟩ := blockAt_split_wp 14 hbW rfl
        exact sSeqL (sSeq (sEmit1 0x30#8 hw16 hbE1)
          (sSeq (sWalk 14 dst [true, false, true, true, false] hst ⟨hv1, by omega, hh0, hh1, by omega, trivial⟩
            (by simpa [walkSeq, List.append_assoc, Nat.add_assoc] using hbW0))
            (sMask32 L.pSpk (by simpa [Nat.add_assoc] using hbM))))
          (sEmitVar hw16 (by simpa [Nat.add_assoc] using hbEV))
      have s8 : SPT (spec := spec) w M p hp 0 t0 (o + 744) 83 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segPqspk] at hb8; obtain ⟨hb8a, hbEV⟩ := blockAt_split_wp 51 hb8 (by simp [emit1_length, walkPqspk_length])
        obtain ⟨hbE1, hbW⟩ := blockAt_split_wp 24 hb8a (emit1_length _)
        dsimp only [walkPqspk] at hbW; obtain ⟨hbW0, hbM⟩ := blockAt_split_wp 20 hbW rfl
        exact sSeqL (sSeq (sEmit1 0x38#8 hw16 hbE1)
          (sSeq (sWalk 20 dst [true, false, true, true, true, true, false] hst
            ⟨hv1, by omega, hh0, hh1, hh2, hh3, by omega, trivial⟩
            (by simpa [walkSeq, List.append_assoc, Nat.add_assoc] using hbW0))
            (sMask32 L.pPqspk (by simpa [Nat.add_assoc] using hbM))))
          (sEmitVar hw16 (by simpa [Nat.add_assoc] using hbEV))
      have s9 : SPT (spec := spec) w M p hp 0 t0 (o + 827) 196 (WInv w fp hp t0 m0) (WInv w fp hp t0 m0) := by
        dsimp only [segKemCt] at hb9; obtain ⟨hb9a, hbCP⟩ := blockAt_split_wp 118 hb9 (by simp [emit4_length, walkKemCt_length])
        obtain ⟨hbE4, hbW⟩ := blockAt_split_wp 96 hb9a (emit4_length _ _ _ _)
        exact sSeqL (sSeq (sEmit4 0x42#8 0xa1#8 0x0c#8 0x08#8 hw16 hbE4)
          (sWalk 22 dst [true, false, true, true, true, true, true] hst
            ⟨hv1, by omega, hh0, hh1, hh2, hh3, hh4, trivial⟩
            (by simpa [walkKemCt, walkSeq, List.append_assoc, Nat.add_assoc] using hbW)))
          (sCopyPad 49 32 hw16 hKem_lt (by simpa [Nat.add_assoc] using hbCP))
      have s10 := sCloseClamp (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 0) (k0 := 0) (t0 := t0) (m0 := m0) (s := Fin.elim0) C dst hw16 (by omega) (by simpa [Nat.add_assoc] using hb10)
      exact (MonoPT.seq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq s0 s1) s2) s3) s4) s5) s6) s7) s8) s9) s10
        (by omega) (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
    have hEmp : MonoPT (spec := spec) w M p (o + 11 + 1038 + 2) 9 PreNE
        (fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1) (B16 hp t0) :=
      (MonoPT.simple (emptyPreKey dst) (by simpa [nonEmptyPreKey_length] using hbEmp) rfl fun c _ ⟨ht, hF, hH, _⟩ _ => by
        have hBle := bStream_mono hp 0 t0 c (execs (emptyPreKey dst) c) (by rw [execs_time]; omega)
        set B1 := B16 hp t0 (execs (emptyPreKey dst) c); have hB1 : hp + 3 ≤ B1 := by dsimp only [B1, B16, BStream]; omega
        refine ⟨hBle, ?_⟩
        simp +decide only [emptyPreKey, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hF, hH]
        exact ⟨by omega, by omega, by omega⟩).len_eq rfl
    exact (MonoPT.iteLe (Post := fun c c1 => B16 hp t0 c ≤ B16 hp t0 c1)
      (.eq u2 u5) (by simpa [nonEmptyPreKey_length] using hbr)
      (by simpa [nonEmptyPreKey_length, emptyPreKey_length] using hj)
      (fun _ pc' ⟨ht, hF, hH, hm⟩ => ⟨by simp only [goto]; omega, hF, hH, hm⟩)
      (fun _ _ _ _ hB => le_trans (bStream_goto hp 0 t0 _ _) (le_trans hB (bStream_goto hp 0 t0 _ _)))
      (fun _ _ _ hB => le_trans (bStream_goto hp 0 t0 _ _) hB) (bStream_goto hp 0 t0)
      (hNE.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))
      (hEmp.mono (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl))).len_eq rfl
  have hMono := (MonoPT.seq sGuard sIte (by omega) (fun _ _ _ _ _ h => h.1)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ ProPre fp hp m0 q0 f0 c)
    (B0 := fun _ => hp + wrapPreKeyExtra inner.length)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [t0, B16, BStream, wrapPreKeyExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

end WrapPreKeySection

section WrapPreKeyOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

private theorem extract_layout_okt {w fp hp hb : Nat} {m0 : Nat → Nat} {dst : Nat}
    (hw : 64 ≤ w) (hdst : fp + (dst + 1) < hb) (hhb : hb ≤ hp)
    (v : ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire).denote)
    (hR : Repr w (@sEnc (atomicSig ℓ Pt) _) hb hp m0
      ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire) v (m0 (fp + (dst + 1)))) :
    PreKeyLayout w fp hp hb dst m0
      v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
      (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2 := by
  obtain ⟨-, -, hv, rReg, -, -, hq,
    ⟨-, -, hh0, rIk, -, -, hh1, rEk, -, -, hh2, rSpk, -, -, hh3, rOpk, -, -, hh4, rPq, rKem⟩,
    rIn⟩ := hR
  have hw32 : 32 ≤ w := by omega
  obtain ⟨pReg, hrReg⟩ := blob_word (L := 32) (by decide) hw32 rfl rReg
  obtain ⟨pSpk, hrSpk⟩ := blob_word (L := 32) (by decide) hw32 rfl rSpk
  obtain ⟨pPq, hrPq⟩ := blob_word (L := 32) (by decide) hw32 rfl rPq
  obtain ⟨-, fIk, bIk⟩ := rIk
  have heIk : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 32) v.2.1.1) = BitCodec.encode (ofU8 v.2.1.1) := (encode_ofU8 _).symm
  rw [heIk] at fIk bIk; rw [enc_len] at fIk
  obtain ⟨-, fEk, bEk⟩ := rEk
  have heEk : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 32) v.2.1.2.1) = BitCodec.encode (ofU8 v.2.1.2.1) := (encode_ofU8 _).symm
  rw [heEk] at fEk bEk; rw [enc_len] at fEk
  obtain ⟨-, fKem, bKem⟩ := rKem
  have heKem : (@sEnc (atomicSig ℓ Pt) _ (.pbytes 1568) v.2.1.2.2.2.2.2) = BitCodec.encode (ofU8 v.2.1.2.2.2.2.2) := (encode_ofU8 _).symm
  rw [heKem] at fKem bKem; rw [enc_len] at fKem
  obtain ⟨-, fIn, bIn⟩ := rIn
  have heIn : (@sEnc (atomicSig ℓ Pt) _ (.bytes 32) v.2.2) = BitCodec.encode v.2.2 := rfl
  rw [heIn] at fIn bIn; rw [enc_len] at fIn
  refine ⟨hdst, hhb, hv, hq, hh0, hh1, hh2, hh3, hh4, pReg, hrReg, pSpk, hrSpk, pPq, hrPq,
    ?_, ?_, bIk, fIk, bEk, fEk, bKem, fKem, bIn, fIn⟩
  · intro hNone; cases hOpt : v.2.1.2.2.2.1 with
    | none => rw [hOpt] at rOpk; exact rOpk | some _ => simp [hOpt] at hNone
  · intro u hSome; cases hOpt : v.2.1.2.2.2.1 with
    | none => simp [hOpt] at hSome
    | some id =>
      simp only [hOpt, Option.map_some, Option.some.injEq] at hSome; subst hSome; rw [hOpt] at rOpk
      obtain ⟨hc0, _, hc1, rId⟩ := rOpk
      obtain ⟨pId, hrId⟩ := blob_word (L := 32) (by decide) hw32 rfl rId
      exact ⟨hc0, hc1, pId, hrId⟩

theorem gen_wrapPreKey_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty (atomicSig ℓ Pt))}
    (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.wrapPreKeyWire))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeWrapPreKey w ℓ ga la) (la + 1060) (opReq ra)
      (fun ρ => Xa ρ + wrapPreKeyExtra (a.eval ρ).2.2.length)
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) := by
  refine GenOKT.of_genOK (gen_wrapPreKey ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.wrapPreKeyWire a) a
    (fun _ dst oF => wrapPreKeyFin w (capK w (preKeyCap ℓ)) dst oF) 1060
    (fun ρ => wrapPreKeyExtra (a.eval ρ).2.2.length) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  set v := a.eval ρ
  exact wrapPreKeyFin_exitsTouched (spec := spec) (capK w (preKeyCap ℓ)) dst (oP + la) hblk
    (c.data.regs regFp) (c.data.regs regHp) hb c.data.mem c.queries (c.data.regs xF)
    v.1.toNat v.2.1.2.2.1.toNat v.2.1.2.2.2.2.1.toNat (v.2.1.2.2.2.1.map UInt32.toNat)
    (ofU8 v.2.1.1) (ofU8 v.2.1.2.1) (ofU8 v.2.1.2.2.2.2.2) v.2.2
    hw (extract_layout_okt ℓ Pt hw (by omega) hbh v hR) fits_capK hfit
    v.1.isLt v.2.1.2.2.1.toBitVec.isLt v.2.1.2.2.2.2.1.toBitVec.isLt
    (fun u hu => by cases hOpt : v.2.1.2.2.2.1 with | none => simp [hOpt] at hu | some id => simp [hOpt] at hu; subst hu; exact id.toBitVec.isLt)
    T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

theorem wrapPreKeyOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (wrapPreKeyOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_wrapPreKey_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicWrapPreKeyTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicWrapPreKeyTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicWrapPreKeyTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact wrapPreKeyOp_OKT ℓ Pt w B hw

end WrapPreKeyOKT

end Computational.Proofs.WordRAM.Compile.Touched.Inline.VarintAndWrap
