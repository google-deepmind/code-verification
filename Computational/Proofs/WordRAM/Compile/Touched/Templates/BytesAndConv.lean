/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ConvFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesFin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.CatLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.AppendLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesLt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesAppend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesLt  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for byte-slice & conversion templates (`BytesAndConv`)

Compact `AutoTouchedMacroMono` (`MonoPT` / `MonoInv` + `toExitsTouched_of_detB_time`) proofs for
`ConvFin`, `DeconvLoop`, `BytesOps`, `CatLoop`, `AppendLoop`, and `BytesLt`, plus shared
`BlockPostTouched` helpers for `Inline/*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits
  wordsFor unpackWords)
open _root_.ReductionDsl (Sig Ty Env Ops Expr AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_append execs_cons execs_nil
  execs_time)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb unpackWords_eq_iff_sb)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2 u3
  u4 u5 rdCode wrCode stepCode bodyCode copyLoop copyLoop_length fits_two_pow_le)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (setupCode finCode tailCode
  setupCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode step8Code cbodyCode convLoop)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (frameF frameF_length frameF_getElem
  openCode closeCode convFin convExtra div_lt_wordsFor convFin_det)
open Computational.Proofs.WordRAM.Compile.Templates.DeconvLoop (dfixCode dstepCode dbodyCode
  deconvLoop dB DeconvInv dbody_det deconvLoop_det dopenCode deconvFin encode_bytes_dB
  deconvFin_det)
open Computational.Proofs.WordRAM.Compile.Templates.FinVal (castDomBase)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (litCode ldArg proCons proTakeK proDrop
  proTake shape ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (consFin takeKFin takeFin dropFin
  blob_facts cons_det takeK_det take_det drop_det)
open Computational.Proofs.WordRAM.Compile.Templates.CatLoop (proCat2 catRe catLoop catFin2
  proCat2_length catRe_length cat2_det)
open Computational.Proofs.WordRAM.Compile.Templates.AppendLoop (proApp appRe appLoop appFin
  proApp_length appRe_length app2_det)
open Computational.Proofs.WordRAM.Compile.Templates.BytesLt (ltOpen selX midCode mskCode cmpCode
  stepS lbody ltLoop ltClose ltFin ltExtra ltFin_det)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (ConvSpec gen_conv convOp atomicConvTbl)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (DeconvSpec gen_deconv deconvOp
  atomicDeconvTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (bx castNB castBB ConsSpec TakeSpec
  DropSpec TakeNSpec CatSpec capK fits_capK codeDrop codeTakeN gen_cons gen_take gen_drop gen_takeN
  gen_cat consOp takeOp dropOp takeNOp catOp atomicBytesTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (ax AppendSpec gen_append appOp
  atomicBytesAppendTbl)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (ltX gen_bytesLt bytesLtOpI
  atomicBytesLtTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll InstrTouchedBelow
  InstrsTouchedBelow instrsTouchedBelow_append BlockTouched BlockExitsTouched blockTouched_of_det
  GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT TouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (BlockPostTouched
  simple_blockPostTouched blockAt_while_parts execs_preserves)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoInv
  MonoPT.len_eq MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.nil
  MonoPT.toExitsTouched_of_detB_time MonoInv.simple MonoInv.rawWhileLe MonoInv.rawWhileCondLe)
open Computational.Proofs.WordRAM.Compile.Touched.Templates.BitCopy (rdCode_instrsTouchedBelow
  wrCode_instrsTouchedBelow)

/-! ## 1. Low-level `isSimpleAll` / `InstrsTouchedBelow` / `*_tch` Lemmas -/

@[simp] theorem fixCode_isSimpleAll : isSimpleAll fixCode = true := rfl
@[simp] theorem step8Code_isSimpleAll : isSimpleAll step8Code = true := rfl
@[simp] theorem cbodyCode_isSimpleAll : isSimpleAll cbodyCode = true := rfl
@[simp] theorem closeCode_isSimpleAll (dst : Nat) : isSimpleAll (closeCode dst) = true := rfl
@[simp] theorem dfixCode_isSimpleAll : isSimpleAll dfixCode = true := rfl
@[simp] theorem dstepCode_isSimpleAll : isSimpleAll dstepCode = true := rfl
@[simp] theorem dbodyCode_isSimpleAll : isSimpleAll dbodyCode = true := rfl

@[simp] theorem fixCode_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B fixCode c := by simp +decide [fixCode, InstrsTouchedBelow, InstrTouchedBelow]

@[simp] theorem step8Code_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B step8Code c := by simp +decide [step8Code, InstrsTouchedBelow, InstrTouchedBelow]

@[simp] theorem dfixCode_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B dfixCode c := by simp +decide [dfixCode, InstrsTouchedBelow, InstrTouchedBelow]

@[simp] theorem dstepCode_instrsTouchedBelow (B : Nat) (c : RAMCfg numRegs) :
    InstrsTouchedBelow B dstepCode c := by simp +decide [dstepCode, InstrsTouchedBelow, InstrTouchedBelow]

theorem closeCode_instrsTouchedBelow {dst B : Nat} {c : RAMCfg numRegs}
    (hdst : c.data.regs regFp + dst < B) : InstrsTouchedBelow B (closeCode dst) c := by
  simp +decide only [closeCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
    set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true]; exact hdst

theorem closeCode_tch {B0 dst : Nat} {c : RAMCfg numRegs}
    (hdst : c.data.regs regFp + dst < B0) : InstrsTouchedBelow B0 (closeCode dst) c :=
  closeCode_instrsTouchedBelow hdst

private theorem regs_lt11_ne_u (i : Fin numRegs) (hi : i.val < 11) :
    i ≠ u1 ∧ i ≠ u2 ∧ i ≠ u3 ∧ i ≠ u4 ∧ i ≠ u5 :=
  ⟨fun h => by subst h; simp at hi, fun h => by subst h; simp at hi,
   fun h => by subst h; simp at hi, fun h => by subst h; simp at hi,
   fun h => by subst h; simp at hi⟩

theorem rdCode_tch {B0 : Nat} {c : RAMCfg numRegs}
    (ha : c.data.regs xA + c.data.regs xS / c.data.regs xW + 1 < B0) :
    InstrsTouchedBelow B0 rdCode c ∧ (execs rdCode c).data.mem = c.data.mem ∧
    ∀ i : Fin numRegs, i.val < 11 → (execs rdCode c).data.regs i = c.data.regs i := by
  refine ⟨rdCode_instrsTouchedBelow rfl rfl rfl ha,
    by simp only [rdCode, execs_cons, execs_nil, exec, set_mem], fun i hi => ?_⟩
  obtain ⟨h11, h12, h13, h14, h15⟩ := regs_lt11_ne_u i hi
  simp +decide only [rdCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
    h11, h12, h13, h14, h15, ite_false]

private theorem wrCode_tch {B0 : Nat} {c : RAMCfg numRegs}
    (hd : c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 < B0) :
    InstrsTouchedBelow B0 wrCode c ∧
    ∀ i : Fin numRegs, i.val < 11 → (execs wrCode c).data.regs i = c.data.regs i := by
  refine ⟨wrCode_instrsTouchedBelow rfl rfl rfl hd, fun i hi => ?_⟩
  obtain ⟨h11, h12, h13, h14, h15⟩ := regs_lt11_ne_u i hi
  simp +decide only [wrCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
    h11, h12, h13, h14, h15, ite_false]

private theorem wrCode_mem_lt {c : RAMCfg numRegs} {y : Nat} (hy : y < c.data.regs xD) :
    (execs wrCode c).data.mem y = c.data.mem y := by
  have hz := Nat.zero_le (c.data.regs xP / c.data.regs xW)
  have hne1 : y ≠ c.data.regs xD + c.data.regs xP / c.data.regs xW := by omega
  have hne2 : y ≠ c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 := by omega
  simp +decide only [wrCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
    Function.update_apply, ite_true, ite_false]
  rw [ite_eq_right hne2, ite_eq_right hne1]

theorem cbodyCode_instrsTouchedBelow {w a S d P B : Nat} {c : RAMCfg numRegs}
    (hW : c.data.regs xW = w) (hA : c.data.regs xA = a) (hS : c.data.regs xS = S)
    (hD : c.data.regs xD = d) (hP : c.data.regs xP = P)
    (ha : a + S / w + 1 < B) (hd : d + P / w + 1 < B) :
    InstrsTouchedBelow B cbodyCode c := by
  unfold cbodyCode; simp only [instrsTouchedBelow_append, execs_append]
  refine ⟨⟨⟨rdCode_instrsTouchedBelow hW hA hS ha, fixCode_instrsTouchedBelow B _⟩, ?_⟩,
    step8Code_instrsTouchedBelow B _⟩
  exact wrCode_instrsTouchedBelow
    (by simp +decide [rdCode, fixCode, execs_cons, execs_nil, exec, set_regs, hW])
    (by simp +decide [rdCode, fixCode, execs_cons, execs_nil, exec, set_regs, hD])
    (by simp +decide [rdCode, fixCode, execs_cons, execs_nil, exec, set_regs, hP]) hd

theorem dbodyCode_tch {B0 : Nat} {c : RAMCfg numRegs}
    (ha : c.data.regs xA + c.data.regs xS / c.data.regs xW + 1 < B0)
    (hd : c.data.regs xD + c.data.regs xP / c.data.regs xW + 1 < B0) :
    InstrsTouchedBelow B0 dbodyCode c := by
  unfold dbodyCode; simp only [instrsTouchedBelow_append, execs_append]
  refine ⟨⟨⟨rdCode_instrsTouchedBelow rfl rfl rfl ha, dfixCode_instrsTouchedBelow B0 _⟩, ?_⟩,
    dstepCode_instrsTouchedBelow B0 _⟩
  exact wrCode_instrsTouchedBelow
    (by simp +decide [rdCode, dfixCode, execs_cons, execs_nil, exec, set_regs])
    (by simp +decide [rdCode, dfixCode, execs_cons, execs_nil, exec, set_regs])
    (by simp +decide [rdCode, dfixCode, execs_cons, execs_nil, exec, set_regs]) hd

theorem blockPostTouched_of_det {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat}
    {M : RAMMacros} {p : RAMProgram r} {o len t : Nat} {Pre : RAMCfg r → Prop}
    {Q : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r} {B : RAMCfg r → Nat}
    (hD : DetB (spec := spec) w M p o len Pre g Q t)
    (hg : ∀ c, c.pc = o → Pre c → TouchedBelow (B c) c (g c)) :
    BlockPostTouched (spec := spec) w M p o len Pre Q B :=
  BlockPostTouched.of_detB hD (blockTouched_of_det hD hg)

theorem execs_data_queries_goto :
    ∀ (is : List (RAMInstr numRegs)) (c : RAMCfg numRegs) (pc' : Nat),
      (execs is (goto c pc')).data = (execs is c).data ∧
      (execs is (goto c pc')).queries = (execs is c).queries
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: is, c, pc' => by
    have h2 : exec i (goto c pc') = goto (exec i c) ((exec i (goto c pc')).pc) := by
      cases i <;> rfl
    rw [execs_cons, execs_cons, h2]; exact execs_data_queries_goto is (exec i c) _

/-! ## 2. Shared `BTime` Monotone-Ceiling Engine for All 9 Templates -/

section MonoEngine

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private def BTime (hp t0 : Nat) (c : RAMCfg numRegs) : Nat := hp + 2 + (c.time - t0) / 2

private theorem btime_goto (hp t0 : Nat) (c : RAMCfg numRegs) (pc' : Nat) :
    BTime hp t0 c ≤ BTime hp t0 (goto c pc') := by simp only [BTime, goto]; omega

private theorem div_add_le {a b w : Nat} (hw : 0 < w) : (a + b) / w ≤ a / w + b / w + 1 := by
  rw [Nat.add_div hw]; split_ifs <;> omega

private theorem src_lt_btime {w hp t0 a S0 S tm lb : Nat}
    (hw : 16 ≤ w) (ht : t0 ≤ tm) (ha : a + S0 / w ≤ hp) (hS : S ≤ S0 + (tm - t0)) (hlb : 16 ≤ lb) :
    a + S / w + 1 < hp + 2 + (tm + lb - t0) / 2 := by
  have h1 : S / w ≤ (S0 + (tm - t0)) / w := Nat.div_le_div_right hS
  have h2 := div_add_le (a := S0) (b := tm - t0) (w := w) (by omega)
  have h3 : (tm - t0) / w ≤ (tm - t0) / 16 := Nat.div_le_div_left hw (by omega)
  omega

private theorem dst_lt_btime {w hp t0 P tm lb : Nat}
    (hw : 16 ≤ w) (ht : t0 ≤ tm) (hP : P ≤ tm - t0) (hlb : 16 ≤ lb) :
    hp + 1 + P / w + 1 < hp + 2 + (tm + lb - t0) / 2 := by
  have h1 : P / w ≤ (tm - t0) / w := Nat.div_le_div_right hP
  have h2 : (tm - t0) / w ≤ (tm - t0) / 16 := Nat.div_le_div_left hw (by omega)
  omega

private theorem mseq {o o2 la lb : Nat} {P Q R : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hA : MonoPT (spec := spec) w M p o la P (fun c c' => Q c' ∧ B c ≤ B c') B)
    (hB : MonoPT (spec := spec) w M p o2 lb Q (fun c c' => R c' ∧ B c ≤ B c') B)
    (ho2 : o + la = o2 := by omega) :
    MonoPT (spec := spec) w M p o (la + lb) P (fun c c' => R c' ∧ B c ≤ B c') B :=
  MonoPT.seq hA hB ho2 (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h.2)
    (fun _ _ _ _ _ h1 h2 => ⟨h2.1, le_trans h1.2 h2.2⟩)

private def BSInv (w fp hp t0 : Nat) (c : RAMCfg numRegs) : Prop :=
  t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xA ≤ hp ∧ c.data.regs xD = hp + 1 ∧
  c.data.regs xS ≤ c.time - t0 ∧ c.data.regs xP ≤ c.time - t0 ∧ c.data.regs regFp = fp

private theorem bsInv_goto {w fp hp t0 : Nat} {c : RAMCfg numRegs} (pc' : Nat)
    (h : BSInv w fp hp t0 c) : BSInv w fp hp t0 (goto c pc') :=
  ⟨by have := h.1; simp only [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1,
   by have := h.2.2.2.2.1; simp only [goto]; omega,
   by have := h.2.2.2.2.2.1; simp only [goto]; omega, h.2.2.2.2.2.2⟩

private theorem convDeconvLoop_mono {fp hp t0 oL : Nat} (isDeconv : Bool) (hw : 16 ≤ w)
    (hb : BlockAt p oL (if isDeconv then deconvLoop oL else convLoop oL)) :
    MonoInv (spec := spec) w M p oL 44 (BSInv w fp hp t0) (BTime hp t0) := by
  cases isDeconv
  · exact MonoInv.rawWhileLe hb (lb := 42) rfl rfl (fun _ pc' h => bsInv_goto pc' h) (btime_goto hp t0) fun hbB =>
      MonoInv.simple cbodyCode hbB rfl rfl fun c _ ⟨ht, hW, hA, hD, hS, hP, hfp⟩ _ => by
        have htm : (execs cbodyCode c).time = c.time + 42 := execs_time _ _
        have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xW ∨ i = xA ∨ i = xD ∨ i = regFp)) cbodyCode c (by decide)
        have hkpS := execs_preserves (fun i : Fin numRegs => decide (i = xS ∨ i = xP)) (rdCode ++ fixCode ++ wrCode) c (by decide)
        have hSP : (execs cbodyCode c).data.regs xS = c.data.regs xS + 8 ∧ (execs cbodyCode c).data.regs xP = c.data.regs xP + 9 := by
          have heq : cbodyCode = (rdCode ++ fixCode ++ wrCode) ++ step8Code := rfl
          rw [heq, execs_append]
          constructor <;> (simp +decide only [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false]; rw [hkpS _ (by decide)])
        refine ⟨⟨by omega, (hkp xW (by decide)).trans hW, by rw [hkp xA (by decide)]; exact hA,
          (hkp xD (by decide)).trans hD, by rw [hSP.1, htm]; omega, by rw [hSP.2, htm]; omega,
          (hkp regFp (by decide)).trans hfp⟩, by simp only [BTime, htm]; omega,
          cbodyCode_instrsTouchedBelow hW rfl rfl hD rfl
            (by rw [BTime, htm]; exact src_lt_btime hw ht (by rw [Nat.zero_div]; exact hA) (by simpa using hS) (by omega))
            (by rw [BTime, htm]; exact dst_lt_btime hw ht hP (by omega))⟩
  · exact MonoInv.rawWhileLe hb (lb := 42) rfl rfl (fun _ pc' h => bsInv_goto pc' h) (btime_goto hp t0) fun hbB =>
      MonoInv.simple dbodyCode hbB rfl rfl fun c _ ⟨ht, hW, hA, hD, hS, hP, hfp⟩ _ => by
        have htm : (execs dbodyCode c).time = c.time + 42 := execs_time _ _
        have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xW ∨ i = xA ∨ i = xD ∨ i = regFp)) dbodyCode c (by decide)
        have hkp1 := execs_preserves (fun i : Fin numRegs => decide (i = xS)) rdCode c (by decide)
        have hkp2 := execs_preserves (fun i : Fin numRegs => decide (i = xS)) (wrCode ++ dstepCode) (execs dfixCode (execs rdCode c)) (by decide)
        have hkpP := execs_preserves (fun i : Fin numRegs => decide (i = xP)) (rdCode ++ dfixCode ++ wrCode) c (by decide)
        have hS' : (execs dbodyCode c).data.regs xS ≤ c.data.regs xS + 9 := by
          have h1 : execs dbodyCode c = execs (wrCode ++ dstepCode) (execs dfixCode (execs rdCode c)) := by
            simp only [dbodyCode, execs_append]
          rw [h1, hkp2 xS (by decide)]
          simp +decide only [dfixCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false]
          rw [hkp1 xS (by decide)]
          have : ((execs rdCode c).data.regs u3 &&& 1) ≤ 1 := by rw [Nat.and_one_is_mod]; omega
          omega
        have hP' : (execs dbodyCode c).data.regs xP = c.data.regs xP + 8 := by
          have heq : dbodyCode = (rdCode ++ dfixCode ++ wrCode) ++ dstepCode := rfl
          rw [heq, execs_append]
          simp +decide only [dstepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
            Function.update_apply, ite_true, ite_false]; rw [hkpP xP (by decide)]
        refine ⟨⟨by omega, (hkp xW (by decide)).trans hW, by rw [hkp xA (by decide)]; exact hA,
          (hkp xD (by decide)).trans hD, by rw [htm]; omega, by rw [hP', htm]; omega,
          (hkp regFp (by decide)).trans hfp⟩, by simp only [BTime, htm]; omega,
          dbodyCode_tch
            (by rw [hW, BTime, htm]; exact src_lt_btime hw ht (by rw [Nat.zero_div]; exact hA) (by simpa using hS) (by omega))
            (by rw [hW, hD, BTime, htm]; exact dst_lt_btime hw ht hP (by omega))⟩

private theorem convDeconv_exitsTouched {oF n hbase dst room : Nat} (isDeconv : Bool)
    (hroom : 2 ≤ room) (hw : 16 ≤ w)
    (hb : BlockAt p oF (if isDeconv then deconvFin w n dst oF else convFin w n dst oF))
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hDet : DetB (spec := spec) w M p oF 71 Pre g Post (convExtra n))
    (hPre : ∀ c, Pre c → c.data.regs regFp + dst + room ≤ hbase ∧ hbase ≤ c.data.regs regHp ∧
      c.data.mem (c.data.regs regFp + (dst + 1)) + 1 ≤ c.data.regs regHp) :
    BlockExitsTouched (spec := spec) w M p oF 71 Pre (fun c => c.data.regs regHp + convExtra n) := by
  intro T c0 c' hpc0 hP0 hc'
  obtain ⟨hdr, hbh, hxp⟩ := hPre c0 hP0
  set fp := c0.data.regs regFp; set hp := c0.data.regs regHp; set t0 := c0.time
  have hClose : ∀ (hbC : BlockAt p (oF + 24 + 44) (closeCode dst)),
      MonoPT (spec := spec) w M p (oF + 24 + 44) 3 (BSInv w fp hp t0)
        (fun c c1 => BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) := fun hbC =>
    (MonoPT.simple (closeCode dst) hbC rfl fun c _ hI _ =>
      ⟨by simp only [BTime, execs_time]; omega,
       closeCode_instrsTouchedBelow (by rw [hI.2.2.2.2.2.2, BTime, execs_time]; omega)⟩).len_eq rfl
  have hMono : MonoPT (spec := spec) w M p oF 71 (fun c => c = c0)
      (fun c c1 => BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) := by
    cases isDeconv
    · simp only [Bool.false_eq_true, ↓reduceIte, convFin] at hb
      have hbL : BlockAt p (oF + 24) (convLoop (oF + 24)) := hb.right.left
      have s1 : MonoPT (spec := spec) w M p oF 24 (fun c => c = c0)
          (fun c c1 => BSInv w fp hp t0 c1 ∧ BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) :=
        (MonoPT.simple (openCode w n dst) hb.left rfl fun c _ hEq _ => by
          subst hEq; have hF : c.data.regs regFp = fp := rfl; have hH : c.data.regs regHp = hp := rfl
          have htm : (execs (openCode w n dst) c).time = c.time + 24 := rfl
          have hfd : fp + dst + 1 = fp + (dst + 1) := by omega
          refine ⟨⟨⟨by omega, by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [openCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hF, hfd]; omega,
            by simp +decide [openCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH],
            by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [openCode, execs_cons, execs_nil, exec, set_regs, hF]⟩,
            by simp only [BTime, htm]; omega⟩, ?_⟩
          set B1 := BTime hp t0 (execs (openCode w n dst) c)
          have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
          simp +decide only [openCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hF, hH, hfd, true_and, and_true]
          exact ⟨by omega, by omega, by omega⟩).len_eq rfl
      exact (MonoPT.seq (mseq s1 (convDeconvLoop_mono false hw hbL)) (hClose hb.right.right) (by omega)
        (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
    · simp only [↓reduceIte, deconvFin] at hb
      have hbL : BlockAt p (oF + 24) (deconvLoop (oF + 24)) := hb.right.left
      have s1 : MonoPT (spec := spec) w M p oF 24 (fun c => c = c0)
          (fun c c1 => BSInv w fp hp t0 c1 ∧ BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) :=
        (MonoPT.simple (dopenCode w n dst) hb.left rfl fun c _ hEq _ => by
          subst hEq; have hF : c.data.regs regFp = fp := rfl; have hH : c.data.regs regHp = hp := rfl
          have htm : (execs (dopenCode w n dst) c).time = c.time + 24 := rfl
          have hfd : fp + dst + 1 = fp + (dst + 1) := by omega
          refine ⟨⟨⟨by omega, by simp +decide [dopenCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [dopenCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hF, hfd]; omega,
            by simp +decide [dopenCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH],
            by simp +decide [dopenCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [dopenCode, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [dopenCode, execs_cons, execs_nil, exec, set_regs, hF]⟩,
            by simp only [BTime, htm]; omega⟩, ?_⟩
          set B1 := BTime hp t0 (execs (dopenCode w n dst) c)
          have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
          simp +decide only [dopenCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
            set_regs, Function.update_apply, ite_true, ite_false, hF, hH, hfd, true_and, and_true]
          exact ⟨by omega, by omega, by omega⟩).len_eq rfl
      exact (MonoPT.seq (mseq s1 (convDeconvLoop_mono true hw hbL)) (hClose hb.right.right) (by omega)
        (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
        (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ Pre c)
    (B0 := fun c => c.data.regs regHp + convExtra n)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [hp, t0, BTime, convExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

private def CopyInv (w fp hp t0 a S0 xf : Nat) (m0 : Nat → Nat) (c : RAMCfg numRegs) : Prop :=
  t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD = hp + 1 ∧ c.data.regs regFp = fp ∧
  c.data.regs regHp = hp ∧ c.data.regs xA = a ∧ c.data.regs xS ≤ S0 + (c.time - t0) ∧
  c.data.regs xP ≤ c.time - t0 ∧ c.data.regs xF = xf ∧ ∀ y < hp, c.data.mem y = m0 y

private theorem copyInv_goto {w fp hp t0 a S0 xf : Nat} {m0 : Nat → Nat} {c : RAMCfg numRegs}
    (pc' : Nat) (h : CopyInv w fp hp t0 a S0 xf m0 c) : CopyInv w fp hp t0 a S0 xf m0 (goto c pc') :=
  ⟨by have := h.1; simp only [goto]; omega, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
   by have := h.2.2.2.2.2.2.1; simp only [goto]; omega,
   by have := h.2.2.2.2.2.2.2.1; simp only [goto]; omega, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private theorem copyLoop_mono {fp hp t0 a S0 xf oL : Nat} {m0 : Nat → Nat}
    (hw : 16 ≤ w) (ha : a + S0 / w + 1 ≤ hp) (hb : BlockAt p oL (copyLoop oL)) :
    MonoInv (spec := spec) w M p oL 38 (CopyInv w fp hp t0 a S0 xf m0) (BTime hp t0) :=
  MonoInv.rawWhileLe hb (lb := 36) rfl rfl (fun _ pc' h => copyInv_goto pc' h) (btime_goto hp t0) fun hbB =>
    MonoInv.simple bodyCode hbB rfl rfl fun c _ ⟨ht, hW, hD, hfp, hhp, hA, hS, hP, hxf, hm⟩ _ => by
      have htm : (execs bodyCode c).time = c.time + 36 := execs_time _ _
      have hR := rdCode_tch (B0 := BTime hp t0 (execs bodyCode c)) (c := c) (by
        rw [hW, hA, BTime, htm]; exact src_lt_btime hw ht (by omega) hS (by omega))
      set c1 := execs rdCode c
      have hW' := wrCode_tch (B0 := BTime hp t0 (execs bodyCode c)) (c := c1) (by
        rw [hR.2.2 xD (by decide), hR.2.2 xP (by decide), hR.2.2 xW (by decide), hD, hW, BTime, htm]
        exact dst_lt_btime hw ht hP (by omega))
      have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xW ∨ i = xD ∨ i = regFp ∨ i = regHp ∨ i = xA ∨ i = xF)) bodyCode c (by decide)
      have hSP : (execs bodyCode c).data.regs xS = c.data.regs xS + 9 ∧ (execs bodyCode c).data.regs xP = c.data.regs xP + 9 := by
        have hkp1 := execs_preserves (fun i : Fin numRegs => decide (i = xS ∨ i = xP)) (rdCode ++ wrCode) c (by decide)
        have heq : bodyCode = (rdCode ++ wrCode) ++ stepCode := rfl
        rw [heq, execs_append]
        constructor <;> (simp +decide only [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false]; rw [hkp1 _ (by decide)])
      have hM : ∀ y < hp, (execs bodyCode c).data.mem y = m0 y := fun y hy => by
        have hstepM : (execs stepCode (execs wrCode c1)).data.mem = (execs wrCode c1).data.mem := by
          simp only [stepCode, execs_cons, execs_nil, exec, set_mem]
        have hD1 : c1.data.regs xD = hp + 1 := (hR.2.2 xD (by decide)).trans hD
        simp only [bodyCode, execs_append]
        rw [hstepM, wrCode_mem_lt (by omega), hR.2.1]; exact hm y hy
      refine ⟨⟨by omega, (hkp xW (by decide)).trans hW, (hkp xD (by decide)).trans hD,
        (hkp regFp (by decide)).trans hfp, (hkp regHp (by decide)).trans hhp,
        (hkp xA (by decide)).trans hA, by rw [hSP.1, htm]; omega, by rw [hSP.2, htm]; omega,
        (hkp xF (by decide)).trans hxf, hM⟩, by simp only [BTime, htm]; omega,
        by unfold bodyCode; simp only [instrsTouchedBelow_append, execs_append]
           exact ⟨⟨hR.1, hW'.1⟩, by simp [stepCode, InstrsTouchedBelow, InstrTouchedBelow]⟩⟩

private theorem setupCode_mono {fp hp t0 a S0 xf o : Nat} {m0 : Nat → Nat}
    (hb : BlockAt p o (setupCode w)) :
    MonoPT (spec := spec) w M p o 13
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xA = a ∧ c.data.regs xS = S0 ∧ c.data.regs xF = xf ∧
        ∀ y < hp, c.data.mem y = m0 y)
      (fun c c' => (CopyInv w fp hp t0 a S0 xf m0 c' ∧ t0 + 13 ≤ c'.time ∧ c'.data.regs u1 = 1) ∧
        BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) :=
  (MonoPT.simple (setupCode w) hb rfl fun c _ ⟨ht, hfp, hhp, hA, hS, hxf, hm⟩ _ => by
    have htm : (execs (setupCode w) c).time = c.time + 13 := rfl
    refine ⟨⟨⟨⟨by omega,
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hhp],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hfp],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hhp],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hA],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hS],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
      by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hxf],
      fun y hy => by
        simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
          Function.update_apply, ite_true, ite_false, hhp]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm y hy⟩,
      by omega, by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs]⟩,
      by simp only [BTime, htm]; omega⟩, ?_⟩
    set B1 := BTime hp t0 (execs (setupCode w) c)
    have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
    simp +decide only [setupCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
      set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hhp]
    exact ⟨by omega, by omega⟩).len_eq rfl

private theorem finCode_mono {fp hp t0 dst o : Nat} (hd : fp + dst < hp)
    (hb : BlockAt p o (finCode dst)) :
    MonoPT (spec := spec) w M p o 10
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp)
      (fun c c' => BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) :=
  (MonoPT.simple (finCode dst) hb rfl fun c _ ⟨ht, hfp, hhp⟩ _ => by
    have htm : (execs (finCode dst) c).time = c.time + 10 := rfl
    exact ⟨by simp only [BTime, htm]; omega, by
      set B1 := BTime hp t0 (execs (finCode dst) c)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [finCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hfp, hhp]
      exact ⟨by omega, by omega⟩⟩).len_eq rfl

private theorem shape_mono {fp hp t0 a S0 xf dst o ml : Nat} {m0 : Nat → Nat}
    (pro : List (RAMInstr numRegs)) (mid : Nat → List (RAMInstr numRegs))
    (hw : 16 ≤ w) (hd : fp + dst < hp) (ha : a + S0 / w + 1 ≤ hp)
    (hml : (mid (o + pro.length + 13)).length = ml)
    (hb : BlockAt p o (shape w pro mid ml dst o)) {Pre : RAMCfg numRegs → Prop}
    (hpro : BlockAt p o pro → MonoPT (spec := spec) w M p o pro.length Pre
      (fun c c' => (t0 ≤ c'.time ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xA = a ∧ c'.data.regs xS = S0 ∧ c'.data.regs xF = xf ∧
        ∀ y < hp, c'.data.mem y = m0 y) ∧ BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0))
    (hmid : BlockAt p (o + pro.length + 13) (mid (o + pro.length + 13)) →
      MonoPT (spec := spec) w M p (o + pro.length + 13) ml
        (fun c => CopyInv w fp hp t0 a S0 xf m0 c ∧ t0 + 13 ≤ c.time ∧ c.data.regs u1 = 1)
        (fun c c' => CopyInv w fp hp t0 a S0 xf m0 c' ∧ BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0)) :
    MonoPT (spec := spec) w M p o (pro.length + 13 + ml + 48) Pre
      (fun c c' => BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) := by
  unfold shape at hb
  have hbS : BlockAt p (o + pro.length) (setupCode w) := hb.left.left.right
  have hbM : BlockAt p (o + pro.length + 13) (mid (o + pro.length + 13)) := by
    have h := hb.left.right; simp only [List.length_append, setupCode_length] at h; rwa [← Nat.add_assoc] at h
  have hbT : BlockAt p (o + pro.length + 13 + ml) (tailCode (o + pro.length + 13 + ml) dst) := by
    have e : (pro ++ setupCode w ++ mid (o + pro.length + 13)).length = pro.length + 13 + ml := by
      simp [setupCode_length, hml]; omega
    have h := hb.right; rwa [e, show o + (pro.length + 13 + ml) = o + pro.length + 13 + ml by omega] at h
  have s1 := mseq (hpro hb.left.left.left) (setupCode_mono hbS)
  have s2 := mseq s1 (hmid hbM) (by omega)
  have s3 := mseq s2 (copyLoop_mono hw ha hbT.left) (by omega)
  have s4 := MonoPT.seq s3 (finCode_mono hd hbT.right) (by simp only [copyLoop_length]; omega)
    (fun _ _ _ _ _ ⟨hC, _⟩ => ⟨hC.1, hC.2.2.2.1, hC.2.2.2.2.1⟩) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)
  exact s4.len_eq (by omega)

private theorem shape_exits_of_det {hp t0 o len t B : Nat}
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hDet : DetB (spec := spec) w M p o len Pre g Post t) (htB : hp + 2 + t / 2 ≤ B)
    (hMono : MonoPT (spec := spec) w M p o len (fun c => Pre c ∧ c.time = t0)
      (fun c c' => BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0)) :
    BlockExitsTouched (spec := spec) w M p o len (fun c => Pre c ∧ c.time = t0) (fun _ => B) :=
  MonoPT.toExitsTouched_of_detB_time
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl) hMono
    (fun _ _ h => h) fun _ c' _ ⟨_, ht0⟩ _ _ htm => by dsimp only [BTime]; omega

private theorem catApp_exits_of_det {fp hp t0 v pa pb dst o lp lr t B : Nat} {m0 : Nat → Nat}
    (pro re : List (RAMInstr numRegs)) (hw : 16 ≤ w)
    (hd1 : fp + (dst + 1) < hp) (hpa2 : pa + 2 ≤ hp) (hpb2 : pb + 2 ≤ hp)
    (hpa : m0 v = pa) (hpb : m0 (v + 1) = pb) (hlp : pro.length = lp) (hlr : re.length = lr)
    (hb : BlockAt p o (pro ++ setupCode w ++
      (.branch (.eq xF u1) (o + lp + 13 + (lr + 39) + 2) ::
        ((re ++ copyLoop (o + lp + 13 + 1 + lr) ++ [.const u1 2]) ++ [.jump (o + lp + 13)])) ++
      finCode dst))
    (hpro : BlockAt p o pro → MonoPT (spec := spec) w M p o lp
      (fun c => c.time = t0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (fun c c' => (t0 ≤ c'.time ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
        c'.data.regs xF = 0 ∧ ∀ y < hp, c'.data.mem y = m0 y) ∧
        BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0))
    (hre : ∀ (oR : Nat), BlockAt p oR re → ∀ (i : Nat), i ≤ 1 →
      MonoPT (spec := spec) w M p oR lr
        (fun c => t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD = hp + 1 ∧
          c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.regs xP ≤ c.time - t0 ∧
          c.data.regs xF = i ∧ ∀ y < hp, c.data.mem y = m0 y)
        (fun c c' => CopyInv w fp hp t0 (m0 (v + i) + 1) 0 (i + 1) m0 c' ∧
          BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0))
    {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (hDet : DetB (spec := spec) w M p o (lp + 13 + (lr + 41) + 10) Pre g Post t)
    (hPre : ∀ c, Pre c → c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
    (htB : hp + 2 + t / 2 ≤ B) :
    BlockExitsTouched (spec := spec) w M p o (lp + 13 + (lr + 41) + 10)
      (fun c => Pre c ∧ c.time = t0) (fun _ => B) := by
  have hbP : BlockAt p o pro := hb.left.left.left
  have hbS : BlockAt p (o + lp) (setupCode w) := by have h := hb.left.left.right; rwa [hlp] at h
  have hbL : BlockAt p (o + lp + 13) (.branch (.eq xF u1) (o + lp + 13 + (lr + 39) + 2) ::
      ((re ++ copyLoop (o + lp + 13 + 1 + lr) ++ [.const u1 2]) ++ [.jump (o + lp + 13)])) := by
    have h := hb.left.right; simp only [List.length_append, hlp, setupCode_length] at h; rwa [← Nat.add_assoc] at h
  have hbF : BlockAt p (o + lp + 13 + (lr + 41)) (finCode dst) := by
    have h := hb.right
    simp only [List.length_append, List.length_cons, List.length_nil, hlp, hlr, setupCode_length, copyLoop_length] at h
    rwa [show o + (lp + 13 + (lr + 38 + 1 + 1 + 1)) = o + lp + 13 + (lr + 41) by omega] at h
  let LInv (c : RAMCfg numRegs) : Prop :=
    t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD = hp + 1 ∧ c.data.regs regFp = fp ∧
    c.data.regs regHp = hp ∧ c.data.regs xP ≤ c.time - t0 ∧ (∀ y < hp, c.data.mem y = m0 y) ∧
    ((c.data.regs xF = 0 ∧ c.data.regs u1 = 1) ∨ (c.data.regs xF = 1 ∧ c.data.regs u1 = 2) ∨
     (c.data.regs xF = 2 ∧ c.data.regs u1 = 2))
  have sS : MonoPT (spec := spec) w M p (o + lp) 13
      (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.regs xF = 0 ∧ ∀ y < hp, c.data.mem y = m0 y)
      (fun c c' => LInv c' ∧ BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) :=
    (MonoPT.simple (setupCode w) hbS rfl fun c _ ⟨ht, hfp, hhp, hxf, hm⟩ _ => by
      have htm : (execs (setupCode w) c).time = c.time + 13 := rfl
      refine ⟨⟨⟨by omega, by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hhp],
        by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hfp],
        by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hhp],
        by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs],
        fun y hy => by
          simp +decide only [setupCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
            Function.update_apply, ite_true, ite_false, hhp]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hm y hy,
        Or.inl ⟨by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs, hxf],
                by simp +decide [setupCode, execs_cons, execs_nil, exec, set_regs]⟩⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (setupCode w) c)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [setupCode, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hhp]
      exact ⟨by omega, by omega⟩).len_eq rfl
  have sL : MonoInv (spec := spec) w M p (o + lp + 13) (lr + 41) LInv (BTime hp t0) :=
    MonoInv.rawWhileCondLe hbL (lb := lr + 39) (by simp [hlr, copyLoop_length]) (by omega)
      (fun _ pc' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
        ⟨by simp only [goto]; omega, h2, h3, h4, h5, by simp only [goto]; omega, h7, h8⟩)
      (btime_goto hp t0) fun hbB => by
        have hbR : BlockAt p (o + lp + 13 + 1) re := hbB.left.left
        have hbC : BlockAt p (o + lp + 13 + 1 + lr) (copyLoop (o + lp + 13 + 1 + lr)) := by
          have h := hbB.left.right; rwa [hlr] at h
        have hbU : BlockAt p (o + lp + 13 + 1 + lr + 38) [RAMInstr.const u1 2] := by
          have h := hbB.right; simp only [List.length_append, hlr, copyLoop_length] at h
          rwa [show o + lp + 13 + 1 + (lr + 38) = o + lp + 13 + 1 + lr + 38 by omega] at h
        have stepI : ∀ (i : Nat), i ≤ 1 →
            MonoPT (spec := spec) w M p (o + lp + 13 + 1) (lr + 39)
              (fun c => LInv c ∧ c.data.regs xF = i)
              (fun c c' => LInv c' ∧ BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) := fun i hi => by
          have ha : m0 (v + i) + 1 + 0 / w + 1 ≤ hp := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
            · simp only [Nat.add_zero, Nat.zero_div, hpa]; omega
            · simp only [Nat.zero_div, hpb]; omega
          have s1 := (hre _ hbR i hi).mono (Pre' := fun c => LInv c ∧ c.data.regs xF = i)
            (fun _ _ ⟨⟨h1, h2, h3, h4, h5, h6, h7, _⟩, hxf⟩ => ⟨h1, h2, h3, h4, h5, h6, hxf, h7⟩)
            (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)
          have s2 := mseq s1 (copyLoop_mono hw ha hbC) (by omega)
          have s3 : MonoPT (spec := spec) w M p (o + lp + 13 + 1 + lr + 38) 1
              (CopyInv w fp hp t0 (m0 (v + i) + 1) 0 (i + 1) m0)
              (fun c c' => LInv c' ∧ BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) :=
            MonoPT.simple [RAMInstr.const u1 2] hbU rfl fun c _ hC _ =>
              ⟨⟨⟨by have := hC.1; simp only [execs_time]; omega,
                 by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.1],
                 by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.2.1],
                 by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.2.2.1],
                 by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.1],
                 by have := hC.2.2.2.2.2.2.2.1; simp +decide [execs_cons, execs_nil, exec, set_regs]; omega,
                 hC.2.2.2.2.2.2.2.2.2,
                 by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
                    · exact Or.inr (Or.inl ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.2.2.2.2.1],
                        by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
                    · exact Or.inr (Or.inr ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.2.2.2.2.1],
                        by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)⟩,
                by simp only [BTime, execs_time]; omega⟩, ⟨trivial, trivial⟩⟩
          exact (mseq s2 s3 (by omega)).len_eq (by omega)
        intro T c c' hpc ⟨hL, hcnd⟩ hc'
        rcases hL.2.2.2.2.2.2.2 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, hu2⟩
        · exact stepI 0 (by omega) T c c' hpc ⟨hL, h0⟩ hc'
        · exact stepI 1 le_rfl T c c' hpc ⟨hL, h1⟩ hc'
        · simp [condHolds, h2, hu2] at hcnd
  have s01 := mseq (hpro hbP) sS (by omega)
  have s012 := mseq s01 sL (by omega)
  have sAll : MonoPT (spec := spec) w M p o (lp + 13 + (lr + 41) + 10)
      (fun c => c.time = t0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧ c.data.mem = m0)
      (fun c c' => BTime hp t0 c ≤ BTime hp t0 c') (BTime hp t0) :=
    (MonoPT.seq s012 (finCode_mono (by omega) hbF) (by omega)
      (fun _ _ _ _ _ ⟨hL, _⟩ => ⟨hL.1, hL.2.2.2.1, hL.2.2.2.2.1⟩) (fun _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq (by omega)
  exact MonoPT.toExitsTouched_of_detB_time
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
    sAll (fun c _ ⟨hP, ht0⟩ => let ⟨hfp, hhp, hm⟩ := hPre c hP; ⟨ht0, hfp, hhp, hm⟩)
    (fun _ c' _ ⟨_, ht0⟩ _ _ htm => by dsimp only [BTime]; omega)

private theorem ltLoop_mono {fp hp t0 oL : Nat} (hw : 16 ≤ w) (hb : BlockAt p oL (ltLoop oL)) :
    MonoInv (spec := spec) w M p oL 63
      (fun c => t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD + 1 ≤ hp ∧
        c.data.regs xE + 1 ≤ hp ∧ c.data.regs xS ≤ c.time - t0 ∧ c.data.regs regFp = fp)
      (BTime hp t0) :=
  MonoInv.rawWhileLe hb (lb := 61) rfl rfl
    (fun _ pc' ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨by simp only [goto]; omega, h2, h3, h4, by simp only [goto]; omega, h6⟩)
    (btime_goto hp t0) fun hbB =>
    MonoInv.simple lbody hbB rfl rfl fun c _ ⟨ht, hW, hD, hE, hS, hfp⟩ _ => by
      have htm : (execs lbody c).time = c.time + 61 := execs_time _ _
      have hkp := execs_preserves (fun i : Fin numRegs => decide (i = xW ∨ i = xD ∨ i = xE ∨ i = regFp)) lbody c (by decide)
      have hkpPre := execs_preserves (fun i : Fin numRegs => decide (i = xS))
        (selX ++ rdCode ++ midCode ++ rdCode ++ mskCode ++ cmpCode) c (by decide)
      have hS' : (execs lbody c).data.regs xS = c.data.regs xS + 9 := by
        have hs : lbody = (selX ++ rdCode ++ midCode ++ rdCode ++ mskCode ++ cmpCode) ++ stepS := rfl
        rw [hs, execs_append]
        simp +decide only [stepS, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]; rw [hkpPre xS (by decide)]
      refine ⟨⟨by omega, (hkp xW (by decide)).trans hW, by rw [hkp xD (by decide)]; exact hD,
        by rw [hkp xE (by decide)]; exact hE, by rw [hS', htm]; omega,
        (hkp regFp (by decide)).trans hfp⟩, by simp only [BTime, htm]; omega, ?_⟩
      set B1 := BTime hp t0 (execs lbody c)
      have hB1 : B1 = hp + 2 + (c.time + 61 - t0) / 2 := by dsimp only [B1, BTime]; rw [htm]
      unfold lbody; simp only [instrsTouchedBelow_append, execs_append]
      have h1 : (execs selX c).data.regs xW = w ∧ (execs selX c).data.regs xA = c.data.regs xD ∧
          (execs selX c).data.regs xS = c.data.regs xS ∧ (execs selX c).data.regs xE = c.data.regs xE := by
        simp +decide [selX, execs_cons, execs_nil, exec, set_regs, hW]
      have hkp2 := execs_preserves (fun i : Fin numRegs => decide (i = xW ∨ i = xS ∨ i = xE)) rdCode (execs selX c) (by decide)
      have h2 : (execs midCode (execs rdCode (execs selX c))).data.regs xW = w ∧
          (execs midCode (execs rdCode (execs selX c))).data.regs xA = c.data.regs xE ∧
          (execs midCode (execs rdCode (execs selX c))).data.regs xS = c.data.regs xS := by
        simp +decide only [midCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply, ite_true, ite_false]
        exact ⟨(hkp2 xW (by decide)).trans h1.1, (hkp2 xE (by decide)).trans h1.2.2.2, (hkp2 xS (by decide)).trans h1.2.2.1⟩
      refine ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩,
        rdCode_instrsTouchedBelow h1.1 h1.2.1 h1.2.2.1 (by rw [hB1]; exact src_lt_btime hw ht (by rw [Nat.zero_div]; omega) (by simpa using hS) (by omega))⟩,
        by simp +decide [midCode, InstrsTouchedBelow, InstrTouchedBelow]⟩,
        rdCode_instrsTouchedBelow h2.1 h2.2.1 h2.2.2 (by rw [hB1]; exact src_lt_btime hw ht (by rw [Nat.zero_div]; omega) (by simpa using hS) (by omega))⟩,
        by simp +decide [mskCode, InstrsTouchedBelow, InstrTouchedBelow]⟩,
        by simp +decide [cmpCode, InstrsTouchedBelow, InstrTouchedBelow]⟩,
        by simp +decide [stepS, InstrsTouchedBelow, InstrTouchedBelow]⟩

end MonoEngine

/-! ## 3. `InlineOp.OKT` and `InlineTbl.OKT` Theorems -/

section OKT

variable {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}

private theorem repr_cast_base {w hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base}
    (h : ta = .base b) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.base b) (castDomBase h v) x := by cases h; rfl

private theorem repr_cast_nb {w hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b : S.Base}
    (h : ta = .prod .nat (.base b)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod .nat (.base b)) (castNB h v) x := by cases h; rfl

private theorem repr_cast_bb {w hb hp : Nat} {mem : Nat → Nat} {ta : Ty S} {b₁ b₂ : S.Base}
    (h : ta = .prod (.base b₁) (.base b₂)) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp mem ta v x ↔ Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castBB h v) x := by cases h; rfl

theorem convOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : ConvSpec enc o) : InlineOp.OKT w enc B (convOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [convOp]
  refine GenOKT.of_genOK (gen_conv hw o sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => convFin w sp.n dst oF) 71
    (fun _ => convExtra sp.n) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨_, hD⟩ := convFin_det (spec := spec) (M := M) sp.n (enc sp.b x) (sp.len_eq x) hb dst room (oP + la) hrf hw hblk
  refine (convDeconv_exitsTouched false hrf hw hblk hD fun c ⟨⟨hdr, _, hbh, _⟩, hBl⟩ => by
    obtain ⟨_, _, hxp, _⟩ := hBl; rw [sp.len_eq x] at hxp
    refine ⟨hdr, hbh, ?_⟩
    omega).mono
    (fun c _ ⟨hP, _, ha⟩ => by
      obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
      obtain ⟨_, _, hBlob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp ha
      exact ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩) (fun _ _ _ => le_rfl)

theorem atomicConvTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicConvTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicConvTbl, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; exact convOp_OKT w B hw _)

theorem deconvOp_OKT (w B : Nat) (hw : 16 ≤ w) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : DeconvSpec enc o) : InlineOp.OKT w enc B (deconvOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [deconvOp]
  refine GenOKT.of_genOK (gen_deconv hw o sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => deconvFin w sp.n dst oF) 71
    (fun _ => convExtra sp.n) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _
  let x : S.den sp.b := castDomBase sp.hdom (a.eval ρ)
  obtain ⟨_, hD⟩ := deconvFin_det (spec := spec) (M := M) sp.n (sp.src x) hb dst room (oP + la) hrf hw hblk
  refine (convDeconv_exitsTouched true hrf hw hblk hD fun c ⟨⟨hdr, _, hbh, _⟩, hBl⟩ => by
    obtain ⟨_, _, hxp, _⟩ := hBl; rw [encode_bytes_dB, frameF_length] at hxp
    exact ⟨hdr, hbh, by omega⟩).mono
    (fun c _ ⟨hP, _, ha⟩ => by
      obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
      obtain ⟨_, _, hBlob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp ha
      change BlobAt w c.data.mem hb (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))) (enc sp.b x) at hBlob
      rw [sp.enc_src x] at hBlob; exact ⟨⟨hdr, hb0, hbh, hfit⟩, hBlob⟩) (fun _ _ _ => le_rfl)

theorem atomicDeconvTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicDeconvTbl ℓ Pt w) := by
  intro o io h; cases o <;> simp only [atomicDeconvTbl, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; exact deconvOp_OKT w B hw _)

private theorem consOp_OKT (w B : Nat) (hw : 16 ≤ w) (sp : ConsSpec enc o) :
    InlineOp.OKT w enc B (consOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [consOp]
  refine GenOKT.of_genOK (gen_cons hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => consFin w sp.c8 dst oF) 74
    (fun ρ => bx (sp.src (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨_, _, hblob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp ha; rw [sp.enc_eq] at hblob
  set xs := sp.bl (castDomBase sp.hdom (a.eval ρ))
  have hsrc : sp.src (a.eval ρ) = xs.length := rfl; rw [hsrc] at hfit ⊢
  set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  set v := m0 (fp + (dst + 1)); set t0 := c.time
  obtain ⟨_, _, hvh⟩ := blob_facts (by omega) hblob
  have hd := Nat.div_le_self (9 * xs.length + 9) w; have hz := Nat.zero_le (9 * xs.length / w)
  obtain ⟨_, hD⟩ := cons_det (spec := spec) (M := M) dst (oP + la) sp.c8 hblk fp hp hb v m0 c.queries
    (c.data.regs xF) xs hw rfl hblob (by omega) hbh (fits_mono hfit (by unfold bx; omega))
    (fits_mono hfit (by unfold bx; omega))
  refine shape_exits_of_det (hp := hp) (t0 := t0) hD (by unfold bx; omega)
    (shape_mono (fp := fp) (hp := hp) (t0 := t0) (a := v + 1) (S0 := 0) (xf := c.data.regs xF) (m0 := m0)
      (proCons dst) (fun _ => litCode (1 + 2 * sp.c8.toNat)) hw (by omega) (by rw [Nat.zero_div]; omega)
      rfl hblk
      (fun hbP => (MonoPT.simple (proCons dst) hbP rfl fun c1 _ ⟨⟨_, hF, hH, hm, hxf⟩, ht0⟩ _ => by
        have htm : (execs (proCons dst) c1).time = c1.time + 10 := rfl
        refine ⟨⟨⟨by omega, by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
          by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
          by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm]; rfl,
          by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, set_regs],
          by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, set_regs, hxf],
          fun y _ => by simp +decide [proCons, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
          by simp only [BTime, htm]; omega⟩, ?_⟩
        set B1 := BTime hp t0 (execs (proCons dst) c1)
        have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
        simp +decide only [proCons, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
          ite_false, true_and, and_true, hF, hm]; exact ⟨by omega, by omega⟩).len_eq rfl)
      (fun hbM => (MonoPT.simple (litCode (1 + 2 * sp.c8.toNat)) hbM rfl fun c1 _ ⟨hC, ht13, _⟩ _ => by
        have htm : (execs (litCode (1 + 2 * sp.c8.toNat)) c1).time = c1.time + 3 := rfl
        refine ⟨⟨⟨by omega, by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.1],
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.2.1],
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.2.2.1],
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.1],
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.2.1],
          by have := hC.2.2.2.2.2.2.1; simp +decide [litCode, execs_cons, execs_nil, exec, set_regs]; omega,
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs]; omega,
          by simp +decide [litCode, execs_cons, execs_nil, exec, set_regs, hC.2.2.2.2.2.2.2.2.1],
          fun y hy => by
            simp +decide only [litCode, execs_cons, execs_nil, exec, set_regs, set_mem,
              Function.update_apply, ite_false, hC.2.2.1]
            rw [ite_eq_right (by omega)]; exact hC.2.2.2.2.2.2.2.2.2 y hy⟩,
          by simp only [BTime, htm]; omega⟩, ?_⟩
        set B1 := BTime hp t0 (execs (litCode (1 + 2 * sp.c8.toNat)) c1)
        have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
        simp +decide only [litCode, InstrsTouchedBelow, InstrTouchedBelow, exec, set_regs,
          Function.update_apply, ite_false, hC.2.2.1, true_and, and_true]; omega).len_eq rfl))
    T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'

private theorem takeOp_OKT (w B : Nat) (hw : 16 ≤ w) (sp : TakeSpec enc o) :
    InlineOp.OKT w enc B (takeOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [takeOp]
  refine GenOKT.of_genOK (gen_take hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => takeKFin w (capK w sp.k) dst oF) 77
    (fun ρ => bx (sp.src (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨_, _, hblob⟩ := (repr_cast_base sp.hdom (a.eval ρ) _).mp ha; rw [sp.enc_eq] at hblob
  set xs := sp.bl (castDomBase sp.hdom (a.eval ρ))
  have hsrc : sp.src (a.eval ρ) = xs.length := rfl; rw [hsrc] at hfit ⊢
  set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  set v := m0 (fp + (dst + 1)); set t0 := c.time
  obtain ⟨_, _, hvh⟩ := blob_facts (by omega) hblob
  have hd := Nat.div_le_self (9 * xs.length) w; have hz := Nat.zero_le (9 * xs.length / w)
  obtain ⟨_, hD⟩ := takeK_det (spec := spec) (M := M) dst (oP + la) (capK w sp.k) hblk fp hp hb v
    m0 c.queries (c.data.regs xF) xs hw rfl hblob (by omega) hbh
    (fits_mono hfit (by unfold bx; omega)) fits_capK (fits_mono hfit (by unfold bx; omega))
  refine shape_exits_of_det (hp := hp) (t0 := t0) hD (by unfold bx; omega)
    (shape_mono (fp := fp) (hp := hp) (t0 := t0) (a := v + 1) (S0 := 0) (xf := c.data.regs xF) (m0 := m0)
      (proTakeK dst (capK w sp.k)) (fun _ => []) hw (by omega) (by rw [Nat.zero_div]; omega) rfl hblk
      (fun hbP => (MonoPT.simple (proTakeK dst (capK w sp.k)) hbP rfl fun c1 _ ⟨⟨_, hF, hH, hm, hxf⟩, ht0⟩ _ => by
        have htm : (execs (proTakeK dst (capK w sp.k)) c1).time = c1.time + 16 := rfl
        refine ⟨⟨⟨by omega, by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
          by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
          by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm]; rfl,
          by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, set_regs],
          by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, set_regs, hxf],
          fun y _ => by simp +decide [proTakeK, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
          by simp only [BTime, htm]; omega⟩, ?_⟩
        set B1 := BTime hp t0 (execs (proTakeK dst (capK w sp.k)) c1)
        have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
        simp +decide only [proTakeK, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true,
          ite_false, true_and, and_true, hF, hm]; exact ⟨by omega, by omega⟩).len_eq rfl)
      (fun _ => (MonoPT.nil _ _ _).mono (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨heq, hC, _, _⟩ => by subst heq; exact ⟨hC, le_rfl⟩) (fun _ _ _ _ _ _ => le_rfl)))
    T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'

private theorem takeDrop_OKT {w B : Nat} {M : RAMMacros} {Γ : List (Ty S)} (isDrop : Bool)
    (hw : 16 ≤ w) {b : S.Base} (hdom : O.dom o = .prod .nat (.base b))
    (bl : S.den b → List (BitVec 8)) (enc_eq : ∀ y, enc b y = BitCodec.encode (bl y))
    (a : Expr O Γ (O.dom o)) (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M enc B ga la ra Xa a)
    (hG : ExprCompile.GenOK w M enc B (if isDrop then codeDrop w ga la else codeTakeN w ga la) (la + 79)
      (max 2 (ra + 1)) (fun ρ => Xa ρ + bx (bl (castNB hdom (a.eval ρ)).2).length) (Expr.op o a)) :
    GenOKT w M enc B (if isDrop then codeDrop w ga la else codeTakeN w ga la) (la + 79)
      (max 2 (ra + 1)) (fun ρ => Xa ρ + bx (bl (castNB hdom (a.eval ρ)).2).length) (Expr.op o a) := by
  refine GenOKT.of_genOK hG ?_
  have hAux : ∀ (fin : Nat → Nat → Nat → List (RAMInstr numRegs)),
      (if isDrop then codeDrop w ga la else codeTakeN w ga la) =
        ExprCompile.codeUn ga la (fun _ dst oF => fin w dst oF) →
      (∀ (p : RAMProgram numRegs) (offs : Interface.Slots) (dst room oP : Nat), 2 ≤ room →
        BlockAt p (oP + la) (fin w dst (oP + la)) →
        ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
          [BitCodec (Σ q : spec.Domain, spec.Range q)],
          BlockExitsTouched (spec := spec) w M p (oP + la) 79
            (fun c =>
              Spec.FramePre w enc ρ offs hb dst room (bx (bl (castNB hdom (a.eval ρ)).2).length) c ∧
              Interface.exprFitsW w enc (Expr.op o a) ρ ∧
              Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))))
            (fun c => c.data.regs regHp + bx (bl (castNB hdom (a.eval ρ)).2).length)) →
      Compile.Touched.Basic.GenTouched w M enc B (if isDrop then codeDrop w ga la else codeTakeN w ga la) (la + 79)
        (max 2 (ra + 1)) (fun ρ => Xa ρ + bx (bl (castNB hdom (a.eval ρ)).2).length) (Expr.op o a) := fun fin hcode hFin => by
    rw [hcode]
    exact genTouched_un (Xfin := fun ρ => bx (bl (castNB hdom (a.eval ρ)).2).length)
      (Expr.op o a) a (fun _ dst oF => fin w dst oF) 79
      (fun ρ => bx (bl (castNB hdom (a.eval ρ)).2).length) hA le_rfl
      (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      (fun p offs dst room oP hrf hblk ρ hb _ _ _ _ => hFin p offs dst room oP hrf hblk ρ hb)
  refine hAux (if isDrop then dropFin else takeFin) (by cases isDrop <;> rfl) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨-, -, hvp, ⟨hnv, hfn⟩, -, -, hblob⟩ := (repr_cast_nb hdom (a.eval ρ) _).mp ha
  rw [enc_eq] at hblob
  set xs := bl (castNB hdom (a.eval ρ)).2; set nv := (castNB hdom (a.eval ρ)).1
  set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  set v := m0 (fp + (dst + 1)); set pa := m0 (v + 1); set t0 := c.time
  obtain ⟨hLv, _, hvh⟩ := blob_facts (by omega) hblob
  have hd := Nat.div_le_self (9 * xs.length) w; have hz := Nat.zero_le (9 * xs.length / w)
  have hmv : m0 (fp + (dst + 1)) = v := rfl
  have hmpa : m0 (v + 1) = pa := rfl
  cases isDrop
  · simp only [Bool.false_eq_true, ↓reduceIte] at hblk ⊢
    obtain ⟨_, hD⟩ := take_det (spec := spec) (M := M) dst (oP + la) hblk fp hp hb v nv pa m0
      c.queries (c.data.regs xF) xs hw rfl hnv rfl hvp hblob (by omega) hbh
      (fits_mono hfit (by unfold bx; omega)) hfn (fits_mono hfit (by unfold bx; omega))
    refine shape_exits_of_det (hp := hp) (t0 := t0) hD (by unfold bx; omega)
      (shape_mono (fp := fp) (hp := hp) (t0 := t0) (a := pa + 1) (S0 := 0) (xf := c.data.regs xF) (m0 := m0)
        (proTake dst) (fun _ => []) hw (by omega) (by rw [Nat.zero_div]; omega) rfl hblk
        (fun hbP => (MonoPT.simple (proTake dst) hbP rfl fun c1 _ ⟨⟨_, hF, hH, hm, hxf⟩, ht0⟩ _ => by
          have htm : (execs (proTake dst) c1).time = c1.time + 18 := rfl
          refine ⟨⟨⟨by omega, by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
            by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
            by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm, hmv, hmpa],
            by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, set_regs],
            by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, set_regs, hxf],
            fun y _ => by simp +decide [proTake, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
            by simp only [BTime, htm]; omega⟩, ?_⟩
          set B1 := BTime hp t0 (execs (proTake dst) c1)
          have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
          simp +decide only [proTake, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
            InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
            ite_true, ite_false, true_and, and_true, hF, hm, hmv, hmpa]
          exact ⟨by omega, by omega, by omega, by omega⟩).len_eq rfl)
        (fun _ => (MonoPT.nil _ _ _).mono (fun _ _ h => h)
          (fun _ _ _ _ _ ⟨heq, hC, _, _⟩ => by subst heq; exact ⟨hC, le_rfl⟩) (fun _ _ _ _ _ _ => le_rfl)))
      T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'
  · simp only [↓reduceIte] at hblk ⊢
    obtain ⟨_, hD⟩ := drop_det (spec := spec) (M := M) dst (oP + la) hblk fp hp hb v nv pa m0
      c.queries (c.data.regs xF) xs hw rfl hnv rfl hvp hblob (by omega) hbh
      (fits_mono hfit (by unfold bx; omega)) hfn (fits_mono hfit (by unfold bx; omega))
    let S0 := (nv - (nv - (9 * xs.length + 1 - 1) / 9)) * 9
    have hS0 : pa + 1 + S0 / w + 1 ≤ hp := by
      have h1 : S0 / w ≤ 9 * xs.length / w := Nat.div_le_div_right (by dsimp [S0]; omega)
      omega
    refine shape_exits_of_det (hp := hp) (t0 := t0) hD (by unfold bx; omega)
      (shape_mono (fp := fp) (hp := hp) (t0 := t0) (a := pa + 1) (S0 := S0) (xf := c.data.regs xF) (m0 := m0)
        (proDrop dst) (fun _ => []) hw (by omega) hS0 rfl hblk
        (fun hbP => (MonoPT.simple (proDrop dst) hbP rfl fun c1 _ ⟨⟨_, hF, hH, hm, hxf⟩, ht0⟩ _ => by
          have htm : (execs (proDrop dst) c1).time = c1.time + 18 := rfl
          refine ⟨⟨⟨by omega, by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
            by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
            by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm, hmv, hmpa],
            by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hm, hmv, hmpa, hnv, hLv]; dsimp [S0]; omega,
            by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, set_regs, hxf],
            fun y _ => by simp +decide [proDrop, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
            by simp only [BTime, htm]; omega⟩, ?_⟩
          set B1 := BTime hp t0 (execs (proDrop dst) c1)
          have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
          simp +decide only [proDrop, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
            InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
            ite_true, ite_false, true_and, and_true, hF, hm, hmv, hmpa]
          exact ⟨by omega, by omega, by omega, by omega⟩).len_eq rfl)
        (fun _ => (MonoPT.nil _ _ _).mono (fun _ _ h => h)
          (fun _ _ _ _ _ ⟨heq, hC, _, _⟩ => by subst heq; exact ⟨hC, le_rfl⟩) (fun _ _ _ _ _ _ => le_rfl)))
      T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'

private theorem catOp_OKT (w B : Nat) (hw : 16 ≤ w) (sp : CatSpec enc o) :
    InlineOp.OKT w enc B (catOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [catOp]
  refine GenOKT.of_genOK (gen_cat hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => catFin2 w dst oF) 87
    (fun ρ => bx (sp.src (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (repr_cast_bb sp.hdom (a.eval ρ) _).mp ha
  rw [sp.enc_eq₁] at hbx; rw [sp.enc_eq₂] at hby
  set xs := sp.bl₁ (castBB sp.hdom (a.eval ρ)).1; set ys := sp.bl₂ (castBB sp.hdom (a.eval ρ)).2
  have hsrc : sp.src (a.eval ρ) = xs.length + ys.length := rfl; rw [hsrc] at hfit ⊢
  set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  set v := m0 (fp + (dst + 1)); set pa := m0 v; set pb := m0 (v + 1); set t0 := c.time
  obtain ⟨_, _, hxh⟩ := blob_facts (by omega) hbx; obtain ⟨_, _, hyh⟩ := blob_facts (by omega) hby
  have hd := Nat.div_le_self (9 * (xs.length + ys.length)) w
  have hz1 := Nat.zero_le (9 * xs.length / w); have hz2 := Nat.zero_le (9 * ys.length / w)
  obtain ⟨_, hD⟩ := cat2_det (spec := spec) (M := M) dst (oP + la) hblk fp hp hb v pa pb m0
    c.queries (c.data.regs xF) xs ys hw rfl rfl rfl hvp hbx hby (by omega) hbh
    (fits_mono hfit (by unfold bx; omega)) (fits_mono hfit (by unfold bx; omega))
  refine catApp_exits_of_det (fp := fp) (hp := hp) (t0 := t0) (v := v) (pa := pa) (pb := pb) (proCat2 dst) (catRe dst)
    hw (by omega) (by omega) (by omega) rfl rfl (proCat2_length dst) (catRe_length dst) hblk
    (fun hbP => (MonoPT.simple (proCat2 dst) hbP rfl fun c1 _ ⟨ht0, hF, hH, hm⟩ _ => by
      have htm : (execs (proCat2 dst) c1).time = c1.time + 12 := rfl
      have hmv : c.data.mem (fp + (dst + 1)) = v := rfl
      have hmpa : c.data.mem v = pa := rfl; have hmpb : c.data.mem (v + 1) = pb := rfl
      refine ⟨⟨⟨by omega, by simp +decide [proCat2, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [proCat2, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [proCat2, ldArg, execs_cons, execs_nil, exec, set_regs],
        fun y _ => by simp +decide [proCat2, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (proCat2 dst) c1)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [proCat2, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hm, hmv, hmpa, hmpb]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩).len_eq rfl)
    (fun oR hbR i hi => (MonoPT.simple (catRe dst) hbR rfl fun c1 _ ⟨ht, hW, hD', hF, hH, hP', hxf, hm⟩ _ => by
      have htm : (execs (catRe dst) c1).time = c1.time + 11 := rfl
      have hm1 : c1.data.mem (fp + (dst + 1)) = v := hm _ (by omega)
      have hm2 : c1.data.mem (v + i) = m0 (v + i) := hm _ (by omega)
      have hmi : m0 (v + i) < hp := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · simp only [Nat.add_zero]; change pa < hp; omega
        · change pb < hp; omega
      refine ⟨⟨⟨by omega, by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs, hW],
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs, hD'],
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hxf, hm1, hm2]; rfl,
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_regs]; omega,
        by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hxf],
        fun y hy => by simp +decide [catRe, ldArg, execs_cons, execs_nil, exec, set_mem]; exact hm y hy⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (catRe dst) c1)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [catRe, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hxf, hm1, hm2]
      exact ⟨by omega, by omega, by omega⟩).len_eq rfl)
    hD (fun _ ⟨_, hF, hH, hm, _⟩ => ⟨hF, hH, hm⟩) (by unfold bx; omega)
    T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'

theorem atomicBytesTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBytesTbl ℓ Pt w) := by
  intro op io h; cases op <;> simp only [atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h
  case pbytesCons | bytesCons => subst h; exact consOp_OKT w B hw _
  case pbytesTakeK | bytesTakeK => subst h; exact takeOp_OKT w B hw _
  case pbytesTake | bytesTake =>
    subst h; intro M _ a ga la ra Xa hA; dsimp only [takeNOp]
    exact takeDrop_OKT false hw _ _ (fun _ => by first | rfl | exact (InlineWordOps.encode_ofU8 _).symm) a ga la ra Xa hA (gen_takeN hw _ a ga la ra Xa hA.toGenOK)
  case pbytesDrop | bytesDrop =>
    subst h; intro M _ a ga la ra Xa hA; dsimp only [dropOp]
    exact takeDrop_OKT true hw _ _ (fun _ => by first | rfl | exact (InlineWordOps.encode_ofU8 _).symm) a ga la ra Xa hA (gen_drop hw _ a ga la ra Xa hA.toGenOK)
  case pbytesCat | bytesCat => subst h; exact catOp_OKT w B hw _

private theorem appOp_OKT (w B : Nat) (hw : 16 ≤ w) (sp : AppendSpec enc o) :
    InlineOp.OKT w enc B (appOp w sp) := fun M _ a ga la ra Xa hA => by
  dsimp only [appOp]
  refine GenOKT.of_genOK (gen_append hw sp a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op o a) a (fun _ dst oF => appFin sp.K w dst oF) 94
    (fun ρ => ax (sp.src (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c c' hpc ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨-, -, hvp, ⟨-, -, hbx⟩, -, -, hby⟩ := (repr_cast_bb sp.hdom (a.eval ρ) _).mp ha
  rw [sp.enc_eq₁] at hbx; rw [sp.enc_eq₂] at hby
  set xs := sp.bl₁ (castBB sp.hdom (a.eval ρ)).1; set ys := sp.bl₂ (castBB sp.hdom (a.eval ρ)).2
  have hsrc : sp.src (a.eval ρ) = xs.length + ys.length := rfl; rw [hsrc] at hfit ⊢
  set fp := c.data.regs regFp; set hp := c.data.regs regHp; set m0 := c.data.mem
  set v := m0 (fp + (dst + 1)); set pa := m0 v; set pb := m0 (v + 1); set t0 := c.time
  obtain ⟨_, _, hxh⟩ := blob_facts (by omega) hbx; obtain ⟨_, _, hyh⟩ := blob_facts (by omega) hby
  have hd := Nat.div_le_self (9 * (xs.length + ys.length)) w
  have hz1 := Nat.zero_le (9 * xs.length / w); have hz2 := Nat.zero_le (9 * ys.length / w)
  have hfK : Fits w (9 * sp.K) := fits_two_pow_le hw (by have := sp.hK; norm_num; omega)
  have hmn : min ys.length sp.K ≤ ys.length := Nat.min_le_left _ _
  obtain ⟨_, hD⟩ := app2_det (spec := spec) (M := M) sp.K dst (oP + la) hblk fp hp hb v pa pb m0
    c.queries (c.data.regs xF) xs ys hw rfl rfl rfl hvp hbx hby (by omega) hbh
    (fits_mono hfit (by unfold ax; omega)) hfK (fits_mono hfit (by unfold ax; omega))
  refine catApp_exits_of_det (fp := fp) (hp := hp) (t0 := t0) (v := v) (pa := pa) (pb := pb) (proApp sp.K dst) (appRe sp.K dst)
    hw (by omega) (by omega) (by omega) rfl rfl (proApp_length sp.K dst) (appRe_length sp.K dst) hblk
    (fun hbP => (MonoPT.simple (proApp sp.K dst) hbP rfl fun c1 _ ⟨ht0, hF, hH, hm⟩ _ => by
      have htm : (execs (proApp sp.K dst) c1).time = c1.time + 15 := rfl
      have hmv : c.data.mem (fp + (dst + 1)) = v := rfl
      have hmpa : c.data.mem v = pa := rfl; have hmpb : c.data.mem (v + 1) = pb := rfl
      refine ⟨⟨⟨by omega, by simp +decide [proApp, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [proApp, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [proApp, ldArg, execs_cons, execs_nil, exec, set_regs],
        fun y _ => by simp +decide [proApp, ldArg, execs_cons, execs_nil, exec, set_mem, hm]⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (proApp sp.K dst) c1)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [proApp, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hm, hmv, hmpa, hmpb]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩).len_eq rfl)
    (fun oR hbR i hi => (MonoPT.simple (appRe sp.K dst) hbR rfl fun c1 _ ⟨ht, hW, hD', hF, hH, hP', hxf, hm⟩ _ => by
      have htm : (execs (appRe sp.K dst) c1).time = c1.time + 15 := rfl
      have hm1 : c1.data.mem (fp + (dst + 1)) = v := hm _ (by omega)
      have hm2 : c1.data.mem (v + i) = m0 (v + i) := hm _ (by omega)
      have hmi : m0 (v + i) < hp := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · simp only [Nat.add_zero]; change pa < hp; omega
        · change pb < hp; omega
      refine ⟨⟨⟨by omega, by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs, hW],
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs, hD'],
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs, hF],
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs, hH],
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, hF, hxf, hm1, hm2]; rfl,
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_regs]; omega,
        by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hxf],
        fun y hy => by simp +decide [appRe, ldArg, execs_cons, execs_nil, exec, set_mem]; exact hm y hy⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (appRe sp.K dst) c1)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [appRe, ldArg, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hF, hxf, hm1, hm2]
      exact ⟨by omega, by omega, by omega⟩).len_eq rfl)
    hD (fun _ ⟨_, hF, hH, hm, _⟩ => ⟨hF, hH, hm⟩) (by unfold ax; omega)
    T c c' hpc ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ hc'

theorem atomicBytesAppendTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBytesAppendTbl ℓ Pt w) := by
  intro op io h; cases op <;> simp only [atomicBytesAppendTbl, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; exact appOp_OKT w B hw _)

theorem atomicBytesLtTbl_OKT (ℓ : Nat) (Pt : Type) [BitCodec Pt] (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBytesLtTbl ℓ Pt w) := by
  intro op io h; cases op <;> simp only [atomicBytesLtTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; intro M _ a ga la ra Xa hA; dsimp only [bytesLtOpI]
  refine GenOKT.of_genOK (gen_bytesLt ℓ Pt hw _ _ a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.bytesLtOp _ _) a) a
    (fun _ dst oF => ltFin w dst oF) 85 (fun ρ => ltX ℓ Pt _ _ (a.eval ρ)) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb ι spec _ _ T c0 c' hpc0 ⟨hP, _, ha⟩ hc'
  obtain ⟨_, _, hb0, hdr, hbh, hfit, _⟩ := hP
  obtain ⟨_, hbx, hx2, ⟨_, _, hBx⟩, ⟨_, _, hBy⟩⟩ := ha
  set fp := c0.data.regs regFp; set hp := c0.data.regs regHp; set t0 := c0.time
  obtain ⟨_, _, hxh⟩ := blob_facts (by omega) hBx; obtain ⟨_, _, hyh⟩ := blob_facts (by omega) hBy
  have hz1 := Nat.zero_le (9 * (a.eval ρ).1.length / w); have hz2 := Nat.zero_le (9 * (a.eval ρ).2.length / w)
  obtain ⟨_, hD⟩ := ltFin_det (spec := spec) (M := M) (a.eval ρ).1 (a.eval ρ).2 hb dst room (oP + la) hrf hw hblk
  have s1 : MonoPT (spec := spec) w M p (oP + la) 19 (fun c => c = c0)
      (fun c c1 => (t0 ≤ c1.time ∧ c1.data.regs xW = w ∧ c1.data.regs xD + 1 ≤ hp ∧
        c1.data.regs xE + 1 ≤ hp ∧ c1.data.regs xS ≤ c1.time - t0 ∧ c1.data.regs regFp = fp) ∧
        BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) :=
    (MonoPT.simple (ltOpen w dst) hblk.left rfl fun c _ hEq _ => by
      subst hEq; have hF : c.data.regs regFp = fp := rfl; have hH : c.data.regs regHp = hp := rfl
      have htm : (execs (ltOpen w dst) c).time = c.time + 19 := rfl
      have hfd : fp + dst + 1 = fp + (dst + 1) := by omega
      refine ⟨⟨⟨by omega, by simp +decide [ltOpen, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [ltOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hF, hfd]; omega,
        by simp +decide [ltOpen, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hF, hfd]; omega,
        by simp +decide [ltOpen, execs_cons, execs_nil, exec, set_regs],
        by simp +decide [ltOpen, execs_cons, execs_nil, exec, set_regs, hF]⟩,
        by simp only [BTime, htm]; omega⟩, ?_⟩
      set B1 := BTime hp t0 (execs (ltOpen w dst) c)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      simp +decide only [ltOpen, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
        set_regs, set_mem, Function.update_apply, ite_true, ite_false, hF, hfd, true_and, and_true]
      exact ⟨by omega, by omega, by omega⟩).len_eq rfl
  have hbL : BlockAt p (oP + la + 19) (ltLoop (oP + la + 19)) := hblk.right.left
  have s3 : MonoPT (spec := spec) w M p (oP + la + 19 + 63) 3
      (fun c => t0 ≤ c.time ∧ c.data.regs xW = w ∧ c.data.regs xD + 1 ≤ hp ∧
        c.data.regs xE + 1 ≤ hp ∧ c.data.regs xS ≤ c.time - t0 ∧ c.data.regs regFp = fp)
      (fun c c1 => BTime hp t0 c ≤ BTime hp t0 c1) (BTime hp t0) :=
    (MonoPT.simple (ltClose dst) hblk.right.right rfl fun c _ ⟨_, _, _, _, _, hfp⟩ _ => by
      have htm : (execs (ltClose dst) c).time = c.time + 3 := rfl
      have hBle : BTime hp t0 c ≤ BTime hp t0 (execs (ltClose dst) c) := by simp only [BTime, htm]; omega
      set B1 := BTime hp t0 (execs (ltClose dst) c)
      have hB1 : hp + 2 ≤ B1 := by dsimp only [B1, BTime]; omega
      exact ⟨hBle, by
        simp +decide only [ltClose, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval,
          set_regs, Function.update_apply, ite_true, ite_false, true_and, and_true, hfp]; omega⟩).len_eq rfl
  have hMono := (MonoPT.seq (mseq s1 (ltLoop_mono hw hbL)) s3 (by omega)
    (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time
    (Pre := fun c => c = c0 ∧ (c.data.regs regFp + dst + room ≤ hb ∧ 0 < hb ∧
      hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + ltExtra (a.eval ρ).1 (a.eval ρ).2)) ∧
      (hb ≤ c.data.mem (c.data.regs regFp + (dst + 1)) ∧
        c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp ∧
        BlobAt w c.data.mem hb (c.data.regs regHp) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)))) (BitCodec.encode (a.eval ρ).1) ∧
        BlobAt w c.data.mem hb (c.data.regs regHp) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + 1)) (BitCodec.encode (a.eval ρ).2)))
    (B0 := fun c => c.data.regs regHp + ltX ℓ Pt _ _ (a.eval ρ))
    (hD.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [hp, t0, BTime, ltX, ltExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, ⟨hdr, hb0, hbh, hfit⟩, hbx, hx2, hBx, hBy⟩ hc'

end OKT

/-! ## 4. Shared `BlockPostTouched` Loop Helpers for `Inline/*` -/

section InlinePostHelpers

private theorem bitLoop_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL a d S₀ P₀ N stepS B0 lb : Nat) (body : List (RAMInstr numRegs))
    (hlb : body.length = lb) (hsimp : isSimpleAll body = true)
    (hstep : ∀ c : RAMCfg numRegs, c.data.regs xW = w → c.data.regs xA = a → c.data.regs xD = d →
      a + c.data.regs xS / w + 1 < B0 → d + c.data.regs xP / w + 1 < B0 →
      (execs body c).data.regs xS = c.data.regs xS + stepS ∧
      (execs body c).data.regs xP = c.data.regs xP + 9 ∧
      (∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → (execs body c).data.regs i = c.data.regs i) ∧
      InstrsTouchedBelow B0 body c)
    (hstep_pos : 0 < stepS)
    (ha : ∀ j < N, a + (S₀ + stepS * j) / w + 1 < B0)
    (hd : ∀ j < N, d + (P₀ + 9 * j) / w + 1 < B0)
    (hb : BlockAt p oL (.branch (.eq xS xE) (oL + lb + 2) :: (body ++ [.jump oL]))) :
    BlockPostTouched (spec := spec) w M p oL (lb + 2)
      (fun c => c.data.regs xW = w ∧ c.data.regs xA = a ∧ c.data.regs xD = d ∧
        c.data.regs xE = S₀ + stepS * N ∧ c.data.regs xS = S₀ ∧ c.data.regs xP = P₀)
      (fun c c' => c'.data.regs xS = S₀ + stepS * N ∧ c'.data.regs xP = P₀ + 9 * N ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c'.data.regs i = c.data.regs i)
      (fun _ => B0) := by
  subst hlb
  refine BlockPostTouched.param (fun c => c.data.regs) fun rs => ?_
  obtain ⟨hbr, hbody, hj⟩ := blockAt_while_parts (body := body) hb
  let Inv (c : RAMCfg numRegs) : Prop :=
    ∃ j ≤ N, c.data.regs xW = w ∧ c.data.regs xA = a ∧ c.data.regs xD = d ∧
      c.data.regs xE = S₀ + stepS * N ∧ c.data.regs xS = S₀ + stepS * j ∧ c.data.regs xP = P₀ + 9 * j ∧
      ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c.data.regs i = rs i
  have hLoop := BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B0)
    (.eq xS xE) Inv hbr hj (fun _ _ h => h) ?_
  · refine hLoop.mono
      (fun _ _ ⟨hrs, hW, hA, hD, hE, hS, hP⟩ =>
        ⟨0, Nat.zero_le _, hW, hA, hD, hE, by simpa using hS, by simpa using hP, fun i _ _ _ => by rw [hrs]⟩)
      (fun _ _ _ ⟨hrs, _⟩ _ ⟨⟨j, _, _, _, _, hE, hS, hP, hk⟩, hcnd⟩ => ?_) (fun _ _ _ => le_rfl)
    have hjN : j = N := by
      simp only [condHolds, hS, hE, decide_eq_true_eq] at hcnd
      exact Nat.eq_of_mul_eq_mul_left hstep_pos (by omega)
    subst hjN; exact ⟨hS, hP, fun i hi h1 h2 => by rw [hk i hi h1 h2, hrs]⟩
  · refine simple_blockPostTouched body hbody hsimp ?_
    rintro c _ ⟨⟨j, hle, hW, hA, hD, hE, hS, hP, hrs⟩, hne⟩ _
    have hjlt : j < N := by
      simp only [condHolds, hS, hE, decide_eq_false_iff_not] at hne
      rcases Nat.lt_or_eq_of_le hle with h | rfl; exact h; exact (hne rfl).elim
    obtain ⟨hS', hP', hk, hT⟩ := hstep c hW hA hD (by rw [hS]; exact ha j hjlt) (by rw [hP]; exact hd j hjlt)
    refine ⟨⟨j + 1, by omega, (hk xW (by decide) (by decide) (by decide)).trans hW,
      (hk xA (by decide) (by decide) (by decide)).trans hA,
      (hk xD (by decide) (by decide) (by decide)).trans hD,
      (hk xE (by decide) (by decide) (by decide)).trans hE,
      by rw [hS', hS, Nat.mul_add]; omega, by rw [hP', hP]; omega,
      fun i hi h1 h2 => (hk i hi h1 h2).trans (hrs i hi h1 h2)⟩, hT⟩

theorem copyLoop_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL a d S₀ P₀ N B0 : Nat)
    (ha : ∀ j < N, a + (S₀ + 9 * j) / w + 1 < B0)
    (hd : ∀ j < N, d + (P₀ + 9 * j) / w + 1 < B0)
    (hb : BlockAt p oL (copyLoop oL)) :
    BlockPostTouched (spec := spec) w M p oL 38
      (fun c => c.data.regs xW = w ∧ c.data.regs xA = a ∧ c.data.regs xD = d ∧
        c.data.regs xE = S₀ + 9 * N ∧ c.data.regs xS = S₀ ∧ c.data.regs xP = P₀)
      (fun c c' => c'.data.regs xS = S₀ + 9 * N ∧ c'.data.regs xP = P₀ + 9 * N ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c'.data.regs i = c.data.regs i)
      (fun _ => B0) :=
  bitLoop_postTouched oL a d S₀ P₀ N 9 B0 36 bodyCode rfl rfl (fun c hW hA hD ha' hd' => by
    obtain ⟨hR, -, kR⟩ := rdCode_tch (B0 := B0) (c := c) (by rw [hW, hA]; exact ha')
    obtain ⟨hW', kW⟩ := wrCode_tch (B0 := B0) (c := execs rdCode c) (by
      rw [kR xD (by decide), kR xP (by decide), kR xW (by decide), hD, hW]; exact hd')
    refine ⟨(by
        simp only [bodyCode, execs_append]
        simp +decide only [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]
        rw [kW xS (by decide), kR xS (by decide)]),
      (by
        simp only [bodyCode, execs_append]
        simp +decide only [stepCode, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]
        rw [kW xP (by decide), kR xP (by decide)]),
      fun i hi h1 h2 => by
        obtain ⟨_, _, _, _, h15⟩ := regs_lt11_ne_u i hi
        simp only [bodyCode, execs_append]; simp +decide only [stepCode, execs_cons, execs_nil,
          exec, set_regs, Function.update_apply, h1, h2, h15, ite_false]
        exact (kW i hi).trans (kR i hi),
      by unfold bodyCode; simp only [instrsTouchedBelow_append, execs_append]
         exact ⟨⟨hR, hW'⟩, by simp [stepCode, InstrsTouchedBelow, InstrTouchedBelow]⟩⟩)
    (by omega) ha hd hb

theorem convLoop_postTouched {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL a d P₀ N B0 : Nat)
    (ha : ∀ j < N, a + (8 * j) / w + 1 < B0)
    (hd : ∀ j < N, d + (P₀ + 9 * j) / w + 1 < B0)
    (hb : BlockAt p oL (convLoop oL)) :
    BlockPostTouched (spec := spec) w M p oL 44
      (fun c => c.data.regs xW = w ∧ c.data.regs xA = a ∧ c.data.regs xD = d ∧
        c.data.regs xE = 8 * N ∧ c.data.regs xS = 0 ∧ c.data.regs xP = P₀)
      (fun c c' => c'.data.regs xS = 8 * N ∧ c'.data.regs xP = P₀ + 9 * N ∧
        ∀ i : Fin numRegs, i.val < 11 → i ≠ xS → i ≠ xP → c'.data.regs i = c.data.regs i)
      (fun _ => B0) :=
  (bitLoop_postTouched oL a d 0 P₀ N 8 B0 42 cbodyCode rfl rfl (fun c hW hA hD ha' hd' => by
    obtain ⟨hR, -, kR⟩ := rdCode_tch (B0 := B0) (c := c) (by rw [hW, hA]; exact ha')
    have kFx : ∀ i : Fin numRegs, i.val < 11 → (execs fixCode (execs rdCode c)).data.regs i =
        (execs rdCode c).data.regs i := fun i hi => by
      obtain ⟨_, _, h13, h14, h15⟩ := regs_lt11_ne_u i hi
      simp +decide only [fixCode, execs_cons, execs_nil, exec, set_regs, Function.update_apply,
        h13, h14, h15, ite_false]
    obtain ⟨hW', kW⟩ := wrCode_tch (B0 := B0) (c := execs fixCode (execs rdCode c)) (by
      rw [kFx xD (by decide), kR xD (by decide), kFx xP (by decide), kR xP (by decide),
        kFx xW (by decide), kR xW (by decide), hD, hW]; exact hd')
    refine ⟨(by
        simp only [cbodyCode, execs_append]
        simp +decide only [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]
        rw [kW xS (by decide), kFx xS (by decide), kR xS (by decide)]),
      (by
        simp only [cbodyCode, execs_append]
        simp +decide only [step8Code, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false]
        rw [kW xP (by decide), kFx xP (by decide), kR xP (by decide)]),
      fun i hi h1 h2 => by
        obtain ⟨_, _, _, _, h15⟩ := regs_lt11_ne_u i hi
        simp only [cbodyCode, execs_append]; simp +decide only [step8Code, execs_cons, execs_nil,
          exec, set_regs, Function.update_apply, h1, h2, h15, ite_false]
        exact (kW i hi).trans ((kFx i hi).trans (kR i hi)),
      by unfold cbodyCode; simp only [instrsTouchedBelow_append, execs_append]
         exact ⟨⟨⟨hR, fixCode_instrsTouchedBelow B0 _⟩, hW'⟩, step8Code_instrsTouchedBelow B0 _⟩⟩)
    (by omega) (fun j hj => by simpa using ha j hj) hd hb).mono
    (fun _ _ h => by simpa using h) (fun _ _ _ _ _ h => by simpa using h) (fun _ _ _ => le_rfl)

theorem deconvLoop_postTouched_of_blob {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (oL hbase hp x d n q0 B0 : Nat) (bs : List (BitVec 8))
    (m0 m1 : Nat → Nat) (rs : Fin numRegs → Nat)
    (hw : 16 ≤ w) (hfS0 : Fits w (9 * n)) (hfP0 : Fits w (8 * n))
    (hfa : Fits w (x + 1 + 9 * bs.length / w + 1)) (hfd : Fits w (d + 8 * n / w + 1))
    (hBlob : BlobAt w m0 hbase hp x (BitCodec.encode bs))
    (hlow1 : ∀ y < hp, m1 y = m0 y) (hhpd : hp ≤ d)
    (haB : hp < B0) (hdB : ∀ j < n, d + (8 * j) / w + 1 < B0)
    (hb : BlockAt p oL (deconvLoop oL)) :
    BlockPostTouched (spec := spec) w M p oL 44
      (DeconvInv w (x + 1) d n bs.length bs m1 rs q0 n)
      (fun _ c' => DeconvInv w (x + 1) d n bs.length bs m1 rs q0 0 c') (fun _ => B0) := by
  have hw0 : 0 < w := by omega
  have hl : (BitCodec.encode bs).length = 9 * bs.length + 1 := by rw [encode_bytes_dB, frameF_length]
  obtain ⟨-, -, hxp, hunp⟩ := hBlob; rw [hl] at hxp
  have hsrcW : ∀ t, t < 9 * bs.length + 1 → x + 1 + t / w < hp := fun t ht => by
    have := div_lt_wordsFor hw0 ht; omega
  have hbits : ∀ t (ht : t < 9 * bs.length + 1), sb w m1 (x + 1) t =
      (frameF bs.length (dB bs))[t]'(by rw [frameF_length]; exact ht) := fun t ht => by
    have hsrc := (unpackWords_eq_iff_sb hw0 m0 (x + 1) (BitCodec.encode bs)).mp hunp t (by rw [hl]; exact ht)
    have e : (BitCodec.encode bs)[t]'(by rw [hl]; exact ht) =
        (frameF bs.length (dB bs))[t]'(by rw [frameF_length]; exact ht) := by simp only [encode_bytes_dB]
    rw [← e, ← hsrc]; unfold sb; rw [hlow1 _ (hsrcW t ht)]
  have hfr : ∀ i < bs.length, sb w m1 (x + 1) (9 * i) = true := fun i hi => by
    rw [hbits _ (by omega), frameF_getElem]; simp [show 9 * i ≠ 9 * bs.length by omega]
  have hend : sb w m1 (x + 1) (9 * bs.length) = false := by
    rw [hbits _ (by omega), frameF_getElem]; simp
  have hdat : ∀ i t, i < bs.length → t < 8 → sb w m1 (x + 1) (9 * i + 1 + t) = dB bs (8 * i + t) :=
    fun i t hi ht => by
      rw [hbits _ (by omega), frameF_getElem]
      have e1 : (9 * i + 1 + t) % 9 = t + 1 := by omega
      have e2 : (9 * i + 1 + t) / 9 = i := by omega
      simp only [show 9 * i + 1 + t ≠ 9 * bs.length by omega, ite_false, e1, e2, show t + 1 ≠ 0 by omega]; congr 1
  obtain ⟨_, hLoopDet⟩ := deconvLoop_det (spec := spec) (w := w) (M := M) (p := p) oL hb (x + 1) d n
    bs.length bs m1 rs q0 hw hfS0 hfa hfP0 hfd (fun t ht => lt_of_lt_of_le (hsrcW t ht) hhpd) hfr hend hdat rfl
  obtain ⟨hbr, hbody, hj⟩ := blockAt_while_parts (body := dbodyCode) hb
  have hBT : BlockTouched (spec := spec) w M p oL 44
      (DeconvInv w (x + 1) d n bs.length bs m1 rs q0 n) (fun _ => B0) := by
    let Inv (c : RAMCfg numRegs) : Prop := ∃ k ≤ n, DeconvInv w (x + 1) d n bs.length bs m1 rs q0 k c
    refine (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B0)
      (.eq xP xE) Inv hbr hj (fun _ _ ⟨k, hk, hI⟩ => ⟨k, hk, by simpa [DeconvInv, goto] using hI⟩) ?_).mono
      (fun _ _ h => ⟨n, le_rfl, h⟩) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ => le_rfl) |>.toBlockTouched
    intro T c c' hpc ⟨⟨k, hkn, hIk⟩, hne⟩ hc'
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · obtain ⟨_, _, _, _, _, _, hE, _, _, hP, _⟩ := hIk; simp [condHolds, hE, hP] at hne
      · exact hpos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
    have hD := dbody_det (spec := spec) (w := w) (M := M) (p := p) (oL + 1) hbody
      (x + 1) d n bs.length bs m1 rs q0 m hw hfS0 hfa hfP0 hfd
      (fun t ht => lt_of_lt_of_le (hsrcW t ht) hhpd) hfr hend hdat rfl
    have hT : BlockPostTouched (spec := spec) w M p (oL + 1) 42
        (DeconvInv w (x + 1) d n bs.length bs m1 rs q0 (m + 1))
        (fun _ c'' => DeconvInv w (x + 1) d n bs.length bs m1 rs q0 m c'') (fun _ => B0) :=
      simple_blockPostTouched dbodyCode hbody dbodyCode_isSimpleAll fun c0 hpc0 hI0 _ => by
        have ⟨_, _, hW0, _, hA0, hD0, _, _, hS0, hP0, _⟩ := hI0
        refine ⟨(hD.facts hpc0 hI0).2.1, dbodyCode_tch (B0 := B0) (c := c0) ?_ ?_⟩
        · rw [hA0, hS0, hW0]
          rcases Nat.lt_or_ge (n - (m + 1)) bs.length with hlt | hge
          · rw [Nat.min_eq_left (Nat.le_of_lt hlt)]
            have := hsrcW (9 * (n - (m + 1))) (by omega); omega
          · have : x + 1 + (9 * bs.length) / w + 1 ≤ hp := by
              have := div_lt_wordsFor hw0 (show 9 * bs.length < 9 * bs.length + 1 by omega); omega
            rw [Nat.min_eq_right hge]; omega
        · rw [hD0, hP0, hW0]; exact hdB (n - (m + 1)) (by omega)
    obtain ⟨hpc', hIm, ht⟩ := hT T c c' hpc hIk hc'
    exact ⟨hpc', ⟨m, by omega, hIm⟩, ht⟩
  exact BlockPostTouched.of_detB hLoopDet hBT

end InlinePostHelpers

end Computational.Proofs.WordRAM.Compile.Touched.Templates.BytesAndConv
