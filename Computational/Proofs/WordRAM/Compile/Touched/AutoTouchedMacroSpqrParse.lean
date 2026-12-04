/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroTac  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseBlockDet  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Templates.BytesOps

/-!
# Compositional Touched-Address Proof for `spqrParseBlock` (`AutoTouchedMacroSpqrParse`)

Consolidates all 11 SPQR state-parse touched sidecar modules (`spqrPrologue`, `spqrBody`,
`spqrLoop`, `spqrPostCheck`, `spqrParseBlock`) into a single model-free touched proof paired
with the upstream `DetB` theorems (`spqrPrologue_det`, `spqrBody_det`, `spqrLoop_det`,
`spqrPostCheck_det`) via `BlockPostTouched.of_detB`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrParse

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll execs_cons execs_nil
  execs_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode iteCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrSplitTypes (SpqrMState spqrMInit
  spqrMMeasure spqrMRunAux SpqrParseMPost)
open Computational.Proofs.WordRAM.Compile.Templates.SignalMsgParse (rW rMask rPtr rBuf rRem
  rEnd rPos rDepth rMode rAcc rShift t1 t2 t3 fastReadCode slowReadCode readByteBlock SmBufSync)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParse (KeyTableAt KeyTableAt_upd
  SpqrCoreInv SpqrMInv SpqrStateInv ValidModeTarget c0_rMode c0_t2 c0_t3 c103_t2 c104_t2 c105_t2
  c106_t2 c126_t2 c128_t2 c153_t3 c1_t1 c1_t3 c233_t2 c253_t2 c2_t3 c350_t3 c361_t2 c4_t2 c63_t3
  c7_t2 c8_t2 c96_t2 contFirstCode encCtx encMT encMTMode3 endGrpSubCode endGrpTopCode
  enterKind1Init enterKind1Pre enterKind2Init enterKind2Pre enterKind3 enterKind8Ge enterKind8Lt
  enterKind8Pre enterKindDir enterKindTree enterOneFlag enterRowLoadMeta enterRowPushCode
  enterRowSub enterSub10Push enterSub10Tail enterSub5Push enterSub5Tail enterSub7Disp
  enterSub7FlipCode enterSub7Ok enterSub7Push enterSub7VtPre fusePosChk groupDispBody
  groupOtherTailIte groupStartCode grpDepthPre grpLoadTop keyDisp keyStartGroup0 keyTableCell
  keyTailOtherIte mode8Disp mode8WriteCode popLvl1 popLvl1Inner popLvl1Ite popLvl1_length popLvl2
  popLvl2Inner popLvl2Ite popLvl2_length popLvl3 popLvl3Inner popLvl3Ite popLvl3_length popOneCode
  popOneCode_length postChk postErr postFinOk postGenGt1 postGenGt1_length postLoop82
  postLoop82Adv postLoop82Body postLoop82Clr postLoop82Init postLoop82Pre postLoop82_length
  postNorm95 postNorm95Clr postNorm95Pre postNorm95_length postNorm99 postNorm99Clr postNorm99Pre
  postNorm99_length postNormSet1 postOkGenIte postOkGenIte_length postOkPre postOkPre_length
  postProtect postProtect_length proFin proHdr proInnerBody proInnerPost proInnerPre proMaskInit
  proMaskSetupA proMaskSetupB proMeta proOuter21 proOuterBody proOuterMid proOuterPost proPatchAll
  proPatchRest proRow3 proRow3Body proRow3Pre proSetup proWriteUnk proZ8 proZ9 proZLoop rHpBase
  rowFlagSlot rowMeta126 rowOf_le_twenty schemaDispBody shr32_t2 skipBytesAdvSync skipBytesTail
  skipFixedArm skipFixedOk spqrBody spqrBody_length spqrByteIte spqrContOkCode spqrFailCode
  spqrFailCode_length spqrLoop spqrLoop_length spqrMInit_inv spqrMInv_curEnd_le
  spqrMInv_msgDepth_le spqrMRunAux_fuel_irrel spqrMergeOkCode spqrParseBlock spqrPopActive
  spqrPopActive_length spqrPopGuardIte spqrPopGuardPre spqrPopGuardPre_length spqrPopSlow
  spqrPopSlowIte spqrPopSlowPre spqrPopSlowPre_length spqrPopSlow_length spqrPopTail
  spqrPopTail_length spqrPostCheck spqrPrologue spqrPrologue_length spqrTermArm subPosPre
  tblHitCode termKeyIte termMergeIte termValIte unkLookupCode unkWtEntry val103orU64
  val103orU64Ite val103orU64_length val103to107 val103to107Ite val103to107_length valBoolClamp
  valBoolCode valBoolCode_length valBoolStore valDisp valGe232 valSliceDirectPre valSliceLinkCode
  valSliceStampTail valU32Code valU32DirectPre valU32LinkCode valU32MaskPre valU32StampTail
  valU64Disp valU64Disp_length valU64Hi valU64HiIte valU64Hi_length valU64Ite valU64_12 valU64_15
  valU64_83 validMsgTiers_len wt3Pre)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseKeyDet (SpqrCoreOrErr
  spqrCoreOrErr_of_core spqrErrInv_of_err)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue (SymVal SymRegs
  SymState symStep symExec symExecTree CodeTree symInit symPatchTree symPatchCode symFinalOpt
  symFinal_isSome symFinal spqrPrologue_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParseLoopDet (SpqrLoopStateInv
  spqrBody_det spqrLoop_det)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePost (SpqrCoreOrErrLocal
  spqrPostCheck_det)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow instrsTouchedBelow_append BlockTouched BlockExitsTouched)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  blockAt_of_eq blockAt_cons_wp blockAt_while_parts blockAt_iteCode_parts BlockPostTouched
  PostTouched simple_blockPostTouched isNoMemSimpleAll isSimpleAll_of_noMemSimpleAll
  noMemSimpleAll_instrsTouchedBelow execs_mem_of_noMemSimpleAll progPreserves execs_preserves
  execs_noStore)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (CfgSpec cfgCheck
  cfgCheck_mono shiftInstr shiftCode shiftCode_nil shiftCode_cons shiftCode_append
  shiftCode_iteCode)

/-! ## §0. Shared tactics & combinators -/

local syntax "psimp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| psimp [$ls,*]) =>
    `(tactic| (
      simp +decide only [InstrsTouchedBelow, InstrTouchedBelow, execs_cons, execs_nil, exec,
        RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
        List.cons_append, List.nil_append, true_and, and_true, $ls,*]
      all_goals (repeat' refine And.intro ?_ ?_)
      all_goals (repeat rw [ite_eq_right (by omega)])
      all_goals ((try split_ifs) <;> omega)))

local syntax "det_simp_at" ident "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| det_simp_at $h:ident [$ls,*]) =>
    `(tactic| simp +decide only [execs_cons, execs_nil, exec, goto, RAMBinOp.eval,
        set_regs, set_mem, MainSecurity.RAMData.set, Function.update_apply,
        ite_true, ite_false, List.cons_append, List.nil_append, $ls,*] at $h:ident)

private theorem blockAt_of_code {p : RAMProgram numRegs} {f : Nat → List (RAMInstr numRegs)}
    {o1 o2 : Nat} (hb : BlockAt p o1 (f o2)) (heq : o1 = o2) : BlockAt p o2 (f o2) :=
  heq ▸ hb

private theorem shiftCode_simple (δ : Nat) (cs : List (RAMInstr numRegs))
    (hs : isSimpleAll cs = true := by decide) : shiftCode δ cs = cs := by
  induction cs with
  | nil => rfl
  | cons i rest ih =>
    cases i <;> simp only [isSimpleAll, Computational.Proofs.WordRAM.Compile.Touched.Basic.isSimple,
      Bool.and_eq_true] at hs
    all_goals try exact absurd hs.1 (by decide)
    all_goals simp only [shiftCode_cons, shiftInstr, ih hs.2]

section Combinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem pt_simple {o len B : Nat} (is : List (RAMInstr numRegs))
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hsimp : isSimpleAll is = true := by decide)
    (htch : ∀ c, Pre c → InstrsTouchedBelow B is c)
    (hpost : ∀ c, Pre c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o len Pre Post B := by
  subst hlen
  exact simple_blockPostTouched is hb hsimp fun c _ hc _ => ⟨hpost c hc, htch c hc⟩

private theorem pt_noMem {o len B : Nat} (is : List (RAMInstr numRegs))
    {Pre Post : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hnm : isNoMemSimpleAll is = true := by decide)
    (hpost : ∀ c, Pre c → Post (execs is c)) :
    PostTouched (spec := spec) w M p o len Pre Post B :=
  pt_simple is hb hlen (isSimpleAll_of_noMemSimpleAll hnm)
    (fun c _ => noMemSimpleAll_instrsTouchedBelow B hnm c) hpost

private theorem pt_ite {o le lt B : Nat} (cnd : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {Pre Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hle : e.length = le := by rfl) (hlt : t.length = lt := by rfl)
    (hE : BlockAt p (o + 1) e → PostTouched (spec := spec) w M p (o + 1) le Pre Post B)
    (hT : BlockAt p (o + le + 2) t → PostTouched (spec := spec) w M p (o + le + 2) lt Pre Post B)
    (hPre : ∀ c pc', Pre c → Pre (goto c pc') := by intro _ _ h; exact h)
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h) :
    PostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  subst hle; subst hlt
  obtain ⟨_, hbE, _, hbT⟩ := blockAt_iteCode_parts hb
  exact PostTouched.of_iteCode cnd e t hb hPost (hE hbE) (hT hbT)
    (fun c _ hc _ => hPre c _ hc) (fun c _ hc _ => hPre c _ hc)

private theorem pt_iteC {o le lt B : Nat} (cnd : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {Pre PreE PreT Post : RAMCfg numRegs → Prop}
    (hb : BlockAt p o (iteCode cnd e t o))
    (hle : e.length = le := by rfl) (hlt : t.length = lt := by rfl)
    (hE : BlockAt p (o + 1) e → PostTouched (spec := spec) w M p (o + 1) le PreE Post B)
    (hT : BlockAt p (o + le + 2) t → PostTouched (spec := spec) w M p (o + le + 2) lt PreT Post B)
    (hPE : ∀ c, Pre c → condHolds c cnd = false → PreE (goto c (o + 1)))
    (hPT : ∀ c, Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)))
    (hPost : ∀ c pc', Post c → Post (goto c pc') := by intro _ _ h; exact h) :
    PostTouched (spec := spec) w M p o (le + 2 + lt) Pre Post B := by
  subst hle; subst hlt
  obtain ⟨_, hbE, _, hbT⟩ := blockAt_iteCode_parts hb
  exact PostTouched.of_iteCode cnd e t hb hPost (hE hbE) (hT hbT)
    (fun c _ hc hcf => hPE c hc hcf) (fun c _ hc hct => hPT c hc hct)

private def hpCfgSpec (keep : Fin numRegs → Bool) (bound : Nat) : CfgSpec numRegs :=
  { fReg := regHp, hReg := regHp, wReg := rW, dReg := regHp, pReg := rPos,
    keep := keep, allowFRd := fun off => decide (0 ≤ off ∧ off < bound),
    allowFWr := fun off => decide (0 ≤ off ∧ off < bound) }

private theorem pt_cfgHp {o len hp bound B : Nat}
    (keep : Fin numRegs → Bool) (code0 : List (RAMInstr numRegs))
    (hb : BlockAt p o (shiftCode o code0)) (hlen : code0.length = len := by rfl)
    (hchk : cfgCheck (hpCfgSpec keep bound) code0 = true := by decide) (hB : hp + bound ≤ B)
    (hpos : 0 < bound := by omega) :
    BlockPostTouched (spec := spec) w M p o len
      (fun c => c.data.regs regHp = hp)
      (fun c c' => c'.data.regs regHp = hp ∧ ∀ i, keep i = true → c'.data.regs i = c.data.regs i)
      (fun _ => B) := by
  have hM := cfgCheck_mono (spec := spec) (w := w) (M := M) (p := p) (o := o) (len := len)
    (hpCfgSpec keep bound) code0 hp 0 0 0 0 0 0 (fun _ => False) (fun _ => 0) (fun _ => B) hb hlen hchk
    (Nat.zero_le _) (fun _ _ _ => le_rfl) (fun _ h => by cases h)
    (fun _ _ _ _ _ h => h) (fun h => by cases h) (fun _ _ h => h) (fun h => by cases h)
    (fun off hor _ a ha _ _ => by rcases hor with h | h <;> simp only [hpCfgSpec, decide_eq_true_eq] at h <;> omega)
    (fun h => by cases h) (fun _ _ => by simp only [hpCfgSpec]; omega) (fun h => by cases h)
  intro T c c' hpc hH hc'
  obtain ⟨hpc', ⟨hInv, _, hkr, _⟩, hT⟩ := hM T c c' hpc
    ⟨Nat.zero_le _, hH, (fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h),
     (fun _ h => by cases h), fun _ h => False.elim h⟩ hc'
  exact ⟨hpc', ⟨hInv.2.1, hkr⟩, hT⟩

end Combinators

/-! ## §1. `spqrPrologue` (606 instrs) -/

section Prologue

private theorem symRegs_get_set (s : SymRegs) (rd r : Fin numRegs) (v : SymVal) :
    (s.set rd v).get r = if r = rd then some v else s.get r := by
  rcases rd with ⟨d, hd⟩; rcases r with ⟨q, hq⟩; simp only [Fin.mk.injEq]
  have : d < 16 := hd; have : q < 16 := hq
  interval_cases d <;> interval_cases q <;> rfl

private def TMatch (hp aux : Nat) (st : SymState) (c : RAMCfg numRegs) : Prop :=
  ∀ (r : Fin numRegs) (v : SymVal), st.regs.get r = some v → c.data.regs r = v.eval hp aux

private theorem tmatch_set {hp aux : Nat} {st : SymState} {c c' : RAMCfg numRegs}
    {rd : Fin numRegs} {v : SymVal}
    (hm : TMatch hp aux st c) (hrd : c'.data.regs rd = v.eval hp aux)
    (hro : ∀ r, r ≠ rd → c'.data.regs r = c.data.regs r) :
    TMatch hp aux { st with regs := st.regs.set rd v } c' := by
  intro r v' hv; dsimp only at hv; rw [symRegs_get_set] at hv
  by_cases hr : r = rd
  · subst hr; simp only [ite_true, Option.some.injEq] at hv; subst hv; exact hrd
  · simp only [hr, ite_false] at hv; rw [hro r hr]; exact hm r v' hv

private theorem symStep_touched {hp aux B : Nat} {i : RAMInstr numRegs} {st st' : SymState}
    {c : RAMCfg numRegs} (_hB1 : hp + 130 ≤ B) (hB2 : aux + 2700 ≤ B) (hA : hp + 118 ≤ aux)
    (hm : TMatch hp aux st c) (hs : symStep i st = some st') :
    InstrTouchedBelow B i c ∧ TMatch hp aux st' (exec i c) ∧
      (exec i c).data.mem (hp + 117) = c.data.mem (hp + 117) := by
  cases i with
  | const rd k =>
    simp only [symStep] at hs; split_ifs at hs; injection hs with hs'; subst hs'
    exact ⟨trivial, tmatch_set hm (by simp [exec, set_regs, SymVal.eval])
      (fun _ hr => by simp [exec, set_regs, Function.update_of_ne hr]), rfl⟩
  | bin bop rd r1 r2 =>
    cases bop with
    | add =>
      simp only [symStep] at hs
      cases h1 : st.regs.get r1 with
      | none => simp [h1] at hs
      | some v1 =>
        cases h2 : st.regs.get r2 with
        | none => simp [h1, h2] at hs
        | some v2 =>
          simp only [h1, h2] at hs
          cases ha : Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue.symAdd v1 v2 with
          | none => simp [ha] at hs
          | some v =>
            simp only [ha] at hs; split_ifs at hs; injection hs with hs'; subst hs'
            have hadd : v.eval hp aux = v1.eval hp aux + v2.eval hp aux := by
              cases v1 <;> cases v2 <;>
                simp [Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue.symAdd] at ha <;>
                subst ha <;> dsimp [SymVal.eval] <;> omega
            exact ⟨trivial, tmatch_set hm (by simp [exec, set_regs, RAMBinOp.eval, hm r1 v1 h1, hm r2 v2 h2, hadd])
              (fun _ hr => by simp [exec, set_regs, Function.update_of_ne hr]), rfl⟩
    | mul =>
      simp only [symStep] at hs
      cases h1 : st.regs.get r1 with
      | none => simp [h1] at hs
      | some v1 =>
        rw [h1] at hs
        cases v1 with
        | hpOff _ | auxOff _ => simp at hs
        | const a =>
          cases h2 : st.regs.get r2 with
          | none => rw [h2] at hs; simp at hs
          | some v2 =>
            rw [h2] at hs
            cases v2 with
            | hpOff _ | auxOff _ => simp at hs
            | const b =>
              dsimp only at hs; split_ifs at hs; injection hs with hs'; subst hs'
              exact ⟨trivial, tmatch_set hm
                (by simp [exec, set_regs, RAMBinOp.eval, SymVal.eval, hm r1 _ h1, hm r2 _ h2])
                (fun _ hr => by simp [exec, set_regs, Function.update_of_ne hr]), rfl⟩
    | sub | div | mod | and | or | xor | shiftLeft | shiftRight => simp [symStep] at hs
  | store ra rv =>
    simp only [symStep] at hs
    cases ha : st.regs.get ra with
    | none => simp [ha] at hs
    | some va =>
      rw [ha] at hs
      cases va with
      | const _ => simp at hs
      | hpOff off =>
        cases hv : st.regs.get rv with
        | none => rw [hv] at hs; simp at hs
        | some vv =>
          rw [hv] at hs; dsimp only at hs; split_ifs at hs with hcond
          simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
          cases hm9 : Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue.Trie.setM 9 st.hpMem off vv with
          | none => rw [hm9] at hs; simp at hs
          | some _ =>
            rw [hm9] at hs; injection hs with hs'; subst hs'
            have hra := hm ra _ ha; simp only [SymVal.eval] at hra
            exact ⟨show c.data.regs ra < B by omega, fun r v' hv' => hm r v' hv',
              by simp only [exec, hra]; rw [Function.update_of_ne (by omega)]⟩
      | auxOff off =>
        cases hv : st.regs.get rv with
        | none => rw [hv] at hs; simp at hs
        | some vv =>
          rw [hv] at hs; dsimp only at hs; split_ifs at hs with hcond
          simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
          cases hm12 : Computational.Proofs.WordRAM.Compile.Templates.SpqrStateParsePrologue.Trie.setM 12 st.auxMem off vv with
          | none => rw [hm12] at hs; simp at hs
          | some _ =>
            rw [hm12] at hs; injection hs with hs'; subst hs'
            have hra := hm ra _ ha; simp only [SymVal.eval] at hra
            exact ⟨show c.data.regs ra < B by omega, fun r v' hv' => hm r v' hv',
              by simp only [exec, hra]; rw [Function.update_of_ne (by omega)]⟩
  | copy _ _ | load _ _ | jump _ | branch _ _ | rand _ _ | query _ _ _ _ | «macro» _ _ _ _ _ | halt =>
    simp [symStep] at hs

private theorem symExec_touched {hp aux B : Nat}
    (hB1 : hp + 130 ≤ B) (hB2 : aux + 2700 ≤ B) (hA : hp + 118 ≤ aux) :
    ∀ (code : List (RAMInstr numRegs)) {st st' : SymState} {c : RAMCfg numRegs},
      TMatch hp aux st c → symExec code st = some st' →
      InstrsTouchedBelow B code c ∧ TMatch hp aux st' (execs code c) ∧
        (execs code c).data.mem (hp + 117) = c.data.mem (hp + 117)
  | [], _, _, _, hm, hs => by injection hs with hs'; subst hs'; exact ⟨trivial, hm, rfl⟩
  | i :: is, st, _, c, hm, hs => by
    simp only [symExec] at hs
    cases h1 : symStep i st with
    | none => rw [h1] at hs; simp at hs
    | some st1 =>
      rw [h1] at hs
      obtain ⟨hT1, hm1, hmem1⟩ := symStep_touched hB1 hB2 hA hm h1
      obtain ⟨hT2, hm2, hmem2⟩ := symExec_touched hB1 hB2 hA is hm1 hs
      exact ⟨⟨hT1, hT2⟩, hm2, by rw [execs_cons, hmem2, hmem1]⟩

private theorem symExecTree_touched {hp aux B : Nat}
    (hB1 : hp + 130 ≤ B) (hB2 : aux + 2700 ≤ B) (hA : hp + 118 ≤ aux) :
    ∀ (tr : CodeTree) {st st' : SymState} {c : RAMCfg numRegs},
      TMatch hp aux st c → symExecTree tr st = some st' →
      InstrsTouchedBelow B tr.toList c ∧ TMatch hp aux st' (execs tr.toList c) ∧
        (execs tr.toList c).data.mem (hp + 117) = c.data.mem (hp + 117)
  | .leaf code, _, _, _, hm, hs => symExec_touched hB1 hB2 hA code hm hs
  | .node l r, st, _, c, hm, hs => by
    simp only [symExecTree] at hs
    cases hl : symExecTree l st with
    | none => rw [hl] at hs; simp at hs
    | some st1 =>
      rw [hl] at hs
      obtain ⟨hTL, hmL, hmemL⟩ := symExecTree_touched hB1 hB2 hA l hm hl
      obtain ⟨hTR, hmR, hmemR⟩ := symExecTree_touched hB1 hB2 hA r hmL hs
      simp only [CodeTree.toList]; rw [instrsTouchedBelow_append, execs_append]
      exact ⟨⟨hTL, hTR⟩, hmR, by rw [hmemR, hmemL]⟩

private def isHpOff0 : Option SymVal → Bool | some (.hpOff c) => c == 0 | _ => false

private theorem symFinal_regHp' : symFinal.regs.get regHp = some (.hpOff 0) := by
  have h : isHpOff0 symFinal.regs.r0 = true := by decide
  show symFinal.regs.r0 = some (.hpOff 0)
  rcases hr : symFinal.regs.r0 with _ | (c | c | c) <;> simp_all [isHpOff0]

private theorem symPatchCode_length' : symPatchCode.length = 380 := by decide +kernel
private theorem symPatchCode_isSimpleAll : isSimpleAll symPatchCode = true := by decide +kernel

private theorem tmatch_symInit {hp aux : Nat} {c : RAMCfg numRegs}
    (hH : c.data.regs regHp = hp) (hA : c.data.regs rAcc = aux) (hS : c.data.regs rShift = 1) :
    TMatch hp aux symInit c := by
  intro r v hv; rcases r with ⟨r, hr⟩; have : r < 16 := hr
  interval_cases r <;> simp [symInit, SymRegs.get] at hv <;> subst hv <;>
    simp only [SymVal.eval, Nat.add_zero]
  · exact hH
  · exact hA
  · exact hS

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem spqrPrologue_blockTouched (dst o : Nat) (hb : BlockAt p o (spqrPrologue w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) :
    BlockTouched (spec := spec) w M p o 606
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (fun _ => hp + 9 * bs.length + 3200) := by
  set n := bs.length; set B := hp + 9 * n + 3200
  obtain ⟨hmx_len, _, hxh⟩ := blob_facts (by omega : 0 < w) hBlob
  have hx1 : x + 1 < hp := by generalize (9 * n) / w = qd at hxh; omega
  have hx : x < hp := by omega
  let ZInv (c : RAMCfg numRegs) : Prop :=
    c.data.regs regHp = hp ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
    c.data.regs rRem ≤ 19 ∧ c.data.regs t1 + 8 * c.data.regs rRem = hp + 153 ∧
    c.data.regs rDepth = n ∧ c.data.regs rPos = x + 1
  let MInv (c : RAMCfg numRegs) : Prop :=
    c.data.regs regHp = hp ∧ c.data.regs rShift = 1 ∧ c.data.regs rBuf = 0 ∧
    c.data.regs rAcc = hp + 400 + 3 * n ∧ c.data.mem (hp + 117) = x + 1
  let OInv (c : RAMCfg numRegs) : Prop :=
    MInv c ∧ c.data.regs rRem ≤ 21 ∧ c.data.regs rMode + c.data.regs rRem = hp + 221 ∧
    c.data.regs t1 + 128 * c.data.regs rRem = hp + 400 + 3 * n + 2688
  let IInv (c : RAMCfg numRegs) : Prop :=
    MInv c ∧ 1 ≤ c.data.regs rRem ∧ c.data.regs rRem ≤ 21 ∧
    c.data.regs rMode + c.data.regs rRem = hp + 221 ∧ c.data.regs rW ≤ 15 ∧
    c.data.regs t1 + 8 * c.data.regs rW + 128 * c.data.regs rRem = hp + 400 + 3 * n + 2816
  let JInv (c : RAMCfg numRegs) : Prop :=
    MInv c ∧ 1 ≤ c.data.regs rRem ∧ c.data.regs rRem ≤ 21 ∧
    c.data.regs rMode + c.data.regs rRem = hp + 221 ∧ 1 ≤ c.data.regs rW ∧ c.data.regs rW ≤ 15 ∧
    c.data.regs t1 + 8 * c.data.regs rW + 128 * c.data.regs rRem = hp + 400 + 3 * n + 2824
  let RInv (c : RAMCfg numRegs) : Prop :=
    MInv c ∧ c.data.regs rPos = 8 ∧ c.data.regs rRem ≤ 11 ∧
    c.data.regs t2 + 8 * c.data.regs rRem = hp + 400 + 3 * n + 482
  have hb0' : BlockAt p o ((proSetup w dst o ++ symPatchCode) ++ proFin w) := by
    simpa only [spqrPrologue, symPatchCode, List.append_assoc] using hb
  obtain ⟨hbSP, hbFin⟩ := blockAt_split_wp 581 hb0' (by have := symPatchCode_length'; simp [this])
  obtain ⟨hbSet, hbPat⟩ := blockAt_split_wp 201 hbSP (by simp)
  have hbSet' : BlockAt p o
      ((proHdr w dst ++ proZLoop (o + 23) ++
        (proMeta ++ proMaskSetupA ++ proMaskSetupB ++ proMaskInit) ++
        proOuter21 (o + 129)) ++ proRow3 (o + 190)) := by
    simpa only [proSetup, List.append_assoc] using hbSet
  obtain ⟨hbSO, hbR3⟩ := blockAt_split_wp 190 hbSet' (by simp)
  obtain ⟨hbSM, hbO21⟩ := blockAt_split_wp 129 hbSO (by simp)
  obtain ⟨hbHZ, hbMM⟩ := blockAt_split_wp 42 hbSM (by simp)
  obtain ⟨hbHdr, hbZ⟩ := blockAt_split_wp 23 hbHZ (by simp)
  have s1 : PostTouched (spec := spec) w M p o 23
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a) ZInv B :=
    pt_simple (proHdr w dst) hbHdr rfl rfl
      (fun c ⟨_, hF, hH, hm_arg, hlow⟩ => by
        have hmx' : c.data.mem x = 9 * n + 1 := by rw [hlow x hx, hmx_len]
        psimp [proHdr, hF, hH, hm_arg, hmx'])
      (fun c ⟨_, hF, hH, hm_arg, hlow⟩ => by
        have hmx' : c.data.mem x = 9 * n + 1 := by rw [hlow x hx, hmx_len]
        have hdiv9 : (9 * n + 1 - 1) / 9 = n := by omega
        psimp [ZInv, proHdr, hF, hH, hm_arg, hmx', hdiv9])
  obtain ⟨hbrZ, hbZ9, hjZ⟩ := blockAt_while_parts (cnd := .eq rRem rBuf) (body := proZ9) hbZ
  have s2 := (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B)
    (.eq rRem rBuf) ZInv hbrZ hjZ (fun _ _ h => h)
    (pt_simple proZ9 hbZ9 rfl rfl
      (fun _ ⟨⟨_, hS, hB0, _⟩, _⟩ => by psimp [proZ9, hS, hB0])
      (fun _ ⟨⟨hH, hS, hB0, hR, ht1, hD, hP⟩, hc⟩ => by
        simp only [condHolds, decide_eq_false_iff_not] at hc
        psimp [ZInv, proZ9, hH, hS, hB0, hD, hP]))).len_eq (len' := 19) rfl
  obtain ⟨hb123, hbInit⟩ := blockAt_split_wp 79 hbMM (by simp)
  obtain ⟨hb12, hbB⟩ := blockAt_split_wp 51 hb123 (by simp)
  obtain ⟨hbMeta, hbA⟩ := blockAt_split_wp 27 hb12 (by simp)
  have sMeta : PostTouched (spec := spec) w M p (o + 42) 27
      (fun c => ZInv c ∧ condHolds c (.eq rRem rBuf) = true) MInv B :=
    pt_simple proMeta hbMeta rfl rfl (fun _ ⟨⟨hH, hS, _, _, _, hD, _⟩, _⟩ => by psimp [proMeta, hH, hS, hD])
      (fun _ ⟨⟨hH, hS, hB0, _, _, hD, hP⟩, _⟩ => by psimp [MInv, proMeta, hH, hS, hB0, hD, hP])
  have sA : PostTouched (spec := spec) w M p (o + 42 + 27) 24 MInv (fun c => MInv c ∧ c.data.regs t1 = hp + 207) B :=
    pt_simple proMaskSetupA hbA rfl rfl (fun _ ⟨hH, hS, _⟩ => by psimp [proMaskSetupA, hH, hS])
      (fun _ ⟨hH, hS, hB0, hA, h117⟩ => by psimp [MInv, proMaskSetupA, hH, hS, hB0, hA])
  have sB : PostTouched (spec := spec) w M p (o + 42 + 51) 28 (fun c => MInv c ∧ c.data.regs t1 = hp + 207) MInv B :=
    pt_simple proMaskSetupB hbB rfl rfl (fun _ ⟨⟨hH, hS, _⟩, ht1⟩ => by psimp [proMaskSetupB, hH, hS, ht1])
      (fun _ ⟨⟨hH, hS, hB0, hA, h117⟩, ht1⟩ => by psimp [MInv, proMaskSetupB, hH, hS, hB0, hA, ht1])
  have sInit : PostTouched (spec := spec) w M p (o + 42 + 79) 8 MInv OInv B :=
    pt_simple proMaskInit hbInit rfl rfl (fun _ _ => by psimp [proMaskInit])
      (fun _ ⟨hH, hS, hB0, hA, h117⟩ => by psimp [OInv, MInv, proMaskInit, hH, hS, hB0, hA, h117])
  have s3 := ((sMeta.seq1 sA).seq1 sB).seq1 sInit
  obtain ⟨hbrO, hbOB, hjO⟩ := blockAt_while_parts (cnd := .eq rRem rBuf) (body := proOuterBody (o + 129 + 1)) hbO21
  obtain ⟨hbZMI, hbOPost⟩ := blockAt_split_wp 57 hbOB (by simp)
  obtain ⟨hbZM, hbIn⟩ := blockAt_split_wp 18 hbZMI (by simp)
  have sO1 : PostTouched (spec := spec) w M p (o + 129 + 1) 18
      (fun c => OInv c ∧ condHolds c (.eq rRem rBuf) = false) IInv B :=
    pt_simple (proZ8 ++ proOuterMid) hbZM rfl rfl (fun _ ⟨⟨⟨_, hS, _⟩, _⟩, _⟩ => by psimp [proZ8, proOuterMid, hS])
      (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hR, hMo, ht1⟩, hc⟩ => by
        simp only [condHolds, decide_eq_false_iff_not] at hc; psimp [IInv, MInv, proZ8, proOuterMid, hH, hS, hB0, hA])
  obtain ⟨hbrI, hbIB, hjI⟩ := blockAt_while_parts (cnd := .eq rW rBuf) (body := proInnerBody (o + 129 + 1 + 18 + 1)) hbIn
  obtain ⟨hbIPreIte, hbIPost⟩ := blockAt_split_wp 35 hbIB (by simp)
  obtain ⟨hbIPre, hbIIte⟩ := blockAt_split_wp 1 hbIPreIte (by simp)
  have sIPre : PostTouched (spec := spec) w M p (o + 129 + 1 + 18 + 1) 1
      (fun c => IInv c ∧ condHolds c (.eq rW rBuf) = false) (fun c => IInv c ∧ 1 ≤ c.data.regs rW) B :=
    pt_simple proInnerPre hbIPre rfl rfl (fun _ _ => by psimp [proInnerPre])
      (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hR1, hR2, hMo, hW, ht1⟩, hc⟩ => by
        simp only [condHolds, decide_eq_false_iff_not] at hc; psimp [IInv, MInv, proInnerPre, hH, hS, hB0, hA, h117])
  have sIIte : PostTouched (spec := spec) w M p (o + 129 + 1 + 18 + 1 + 1) 34
      (fun c => IInv c ∧ 1 ≤ c.data.regs rW) JInv B :=
    pt_ite (.eq t3 rBuf) (blockAt_of_eq _ hbIIte (by omega)) (le := 16) (lt := 16) rfl rfl
      (fun hbE => pt_simple proZ8 hbE rfl rfl (fun _ ⟨⟨⟨_, hS, _⟩, _⟩, _⟩ => by psimp [proZ8, hS])
        (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hR1, hR2, hMo, hW, ht1⟩, hW1⟩ => by psimp [JInv, MInv, proZ8, hH, hS, hB0, hA]))
      (fun hbT => pt_simple proWriteUnk hbT rfl rfl (fun _ ⟨⟨⟨_, hS, _⟩, _⟩, _⟩ => by psimp [proWriteUnk, hS])
        (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hR1, hR2, hMo, hW, ht1⟩, hW1⟩ => by psimp [JInv, MInv, proWriteUnk, hH, hS, hB0, hA]))
  have sIPost : PostTouched (spec := spec) w M p (o + 129 + 1 + 18 + 1 + 35) 2 JInv IInv B :=
    pt_simple proInnerPost hbIPost rfl rfl (fun _ _ => by psimp [proInnerPost])
      (fun _ ⟨⟨hH, hS, hB0, hA, h117⟩, hR1, hR2, hMo, hW1, hW, ht1⟩ => by psimp [IInv, MInv, proInnerPost, hH, hS, hB0, hA, h117])
  have sO2 := (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B)
    (.eq rW rBuf) IInv hbrI hjI (fun _ _ h => h) (((sIPre.seq1 sIIte).seq1 sIPost).len_eq (by simp))).len_eq (len' := 39) (by simp)
  have sO3 : PostTouched (spec := spec) w M p (o + 129 + 1 + 57) 2
      (fun c => IInv c ∧ condHolds c (.eq rW rBuf) = true) OInv B :=
    pt_simple proOuterPost hbOPost rfl rfl (fun _ _ => by psimp [proOuterPost])
      (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hR1, hR2, hMo, hW, ht1⟩, hc⟩ => by
        simp only [condHolds, decide_eq_true_eq] at hc; psimp [OInv, MInv, proOuterPost, hH, hS, hB0, hA, h117])
  have s4 := (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B)
    (.eq rRem rBuf) OInv hbrO hjO (fun _ _ h => h) (((sO1.seq1 sO2).seq1 sO3).len_eq (by simp))).len_eq (len' := 61) (by simp)
  obtain ⟨hbR3P, hbR3L⟩ := blockAt_split_wp 5 hbR3 (by simp)
  have sR3P : PostTouched (spec := spec) w M p (o + 190) 5
      (fun c => OInv c ∧ condHolds c (.eq rRem rBuf) = true) RInv B :=
    pt_simple proRow3Pre hbR3P rfl rfl (fun _ _ => by psimp [proRow3Pre])
      (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, _, _, _⟩, _⟩ => by psimp [RInv, MInv, proRow3Pre, hH, hS, hB0, hA, h117])
  obtain ⟨hbrR3, hbR3B, hjR3⟩ := blockAt_while_parts (cnd := .eq rRem rBuf) (body := proRow3Body) hbR3L
  have sR3L := (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B)
    (.eq rRem rBuf) RInv hbrR3 hjR3 (fun _ _ h => h)
    (pt_simple proRow3Body hbR3B rfl rfl (fun _ _ => by psimp [proRow3Body])
      (fun _ ⟨⟨⟨hH, hS, hB0, hA, h117⟩, hP, hR, ht2⟩, hc⟩ => by
        simp only [condHolds, decide_eq_false_iff_not] at hc; psimp [RInv, MInv, proRow3Body, hH, hS, hB0, hA, hP]))).len_eq (len' := 6) rfl
  have s5 := (sR3P.seq1 sR3L).conseq (fun _ h => h) fun _ _ _ h => h.1.1
  have s6 : PostTouched (spec := spec) w M p (o + 201) 380 MInv
      (fun c => c.data.regs regHp = hp ∧ c.data.mem (hp + 117) = x + 1) B :=
    (simple_blockPostTouched symPatchCode hbPat symPatchCode_isSimpleAll fun c _ ⟨hH, hS, _, hA, h117⟩ _ => by
      have h := symExecTree_touched (B := B) (by omega) (by omega) (by omega)
        symPatchTree (tmatch_symInit hH hA hS) (Option.some_get symFinal_isSome).symm
      have htl : symPatchTree.toList = symPatchCode := by
        simp [symPatchTree, symPatchCode, proPatchAll, proPatchRest, CodeTree.toList, List.append_assoc]
      rw [htl] at h
      exact ⟨⟨by simpa [SymVal.eval] using h.2.1 regHp _ symFinal_regHp', by rw [h.2.2, h117]⟩, h.1⟩).len_eq symPatchCode_length'
  have s7 : PostTouched (spec := spec) w M p (o + 581) 25
      (fun c => c.data.regs regHp = hp ∧ c.data.mem (hp + 117) = x + 1) (fun _ => True) B :=
    pt_simple (proFin w) hbFin rfl rfl
      (fun _ ⟨hH, h117⟩ => by psimp [proFin, hH, h117, Nat.mul_zero, Nat.zero_div, Nat.zero_mod, Nat.add_zero])
      (fun _ _ => trivial)
  exact ((((((s1.seq1 s2).seq1 s3).seq1 s4).seq1 s5).seq1 s6).seq1 s7).toBlockTouched

end Prologue

/-! ## §2. `spqrPostCheck` (96 instrs) -/

section PostCheck

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem spqrPostCheck_blockTouched (o hp B : Nat) (hb : BlockAt p o (spqrPostCheck o))
    (hB : hp + 160 ≤ B) :
    BlockTouched (spec := spec) w M p o 96 (fun c => c.data.regs regHp = hp) (fun _ => B) := by
  let PcW (c : RAMCfg numRegs) : Prop := c.data.regs regHp = hp ∧ c.data.regs t3 = 0
  have hPostNorm (pre clr : List (RAMInstr numRegs)) (off le : Nat) {o' : Nat}
      (hbc : BlockAt p o' (pre ++ iteCode (.eq rShift t1) clr postNormSet1 (o' + 3)))
      (hpre : pre.length = 3) (hle : clr.length = le)
      (hP : isSimpleAll pre = true) (hC : isSimpleAll clr = true)
      (htP : ∀ c, PcW c → InstrsTouchedBelow B pre c ∧ PcW (execs pre c) ∧ (execs pre c).data.regs t2 = hp + off)
      (htC : ∀ c, PcW c ∧ c.data.regs t2 = hp + off → InstrsTouchedBelow B clr c ∧ PcW (execs clr c))
      (hoff : off < 160) :
      PostTouched (spec := spec) w M p o' (3 + (le + 2 + 2)) PcW PcW B := by
    obtain ⟨hbP, hbI⟩ := blockAt_split_wp 3 hbc hpre
    have sP : PostTouched (spec := spec) w M p o' 3 PcW (fun c => PcW c ∧ c.data.regs t2 = hp + off) B :=
      pt_simple pre hbP hpre hP (fun c h => (htP c h).1) (fun c h => (htP c h).2)
    exact sP.seq1 (pt_ite (.eq rShift t1) hbI hle rfl
      (fun hbE => pt_simple clr hbE hle hC (fun c h => (htC c h).1) (fun c h => (htC c h).2))
      (fun hbT => pt_simple postNormSet1 hbT rfl rfl (fun _ ⟨_, h2⟩ => by det_simp [postNormSet1, h2]; omega)
        (fun _ ⟨⟨hH, h3⟩, _⟩ => ⟨by det_simp [postNormSet1, hH], by det_simp [postNormSet1, h3]⟩)))
  have hLoop82 : ∀ {o' : Nat}, BlockAt p o' (postLoop82 o') →
      PostTouched (spec := spec) w M p o' 14 PcW PcW B := fun hbc => by
    let L82 (c : RAMCfg numRegs) : Prop :=
      PcW c ∧ c.data.regs rBuf = 49 ∧ c.data.regs rPtr + c.data.regs rRem = hp + 104
    obtain ⟨hbIn, hbLp⟩ := blockAt_split_wp 4 hbc rfl
    have sIn : PostTouched (spec := spec) w M p _ 4 PcW L82 B :=
      pt_simple postLoop82Init hbIn rfl rfl (fun _ _ => by det_simp [postLoop82Init])
        (fun _ ⟨hH, h3⟩ => ⟨⟨by det_simp [postLoop82Init, hH], by det_simp [postLoop82Init, h3]⟩,
          by det_simp [postLoop82Init], by det_simp [postLoop82Init, hH]⟩)
    obtain ⟨hbr, hbB, hj⟩ := blockAt_while_parts (cnd := .eq rRem t3) (body := postLoop82Body _) hbLp
    obtain ⟨hbBA, hbAdv⟩ := blockAt_split_wp 5 hbB (by simp)
    obtain ⟨hbPre, hbI⟩ := blockAt_split_wp 2 hbBA rfl
    have sPre : PostTouched (spec := spec) w M p _ 2
        (fun c => L82 c ∧ condHolds c (.eq rRem t3) = false) (fun c => L82 c ∧ 1 ≤ c.data.regs rRem) B :=
      pt_simple postLoop82Pre hbPre rfl rfl
        (fun _ ⟨⟨⟨hH, h3⟩, hb49, hsum⟩, hc⟩ => by simp only [condHolds, decide_eq_false_iff_not, h3] at hc; det_simp [postLoop82Pre, hb49]; omega)
        (fun _ ⟨⟨⟨hH, h3⟩, hb49, hsum⟩, hc⟩ => by
          simp only [condHolds, decide_eq_false_iff_not, h3] at hc
          exact ⟨⟨⟨by det_simp [postLoop82Pre, hH], by det_simp [postLoop82Pre, h3]⟩, by det_simp [postLoop82Pre, hb49],
            by det_simp [postLoop82Pre]; omega⟩, by det_simp [postLoop82Pre]; omega⟩)
    have sI : PostTouched (spec := spec) w M p _ 3
        (fun c => L82 c ∧ 1 ≤ c.data.regs rRem) (fun c => L82 c ∧ 1 ≤ c.data.regs rRem) B :=
      pt_ite (.eq rShift t1) hbI rfl rfl
        (fun hbE => pt_simple postLoop82Clr hbE rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _, hsum⟩, h1⟩ => by det_simp [postLoop82Clr]; omega)
          (fun _ ⟨⟨⟨hH, h3⟩, hb49, hsum⟩, h1⟩ => ⟨⟨⟨by det_simp [postLoop82Clr, hH], by det_simp [postLoop82Clr, h3]⟩,
            by det_simp [postLoop82Clr, hb49], by det_simp [postLoop82Clr]; omega⟩, by det_simp [postLoop82Clr]; omega⟩))
        (fun hbT => pt_noMem [] hbT rfl rfl fun _ h => h)
    have sAdv : PostTouched (spec := spec) w M p _ 3 (fun c => L82 c ∧ 1 ≤ c.data.regs rRem) L82 B :=
      pt_noMem postLoop82Adv hbAdv rfl rfl fun _ ⟨⟨⟨hH, h3⟩, hb49, hsum⟩, h1⟩ =>
        ⟨⟨by det_simp [postLoop82Adv, hH], by det_simp [postLoop82Adv, h3]⟩, by det_simp [postLoop82Adv, hb49], by det_simp [postLoop82Adv]; omega⟩
    have sLp := (BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := B)
      (.eq rRem t3) L82 hbr hj (fun _ _ h => h) (((sPre.seq1 sI).seq1 sAdv).len_eq (by simp))).len_eq (len' := 10) (by simp)
    exact (sIn.seq1 sLp).conseq (fun _ h => h) fun _ _ _ h => h.1.1
  obtain ⟨hbChk, hbTop⟩ := blockAt_split_wp 18 hb rfl
  have sChk : PostTouched (spec := spec) w M p o 18 (fun c => c.data.regs regHp = hp) PcW B :=
    pt_simple postChk hbChk rfl rfl (fun _ hH => by det_simp [postChk, hH]; omega)
      (fun _ hH => ⟨by det_simp [postChk, hH], by det_simp [postChk]⟩)
  have sTop : PostTouched (spec := spec) w M p (o + 18) 78 PcW (fun _ => True) B :=
    pt_ite (.eq t1 t3) hbTop (le := 7) (lt := 69) rfl (by simp)
      (fun hbErr => pt_simple postErr hbErr rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [postErr, hH]; omega) (fun _ _ => trivial))
      (fun hbOk => by
        obtain ⟨hbOkM, hbFin⟩ := blockAt_split_wp 58 (blockAt_of_code hbOk (by omega)) (by simp)
        have hOkM : PostTouched (spec := spec) w M p (o + 18 + 9) 58 PcW PcW B := by
          auto_inv_pt hbOkM inv_goto (fun _ _ h => h)
            with_unfold [postOkGenIte, postGenGt1]
            with_lens [postNorm95_length, postNorm99_length, postProtect_length, postLoop82_length,
              postOkPre_length, postGenGt1_length, postOkGenIte_length]
            with_leaves [
              match_code postNorm95 =>
                exact hPostNorm postNorm95Pre postNorm95Clr 95 7 hb_cur rfl rfl rfl rfl
                  (fun _ ⟨hH, h3⟩ => ⟨by det_simp [postNorm95Pre, hH]; omega, ⟨by det_simp [postNorm95Pre, hH], by det_simp [postNorm95Pre, h3]⟩, by det_simp [postNorm95Pre, hH]⟩)
                  (fun _ ⟨⟨hH, h3⟩, h2⟩ => ⟨by det_simp [postNorm95Clr, h2]; omega, by det_simp [postNorm95Clr, hH], by det_simp [postNorm95Clr, h3]⟩) (by decide),
              match_code postNorm99 =>
                exact hPostNorm postNorm99Pre postNorm99Clr 99 4 hb_cur rfl rfl rfl rfl
                  (fun _ ⟨hH, h3⟩ => ⟨by det_simp [postNorm99Pre, hH]; omega, ⟨by det_simp [postNorm99Pre, hH], by det_simp [postNorm99Pre, h3]⟩, by det_simp [postNorm99Pre, hH]⟩)
                  (fun _ ⟨⟨hH, h3⟩, h2⟩ => ⟨by det_simp [postNorm99Clr, h2]; omega, by det_simp [postNorm99Clr, hH], by det_simp [postNorm99Clr, h3]⟩) (by decide),
              match_code postLoop82 => exact hLoop82 hb_cur,
              match_code postOkPre => exact pt_simple postOkPre hb_cur rfl rfl
                (fun _ ⟨hH, _⟩ => by det_simp [postOkPre, hH]; omega)
                (fun _ ⟨hH, _⟩ => ⟨by det_simp [postOkPre, hH], by det_simp [postOkPre]⟩),
              match_code postProtect =>
                exact (pt_cfgHp (bound := 160) (fun i => decide (i = t3)) postProtect
                  (by rwa [shiftCode_simple _ postProtect rfl]) rfl (hB := hB)).conseq
                  (fun _ h => h.1) (fun _ _ h ⟨hH, hk⟩ => ⟨hH, (hk t3 (by decide)).trans h.2⟩)]
        have hFin : PostTouched (spec := spec) w M p (o + 18 + 9 + 58) 11 PcW (fun _ => True) B :=
          pt_simple postFinOk hbFin rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [postFinOk, hH]; omega) (fun _ _ => trivial)
        exact (hOkM.seq1 hFin).off_eq (o' := o + 18 + 7 + 2) (by omega))
  exact (sChk.seq1 sTop).toBlockTouched

end PostCheck

/-! ## §3. `spqrBody` (869 instrs) — single model-free walk paired with `spqrBody_det` -/

section Body

private def BufRel (w x pos : Nat) (regs : Fin numRegs → Nat) : Prop :=
  x + 1 < regs rPtr ∧ 9 * pos + regs rRem = w * (regs rPtr - (x + 1))

private def ValidMode (A v : Nat) : Prop :=
  v ≤ 399 ∨ ∃ k, k ≤ 20 ∧ v = A + 128 * k

private def PopP (hp : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp ∧ c.data.regs rEnd ≤ hp + 114

private def BodyInv (w hp x L A B : Nat) (c : RAMCfg numRegs) : Prop :=
  c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
  (c.data.regs rPos ≤ c.data.regs rDepth ∧ c.data.regs rDepth ≤ L) ∧
  hp + 104 ≤ c.data.regs rEnd ∧ c.data.regs rEnd ≤ hp + 112 ∧
  hp + 256 ≤ c.data.regs regFp ∧ c.data.regs regFp + 3 ≤ B ∧
  (c.data.regs rPos < c.data.regs rDepth → BufRel w x (c.data.regs rPos) c.data.regs) ∧
  c.data.mem (hp + 117) = x + 1 ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧
  c.data.mem (hp + 81) ≤ 11 ∧ KeyTableAt c.data.mem hp A

private abbrev biKeep : Fin numRegs → Bool := fun i =>
  decide (i = regHp ∨ i = rW ∨ i = rPtr ∨ i = rRem ∨ i = rPos ∨ i = rDepth ∨ i = rEnd ∨ i = regFp)

private abbrev biKeepAll : Fin numRegs → Bool := fun i =>
  decide (i = regHp ∨ i = rW ∨ i = rPtr ∨ i = rRem ∨ i = rPos ∨ i = rDepth ∨
    i = rEnd ∨ i = regFp ∨ i = rMode ∨ i = rAcc)

private theorem bodyInv_of_keep {w hp x L A B : Nat} {c c' : RAMCfg numRegs}
    (hI : BodyInv w hp x L A B c) (hm : c'.data.mem = c.data.mem)
    (hr : ∀ i, biKeep i = true → c'.data.regs i = c.data.regs i) :
    BodyInv w hp x L A B c' := by
  have hHp := hr regHp (by decide); have hW := hr rW (by decide)
  have hPt := hr rPtr (by decide); have hRm := hr rRem (by decide)
  have hP := hr rPos (by decide); have hD := hr rDepth (by decide)
  have hE := hr rEnd (by decide); have hF := hr regFp (by decide)
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, hBuf, m1, m2, m3, hT⟩ := hI
  refine ⟨hHp.trans r1, hW.trans r2, ⟨hP ▸ hD ▸ r3.1, hD ▸ r3.2⟩, hE ▸ r4, hE ▸ r5, hF ▸ r6, hF ▸ r7,
    fun hlt => ?_, hm ▸ m1, hm ▸ m2, hm ▸ m3, hm ▸ hT⟩
  rw [hP, hD] at hlt; obtain ⟨b1, b2⟩ := hBuf hlt
  exact ⟨hPt ▸ b1, by rw [hP, hRm, hPt]; exact b2⟩

private theorem unkWtEntry_valid (A wt : Nat) : ValidMode A (unkWtEntry wt) := by
  left; unfold unkWtEntry; split_ifs <;> omega

private theorem keyTableCell_valid (A r key : Nat) : ValidMode A (keyTableCell A r key) := by
  have hReq : ∀ (p : Prop) [Decidable p] {v}, ValidMode A v → ValidMode A (if p then v else 0) :=
    fun _ _ _ hv => by split_ifs <;> first | exact hv | exact Or.inl (by omega)
  have hK : ∀ v, v ≤ 399 → ValidMode A v := fun _ h => Or.inl h
  have hR : ∀ k, k ≤ 20 → ValidMode A (A + 128 * k) := fun k hk => Or.inr ⟨k, hk, rfl⟩
  by_cases h8 : key < 8
  · simp [keyTableCell, h8, ValidMode]
  · by_cases hr : r ≤ 20
    · interval_cases r <;>
        (simp only [keyTableCell, h8, ↓reduceIte, Nat.reduceEqDiff]; repeat' split_ifs
         all_goals first
           | exact hK _ (by omega) | exact hR _ (by omega)
           | exact hReq _ (hK _ (by omega)) | exact hReq _ (hR _ (by omega)) | exact unkWtEntry_valid A _)
    · have hne : ∀ k < 20, r ≠ k := fun k hk => by omega
      simp only [keyTableCell, h8, ↓reduceIte,
        hne 0 (by decide), hne 1 (by decide), hne 2 (by decide), hne 3 (by decide),
        hne 4 (by decide), hne 5 (by decide), hne 6 (by decide), hne 7 (by decide),
        hne 8 (by decide), hne 9 (by decide), hne 10 (by decide), hne 11 (by decide),
        hne 12 (by decide), hne 13 (by decide), hne 14 (by decide), hne 15 (by decide),
        hne 16 (by decide), hne 17 (by decide), hne 18 (by decide), hne 19 (by decide)]
      split_ifs <;> first | exact hK _ (by omega) | exact unkWtEntry_valid A _

private theorem rowMeta126_le (r : Nat) : rowMeta126 r ≤ 26 := by unfold rowMeta126; split_ifs <;> omega
private theorem rowMeta126_eq8 {r : Nat} (h : rowMeta126 r = 8) : 1 ≤ r ∧ r ≤ 5 := by unfold rowMeta126 at h; split_ifs at h <;> omega
private theorem rowFlagSlot_le (r : Nat) : rowFlagSlot r ≤ 80 := by unfold rowFlagSlot; split_ifs <;> omega

private theorem encMT_valid {A : Nat} {s : SpqrMState} (hv : ValidModeTarget s)
    (h19 : s.slots 19 ≤ 4) (hvt : s.nextVarTag ≤ 11) : ValidMode A (encMT A s) := by
  obtain ⟨hm8, -, -, h4, -, -, h7, -⟩ := hv
  have h4' : s.mode = 4 → s.target ≤ 101 := fun h => by have := h4 h; omega
  have h7' : s.mode = 7 → s.target ≤ 93 := fun h => by have := h7 h; omega
  clear h4 h7
  rcases (show s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 ∨
      s.mode = 5 ∨ s.mode = 6 ∨ s.mode = 7 ∨ s.mode = 8 by omega)
    with h | h | h | h | h | h | h | h | h <;>
    simp only [ValidMode, encMT, encMTMode3, h, Nat.reduceEqDiff, ↓reduceIte, true_implies] at h4' h7' ⊢ <;>
    (try split_ifs) <;> first | (left; omega) | (right; refine ⟨_, ?_, rfl⟩; omega)

private theorem bodyInv_upd {w hp x L A B a v : Nat} {c : RAMCfg numRegs}
    (h : BodyInv w hp x L A B c) (hA : hp + 400 ≤ A)
    (ha : a = hp + 9 ∨ a = hp + 112 ∨ a = hp + 113 ∨ (hp + 153 ≤ a ∧ a ≤ hp + 253)) :
    BodyInv w hp x L A B { c with data := ⟨c.data.regs, Function.update c.data.mem a v⟩ } := by
  obtain ⟨hH, hW, hD, hE1, hE2, hF1, hF2, hB, h117, h116, h81, hT⟩ := h
  exact ⟨hH, hW, hD, hE1, hE2, hF1, hF2, hB,
    by simp only [Function.update_of_ne (by omega : hp + 117 ≠ a)]; exact h117,
    by simp only [Function.update_of_ne (by omega : hp + 116 ≠ a)]; exact h116,
    by simp only [Function.update_of_ne (by omega : hp + 81 ≠ a)]; exact h81,
    KeyTableAt_upd hT (by omega) (by omega)⟩

private theorem bodyInv_of_core {w fp hp x L q0 B : Nat} {m0 : Nat → Nat} {s : SpqrMState}
    {c : RAMCfg numRegs} (hinv : SpqrMInv L s) (herr : s.err = 0)
    (hc : SpqrCoreInv w fp hp x L q0 m0 s c.queries c.data.regs c.data.mem)
    (hbs : s.pos < L → SmBufSync w x m0 s.pos c) (hw : 64 ≤ w)
    (hB : hp + 9 * L + 3200 ≤ B) :
    BodyInv w hp x L (hp + 400 + 3 * L) B c ∧
    (c.data.regs rAcc ≤ 253 ∨ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = (hp + 400 + 3 * L) + 128 * r) ∧
    ValidMode (hp + 400 + 3 * L) (c.data.regs rMode) := by
  have hce := spqrMInv_curEnd_le hinv; have hmd := spqrMInv_msgDepth_le hinv
  have hpos := hinv.pos_le; have h19 := hinv.link_cnt; have hvt := hinv.var_tag
  refine ⟨⟨hc.reg_hp, hc.reg_w, ⟨by rw [hc.reg_pos, hc.reg_depth]; exact hpos, by rw [hc.reg_depth]; exact hce⟩,
    by rw [hc.reg_end]; omega, by rw [hc.reg_end]; omega, hc.hp_dyn_lo,
    by have := hc.hp_dyn_hi; omega, fun hlt => ?_, hc.x1_slot,
    by rw [hc.link_slot]; omega, by rw [hc.v1_rel.slot81]; omega, hc.tbl_rel⟩, ?_, ?_⟩
  · rw [hc.reg_pos, hc.reg_depth] at hlt; obtain ⟨hptr, -, hrem⟩ := hbs (by omega)
    rw [hc.reg_pos]; unfold BufRel; rw [hptr, hrem]
    have hmod_lt : (9 * s.pos) % w < w := Nat.mod_lt _ (by omega)
    have hdm := Nat.div_add_mod (9 * s.pos) w
    generalize 9 * s.pos / w = k at hdm ⊢; generalize 9 * s.pos % w = rem at hdm hmod_lt ⊢
    exact ⟨by omega, by rw [show x + 1 + k + 1 - (x + 1) = k + 1 by omega, Nat.mul_add, Nat.mul_one]; omega⟩
  · rw [hc.reg_acc]; unfold encCtx; split_ifs
    · right; exact ⟨_, rowOf_le_twenty (hinv.ctx_ok herr).1, rfl⟩
    · left; have := hinv.depth_le; omega
  · rw [hc.reg_mode]; exact encMT_valid hinv.mt_ok h19.1 hvt.2

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem pt_biKeep {o hp x L A B : Nat} (len : Nat) (is : List (RAMInstr numRegs))
    {P Q : RAMCfg numRegs → Prop} (hb : BlockAt p o is)
    (hlen : is.length = len := by rfl) (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves biKeep is = true := by decide)
    (hQ : ∀ c, BodyInv w hp x L A B c → P c → Q (execs is c)) :
    PostTouched (spec := spec) w M p o len
      (fun c => BodyInv w hp x L A B c ∧ P c) (fun c => BodyInv w hp x L A B c ∧ Q c) B :=
  pt_noMem is hb hlen hnm fun c ⟨hI, hP⟩ =>
    ⟨bodyInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves biKeep is c hkp), hQ c hI hP⟩

private theorem pt_biKeep0 {o hp x L A B : Nat} (len : Nat) (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hlen : is.length = len := by rfl)
    (hnm : isNoMemSimpleAll is = true := by decide)
    (hkp : progPreserves biKeep is = true := by decide) :
    PostTouched (spec := spec) w M p o len (BodyInv w hp x L A B) (BodyInv w hp x L A B) B :=
  pt_noMem is hb hlen hnm fun c hI =>
    bodyInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c) (execs_preserves biKeep is c hkp)

private theorem spqrFail_pt {o hp B : Nat} (hb : BlockAt p o spqrFailCode) (hB : hp + 115 ≤ B) :
    PostTouched (spec := spec) w M p o 14 (fun c => c.data.regs regHp = hp)
      (fun c => PopP hp c ∧ c.data.regs t2 = 0 ∧ c.data.regs rShift = 0 ∧ c.data.regs rMode = 0) B :=
  pt_simple spqrFailCode hb rfl rfl (fun _ hH => by det_simp [spqrFailCode, hH]; omega)
    (fun _ hH => ⟨⟨by det_simp [spqrFailCode, hH], by det_simp [spqrFailCode, hH]; omega⟩,
      by det_simp [spqrFailCode], by det_simp [spqrFailCode], by det_simp [spqrFailCode]⟩)

private theorem readByteBlock_pt {o hp x L A B : Nat} (hb : BlockAt p o (readByteBlock o))
    (hw : 64 ≤ w) (hxh : x + 1 + 9 * L / w + 1 ≤ hp) (_hB : hp ≤ B) :
    BlockPostTouched (spec := spec) w M p o 26
      (fun c => BodyInv w hp x L A B c ∧ c.data.regs rPos < c.data.regs rDepth)
      (fun c c' => BodyInv w hp x L A B c' ∧ c'.data.regs rMode = c.data.regs rMode ∧
        c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rShift = c.data.regs rShift ∧
        c'.data.mem = c.data.mem) (fun _ => B) := by
  have hbPre : BlockAt p o [.const t3 1, .bin .add rPos rPos t3, .const t2 9] := hb.left
  have hbIte : BlockAt p (o + 3) (iteCode (.lt t2 rRem) slowReadCode fastReadCode (o + 3)) := hb.right
  let Mid (c : RAMCfg numRegs) : Prop :=
    c.data.regs regHp = hp ∧ c.data.regs rW = w ∧
    (c.data.regs rPos ≤ c.data.regs rDepth ∧ c.data.regs rDepth ≤ L) ∧
    hp + 104 ≤ c.data.regs rEnd ∧ c.data.regs rEnd ≤ hp + 112 ∧
    hp + 256 ≤ c.data.regs regFp ∧ c.data.regs regFp + 3 ≤ B ∧
    c.data.mem (hp + 117) = x + 1 ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧
    c.data.mem (hp + 81) ≤ 11 ∧ KeyTableAt c.data.mem hp A ∧
    c.data.regs t2 = 9 ∧ c.data.regs t3 = 1 ∧ 1 ≤ c.data.regs rPos ∧ c.data.regs rPos ≤ L ∧
    BufRel w x (c.data.regs rPos - 1) c.data.regs
  have sPre : BlockPostTouched (spec := spec) w M p o 3
      (fun c => BodyInv w hp x L A B c ∧ c.data.regs rPos < c.data.regs rDepth)
      (fun c c' => Mid c' ∧ c'.data.regs rMode = c.data.regs rMode ∧
        c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rShift = c.data.regs rShift ∧
        c'.data.mem = c.data.mem) (fun _ => B) :=
    simple_blockPostTouched _ hbPre rfl fun c _ ⟨⟨hH, hW, hD, hE1, hE2, hF1, hF2, hBuf, h117, h116, h81, hT⟩, hlt⟩ _ => by
      obtain ⟨hptr, heq⟩ := hBuf hlt
      exact ⟨⟨⟨by det_simp [hH], by det_simp [hW], ⟨by det_simp []; omega, by det_simp [hD.2]⟩, by det_simp [hE1], by det_simp [hE2],
        by det_simp [hF1], by det_simp [hF2], h117, h116, h81, hT,
        by det_simp [], by det_simp [], by det_simp []; omega, by det_simp []; omega,
        ⟨by det_simp []; omega, by det_simp []; omega⟩⟩,
        by det_simp [], by det_simp [], by det_simp [], rfl⟩, by det_simp []⟩
  have sIte : BlockPostTouched (spec := spec) w M p (o + 3) 23 Mid
      (fun c c' => BodyInv w hp x L A B c' ∧ c'.data.regs rMode = c.data.regs rMode ∧
        c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rShift = c.data.regs rShift ∧
        c'.data.mem = c.data.mem) (fun _ => B) :=
    BlockPostTouched.ite_pt (.lt t2 rRem) hbIte (le := 15) (lt := 6) rfl rfl rfl
      (fun hbF => simple_blockPostTouched (Pre := fun c => Mid c ∧ 9 < c.data.regs rRem)
        (Post := fun c c' => BodyInv w hp x L A B c' ∧ c'.data.regs rMode = c.data.regs rMode ∧
          c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rShift = c.data.regs rShift ∧ c'.data.mem = c.data.mem)
        fastReadCode hbF rfl fun _ _ ⟨⟨hH, hW, hD, hE1, hE2, hF1, hF2, h117, h116, h81, hT, ht2, _, h1, hL, ⟨hptr, heq⟩⟩, hr9⟩ _ =>
          ⟨⟨⟨by det_simp [fastReadCode, hH], by det_simp [fastReadCode, hW], by det_simp [fastReadCode, hD],
             by det_simp [fastReadCode, hE1], by det_simp [fastReadCode, hE2], by det_simp [fastReadCode, hF1],
             by det_simp [fastReadCode, hF2], fun _ => ⟨by det_simp [fastReadCode]; omega, by det_simp [fastReadCode, ht2]; omega⟩,
             h117, h116, h81, hT⟩, by det_simp [fastReadCode], by det_simp [fastReadCode], by det_simp [fastReadCode], rfl⟩,
           by det_simp [fastReadCode]⟩)
      (fun hbS => simple_blockPostTouched (Pre := fun c => Mid c ∧ c.data.regs rRem ≤ 9)
        (Post := fun c c' => BodyInv w hp x L A B c' ∧ c'.data.regs rMode = c.data.regs rMode ∧
          c'.data.regs rAcc = c.data.regs rAcc ∧ c'.data.regs rShift = c.data.regs rShift ∧ c'.data.mem = c.data.mem)
        slowReadCode hbS rfl fun c _ ⟨⟨hH, hW, hD, hE1, hE2, hF1, hF2, h117, h116, h81, hT, _, ht3, h1, hL, ⟨hptr, heq⟩⟩, hr9⟩ _ => by
          have hle : w * (c.data.regs rPtr - (x + 1)) ≤ 9 * L := by omega
          have hdiv : c.data.regs rPtr - (x + 1) ≤ 9 * L / w := by
            have hd := Nat.div_le_div_right (c := w) hle; rwa [Nat.mul_div_right _ (by omega : 0 < w)] at hd
          refine ⟨⟨⟨by det_simp [slowReadCode, hH], by det_simp [slowReadCode, hW], by det_simp [slowReadCode, hD],
             by det_simp [slowReadCode, hE1], by det_simp [slowReadCode, hE2], by det_simp [slowReadCode, hF1],
             by det_simp [slowReadCode, hF2], fun _ => ⟨by det_simp [slowReadCode, ht3]; omega, ?_⟩,
             h117, h116, h81, hT⟩, by det_simp [slowReadCode], by det_simp [slowReadCode], by det_simp [slowReadCode], rfl⟩,
           by det_simp [slowReadCode]; omega⟩
          det_simp [slowReadCode, ht3, hW]
          have hsub : c.data.regs rPtr + 1 - (x + 1) = c.data.regs rPtr - (x + 1) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one]; omega)
      (fun _ _ h hcnd => ⟨⟨h, by dsimp only [condHolds] at hcnd; rw [h.2.2.2.2.2.2.2.2.2.2.2.1] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩, fun _ h' => h'⟩)
      (fun _ _ h hcnd => ⟨⟨h, by dsimp only [condHolds] at hcnd; rw [h.2.2.2.2.2.2.2.2.2.2.2.1] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩, fun _ h' => h'⟩)
  exact sPre.seqC sIte (fun _ _ _ _ h => h.1)
    fun _ _ _ _ _ ⟨_, hM1, hA1, hS1, hm1⟩ ⟨hBI2, hM2, hA2, hS2, hm2⟩ =>
      ⟨hBI2, hM2.trans hM1, hA2.trans hA1, hS2.trans hS1, hm2.trans hm1⟩

private def KeyPost (w hp x L A B : Nat) (c : RAMCfg numRegs) : Prop :=
  PopP hp c ∧ (c.data.regs rShift < c.data.regs t2 → BodyInv w hp x L A B c ∧ ValidMode A (c.data.regs rMode))

private theorem keyPost_of_t2_zero {w hp x L A B : Nat} {c : RAMCfg numRegs}
    (hP : PopP hp c) (h2 : c.data.regs t2 = 0) : KeyPost w hp x L A B c := ⟨hP, fun h => by omega⟩

private theorem keyDisp_pt {o hp x L A B : Nat} (hb : BlockAt p o (keyDisp o))
    (hw : 64 ≤ w) (hxh : x + 1 + 9 * L / w + 1 ≤ hp) (hA : hp + 400 ≤ A) (hB : A + 128 * 20 + 128 ≤ B) :
    PostTouched (spec := spec) w M p o 315
      (fun c => BodyInv w hp x L A B c ∧
        (c.data.regs rAcc ≤ 253 ∨ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r))
      (KeyPost w hp x L A B) B := by
  let BI := BodyInv w hp x L A B
  let KP := KeyPost w hp x L A B
  let BIv (c : RAMCfg numRegs) : Prop := BI c ∧ ValidMode A (c.data.regs rMode)
  have ptBIv (l' : Nat) (code : List (RAMInstr numRegs)) {o' : Nat} (hbc : BlockAt p o' code)
      (hl : code.length = l' := by rfl) (hnm : isNoMemSimpleAll code = true := by decide)
      (hkp : progPreserves biKeepAll code = true := by decide) :
      PostTouched (spec := spec) w M p o' l' BIv BIv B :=
    pt_noMem code hbc hl hnm fun c ⟨hI, hv⟩ =>
      have hk := execs_preserves biKeepAll code c hkp
      ⟨bodyInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c)
        (fun i hi => hk i (by fin_cases i <;> revert hi <;> decide)),
       by rw [hk rMode (by decide)]; exact hv⟩
  have ptFailKP {o' : Nat} (hbF : BlockAt p o' spqrFailCode) :
      PostTouched (spec := spec) w M p o' 14 (fun c => c.data.regs regHp = hp) KP B :=
    (spqrFail_pt hbF (by omega)).conseq (fun _ h => h) fun _ _ _ ⟨hP, h2, _⟩ => keyPost_of_t2_zero hP h2
  have hFuse : ∀ {o' : Nat}, BlockAt p o' (fusePosChk o') →
      PostTouched (spec := spec) w M p o' 38 BIv KP B := fun {o'} hbc =>
    pt_iteC (.lt rPos rDepth) hbc (PreE := BIv) (PreT := fun c => BIv c ∧ c.data.regs rPos < c.data.regs rDepth) (le := 1) (lt := 35) rfl (by simp)
      (fun hbE => pt_noMem c0_t2 hbE rfl rfl fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
        keyPost_of_t2_zero ⟨by det_simp [c0_t2, hH], by det_simp [c0_t2]; omega⟩ (by det_simp [c0_t2]))
      (fun hbT => by
        obtain ⟨hbRC, hbC⟩ := blockAt_split_wp 27 (blockAt_of_eq (o' + 3) hbT (by omega)) (by simp)
        obtain ⟨hbR, hb128⟩ := blockAt_split_wp 26 hbRC (by simp)
        have sR : PostTouched (spec := spec) w M p (o' + 3) 26 (fun c => BIv c ∧ c.data.regs rPos < c.data.regs rDepth) BIv B :=
          (readByteBlock_pt hbR hw hxh (by omega)).conseq (fun _ h => ⟨h.1.1, h.2⟩)
            fun _ _ ⟨⟨_, hv⟩, _⟩ ⟨hBI', hM, _, _⟩ => ⟨hBI', hM.symm ▸ hv⟩
        have sC : PostTouched (spec := spec) w M p (o' + 3 + 27) 8 BIv KP B :=
          pt_ite (.lt t1 t2) hbC rfl rfl
            (fun hbCF => pt_simple contFirstCode hbCF rfl rfl
              (fun _ ⟨⟨hH, _⟩, _⟩ => by det_simp [contFirstCode, hH]; omega)
              (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
                keyPost_of_t2_zero ⟨by det_simp [contFirstCode, hH], by det_simp [contFirstCode]; omega⟩ (by det_simp [contFirstCode])))
            (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => ⟨⟨h.1.1, by dsimp only [execs]; have := h.1.2.2.2.2.1; omega⟩, fun _ => h⟩)
        exact ((sR.seq1 (ptBIv 1 c128_t2 hb128)).seq1 sC).off_eq (o' := o' + 1 + 2) (by omega))
      (fun _ h _ => h) (fun _ h hcnd => ⟨h, by dsimp only [condHolds] at hcnd; exact of_decide_eq_true hcnd⟩)
  have hSkip : ∀ {o' : Nat}, BlockAt p o' (skipFixedArm o') →
      PostTouched (spec := spec) w M p o' 39 BI KP B := fun {o'} hbc => by
    obtain ⟨hbCC, hbBy⟩ := blockAt_split_wp 5 hbc (by simp)
    obtain ⟨hbC2, hbCh⟩ := blockAt_split_wp 1 hbCC rfl
    have sCh : PostTouched (spec := spec) w M p (o' + 1) 4 BI (fun c => BI c ∧ 1 ≤ c.data.regs t2) B :=
      pt_ite (.eq rMode t3) hbCh rfl rfl
        (fun hb8 => (pt_biKeep (w := w) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c8_t2 hb8
          (P := fun _ => True) (Q := fun c => 1 ≤ c.data.regs t2) (hQ := fun _ _ _ => by det_simp [c8_t2])).mono2 (fun _ h => ⟨h, trivial⟩) (fun _ h => h))
        (fun hb4 => (pt_biKeep (w := w) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c4_t2 hb4
          (P := fun _ => True) (Q := fun c => 1 ≤ c.data.regs t2) (hQ := fun _ _ _ => by det_simp [c4_t2])).mono2 (fun _ h => ⟨h, trivial⟩) (fun _ h => h))
    obtain ⟨hbSub, hbSI⟩ := blockAt_cons_wp hbBy
    have sSub := pt_biKeep (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (L := L) (A := A) (B := B)
      1 [.bin .sub t3 rDepth rPos] hbSub
      (P := fun c => 1 ≤ c.data.regs t2) (Q := fun c => 1 ≤ c.data.regs t2 ∧ c.data.regs t3 = c.data.regs rDepth - c.data.regs rPos)
      (hQ := fun _ _ h1 => ⟨by det_simp [h1], by det_simp []⟩)
    have sSI : PostTouched (spec := spec) w M p (o' + 5 + 1) 33
        (fun c => BI c ∧ 1 ≤ c.data.regs t2 ∧ c.data.regs t3 = c.data.regs rDepth - c.data.regs rPos) KP B :=
      pt_iteC (.lt t3 t2) hbSI (PreE := fun c => BI c ∧ 1 ≤ c.data.regs t2 ∧ c.data.regs t2 ≤ c.data.regs rDepth - c.data.regs rPos) rfl rfl
        (fun hbOk => pt_simple skipFixedOk hbOk rfl rfl
          (fun c ⟨⟨hH, hW, ⟨hP, hD⟩, _, _, _, _, _, h117, _⟩, h1, hle⟩ => by
            have hdiv : 9 * (c.data.regs rPos + c.data.regs t2) / w ≤ 9 * L / w := Nat.div_le_div_right (by omega)
            det_simp [skipFixedOk, hH, hW, h117]; omega)
          (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
            keyPost_of_t2_zero ⟨by det_simp [skipFixedOk, hH], by det_simp [skipFixedOk]; omega⟩ (by det_simp [skipFixedOk])))
        (fun hbF => ptFailKP hbF)
        (fun _ ⟨hI, h1, h3⟩ hcnd => ⟨hI, h1, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩)
        (fun _ h _ => h.1.1)
    exact (((pt_biKeep0 1 c2_t3 hbC2).seq1 sCh).seq1 sSub).seq1 sSI
  have hUnk : ∀ {o' : Nat}, BlockAt p o' unkLookupCode → PostTouched (spec := spec) w M p o' 7 BI BIv B := fun hbc =>
    pt_simple unkLookupCode hbc rfl rfl
      (fun c hI => by have hand : c.data.regs t1 &&& 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right; have h254 := hI.2.2.2.2.2.2.2.2.2.2.2.unk_cached; det_simp [unkLookupCode, hI.1, h254]; omega)
      (fun c hI => by
        have hand : c.data.regs t1 &&& 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
        have h254 := hI.2.2.2.2.2.2.2.2.2.2.2.unk_cached; have hcell := hI.2.2.2.2.2.2.2.2.2.2.2.unk_cells _ hand
        exact ⟨bodyInv_of_keep hI (execs_noStore unkLookupCode c (by decide)) (execs_preserves biKeep unkLookupCode c (by decide)),
          by det_simp [unkLookupCode, hI.1, h254, hcell]; exact unkWtEntry_valid A _⟩)
  have hTailArm : ∀ {o' : Nat} (cnd : RAMCond numRegs),
      BlockAt p o' (iteCode cnd (skipFixedArm (o' + 1)) spqrFailCode o') → PostTouched (spec := spec) w M p o' 55 BI KP B :=
    fun cnd hbc => pt_iteC cnd hbc rfl rfl (fun hbS => hSkip hbS) (fun hbF => ptFailKP hbF) (fun _ h _ => h) (fun _ h _ => h.1)
  have hC0M : ∀ {o' : Nat}, BlockAt p o' c0_rMode → PostTouched (spec := spec) w M p o' 1 BI BIv B := fun hb0 =>
    (pt_biKeep (w := w) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c0_rMode hb0
      (P := fun _ => True) (Q := fun c => ValidMode A (c.data.regs rMode))
      (hQ := fun _ _ _ => Or.inl (by det_simp [c0_rMode]))).mono2 (fun _ h => ⟨h, trivial⟩) (fun _ h => h)
  have hSchema : ∀ {o' : Nat}, BlockAt p o' (schemaDispBody o') →
      PostTouched (spec := spec) w M p o' 129 (fun c => BI c ∧ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r) KP B := fun {o'} hbc => by
    obtain ⟨hbA, hbP⟩ := blockAt_split_wp 22 hbc rfl
    obtain ⟨hbB, hb96⟩ := blockAt_split_wp 21 hbA rfl
    obtain ⟨hb126, hbL⟩ := blockAt_split_wp 1 hbB rfl
    have s1 := pt_biKeep (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c126_t2 hb126
      (P := fun c => ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r)
      (Q := fun c => (∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r) ∧ c.data.regs t2 = 126)
      (hQ := fun _ _ hr => ⟨by det_simp [c126_t2]; exact hr, by det_simp [c126_t2]⟩)
    have s2 : PostTouched (spec := spec) w M p (o' + 1) 20
        (fun c => BI c ∧ (∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r) ∧ c.data.regs t2 = 126) BIv B :=
      pt_iteC (.lt t1 t2) hbL (PreE := BI)
        (PreT := fun c => BI c ∧ (∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r) ∧ c.data.regs t1 < 126) (le := 16) (lt := 2) (by simp) rfl
        (fun hbGe => by
          obtain ⟨hbC128, hbI128⟩ := blockAt_split_wp 1 hbGe rfl
          exact (pt_biKeep0 1 c128_t2 hbC128).seq1 (pt_ite (.lt t1 t2) hbI128 (le := 12) (lt := 1) (by simp) rfl
            (fun hbK => by
              obtain ⟨hbSh, hbIK⟩ := blockAt_split_wp 2 hbK rfl
              exact (pt_biKeep0 2 shr32_t2 hbSh).seq1 (pt_ite (.eq t2 rShift) hbIK (le := 1) (lt := 7) rfl rfl hC0M hUnk))
            hC0M))
        (fun hbHit => pt_simple tblHitCode hbHit rfl rfl
          (fun _ ⟨_, ⟨r, hr, hacc⟩, ht1⟩ => by det_simp [tblHitCode, hacc]; omega)
          (fun c ⟨hI, ⟨r, hr, hacc⟩, ht1⟩ =>
            ⟨bodyInv_of_keep hI (execs_noStore tblHitCode c (by decide)) (execs_preserves biKeep tblHitCode c (by decide)),
             by have hcell := hI.2.2.2.2.2.2.2.2.2.2.2.key_cells r _ hr ht1
                det_simp [tblHitCode, hacc, hcell]; exact keyTableCell_valid A r _⟩))
        (fun _ h _ => h.1)
        (fun _ ⟨hI, hr, h2⟩ hcnd => ⟨hI, hr, by dsimp only [condHolds] at hcnd; rw [h2] at hcnd; exact of_decide_eq_true hcnd⟩)
    have s4 : PostTouched (spec := spec) w M p (o' + 22) 107 BIv KP B :=
      pt_ite (.lt t2 rMode) hbP (le := 67) (lt := 38) (by simp) (by simp)
        (fun hbK => by
          obtain ⟨hbC1, hbIK⟩ := blockAt_split_wp 1 hbK rfl
          exact ((pt_biKeep0 1 c1_t3 hbC1).mono2 (fun _ h => h.1) (fun _ h => h)).seq1
            (pt_ite (.eq rMode t3) hbIK (le := 55) (lt := 9) (by simp) rfl (fun hbO => hTailArm _ hbO)
              (fun hbG => pt_simple keyStartGroup0 hbG rfl rfl
                (fun _ hI => by det_simp [keyStartGroup0, hI.1]; omega)
                (fun _ ⟨hH, _, _, _, hE2, _⟩ =>
                  keyPost_of_t2_zero ⟨by det_simp [keyStartGroup0, hH], by det_simp [keyStartGroup0]; omega⟩ (by det_simp [keyStartGroup0])))))
        (fun hbF => (hFuse (blockAt_of_code hbF (by omega))).off_eq (by omega))
    exact ((s1.seq1 s2).seq1 (ptBIv 1 c96_t2 hb96)).seq1 s4
  have hGroup : ∀ {o' : Nat}, BlockAt p o' (groupDispBody o') →
      PostTouched (spec := spec) w M p o' 183 (fun c => BI c ∧ c.data.regs rAcc ≤ 253) KP B := fun {o'} hbc => by
    let GW (c : RAMCfg numRegs) : Prop := BI c ∧ c.data.regs rAcc ≤ 253
    have nmG (l'' : Nat) (code : List (RAMInstr numRegs)) {o'' : Nat} (hbb : BlockAt p o'' code)
        (hl : code.length = l'' := by rfl) (hnm : isNoMemSimpleAll code = true := by decide)
        (hkp : progPreserves biKeepAll code = true := by decide) :
        PostTouched (spec := spec) w M p o'' l'' GW GW B :=
      pt_noMem code hbb hl hnm fun c ⟨hI, hAcc⟩ =>
        have hk := execs_preserves biKeepAll code c hkp
        ⟨bodyInv_of_keep hI (execs_mem_of_noMemSimpleAll hnm c)
          (fun i hi => hk i (by fin_cases i <;> revert hi <;> decide)), (hk rAcc (by decide)) ▸ hAcc⟩
    have failIteG {o'' lt : Nat} (cnd : RAMCond numRegs) (t : List (RAMInstr numRegs))
        (hbi : BlockAt p o'' (iteCode cnd spqrFailCode t o'')) (hlt : t.length = lt := by simp)
        (hT : BlockAt p (o'' + 14 + 2) t → PostTouched (spec := spec) w M p (o'' + 14 + 2) lt GW KP B) :
        PostTouched (spec := spec) w M p o'' (14 + 2 + lt) GW KP B :=
      pt_iteC cnd hbi rfl hlt (fun hbF => ptFailKP hbF) hT (fun _ h _ => h.1.1) (fun _ h _ => h)
    obtain ⟨hbL, hbI⟩ := blockAt_split_wp 2 hbc rfl
    have sL : PostTouched (spec := spec) w M p o' 2 GW GW B :=
      pt_simple grpLoadTop hbL rfl rfl (fun _ ⟨hI, hAcc⟩ => by det_simp [grpLoadTop, hI.1]; omega)
        (fun c ⟨hI, hAcc⟩ =>
          ⟨bodyInv_of_keep hI (execs_noStore grpLoadTop c (by decide)) (execs_preserves biKeep grpLoadTop c (by decide)),
           by det_simp [grpLoadTop]; exact hAcc⟩)
    exact sL.seq1 (pt_ite (.eq t1 t2) hbI (le := 169) (lt := 10) (by simp) (by simp)
      (fun hbNE => by
        obtain ⟨hb7, hbI7⟩ := blockAt_split_wp 1 hbNE rfl
        exact (nmG 1 c7_t2 hb7).seq1 (failIteG (lt := 152) _ _ hbI7 (by simp) fun hbHi => by
          obtain ⟨hbSh, hbIHi⟩ := blockAt_split_wp 2 (blockAt_of_code hbHi (by omega)) rfl
          exact ((nmG 2 shr32_t2 hbSh).seq1 (failIteG (lt := 134) _ _ hbIHi (by simp) fun hbDp => by
            obtain ⟨hbDpP, hbIDp⟩ := blockAt_split_wp 4 (blockAt_of_code hbDp (by omega)) rfl
            exact ((nmG 4 grpDepthPre hbDpP).seq1 (failIteG (lt := 114) _ _ hbIDp (by simp) fun hbOk => by
              obtain ⟨hbWt, hbIOk⟩ := blockAt_split_wp 3 (blockAt_of_code hbOk (by omega)) rfl
              exact ((nmG 3 wt3Pre hbWt).seq1 (pt_ite (.eq t3 t2) hbIOk (le := 103) (lt := 6) (by simp) rfl
                (fun hbOth => by
                  obtain ⟨hbUC, hbOP⟩ := blockAt_split_wp 8 hbOth rfl
                  obtain ⟨hbU, hb96⟩ := blockAt_split_wp 7 hbUC rfl
                  exact (((hUnk hbU).mono2 (fun _ h => h.1) (fun _ h => h)).seq1 (ptBIv 1 c96_t2 hb96)).seq1
                    (pt_ite (.lt t2 rMode) hbOP (le := 55) (lt := 38) (by simp) (by simp)
                      (fun hbT => (hTailArm _ hbT).mono2 (fun _ h => h.1) (fun _ h => h))
                      (fun hbF => (hFuse (blockAt_of_code hbF (by omega))).off_eq (by omega))))
                (fun hbGS => pt_simple groupStartCode hbGS rfl rfl
                  (fun _ ⟨hI, hAcc⟩ => by det_simp [groupStartCode, hI.1]; omega)
                  (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
                    keyPost_of_t2_zero ⟨by det_simp [groupStartCode, hH], by det_simp [groupStartCode]; omega⟩ (by det_simp [groupStartCode]))))).off_eq (by omega))).off_eq (by omega))).off_eq (by omega)))
      (fun hbEnd => by
        obtain ⟨hb153, hbIE⟩ := blockAt_split_wp 1 (blockAt_of_code hbEnd (by omega)) rfl
        exact ((nmG 1 c153_t3 hb153).seq1 (pt_ite (.eq rAcc t3) hbIE (le := 3) (lt := 4) rfl rfl
          (fun hbSub => pt_noMem endGrpSubCode hbSub rfl rfl fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
            keyPost_of_t2_zero ⟨by det_simp [endGrpSubCode, hH], by det_simp [endGrpSubCode]; omega⟩ (by det_simp [endGrpSubCode]))
          (fun hbTop => pt_simple endGrpTopCode hbTop rfl rfl (fun _ ⟨hI, _⟩ => by det_simp [endGrpTopCode, hI.1]; omega)
            (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
              keyPost_of_t2_zero ⟨by det_simp [endGrpTopCode, hH], by det_simp [endGrpTopCode]; omega⟩ (by det_simp [endGrpTopCode]))))).off_eq (by omega)))
  obtain ⟨hbC, hbI⟩ := blockAt_split_wp 1 hb rfl
  have sC := pt_biKeep (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c253_t2 hbC
    (P := fun c => c.data.regs rAcc ≤ 253 ∨ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r)
    (Q := fun c => (c.data.regs rAcc ≤ 253 ∨ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r) ∧ c.data.regs t2 = 253)
    (hQ := fun _ _ hAcc => ⟨by det_simp [c253_t2]; exact hAcc, by det_simp [c253_t2]⟩)
  exact sC.seq1 (pt_iteC (.lt t2 rAcc) hbI (le := 183) (lt := 129) (by simp) (by simp)
    (fun hbG => hGroup hbG)
    (fun hbS => (hSchema (blockAt_of_code hbS (by omega))).off_eq (by omega))
    (fun _ ⟨hI, _, ht2⟩ hcnd => ⟨hI, by dsimp only [condHolds] at hcnd; rw [ht2] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩)
    (fun _ ⟨hI, hAcc, ht2⟩ hcnd => ⟨hI, by
      dsimp only [condHolds] at hcnd; rw [ht2] at hcnd; simp at hcnd; dsimp only [goto]
      rcases hAcc with hle | ⟨r, hr, heq⟩
      · omega
      · exact ⟨r, hr, heq⟩⟩))

private theorem valDisp_pt {o hp x L A B : Nat} (hb : BlockAt p o (valDisp o))
    (hxh : x + 1 + 9 * L / w + 1 ≤ hp) (hA : hp + 400 ≤ A) (hB : A + 2700 ≤ B) :
    PostTouched (spec := spec) w M p o 402
      (fun c => BodyInv w hp x L A B c ∧ ValidMode A (c.data.regs rMode)) (PopP hp) B := by
  let BI := BodyInv w hp x L A B
  let Pop := PopP hp
  let SKB (c : RAMCfg numRegs) : Prop :=
    c.data.regs regHp = hp ∧ c.data.regs rW = w ∧ c.data.mem (hp + 117) = x + 1 ∧
    (c.data.regs rPos ≤ c.data.regs rDepth ∧ c.data.regs rDepth ≤ L) ∧
    c.data.regs rEnd ≤ hp + 112 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos
  let SK (c : RAMCfg numRegs) : Prop := SKB c ∧ c.data.regs rMode = 0
  have ptPop0 (code : List (RAMInstr numRegs)) {o' l' : Nat} {P : RAMCfg numRegs → Prop} (hbc : BlockAt p o' code)
      (hl : code.length = l' := by rfl) (hs : isSimpleAll code = true := by decide)
      (ht : ∀ c, P c → InstrsTouchedBelow B code c)
      (hpst : ∀ c, P c → Pop (execs code c)) : PostTouched (spec := spec) w M p o' l' P Pop B :=
    pt_simple code hbc hl hs ht hpst
  have ptC0Pop {o' : Nat} {P : RAMCfg numRegs → Prop} (hb0 : BlockAt p o' c0_rMode) (hP : ∀ c, P c → Pop c) :
      PostTouched (spec := spec) w M p o' 1 P Pop B :=
    pt_noMem c0_rMode hb0 rfl rfl fun c h => ⟨by det_simp [c0_rMode, (hP c h).1], by det_simp [c0_rMode]; exact (hP c h).2⟩
  have hSkipT : ∀ {o' : Nat}, BlockAt p o' (skipBytesTail o') → PostTouched (spec := spec) w M p o' 17 SK Pop B := fun hbc =>
    pt_ite (.eq t1 rMode) hbc rfl rfl
      (fun hbA => ptPop0 skipBytesAdvSync hbA rfl rfl
        (fun c ⟨⟨hH, hW, h117, ⟨hP, hD⟩, _, ht1⟩, _⟩ => by
          have hdiv : 9 * (c.data.regs rPos + c.data.regs t1) / w ≤ 9 * L / w := Nat.div_le_div_right (by omega)
          det_simp [skipBytesAdvSync, hH, hW, h117]; omega)
        (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ => ⟨by det_simp [skipBytesAdvSync, hH], by det_simp [skipBytesAdvSync]; omega⟩))
      (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => ⟨h.1.1, by dsimp only [execs]; have := h.1.2.2.2.2.1; omega⟩)
  -- `val103to107` (40 instrs): 1-shot reflective CFG check!
  have h103to107 : ∀ {o' : Nat}, BlockAt p o' (val103to107 o') → PostTouched (spec := spec) w M p o' 40 Pop Pop B := fun {o'} hbc => by
    have hsh : val103to107 o' = shiftCode o' (val103to107 0) := by
      simp only [val103to107, val103to107Ite, val103orU64, val103orU64Ite, valU64Disp, valU64Ite,
        valU64Hi, valU64HiIte, valBoolCode, valBoolClamp, shiftCode_append, shiftCode_iteCode,
        shiftCode_nil, shiftCode_simple _ c104_t2 rfl, shiftCode_simple _ c103_t2 rfl,
        shiftCode_simple _ c105_t2 rfl, shiftCode_simple _ c106_t2 rfl, shiftCode_simple _ c0_rMode rfl,
        shiftCode_simple _ c1_t1 rfl, shiftCode_simple _ valBoolStore rfl, shiftCode_simple _ valU64_12 rfl,
        shiftCode_simple _ valU64_15 rfl, shiftCode_simple _ valU64_83 rfl, Nat.zero_add, Nat.add_assoc]
    exact (pt_cfgHp (bound := 256) (fun i => decide (i = rEnd)) (val103to107 0) (hsh ▸ hbc) rfl (hB := by omega)).conseq
      (fun _ h => h.1) (fun _ _ ⟨_, hE⟩ ⟨hH, hk⟩ => ⟨hH, (hk rEnd (by decide)) ▸ hE⟩)
  have hU32 : ∀ {o' : Nat}, BlockAt p o' (valU32Code o') →
      PostTouched (spec := spec) w M p o' 29 (fun c => BI c ∧ 114 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 220) Pop B := fun hbc => by
    obtain ⟨hbP, hbI⟩ := blockAt_split_wp 6 hbc rfl
    have s1 : PostTouched (spec := spec) w M p _ 6 (fun c => BI c ∧ 114 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 220)
        (fun c => c.data.regs regHp = hp ∧ c.data.regs rEnd ≤ hp + 112 ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧
          114 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 220 ∧ c.data.regs t3 = 211) B :=
      pt_noMem valU32MaskPre hbP rfl rfl fun _ ⟨⟨hH, _, _, _, hE2, _, _, _, _, h116, _⟩, hM1, hM2⟩ =>
        ⟨by det_simp [valU32MaskPre, hH], by det_simp [valU32MaskPre]; omega, h116,
         by det_simp [valU32MaskPre]; omega, by det_simp [valU32MaskPre]; omega, by det_simp [valU32MaskPre]⟩
    exact s1.seq1 (pt_iteC (.lt t3 rMode) hbI
      (PreE := fun c => c.data.regs regHp = hp ∧ c.data.regs rEnd ≤ hp + 112 ∧ c.data.regs rMode ≤ 211)
      (PreT := fun c => c.data.regs regHp = hp ∧ c.data.regs rEnd ≤ hp + 112 ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 211 < c.data.regs rMode ∧ c.data.regs rMode ≤ 220) rfl rfl
      (fun hbD => by
        obtain ⟨hbDP, hbDI⟩ := blockAt_split_wp 5 hbD rfl
        have d1 : PostTouched (spec := spec) w M p _ 5
            (fun c => c.data.regs regHp = hp ∧ c.data.regs rEnd ≤ hp + 112 ∧ c.data.regs rMode ≤ 211)
            (fun c => Pop c ∧ c.data.regs t2 ≤ hp + 101) B :=
          pt_simple valU32DirectPre hbDP rfl rfl (fun _ ⟨hH, _, hM⟩ => by det_simp [valU32DirectPre, hH]; omega)
            (fun _ ⟨hH, hE2, hM⟩ => ⟨⟨by det_simp [valU32DirectPre, hH], by det_simp [valU32DirectPre]; omega⟩, by det_simp [valU32DirectPre, hH]; omega⟩)
        exact d1.seq1 (pt_ite (.lt t3 rMode) hbDI rfl rfl (fun hb0 => ptC0Pop hb0 fun _ h => h.1)
          (fun hbSt => ptPop0 valU32StampTail hbSt rfl rfl (fun _ ⟨⟨hH, _⟩, h2⟩ => by det_simp [valU32StampTail, hH]; omega)
            (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [valU32StampTail, hH], by det_simp [valU32StampTail]; omega⟩))))
      (fun hbL => ptPop0 valU32LinkCode hbL rfl rfl (fun _ ⟨hH, _, h116, hM1, hM2⟩ => by det_simp [valU32LinkCode, hH]; omega)
        (fun _ ⟨hH, hE2, _⟩ => ⟨by det_simp [valU32LinkCode, hH], by det_simp [valU32LinkCode]; omega⟩))
      (fun _ ⟨hH, hE2, _, _, _, h3⟩ hcnd => ⟨hH, hE2, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩)
      (fun _ ⟨hH, hE2, h116, _, hM2, h3⟩ hcnd => ⟨hH, hE2, h116, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega, hM2⟩))
  have hSubFail {o' le : Nat} (okArm : List (RAMInstr numRegs)) {P PE : RAMCfg numRegs → Prop}
      (hbc : BlockAt p o' (subPosPre ++ iteCode (.lt t3 t1) okArm spqrFailCode (o' + 1))) (hle : okArm.length = le := by simp)
      (hP : ∀ c, P c → P (execs subPosPre c))
      (hPE : ∀ c, BI c → P c → c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos → PE (goto c (o' + 2)))
      (hOk : BlockAt p (o' + 2) okArm → PostTouched (spec := spec) w M p (o' + 2) le PE Pop B) :
      PostTouched (spec := spec) w M p o' (1 + (le + 2 + 14)) (fun c => BI c ∧ P c) Pop B := by
    obtain ⟨hbS, hbI⟩ := blockAt_split_wp 1 hbc rfl
    have sS := pt_biKeep (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 subPosPre hbS
      (P := P) (Q := fun c => P c ∧ c.data.regs t3 = c.data.regs rDepth - c.data.regs rPos)
      (hQ := fun c _ h => ⟨hP c h, by det_simp [subPosPre]⟩)
    exact sS.seq1 (pt_iteC (.lt t3 t1) hbI hle rfl
      (fun hbE => (hOk (blockAt_of_eq _ hbE (by omega))).off_eq (o' := o' + 1 + 1) (by omega))
      (fun hbF => (spqrFail_pt hbF (by omega)).conseq (fun _ h => h) fun _ _ _ h => h.1)
      (fun c ⟨hI, hPc, h3⟩ hcnd => hPE c hI hPc (by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; omega))
      (fun _ h _ => h.1.1))
  have hSub7 : ∀ {o' : Nat}, BlockAt p o' (enterSub7Disp o') →
      PostTouched (spec := spec) w M p o' 43 (fun c => BI c ∧ c.data.regs rMode ≤ 231) Pop B := fun {o'} hbc =>
    (hSubFail (le := 26) (enterSub7Ok (o' + 1 + 1)) (P := fun c => c.data.regs rMode ≤ 231)
      (PE := fun c => BI c ∧ c.data.regs rMode ≤ 231) hbc (by simp) (fun _ h => by det_simp [subPosPre, h]) (fun _ hI hM _ => ⟨hI, hM⟩)
      fun hbOk => by
        obtain ⟨hbAB, hbF⟩ := blockAt_split_wp 17 hbOk (by simp)
        obtain ⟨hbA, hbV⟩ := blockAt_split_wp 12 hbAB (by simp)
        have sA : PostTouched (spec := spec) w M p (o' + 2) 12 (fun c => BI c ∧ c.data.regs rMode ≤ 231) Pop B :=
          pt_ite (.lt rShift t1) hbA rfl rfl
            (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ => ⟨hH, by dsimp only [execs]; omega⟩)
            (fun hbPu => ptPop0 enterSub7Push hbPu rfl rfl (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, hM⟩ => by det_simp [enterSub7Push, hH]; omega)
              (fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ => ⟨by det_simp [enterSub7Push, hH], by det_simp [enterSub7Push]; omega⟩))
        have sV : PostTouched (spec := spec) w M p (o' + 2 + 12) 5 Pop (fun c => Pop c ∧ c.data.regs t3 = hp + 81) B :=
          pt_simple enterSub7VtPre hbV rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [enterSub7VtPre, hH]; omega)
            (fun _ ⟨hH, hE⟩ => ⟨⟨by det_simp [enterSub7VtPre, hH], by det_simp [enterSub7VtPre]; omega⟩, by det_simp [enterSub7VtPre, hH]⟩)
        have sF : PostTouched (spec := spec) w M p (o' + 2 + 17) 9 (fun c => Pop c ∧ c.data.regs t3 = hp + 81) Pop B :=
          (pt_ite (.eq t2 rMode) (blockAt_of_eq (o' + 1 + 1 + 17) hbF (by omega)) rfl rfl
            (fun hbFl => ptPop0 enterSub7FlipCode hbFl rfl rfl (fun _ ⟨⟨hH, _⟩, h3⟩ => by det_simp [enterSub7FlipCode, hH, h3]; omega)
              (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [enterSub7FlipCode, hH], by det_simp [enterSub7FlipCode]; omega⟩))
            (fun hb0 => ptC0Pop hb0 fun _ h => h.1)).off_eq (by omega)
        exact (sA.seq1 sV).seq1 sF).len_eq rfl
  have hMode8 : ∀ {o' : Nat}, BlockAt p o' (mode8Disp o') →
      PostTouched (spec := spec) w M p o' 45 (fun c => BI c ∧ c.data.regs rMode ≤ 102) Pop B := fun hbc =>
    (hSubFail (le := 28) _ (P := fun c => c.data.regs rMode ≤ 102)
      (PE := fun c => BI c ∧ c.data.regs rMode ≤ 102 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos)
      hbc (by simp) (fun _ h => by det_simp [subPosPre, h]) (fun _ hI hM ht => ⟨hI, hM, ht⟩)
      fun hbOk => by
        obtain ⟨hbW, hbT⟩ := blockAt_split_wp 11 hbOk (by simp)
        have sW : PostTouched (spec := spec) w M p _ 11
            (fun c => BI c ∧ c.data.regs rMode ≤ 102 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos) SK B :=
          pt_simple mode8WriteCode hbW rfl rfl (fun _ ⟨⟨hH, _, _, _, _, _, hF2, _⟩, hM, _⟩ => by det_simp [mode8WriteCode, hH]; omega)
            (fun _ ⟨⟨hH, hW, ⟨hP, hD⟩, _, hE2, _, _, _, h117, _⟩, hM, ht⟩ =>
              ⟨⟨by det_simp [mode8WriteCode, hH], by det_simp [mode8WriteCode, hW],
                by det_simp [mode8WriteCode, hH]; split_ifs <;> omega,
                ⟨by det_simp [mode8WriteCode, hP], by det_simp [mode8WriteCode, hD]⟩,
                by det_simp [mode8WriteCode]; omega, by det_simp [mode8WriteCode]; omega⟩, by det_simp [mode8WriteCode]⟩)
        exact sW.seq1 (hSkipT hbT)).len_eq rfl
  have hGe232 : ∀ {o' : Nat}, BlockAt p o' (valGe232 o') →
      PostTouched (spec := spec) w M p o' 116
        (fun c => BI c ∧ c.data.regs t2 = 232 ∧ 232 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399) Pop B := fun {o'} hbc =>
    (hSubFail (le := 99) _ (P := fun c => c.data.regs t2 = 232 ∧ 232 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399)
      (PE := fun c => BI c ∧ c.data.regs t2 = 232 ∧ 232 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos)
      hbc (by simp) (fun _ ⟨h2, h1, h3⟩ => ⟨by det_simp [subPosPre, h2], by det_simp [subPosPre, h1], by det_simp [subPosPre, h3]⟩)
      (fun _ hI ⟨h2, h1, h3⟩ ht => ⟨hI, h2, h1, h3, ht⟩)
      fun hbOk =>
        pt_iteC (.eq rMode t2) hbOk (PreT := BI)
          (PreE := fun c => BI c ∧ 233 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos)
          (le := 72) (lt := 25) (by simp) (by simp)
          (fun hb233 => by
            obtain ⟨hbC, hbI⟩ := blockAt_split_wp 1 hb233 rfl
            have s1 := pt_biKeep (spec := spec) (w := w) (M := M) (hp := hp) (x := x) (L := L) (A := A) (B := B) 1 c233_t2 hbC
              (P := fun c => 233 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos)
              (Q := fun c => 233 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t1 ≤ c.data.regs rDepth - c.data.regs rPos ∧ c.data.regs t2 = 233)
              (hQ := fun _ _ ⟨h1, h2, ht⟩ => ⟨by det_simp [c233_t2, h1], by det_simp [c233_t2, h2], by det_simp [c233_t2, ht], by det_simp [c233_t2]⟩)
            exact s1.seq1 (pt_iteC (.lt t2 rMode) hbI (PreE := BI)
              (PreT := fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399)
              (le := 15) (lt := 54) (by simp) (by simp)
              (fun hb5 => by
                obtain ⟨hbA, hbT⟩ := blockAt_split_wp 10 hb5 (by simp)
                have sA : PostTouched (spec := spec) w M p _ 10 BI Pop B :=
                  pt_ite (.lt rShift t1) hbA rfl rfl
                    (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => ⟨h.1, by dsimp only [execs]; have := h.2.2.2.2.1; omega⟩)
                    (fun hbPu => ptPop0 enterSub5Push hbPu rfl rfl (fun _ ⟨hH, _, _, _, hE2, _⟩ => by det_simp [enterSub5Push, hH]; omega)
                      (fun _ ⟨hH, _, _, _, hE2, _⟩ => ⟨by det_simp [enterSub5Push, hH], by det_simp [enterSub5Push]; omega⟩))
                exact sA.seq1 (ptPop0 enterSub5Tail hbT rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [enterSub5Tail, hH]; omega)
                  (fun _ ⟨hH, hE⟩ => ⟨by det_simp [enterSub5Tail, hH], by det_simp [enterSub5Tail]; omega⟩)))
              (fun hb250 => by
                obtain ⟨hbAB, hbT⟩ := blockAt_split_wp 37 (blockAt_of_eq (o' + 1 + 1 + 1 + 1 + 17) hb250 (by omega)) (by simp)
                obtain ⟨hbC3, hbCh⟩ := blockAt_split_wp 1 hbAB rfl
                have ptC0SK : ∀ {o'' : Nat}, BlockAt p o'' c0_rMode → PostTouched (spec := spec) w M p o'' 1 SKB SK B := fun hb0 =>
                  pt_noMem c0_rMode hb0 rfl rfl fun _ ⟨hH, hW, h117, hD, hE2, ht⟩ =>
                    ⟨⟨by det_simp [c0_rMode, hH], by det_simp [c0_rMode, hW], h117, by det_simp [c0_rMode, hD],
                      by det_simp [c0_rMode, hE2], by det_simp [c0_rMode, ht]⟩, by det_simp [c0_rMode]⟩
                have c361 : PostTouched (spec := spec) w M p _ 1
                    (fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399)
                    (fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t2 = 361) B :=
                  pt_noMem c361_t2 hbC3 rfl rfl fun _ ⟨⟨hH, hW, h117, hD, hE2, ht⟩, h116, hM1, hM2⟩ =>
                    ⟨⟨by det_simp [c361_t2, hH], by det_simp [c361_t2, hW], h117, by det_simp [c361_t2, hD],
                      by det_simp [c361_t2, hE2], by det_simp [c361_t2, ht]⟩, h116, by det_simp [c361_t2, hM1], by det_simp [c361_t2, hM2], by det_simp [c361_t2]⟩
                have sCh : PostTouched (spec := spec) w M p _ 36
                    (fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399 ∧ c.data.regs t2 = 361) SK B :=
                  pt_iteC (.lt rMode t2) hbCh (PreE := SKB)
                    (PreT := fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 360)
                    (le := 1) (lt := 33) rfl (by simp) ptC0SK
                    (fun hbSW => by
                      obtain ⟨hb350, hbISW⟩ := blockAt_split_wp 1 (blockAt_of_eq (o' + 1 + 1 + 1 + 1 + 17 + 1 + 3) hbSW (by omega)) rfl
                      have c350 : PostTouched (spec := spec) w M p _ 1
                          (fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 360)
                          (fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 234 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 360 ∧ c.data.regs t3 = 350) B :=
                        pt_noMem c350_t3 hb350 rfl rfl fun _ ⟨⟨hH, hW, h117, hD, hE2, ht⟩, h116, hM1, hM2⟩ =>
                          ⟨⟨by det_simp [c350_t3, hH], by det_simp [c350_t3, hW], h117, by det_simp [c350_t3, hD],
                            by det_simp [c350_t3, hE2], by det_simp [c350_t3, ht]⟩, h116, by det_simp [c350_t3, hM1], by det_simp [c350_t3, hM2], by det_simp [c350_t3]⟩
                      exact (c350.seq1 (pt_iteC (.lt t3 rMode) hbISW
                        (PreE := fun c => SKB c ∧ c.data.regs rMode ≤ 350)
                        (PreT := fun c => SKB c ∧ c.data.mem (hp + 116) ≤ hp + 48 ∧ 351 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 360)
                        (le := 19) (lt := 11) (by simp) rfl
                        (fun hbD => by
                          obtain ⟨hbDP, hbDI⟩ := blockAt_split_wp 8 hbD (by simp)
                          have d1 : PostTouched (spec := spec) w M p _ 8 (fun c => SKB c ∧ c.data.regs rMode ≤ 350)
                              (fun c => SKB c ∧ c.data.regs t2 = hp + (c.data.regs rMode - 250) ∧ c.data.regs t3 = 334 ∧ c.data.regs rMode ≤ 350) B :=
                            pt_simple valSliceDirectPre hbDP rfl rfl (fun _ ⟨⟨hH, _⟩, hM⟩ => by det_simp [valSliceDirectPre, hH]; omega)
                              (fun _ ⟨⟨hH, hW, h117, hD, hE2, ht⟩, hM⟩ =>
                                ⟨⟨by det_simp [valSliceDirectPre, hH], by det_simp [valSliceDirectPre, hW],
                                  by det_simp [valSliceDirectPre, hH]; split_ifs <;> omega, by det_simp [valSliceDirectPre, hD],
                                  by det_simp [valSliceDirectPre]; omega, by det_simp [valSliceDirectPre]; omega⟩,
                                 by det_simp [valSliceDirectPre, hH], by det_simp [valSliceDirectPre], by det_simp [valSliceDirectPre]; omega⟩)
                          exact d1.seq1 (pt_iteC (.lt t3 rMode) hbDI (PreE := SKB)
                            (PreT := fun c => SKB c ∧ c.data.regs t2 = hp + (c.data.regs rMode - 250) ∧ 334 < c.data.regs rMode ∧ c.data.regs rMode ≤ 350)
                            (le := 1) (lt := 8) rfl rfl ptC0SK
                            (fun hbSt => pt_simple valSliceStampTail hbSt rfl rfl (fun _ ⟨⟨hH, _⟩, h2, hM1, hM2⟩ => by det_simp [valSliceStampTail, hH]; omega)
                              (fun _ ⟨⟨hH, hW, h117, hD, hE2, ht⟩, h2, hM1, hM2⟩ =>
                                ⟨⟨by det_simp [valSliceStampTail, hH], by det_simp [valSliceStampTail, hW],
                                  by det_simp [valSliceStampTail, hH]; split_ifs <;> omega, by det_simp [valSliceStampTail, hD],
                                  by det_simp [valSliceStampTail]; omega, by det_simp [valSliceStampTail]; omega⟩, by det_simp [valSliceStampTail]⟩))
                            (fun _ h _ => h.1)
                            (fun _ ⟨hS, h2, h3, hM⟩ hcnd => ⟨hS, h2, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega, hM⟩)))
                        (fun hbL => pt_simple valSliceLinkCode hbL rfl rfl (fun _ ⟨⟨hH, _⟩, h116, hM1, hM2⟩ => by det_simp [valSliceLinkCode, hH]; omega)
                          (fun _ ⟨⟨hH, hW, h117, hD, hE2, ht⟩, h116, hM1, hM2⟩ =>
                            ⟨⟨by det_simp [valSliceLinkCode, hH], by det_simp [valSliceLinkCode, hW],
                              by det_simp [valSliceLinkCode, hH]; split_ifs <;> omega, by det_simp [valSliceLinkCode, hD],
                              by det_simp [valSliceLinkCode]; omega, by det_simp [valSliceLinkCode]; omega⟩, by det_simp [valSliceLinkCode]⟩))
                        (fun _ ⟨hS, _, _, _, h3⟩ hcnd => ⟨hS, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩)
                        (fun _ ⟨hS, h116, _, hM2, h3⟩ hcnd => ⟨hS, h116, by dsimp only [condHolds] at hcnd; rw [h3] at hcnd; simp at hcnd; dsimp only [goto]; omega, hM2⟩))).off_eq (o' := o' + 1 + 1 + 1 + 1 + 17 + 1 + 1 + 2) (by omega))
                    (fun _ h _ => h.1)
                    (fun _ ⟨hS, h116, hM1, _, h2⟩ hcnd => ⟨hS, h116, hM1, by dsimp only [condHolds] at hcnd; rw [h2] at hcnd; simp at hcnd; dsimp only [goto]; omega⟩)
                exact ((c361.seq1 sCh).seq1 (hSkipT hbT)).off_eq (o' := o' + 2 + 1 + 1 + 15 + 2) (by omega))
              (fun _ h _ => h.1)
              (fun _ ⟨⟨hH, hW, hD, _, hE2, _, _, _, h117, h116, _⟩, _, hM2, ht, h2⟩ hcnd =>
                ⟨⟨hH, hW, h117, hD, hE2, ht⟩, h116, by dsimp only [condHolds] at hcnd; rw [h2] at hcnd; simp at hcnd; dsimp only [goto]; omega, hM2⟩)))
          (fun hb10 => by
            obtain ⟨hbA, hbT⟩ := blockAt_split_wp 16 (blockAt_of_eq (o' + 1 + 1 + 74) hb10 (by omega)) (by simp)
            have sA : PostTouched (spec := spec) w M p _ 16 BI Pop B :=
              pt_ite (.lt rShift t1) hbA rfl rfl
                (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => ⟨h.1, by dsimp only [execs]; have := h.2.2.2.2.1; omega⟩)
                (fun hbPu => ptPop0 enterSub10Push hbPu rfl rfl
                  (fun _ ⟨hH, _, _, hE1, hE2, _, _, _, _, _, h81, hT⟩ => by have h255 := hT.uc_cached; det_simp [enterSub10Push, hH]; split_ifs <;> omega)
                  (fun _ ⟨hH, _, _, _, hE2, _⟩ => ⟨by det_simp [enterSub10Push, hH], by det_simp [enterSub10Push]; omega⟩))
            exact (sA.seq1 (ptPop0 enterSub10Tail hbT rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [enterSub10Tail, hH]; omega)
              (fun _ ⟨hH, hE⟩ => ⟨by det_simp [enterSub10Tail, hH], by det_simp [enterSub10Tail]; omega⟩))).off_eq (o' := o' + 2 + 72 + 2) (by omega))
          (fun _ ⟨hI, h2, _, hM2, ht⟩ hcnd => ⟨hI, by dsimp only [condHolds] at hcnd; rw [h2] at hcnd; simp at hcnd; dsimp only [goto]; omega, hM2, ht⟩)
          (fun _ h _ => h.1)).len_eq rfl
  have hEnterRow : ∀ {o' : Nat}, BlockAt p o' (enterRowSub o') →
      PostTouched (spec := spec) w M p o' 114 (fun c => BI c ∧ ∃ r, r ≤ 20 ∧ c.data.regs rMode = A + 128 * r) Pop B := fun {o'} hbc => by
    let RQ (r : Nat) (c : RAMCfg numRegs) : Prop :=
      Pop c ∧ r ≤ 20 ∧ c.data.regs rMode = A + 128 * r ∧
      c.data.mem (A + 128 * r + 126) = rowMeta126 r ∧
      (1 ≤ r → r ≤ 5 → c.data.mem (A + 128 * r + 127) = hp + rowFlagSlot r) ∧ c.data.mem (hp + 116) ≤ hp + 48
    let RM (r : Nat) (c : RAMCfg numRegs) : Prop := RQ r c ∧ c.data.regs t2 = rowMeta126 r
    have hR (r : Nat) : PostTouched (spec := spec) w M p o' 114 (fun c => RQ r c ∧ c.data.regs rEnd ≤ hp + 112) Pop B := by
      have cT3 {o'' : Nat} (k : Nat) (hb1 : BlockAt p o'' [.const t3 k]) :
          PostTouched (spec := spec) w M p o'' 1 (RM r) (fun c => RM r c ∧ c.data.regs t3 = k) B :=
        pt_noMem [.const t3 k] hb1 rfl rfl fun _ ⟨⟨⟨hH, hE⟩, hr, hMo, h6, h7, h116⟩, ht2⟩ =>
          ⟨⟨⟨⟨by det_simp [hH], by det_simp [hE]⟩, hr, by det_simp [hMo], h6, h7, h116⟩, by det_simp [ht2]⟩, by det_simp []⟩
      obtain ⟨hbS, hbI⟩ := blockAt_split_wp 1 hbc rfl
      have sS : PostTouched (spec := spec) w M p o' 1 (fun c => RQ r c ∧ c.data.regs rEnd ≤ hp + 112)
          (fun c => RQ r c ∧ c.data.regs rEnd ≤ hp + 112) B :=
        pt_noMem subPosPre hbS rfl rfl fun _ ⟨⟨⟨hH, hE⟩, hr, hMo, h6, h7, h116⟩, hE2⟩ =>
          ⟨⟨⟨by det_simp [subPosPre, hH], by det_simp [subPosPre, hE]⟩, hr, by det_simp [subPosPre, hMo], h6, h7, h116⟩, by det_simp [subPosPre, hE2]⟩
      exact sS.seq1 (pt_iteC (.lt t3 t1) hbI (PreE := fun c => RQ r c ∧ c.data.regs rEnd ≤ hp + 112) rfl rfl
        (fun hbOk => by
          obtain ⟨hbPM, hbT⟩ := blockAt_split_wp 12 hbOk rfl
          obtain ⟨hbP, hbM⟩ := blockAt_split_wp 9 hbPM rfl
          have sP : PostTouched (spec := spec) w M p _ 9 (fun c => RQ r c ∧ c.data.regs rEnd ≤ hp + 112) (RQ r) B :=
            pt_ite (.lt rShift t1) hbP rfl rfl
              (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => h.1)
              (fun hbPu => pt_simple enterRowPushCode hbPu rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _⟩, hE2⟩ => by det_simp [enterRowPushCode]; omega)
                (fun _ ⟨⟨⟨hH, _⟩, hr, hMo, h6, h7, h116⟩, hE2⟩ =>
                  ⟨⟨by det_simp [enterRowPushCode, hH], by det_simp [enterRowPushCode]; omega⟩, hr,
                   by det_simp [enterRowPushCode, hMo], by det_simp [enterRowPushCode]; split_ifs <;> omega,
                   fun h1 h5 => by have := h7 h1 h5; det_simp [enterRowPushCode]; split_ifs <;> omega,
                   by det_simp [enterRowPushCode]; split_ifs <;> omega⟩))
          have sM : PostTouched (spec := spec) w M p _ 3 (RQ r) (RM r) B :=
            pt_simple enterRowLoadMeta hbM rfl rfl (fun _ ⟨_, hr, hMo, _⟩ => by det_simp [enterRowLoadMeta, hMo]; omega)
              (fun _ ⟨⟨hH, hE⟩, hr, hMo, h6, h7, h116⟩ =>
                ⟨⟨⟨by det_simp [enterRowLoadMeta, hH], by det_simp [enterRowLoadMeta, hE]⟩, hr,
                  by det_simp [enterRowLoadMeta, hMo], h6, h7, h116⟩, by det_simp [enterRowLoadMeta, hMo, h6]⟩)
          obtain ⟨hb3, hbI3⟩ := blockAt_split_wp 1 (blockAt_of_code hbT (by omega)) rfl
          have sT : PostTouched (spec := spec) w M p (o' + 1 + 1 + 12) 85 (RM r) Pop B :=
            (cT3 3 hb3).seq1 (pt_iteC (.eq t2 t3) hbI3 (PreE := RM r) (PreT := RM r) (le := 73) (lt := 9) (by simp) rfl
              (fun hbN3 => by
                obtain ⟨hb7, hbI7⟩ := blockAt_split_wp 1 (blockAt_of_code hbN3 (by omega)) rfl
                exact ((cT3 7 hb7).seq1 (pt_iteC (.lt t3 t2) hbI7 (PreE := RM r) (PreT := fun c => RM r c ∧ 7 < rowMeta126 r) (le := 54) (lt := 16) (by simp) (by simp)
                  (fun hbLt7 => by
                    obtain ⟨hb3', hbI3'⟩ := blockAt_split_wp 1 (blockAt_of_code hbLt7 (by omega)) rfl
                    exact ((cT3 3 hb3').seq1 (pt_iteC (.lt t2 t3) hbI3' (PreE := RM r) (PreT := RM r) (le := 22) (lt := 29) (by simp) (by simp)
                      (fun hbK8 => by
                        obtain ⟨hbP8, hbI8'⟩ := blockAt_split_wp 4 (blockAt_of_code hbK8 (by omega)) rfl
                        have p8 : PostTouched (spec := spec) w M p _ 4 (RM r) (fun c => Pop c ∧ c.data.regs t3 = hp + 19) B :=
                          pt_simple enterKind8Pre hbP8 rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _⟩, _⟩ => by det_simp [enterKind8Pre, hH]; omega)
                            (fun _ ⟨⟨⟨hH, hE⟩, _⟩, _⟩ => ⟨⟨by det_simp [enterKind8Pre, hH], by det_simp [enterKind8Pre, hE]⟩, by det_simp [enterKind8Pre, hH]⟩)
                        exact (p8.seq1 (pt_ite (.lt t1 t2) hbI8' rfl rfl
                          (fun hbGe => ptPop0 enterKind8Ge hbGe rfl rfl (fun _ ⟨⟨hH, _⟩, _⟩ => by det_simp [enterKind8Ge, hH]; omega)
                            (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [enterKind8Ge, hH], by det_simp [enterKind8Ge, hE]⟩))
                          (fun hbLt => ptPop0 enterKind8Lt hbLt rfl rfl (fun _ ⟨⟨hH, _⟩, h3⟩ => by det_simp [enterKind8Lt, hH, h3]; omega)
                            (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [enterKind8Lt, hH], by det_simp [enterKind8Lt, hE]⟩)))).off_eq (by omega))
                      (fun hb12 => by
                        obtain ⟨hb1, hbI1⟩ := blockAt_split_wp 1 (blockAt_of_code hb12 (by omega)) rfl
                        exact ((cT3 1 hb1).seq1 (pt_iteC (.eq t2 t3) hbI1 (PreE := RM r) (PreT := RM r) (le := 12) (lt := 14) (by simp) (by simp)
                          (fun hbK2 => by
                            obtain ⟨hbP2, hbI2'⟩ := blockAt_split_wp 4 (blockAt_of_code hbK2 (by omega)) rfl
                            have p2 : PostTouched (spec := spec) w M p _ 4 (RM r) (fun c => Pop c ∧ c.data.regs t3 = hp + 99) B :=
                              pt_simple enterKind2Pre hbP2 rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _⟩, _⟩ => by det_simp [enterKind2Pre, hH]; omega)
                                (fun _ ⟨⟨⟨hH, hE⟩, _⟩, _⟩ => ⟨⟨by det_simp [enterKind2Pre, hH], by det_simp [enterKind2Pre, hE]⟩, by det_simp [enterKind2Pre, hH]⟩)
                            exact (p2.seq1 (pt_ite (.eq t2 t1) hbI2' rfl rfl
                              (fun hbIn => ptPop0 enterKind2Init hbIn rfl rfl (fun _ ⟨_, h3⟩ => by det_simp [enterKind2Init, h3]; omega)
                                (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [enterKind2Init, hH], by det_simp [enterKind2Init, hE]⟩))
                              (fun hb0 => ptC0Pop hb0 fun _ h => h.1))).off_eq (by omega))
                          (fun hbK1 => by
                            obtain ⟨hbP1, hbI1'⟩ := blockAt_split_wp 4 (blockAt_of_code hbK1 (by omega)) rfl
                            have p1 : PostTouched (spec := spec) w M p _ 4 (RM r) (fun c => Pop c ∧ c.data.regs t3 = hp + 95 ∧ c.data.regs t2 ≤ 26) B :=
                              pt_simple enterKind1Pre hbP1 rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _⟩, _⟩ => by det_simp [enterKind1Pre, hH]; omega)
                                (fun _ ⟨⟨⟨hH, hE⟩, _⟩, ht2⟩ => by have := rowMeta126_le r; exact ⟨⟨by det_simp [enterKind1Pre, hH], by det_simp [enterKind1Pre, hE]⟩, by det_simp [enterKind1Pre, hH], by det_simp [enterKind1Pre]; omega⟩)
                            exact (p1.seq1 (pt_ite (.eq rMode t1) hbI1' rfl rfl
                              (fun hbIn => ptPop0 enterKind1Init hbIn rfl rfl (fun _ ⟨_, h3, h2⟩ => by det_simp [enterKind1Init, h3]; omega)
                                (fun _ ⟨⟨hH, hE⟩, _⟩ => ⟨by det_simp [enterKind1Init, hH], by det_simp [enterKind1Init, hE]⟩))
                              (fun hb0 => ptC0Pop hb0 fun _ h => h.1))).off_eq (by omega))
                          (fun _ h _ => h.1) (fun _ h _ => h.1))).off_eq (by omega))
                      (fun _ h _ => h.1) (fun _ h _ => h.1))).off_eq (by omega))
                  (fun hbGe8 => by
                    obtain ⟨hb8, hbI8⟩ := blockAt_split_wp 1 (blockAt_of_code hbGe8 (by omega)) rfl
                    have c8 : PostTouched (spec := spec) w M p _ 1 (fun c => RM r c ∧ 7 < rowMeta126 r)
                        (fun c => RM r c ∧ c.data.regs t3 = 8 ∧ 7 < rowMeta126 r) B :=
                      (cT3 8 hb8).conseq (fun _ h => h.1) (fun _ _ ⟨_, h7⟩ ⟨hRM, h3⟩ => ⟨hRM, h3, h7⟩)
                    exact (c8.seq1 (pt_iteC (.lt t3 t2) hbI8 (PreE := fun c => RM r c ∧ 7 < rowMeta126 r ∧ ¬ 8 < rowMeta126 r) (PreT := RM r) rfl rfl
                      (fun hbFl => ptPop0 enterOneFlag hbFl rfl rfl
                        (fun _ ⟨⟨⟨_, hr, hMo, _, hFl, _⟩, _⟩, h7, h8⟩ => by
                          have ⟨hr1, hr5⟩ := rowMeta126_eq8 (r := r) (by omega); have hF := hFl hr1 hr5; have := rowFlagSlot_le r
                          det_simp [enterOneFlag, hMo, hF]; omega)
                        (fun _ ⟨⟨⟨⟨hH, hE⟩, _⟩, _⟩, _⟩ => ⟨by det_simp [enterOneFlag, hH], by det_simp [enterOneFlag, hE]⟩))
                      (fun hbDir => ptPop0 enterKindDir hbDir rfl rfl
                        (fun _ ⟨⟨⟨hH, _⟩, _, _, _, _, h116⟩, ht2⟩ => by have := rowMeta126_le r; det_simp [enterKindDir, hH]; omega)
                        (fun _ ⟨⟨⟨hH, hE⟩, _⟩, _⟩ => ⟨by det_simp [enterKindDir, hH], by det_simp [enterKindDir, hE]⟩))
                      (fun _ ⟨hRM, h3, h7⟩ hcnd => ⟨hRM, h7, by dsimp only [condHolds] at hcnd; rw [h3, hRM.2] at hcnd; simp at hcnd; omega⟩)
                      (fun _ h _ => h.1))).off_eq (by omega))
                  (fun _ h _ => h.1)
                  (fun _ ⟨hRM, h3⟩ hcnd => ⟨hRM, by dsimp only [condHolds] at hcnd; rw [h3, hRM.2] at hcnd; simp at hcnd; omega⟩))).off_eq (by omega))
              (fun hbK3 => ptPop0 enterKind3 hbK3 rfl rfl (fun _ ⟨⟨⟨hH, _⟩, _⟩, _⟩ => by det_simp [enterKind3, hH]; omega)
                (fun _ ⟨⟨⟨hH, hE⟩, _⟩, _⟩ => ⟨by det_simp [enterKind3, hH], by det_simp [enterKind3, hE]⟩))
              (fun _ h _ => h.1) (fun _ h _ => h.1))
          exact (sP.seq1 sM).seq1 sT)
        (fun hbF => (spqrFail_pt hbF (by omega)).conseq (fun _ h => h) fun _ _ _ h => h.1)
        (fun _ h _ => h) (fun _ h _ => h.1.1.1))
    exact (show PostTouched (spec := spec) w M p o' 114 (fun c => ∃ r, RQ r c ∧ c.data.regs rEnd ≤ hp + 112) Pop B from
        fun T c c' hpc ⟨r, hr⟩ hc' => hR r T c c' hpc hr hc').mono2
      (fun _ ⟨⟨hH, _, _, _, hE2, _, _, _, _, h116, _, hT⟩, ⟨r, hr, hMo⟩⟩ =>
        ⟨r, ⟨⟨⟨hH, by omega⟩, hr, hMo, hT.meta_cells r hr, hT.flag_cells r, h116⟩, hE2⟩⟩)
      (fun _ h => h)
  have splitM {o' : Nat} (k : Nat) (ltFlag : Bool) (le lt : Nat) {e t : List (RAMInstr numRegs)} {P PE PT : RAMCfg numRegs → Prop}
      (hbc : BlockAt p o' ([.const t2 k] ++ iteCode (match ltFlag with | true => .lt rMode t2 | false => .lt t2 rMode) e t (o' + 1)))
      (hsplit : ∀ c, P c →
        ((match ltFlag with | true => k ≤ c.data.regs rMode | false => c.data.regs rMode ≤ k) → PE (goto (execs [.const t2 k] c) (o' + 2))) ∧
        ((match ltFlag with | true => c.data.regs rMode < k | false => k < c.data.regs rMode) → PT (goto (execs [.const t2 k] c) (o' + 1 + le + 2))))
      (hE : BlockAt p (o' + 2) e → PostTouched (spec := spec) w M p (o' + 2) le PE Pop B)
      (hT : BlockAt p (o' + 1 + le + 2) t → PostTouched (spec := spec) w M p (o' + 1 + le + 2) lt PT Pop B)
      (hle : e.length = le := by simp) (hlt : t.length = lt := by simp) :
      PostTouched (spec := spec) w M p o' (1 + (le + 2 + lt)) P Pop B := by
    obtain ⟨hb1, hbI⟩ := blockAt_split_wp 1 hbc rfl
    have s1 : PostTouched (spec := spec) w M p _ 1 P (fun c' => ∃ c0, P c0 ∧ c' = execs [.const t2 k] c0) B :=
      pt_noMem [.const t2 k] hb1 rfl rfl fun c hP => ⟨c, hP, rfl⟩
    exact s1.seq1 (pt_iteC _ hbI hle hlt hE hT
      (fun _ ⟨c0, hP, heq⟩ hcnd => by
        subst heq; cases ltFlag
        · dsimp only [condHolds] at hcnd; det_simp_at hcnd []; simp at hcnd; exact (hsplit c0 hP).1 (by omega)
        · dsimp only [condHolds] at hcnd; det_simp_at hcnd []; simp at hcnd; exact (hsplit c0 hP).1 (by omega))
      (fun _ ⟨c0, hP, heq⟩ hcnd => by
        subst heq; cases ltFlag
        · dsimp only [condHolds] at hcnd; det_simp_at hcnd []; simp at hcnd; exact (hsplit c0 hP).2 (by omega)
        · dsimp only [condHolds] at hcnd; det_simp_at hcnd []; simp at hcnd; exact (hsplit c0 hP).2 (by omega)))
  have biConstT2 (k : Nat) (c : RAMCfg numRegs) (pc' : Nat) (hI : BI c) : BI (goto (execs [.const t2 k] c) pc') :=
    bodyInv_of_keep hI rfl (execs_preserves biKeep [.const t2 k] c (by
      simp [progPreserves, Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore.instrPreserves]; decide))
  exact (splitM 399 false 285 114 hb (PE := fun c => BI c ∧ c.data.regs rMode ≤ 399)
      (PT := fun c => BI c ∧ ∃ r, r ≤ 20 ∧ c.data.regs rMode = A + 128 * r)
    (fun c ⟨hI, hV⟩ => ⟨fun hle => ⟨biConstT2 399 c _ hI, by det_simp [goto]; omega⟩,
      fun hgt => ⟨biConstT2 399 c _ hI, by rcases hV with h | ⟨r, hr, heq⟩; { omega }; exact ⟨r, hr, by det_simp [goto, heq]⟩⟩⟩)
    (fun hbLt400 => (splitM 232 true 116 166 (blockAt_of_code hbLt400 (by omega))
        (PE := fun c => BI c ∧ c.data.regs t2 = 232 ∧ 232 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 399)
        (PT := fun c => BI c ∧ c.data.regs rMode ≤ 231)
      (fun c ⟨hI, hM⟩ => ⟨fun hge => ⟨biConstT2 232 c _ hI, by det_simp [goto], by det_simp [goto]; omega, by det_simp [goto]; omega⟩,
        fun hlt => ⟨biConstT2 232 c _ hI, by det_simp [goto]; omega⟩⟩)
      hGe232
      (fun hbLt232 => (splitM 103 true 118 45 (blockAt_of_code hbLt232 (by omega))
          (PE := fun c => BI c ∧ 103 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 231)
          (PT := fun c => BI c ∧ c.data.regs rMode ≤ 102)
        (fun c ⟨hI, hM⟩ => ⟨fun hge => ⟨biConstT2 103 c _ hI, by det_simp [goto]; omega, by det_simp [goto]; omega⟩,
          fun hlt => ⟨biConstT2 103 c _ hI, by det_simp [goto]; omega⟩⟩)
        (fun hb103 => (splitM 220 false 72 43 hb103
            (PE := fun c => BI c ∧ 103 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 220)
            (PT := fun c => BI c ∧ c.data.regs rMode ≤ 231)
          (fun c ⟨hI, h1, h2⟩ => ⟨fun hle => ⟨biConstT2 220 c _ hI, by det_simp [goto]; omega, by det_simp [goto]; omega⟩,
            fun _ => ⟨biConstT2 220 c _ hI, by det_simp [goto]; omega⟩⟩)
          (fun hb218 => (splitM 113 false 40 29 hb218
              (PE := Pop) (PT := fun c => BI c ∧ 114 ≤ c.data.regs rMode ∧ c.data.regs rMode ≤ 220)
            (fun c ⟨hI, _, _⟩ => ⟨fun _ => ⟨by det_simp [goto, hI.1], by det_simp [goto]; have := hI.2.2.2.2.1; omega⟩,
              fun hgt => ⟨biConstT2 113 c _ hI, by det_simp [goto]; omega, by det_simp [goto]; omega⟩⟩)
            h103to107 (fun hbU => (hU32 (blockAt_of_code hbU (by omega))).off_eq (by omega))).len_eq rfl)
          (fun hbS7 => (hSub7 (blockAt_of_code hbS7 (by omega))).off_eq (by omega))).len_eq rfl)
        (fun hbM8 => (hMode8 (blockAt_of_code hbM8 (by omega))).off_eq (by omega))).off_eq (by omega) |>.len_eq rfl)).off_eq (by omega) |>.len_eq rfl)
    (fun hbRow => (hEnterRow (blockAt_of_code hbRow (by omega))).off_eq (by omega))).len_eq rfl

private theorem spqrPopTail_pt {o hp B : Nat} (hb : BlockAt p o (spqrPopTail o)) (hB : hp + 115 ≤ B) :
    PostTouched (spec := spec) w M p o 55 (PopP hp) (PopP hp) B := by
  have popInv (code : List (RAMInstr numRegs)) {o' : Nat} (hbc : BlockAt p o' code)
      (hnm : isNoMemSimpleAll code = true := by decide)
      (hkp : progPreserves (fun i => decide (i = regHp ∨ i = rEnd)) code = true := by decide) :
      PostTouched (spec := spec) w M p o' code.length (PopP hp) (PopP hp) B :=
    pt_noMem code hbc rfl hnm fun c ⟨hH, hE⟩ =>
      have hk := execs_preserves _ code c hkp
      ⟨(hk regHp (by decide)).trans hH, (hk rEnd (by decide)) ▸ hE⟩
  auto_inv_pt hb inv_goto (fun _ _ h => h)
    with_unfold [spqrPopTail, spqrPopSlow, spqrPopSlowIte, spqrPopActive, spqrPopGuardIte,
      popLvl1, popLvl1Ite, popLvl1Inner, popLvl2, popLvl2Ite, popLvl2Inner, popLvl3, popLvl3Ite, popLvl3Inner]
    with_lens [spqrPopTail_length, spqrPopSlow_length, spqrPopActive_length, popLvl1_length,
      popLvl2_length, popLvl3_length, popOneCode_length, spqrFailCode_length, spqrPopSlowPre_length,
      spqrPopGuardPre_length]
    with_leaves [
      match_code spqrPopSlowPre => exact popInv _ hb_cur,
      match_code spqrPopGuardPre => exact popInv _ hb_cur,
      match_code spqrFailCode => exact (spqrFail_pt hb_cur hB).conseq (fun _ h => h.1) fun _ _ _ h => h.1,
      match_code popOneCode => exact pt_simple popOneCode hb_cur rfl rfl
        (fun _ ⟨_, hE⟩ => by det_simp [popOneCode]; omega)
        (fun _ ⟨hH, hE⟩ => ⟨by det_simp [popOneCode, hH], by det_simp [popOneCode]; omega⟩)]

private theorem spqrBody_blockTouched (o : Nat) (hb : BlockAt p o (spqrBody o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} (bs : Bytes) (s : SpqrMState)
    (hw : 64 ≤ w) (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs)) (hlt : s.pos < s.curEnd) :
    BlockTouched (spec := spec) w M p o 869
      (fun c => SpqrLoopStateInv w fp hp x bs.length q0 m0 s c)
      (fun _ => hp + 9 * bs.length + 3200) := by
  set L := bs.length; set A := hp + 400 + 3 * L; set B := hp + 9 * L + 3200
  have hxh := (blob_facts (by omega : 0 < w) hBlob).2.2
  let BI := BodyInv w hp x L A B
  let Pop := PopP hp
  let AccOk (c : RAMCfg numRegs) : Prop := c.data.regs rAcc ≤ 253 ∨ ∃ r, r ≤ 20 ∧ c.data.regs rAcc = A + 128 * r
  let FullB (c : RAMCfg numRegs) : Prop :=
    BI c ∧ AccOk c ∧ ValidMode A (c.data.regs rMode) ∧ c.data.mem (hp + 114) = L
  have ptFull (l' : Nat) (code : List (RAMInstr numRegs)) {o' : Nat} (hbc : BlockAt p o' code)
      (hl : code.length = l' := by rfl) (hnm : isNoMemSimpleAll code = true := by decide)
      (hkp : progPreserves biKeepAll code = true := by decide) :
      PostTouched (spec := spec) w M p o' l' FullB FullB B :=
    pt_noMem code hbc hl hnm fun c ⟨hI, hAcc, hV, h114⟩ =>
      have hk := execs_preserves biKeepAll code c hkp
      have hm := execs_mem_of_noMemSimpleAll hnm c
      ⟨bodyInv_of_keep hI hm (fun i hi => hk i (by fin_cases i <;> revert hi <;> decide)),
       by dsimp only [AccOk] at hAcc ⊢; rw [hk rAcc (by decide)]; exact hAcc,
       (hk rMode (by decide)) ▸ hV, hm ▸ h114⟩
  have hb' : BlockAt p o ((readByteBlock o ++ c128_t2) ++ (spqrByteIte (o + 27) ++ spqrPopTail (o + 814))) := by
    simpa only [spqrBody, List.append_assoc] using hb
  obtain ⟨hbRC, hbBP⟩ := blockAt_split_wp 27 hb' (by simp)
  obtain ⟨hbR, hb128⟩ := blockAt_split_wp 26 hbRC (by simp)
  obtain ⟨hbBI, hbPop⟩ := blockAt_split_wp 787 hbBP (by simp)
  have sR : PostTouched (spec := spec) w M p o 26 (fun c => FullB c ∧ c.data.regs rPos < c.data.regs rDepth) FullB B :=
    (readByteBlock_pt hbR hw hxh (by omega)).conseq (fun _ h => ⟨h.1.1, h.2⟩)
      fun _ _ ⟨⟨_, hAcc, hV, h114⟩, _⟩ ⟨hBI', hM, hA, _, hmem⟩ =>
        ⟨hBI', by dsimp only [AccOk] at hAcc ⊢; rw [hA]; exact hAcc, hM.symm ▸ hV, hmem ▸ h114⟩
  have sByte : PostTouched (spec := spec) w M p (o + 27) 787 FullB Pop B :=
    pt_ite (.lt t1 t2) hbBI (le := 27) (lt := 758) (by simp) (by simp)
      (fun hbCont => by
        obtain ⟨hbC63, hbIC⟩ := blockAt_split_wp 1 hbCont rfl
        have c1 : PostTouched (spec := spec) w M p _ 1 FullB Pop B :=
          pt_noMem c63_t3 hbC63 rfl rfl fun _ ⟨⟨hH, _, _, _, hE2, _⟩, _⟩ =>
            ⟨by det_simp [c63_t3, hH], by det_simp [c63_t3]; omega⟩
        exact c1.seq1 (pt_ite (.eq rShift t3) hbIC rfl rfl
          (fun hbOk => pt_simple spqrContOkCode hbOk rfl rfl (fun _ ⟨hH, _⟩ => by det_simp [spqrContOkCode, hH]; omega)
            (fun _ ⟨hH, hE⟩ => ⟨by det_simp [spqrContOkCode, hH], by det_simp [spqrContOkCode, hE]⟩))
          (fun hbF => (spqrFail_pt hbF (by omega)).conseq (fun _ h => h.1) fun _ _ _ h => h.1)))
      (fun hbTerm => by
        have hbT' : BlockAt p (o + 27 + 27 + 2)
            ((c0_t3 ++ termMergeIte (o + 27 + 29 + 1)) ++ (termKeyIte (o + 27 + 29 + 37) ++ termValIte (o + 27 + 29 + 354))) := by
          simpa only [spqrTermArm, List.append_assoc] using blockAt_of_eq (o + 27 + 29) hbTerm (by omega)
        obtain ⟨hbCM, hbKV⟩ := blockAt_split_wp 37 hbT' (by simp)
        obtain ⟨hbC0, hbMg⟩ := blockAt_split_wp 1 hbCM rfl
        obtain ⟨hbKey, hbVal⟩ := blockAt_split_wp 317 hbKV (by simp)
        have sKey : PostTouched (spec := spec) w M p (o + 27 + 29 + 37) 317 FullB (KeyPost w hp x L A B) B :=
          pt_ite (.eq rMode rShift) (blockAt_of_code hbKey (by omega)) (le := 0) (lt := 315) rfl (by simp)
            (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ ⟨hBI, _, hV, _⟩ => ⟨⟨hBI.1, by dsimp only [execs]; have := hBI.2.2.2.2.1; omega⟩, fun _ => ⟨hBI, hV⟩⟩)
            (fun hbK => (keyDisp_pt (blockAt_of_code hbK (by omega)) hw hxh (by omega) (by omega)).conseq
              (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => h) |>.off_eq (by omega))
        have sVal : PostTouched (spec := spec) w M p (o + 27 + 29 + 354) 404 (KeyPost w hp x L A B) Pop B :=
          pt_iteC (.lt rShift t2) (blockAt_of_code hbVal (by omega)) (PreE := KeyPost w hp x L A B) (le := 0) (lt := 402) rfl (by simp)
            (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => h.1)
            (fun hbV => (valDisp_pt (blockAt_of_code hbV (by omega)) hxh (by omega) (by omega)).off_eq (by omega))
            (fun _ h _ => h) (fun _ h hcnd => h.2 (by dsimp only [condHolds] at hcnd; exact of_decide_eq_true hcnd))
        have sMg' : PostTouched (spec := spec) w M p (o + 27 + 29 + 1) 36 FullB FullB B :=
          pt_ite (.eq rShift t3) (blockAt_of_code hbMg (by omega)) (le := 34) (lt := 0) (by simp) rfl
            (fun hbM => by
              obtain ⟨hbC63, hbIM⟩ := blockAt_split_wp 1 hbM rfl
              have mOk {o'' : Nat} (hbo : BlockAt p o'' spqrMergeOkCode) : PostTouched (spec := spec) w M p o'' 7 FullB FullB B :=
                pt_simple spqrMergeOkCode hbo rfl rfl (fun _ ⟨hBI, _⟩ => by det_simp [spqrMergeOkCode, hBI.1]; omega)
                  (fun c ⟨hBI, hAcc, hV, h114⟩ => by
                    have h9 := bodyInv_upd (a := hp + 9) (v := 0) hBI (by omega) (Or.inl rfl)
                    have hk := execs_preserves biKeepAll spqrMergeOkCode c (by decide)
                    have hm : (execs spqrMergeOkCode c).data.mem = Function.update c.data.mem (hp + 9) 0 := by det_simp [spqrMergeOkCode, hBI.1]
                    exact ⟨bodyInv_of_keep h9 hm (fun i hi => hk i (by fin_cases i <;> revert hi <;> decide)),
                      by dsimp only [AccOk] at hAcc ⊢; rw [hk rAcc (by decide)]; exact hAcc,
                      (hk rMode (by decide)) ▸ hV, by rw [hm, Function.update_of_ne (by omega)]; exact h114⟩)
              have mFail {o'' : Nat} (hbf : BlockAt p o'' spqrFailCode) : PostTouched (spec := spec) w M p o'' 14 FullB FullB B :=
                pt_simple spqrFailCode hbf rfl rfl (fun _ ⟨hBI, _⟩ => by det_simp [spqrFailCode, hBI.1]; omega)
                  (fun c ⟨hBI, hAcc, _, h114⟩ => by
                    have h112 := bodyInv_upd (a := hp + 112) (v := 1) hBI (by omega) (Or.inr (Or.inl rfl))
                    obtain ⟨hH, hW, _, _, _, hF1, hF2, _, h117, h116, h81, _⟩ := hBI
                    have hT := h112.2.2.2.2.2.2.2.2.2.2.2
                    have h114' : (execs spqrFailCode c).data.regs rDepth = (execs spqrFailCode c).data.regs rPos := by det_simp [spqrFailCode]
                    have hm : (execs spqrFailCode c).data.mem = Function.update c.data.mem (hp + 112) 1 := by det_simp [spqrFailCode, hH]
                    exact ⟨⟨by det_simp [spqrFailCode, hH], by det_simp [spqrFailCode, hW],
                        ⟨by omega, by det_simp [spqrFailCode, hH]; split_ifs <;> first | exact h114.le | omega⟩,
                        by det_simp [spqrFailCode, hH]; omega, by det_simp [spqrFailCode, hH]; omega,
                        by det_simp [spqrFailCode, hF1], by det_simp [spqrFailCode, hF2], fun hlt' => by rw [h114'] at hlt'; omega,
                        by rw [hm, Function.update_of_ne (by omega)]; exact h117,
                        by rw [hm, Function.update_of_ne (by omega)]; exact h116,
                        by rw [hm, Function.update_of_ne (by omega)]; exact h81, by rw [hm]; exact hT⟩,
                      by dsimp only [AccOk] at hAcc ⊢; det_simp [spqrFailCode]; exact hAcc,
                      Or.inl (by det_simp [spqrFailCode]), by rw [hm, Function.update_of_ne (by omega)]; exact h114⟩)
              exact (ptFull 1 c63_t3 hbC63).seq1 (pt_ite (.lt rShift t3) hbIM (le := 24) (lt := 7) (by simp) rfl
                (fun hb63 => by
                  obtain ⟨hbC1, hbI63⟩ := blockAt_split_wp 1 hb63 rfl
                  exact (ptFull 1 c1_t3 hbC1).seq1 (pt_ite (.lt t3 t1) hbI63 rfl rfl mOk mFail))
                mOk))
            (fun hb0 => pt_noMem [] hb0 rfl rfl fun _ h => h)
        exact ((((ptFull 1 c0_t3 hbC0).seq1 sMg').seq1 sKey).seq1 sVal).off_eq (o' := o + 27 + 27 + 2) (by omega))
  have sAll := (((sR.seq1 (ptFull 1 c128_t2 hb128)).seq1 sByte).seq1 (spqrPopTail_pt hbPop (by omega))).toBlockTouched
  refine sAll.mono (fun c _ hL => ?_) (fun _ _ _ => le_rfl)
  obtain ⟨hinv, _, _, _, _, hce, hbs⟩ := hL
  have herr : s.err = 0 := by
    have hce' := spqrMInv_curEnd_le hinv
    by_contra hne; have he1 : s.err = 1 := by have := hinv.err_le; omega
    have := (hinv.fail_state he1).1; omega
  unfold SpqrCoreOrErr at hce; rw [ite_eq_left herr] at hce
  obtain ⟨hBI, hAcc, hV⟩ := bodyInv_of_core hinv herr hce hbs hw le_rfl
  exact ⟨⟨hBI, hAcc, hV, hce.top_slot⟩, by rw [hce.reg_pos, hce.reg_depth]; exact hlt⟩

end Body

/-! ## §4. `spqrParseBlock_postTouched` (1,573 instrs) -/

section ParseBlock

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

private theorem coreOrErrLocal_of_loopStateT {w fp hp x topEnd q0 : Nat} {m0 : Nat → Nat}
    {s : SpqrMState} {c : RAMCfg numRegs}
    (h : SpqrLoopStateInv w fp hp x topEnd q0 m0 s c) :
    SpqrCoreOrErrLocal w fp hp x topEnd q0 m0 s c.queries c.data.regs c.data.mem := by
  obtain ⟨hinv, _, _, _, _, hce, _⟩ := h
  unfold SpqrCoreOrErrLocal
  by_cases herr : s.err = 0
  · rw [ite_eq_left herr]; unfold SpqrCoreOrErr at hce; rwa [ite_eq_left herr] at hce
  · rw [ite_eq_right herr]; have he := spqrErrInv_of_err hinv herr hce
    exact ⟨he.queries_eq, he.reg_hp, he.hp_dyn_lo, he.hp_dyn_hi, he.reg_w, he.reg_mask, he.reg_end,
      he.reg_pos, he.reg_depth, he.reg_mode, he.reg_shift, he.mem_low, he.err_slot, he.top_slot, he.fp_slot⟩

/-- **Complete touched contract for `spqrParseBlock w dst o` (1,573 instrs)**, with the exact
`spqrParseBlock_det` postcondition and ceiling `hp + 9 * bs.length + 3200`. -/
theorem spqrParseBlock_postTouched (dst o : Nat) (hb : BlockAt p o (spqrParseBlock w dst o))
    {hb0 fp hp x q0 : Nat} {m0 : Nat → Nat} {bs : Bytes}
    (hw : 64 ≤ w) (hfp : fp + dst + 1 < hp)
    (hBlob : BlobAt w m0 hb0 hp x (BitCodec.encode bs))
    (hfit : Fits w (hp + 9 * bs.length + 3200)) :
    BlockPostTouched (spec := spec) w M p o 1573
      (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
        c.data.mem (fp + dst + 1) = x ∧ ∀ a, a < hp → c.data.mem a = m0 a)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c')
      (fun _ => hp + 9 * bs.length + 3200) := by
  have hb' : BlockAt p o ((spqrPrologue w dst o ++ spqrLoop (o + 606)) ++ spqrPostCheck (o + 1477)) := by
    simpa only [spqrParseBlock, List.append_assoc] using hb
  obtain ⟨hbPL, hbPost⟩ := blockAt_split_wp 1477 hb' (by simp [spqrPrologue_length, spqrLoop_length])
  obtain ⟨hbPro, hbLp⟩ := blockAt_split_wp 606 hbPL (spqrPrologue_length w dst o)
  obtain ⟨_, dPro⟩ := spqrPrologue_det (spec := spec) (M := M) (q0 := q0) dst o hbPro hw hfp hBlob hfit
  obtain ⟨_, dLp⟩ := spqrLoop_det (spec := spec) (M := M) (q0 := q0) (fp := fp) (o + 606) hbLp hw hBlob hfit
  set s0 := spqrMInit bs.length
  set sf := spqrMRunAux bs bs.length (6 * bs.length) s0
  have hrun := spqrMRunAux_fuel_irrel bs bs.length (6 * bs.length) (6 * bs.length) s0
    (spqrMInit_inv bs.length) (by simp [s0, spqrMInit, spqrMMeasure]) (by simp [s0, spqrMInit, spqrMMeasure])
  change sf = sf ∧ SpqrMInv bs.length sf ∧ ¬(sf.pos < sf.curEnd ∨ 0 < sf.msgDepth) at hrun
  have hsf_inv : SpqrMInv bs.length sf := hrun.2.1
  have hsf_md0 : sf.msgDepth = 0 := by have := hrun.2.2; omega
  have hsf_pos : sf.pos = bs.length := by
    have hms : sf.msgStk = [] := List.eq_nil_of_length_eq_zero (by rw [validMsgTiers_len hsf_inv.tiers_ok]; exact hsf_md0)
    have hsf_ce : sf.curEnd = bs.length := by have hord := hsf_inv.ends_ord; rwa [hms] at hord
    have := hsf_inv.pos_le; have := hrun.2.2; omega
  obtain ⟨_, dPost⟩ := spqrPostCheck_det (spec := spec) (M := M) (o + 1477) hbPost
    fp hp x q0 m0 bs sf rfl hsf_inv hsf_pos hsf_md0 hw hfit
  have tPro := BlockPostTouched.of_detB dPro (spqrPrologue_blockTouched dst o hbPro hw hfp hBlob)
  obtain ⟨hbrL, hbBody, hjL⟩ := blockAt_while_parts (cnd := .eq rPos rDepth) (body := spqrBody (o + 606 + 1)) hbLp
  rw [spqrBody_length] at hbrL hjL
  have hBodyStep : BlockPostTouched (spec := spec) w M p (o + 606 + 1) 869
      (fun c => (∃ s, SpqrLoopStateInv w fp hp x bs.length q0 m0 s c) ∧ condHolds c (.eq rPos rDepth) = false)
      (fun _ c' => ∃ s, SpqrLoopStateInv w fp hp x bs.length q0 m0 s c') (fun _ => hp + 9 * bs.length + 3200) := by
    intro T c c' hpc ⟨⟨s, hL⟩, hcnd⟩ hc'
    have hlt : s.pos < s.curEnd := by
      have hpd : c.data.regs rPos = s.pos ∧ c.data.regs rDepth = s.curEnd := by
        have hc := hL.2.2.2.2.2.1; unfold SpqrCoreOrErr at hc; split_ifs at hc <;> exact ⟨hc.reg_pos, hc.reg_depth⟩
      have hle := hL.1.pos_le; simp only [condHolds, decide_eq_false_iff_not, hpd.1, hpd.2] at hcnd; omega
    obtain ⟨_, dB⟩ := spqrBody_det (spec := spec) (M := M) (fp := fp) (q0 := q0) (o + 606 + 1) hbBody bs s hw hBlob hfit hlt
    have tB := BlockPostTouched.of_detB dB (spqrBody_blockTouched (fp := fp) (q0 := q0) (o + 606 + 1) hbBody bs s hw hBlob hlt)
    obtain ⟨hpc', hL', ht⟩ := tB T c c' hpc hL hc'; exact ⟨hpc', ⟨_, hL'⟩, ht⟩
  have tLpT : BlockTouched (spec := spec) w M p (o + 606) 871
      (fun c => SpqrStateInv w fp hp x bs.length q0 m0 s0 c) (fun _ => hp + 9 * bs.length + 3200) :=
    ((BlockPostTouched.loop (spec := spec) (w := w) (M := M) (p := p) (B0 := hp + 9 * bs.length + 3200)
      (.eq rPos rDepth) (fun c => ∃ s, SpqrLoopStateInv w fp hp x bs.length q0 m0 s c)
      hbrL hjL (fun _ _ h => h) hBodyStep).toBlockTouched).mono
      (fun _ _ h => ⟨s0, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, spqrCoreOrErr_of_core h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
      (fun _ _ _ => le_rfl)
  have tLp := BlockPostTouched.of_detB dLp tLpT
  have tPost : BlockPostTouched (spec := spec) w M p (o + 1477) 96
      (fun c => SpqrLoopStateInv w fp hp x bs.length q0 m0 sf c ∧ sf.pos = bs.length ∧ sf.msgDepth = 0)
      (fun _ c' => c'.data.regs rHpBase = hp ∧ SpqrParseMPost fp hp x q0 m0 bs c') (fun _ => hp + 9 * bs.length + 3200) :=
    (BlockPostTouched.of_detB dPost
      ((spqrPostCheck_blockTouched (o + 1477) hp (hp + 9 * bs.length + 3200) hbPost (by omega)).mono
        (fun _ _ h => by unfold SpqrCoreOrErrLocal at h; split_ifs at h <;> exact h.reg_hp)
        (fun _ _ _ => le_rfl))).conseq
      (fun _ h => coreOrErrLocal_of_loopStateT h.1) fun _ _ _ h => h
  exact (tPro.seq1 tLp).seq1 tPost

end ParseBlock

end Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroSpqrParse
