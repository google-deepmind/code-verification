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
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar for `InlineSpqrStateJoin`

Compact `AutoTouchedMacroStream` (`k = 12`, universal `BStream hp 12 t0` ceiling paired with
`SpqrStateJoin.spqrJoin_det` via `MonoPT.toExitsTouched_of_detB_time`) proofs for
`gen_spqrStateJoin_OKT`, `spqrStateJoinOp_OKT`, and `atomicSpqrStateJoinTbl_OKT`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateJoin

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMBinOp RAMCond Fits)
open _root_.ReductionDsl (Ty Env Expr AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp cellPtr)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs execs_cons execs_nil execs_time)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xD xP xA xS xE xF u1 u2 u3 u4 u5 wrCode)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre)
open Computational.Proofs.WordRAM.Compile.Templates.ConvLoop (fixCode)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode)
open Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey (openOut step0 step1 maskLoad32
  lenBlob emit1 emitVar copyAll closeClamp
  openOut_length emit1_length emitVar_length copyAll_length)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrStateJoin (ParamsData VnData PrevEntry
  DirData LinkData ChainData PartsData spqrJoinCap spqrJoinExtra BytesAt OptAt ListAt ParamsAt VnAt
  PrevEntryAt DirAt LinkAt ChainAt PartsAt slotV1Opt slotVnOpt slotChOpt slotCur slotChAcc
  slotLinkCell slotLinkRem slotLinkPtr slotDirPtr slotEntCell slotEntRem slotTmp rdScr wrScr
  initScr openJoin whenNeZero m64Code loadU64 sext32Code varLenBody varLenLoop varLenCode
  addU32Len addI32Len addU64Len addBytesLen calcPrevLen addPrevLen paramsRawLen addOptParamsLen
  dirRawLen addOptDirLen linkRawLen linksLenInit linksLenStepPre linksLenStepPost linksLenBody
  linksLenWhile linksLenLoop vnRawLen chRawLen emitSubHdr emitU32Field emitI32Field emitU64Field
  emitBytesUncond emitBytesField emitOptParams emitBeByte emitBe4 emitKey32Prep emitKey32 copyTake35
  entInit entStepPre entBody entWhile emitPrevEntries emitPrevBody emitPrevField emitOptDir
  emitLinksInit emitLinksBody emitLinksWhile emitLinksLoop segVn segCh segV1 spqrJoinFin spqrJoin_det
  openJoin_length m64Code_length sext32Code_length varLenCode_length addU32Len_length
  addI32Len_length addU64Len_length addBytesLen_length paramsRawLen_length dirRawLen_length
  addOptDirLen_length linkRawLen_length linksLenStepPost_length linksLenLoop_length vnRawLen_length
  chRawLen_length emitSubHdr_length emitU32Field_length emitI32Field_length emitU64Field_length
  emitBytesUncond_length emitBytesField_length emitOptParams_length emitBe4_length emitKey32_length
  emitPrevEntries_length emitPrevBody_length emitPrevField_length emitOptDir_length
  emitLinksLoop_length segVn_length segCh_length segV1_length)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (partsDataOf codeSpqrStateJoin
  extract_partsAt gen_spqrStateJoin spqrStateJoinOp atomicSpqrStateJoinTbl)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (InstrTouchedBelow InstrsTouchedBelow
  BlockExitsTouched GenOKT GenOKT.of_genOK InlineOp.OKT InlineTbl.OKT genTouched_un)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCore (blockAt_split_wp
  progPreserves instrPreserves execs_preserves execs_noStore noMemSimpleAll_instrsTouchedBelow)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroMono (MonoPT MonoPT.len_eq
  MonoPT.mono MonoPT.simple MonoPT.seq MonoPT.toExitsTouched_of_detB_time MonoInv.rawWhileCondLe)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroCfg (shiftInstr shiftCode
  shiftCode_cons shiftCode_append)
open Computational.Proofs.WordRAM.Compile.Touched.AutoTouchedMacroStream (BStream bStream_mono
  bStream_goto shiftCode_of_simple scrOfK mscrK mscrK_lt mscrK_slot SInv sInv_goto sInv_drop sKeep
  SPT sSeq sSeqL sMono sWeak sWhenNe sWhenNeInv sCfg0_mono sPres sNoMem sEmit1 sEmitVar sConvLoop
  sStep0 sStep1 walkSeq walkLen walkPtr walkOk sWalkSeq sMask32 sLenBlob sCopyAll sCopyClamp
  sSetupCode sCloseClamp)

/-! ## 1. `shiftCode` & `k = 12` Scratch-Frame Combinators -/

private theorem shiftCode_nil (δ : Nat) : shiftCode δ ([] : List (RAMInstr numRegs)) = [] := rfl

private theorem shiftCode_length (δ : Nat) : ∀ is : List (RAMInstr numRegs),
    (shiftCode δ is).length = is.length
  | [] => rfl
  | _ :: rest => by simp [shiftCode_cons, shiftCode_length δ rest]

private theorem shiftCode_whenNeZero (δ k : Nat) (r z : Fin numRegs) (body : List (RAMInstr numRegs)) :
    shiftCode δ (whenNeZero r z body k) = whenNeZero r z (shiftCode δ body) (δ + k) := by
  simp only [whenNeZero, iteCode, shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr,
    shiftCode_length, List.length_nil, Nat.add_zero, Nat.add_assoc]

private theorem shiftCode_varLenCode (δ k : Nat) :
    shiftCode δ (varLenCode k) = varLenCode (δ + k) := by
  simp only [varLenCode, varLenLoop, shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr,
    shiftCode_of_simple δ varLenBody rfl, Nat.add_assoc]

private def listInit (cellSlot remSlot : Fin 12) : List (RAMInstr numRegs) :=
  [.load xS u1] ++ wrScr remSlot xS ++ step1 ++ wrScr cellSlot u1 ++ [.const xE 0]

private def listPop (cellSlot remSlot : Fin 12) : List (RAMInstr numRegs) :=
  rdScr cellSlot u1 ++ [.load u2 u1] ++ step1 ++ wrScr cellSlot u1 ++
    rdScr remSlot u3 ++ [.const u5 1, .bin .sub u3 u3 u5] ++ wrScr remSlot u3

section JoinComb

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs} {fp hp t0 : Nat} {m0 : Nat → Nat}

local notation "JInv" => SInv w fp hp 12 t0 m0
local notation "JPT" => SPT (spec := spec) w M p hp 12 t0

private theorem jRdScr (slot : Fin 12) (r : Fin numRegs) {o k0 : Nat} {s : Fin 12 → Nat}
    (hr : sKeep r = false := by decide) (hb : BlockAt p o (rdScr slot r)) :
    JPT o 3 (JInv k0 s) (fun c => JInv k0 s c ∧ (slot.val < k0 → c.data.regs r = s slot)) := by
  have hkp : progPreserves sKeep (rdScr slot r) = true := by
    simp [rdScr, progPreserves, instrPreserves, hr, show sKeep u5 = false by decide]
  exact (sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 3) (P := fun _ => True) (Q := fun c => slot.val < k0 → c.data.regs r = s slot)
    (rdScr slot r) hb rfl rfl rfl hkp
    (fun c hI _ hlt => by
      have hsl := slot.isLt
      simp only [rdScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, show (regHp : Fin numRegs) ≠ u5 by decide, ite_false,
        hI.2.2.1, show hp + 12 - (12 - slot.val) = hp + slot.val by omega, hI.2.2.2.2.2.2.2 slot hlt])
    (fun c hI _ => by
      have hsl := slot.isLt
      set B1 := BStream hp 12 t0 (execs (rdScr slot r) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp only [rdScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
        Function.update_apply, ite_true, show (regHp : Fin numRegs) ≠ u5 by decide, ite_false,
        hI.2.2.1, true_and, and_true]; omega)).mono
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ => le_rfl)

private theorem jRdScrVal (slot : Fin 12) (r : Fin numRegs) {o k0 : Nat} {s : Fin 12 → Nat}
    (hlt : slot.val < k0) (hr : sKeep r = false := by decide) (hb : BlockAt p o (rdScr slot r)) :
    JPT o 3 (JInv k0 s) (fun c => JInv k0 s c ∧ c.data.regs r = s slot) :=
  sMono (jRdScr slot r hr hb) (fun _ h => h) (fun _ ⟨hI, hv⟩ => ⟨hI, hv hlt⟩)

private theorem jRdScrAny (slot : Fin 12) (r : Fin numRegs) {o k0 : Nat} {s : Fin 12 → Nat}
    (hr : sKeep r = false := by decide) (hb : BlockAt p o (rdScr slot r)) :
    JPT o 3 (JInv k0 s) (JInv k0 s) :=
  sMono (jRdScr slot r hr hb) (fun _ h => h) (fun _ h => h.1)

private theorem jRdWalk (slot : Fin 12) (len : Nat) (bs : List Bool) {o k0 : Nat} {s : Fin 12 → Nat}
    (hlt : slot.val < k0) (hok : walkOk m0 hp (s slot) bs)
    (hb : BlockAt p o (rdScr slot u1 ++ walkSeq bs)) (hl : 3 + walkLen bs = len := by rfl) :
    JPT o len (JInv k0 s) (fun c => JInv k0 s c ∧ c.data.regs u1 = walkPtr m0 (s slot) bs) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 3 hb rfl
  exact sSeqL (jRdScrVal slot u1 hlt (by decide) h1) (sWalkSeq bs hok h2) rfl hl

private theorem jWrScr (slot : Fin 12) (r : Fin numRegs) {o k0 : Nat} {s : Fin 12 → Nat}
    (hk : k0 ≤ slot.val) (hr : r ≠ u5 := by decide) (hb : BlockAt p o (wrScr slot r)) :
    MonoPT (spec := spec) w M p o 3 (JInv k0 s)
      (fun c c' => JInv k0 s c' ∧ c'.data.mem (hp + slot.val) = c.data.regs r ∧
        (∀ a, a ≠ hp + slot.val → c'.data.mem a = c.data.mem a) ∧
        (∀ i, i ≠ u5 → c'.data.regs i = c.data.regs i) ∧
        BStream hp 12 t0 c ≤ BStream hp 12 t0 c') (BStream hp 12 t0) :=
  (MonoPT.simple (wrScr slot r) hb rfl fun c _ hI _ => by
    have hsl := slot.isLt
    have htm : (execs (wrScr slot r) c).time = c.time + 3 := rfl
    have hBle := bStream_mono hp 12 t0 c (execs (wrScr slot r) c) (by omega)
    have hpr := execs_preserves (fun i : Fin numRegs => decide (i ≠ u5)) (wrScr slot r) c rfl
    have hmem : (execs (wrScr slot r) c).data.mem = Function.update c.data.mem (hp + slot.val) (c.data.regs r) := by
      simp only [wrScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem,
        Function.update_apply, ite_true, show (regHp : Fin numRegs) ≠ u5 by decide, hr, ite_false,
        hI.2.2.1, show hp + 12 - (12 - slot.val) = hp + slot.val by omega]
    refine ⟨⟨⟨by have := hI.1; omega, (hpr regFp (by decide)).trans hI.2.1,
      (hpr regHp (by decide)).trans hI.2.2.1, (hpr xW (by decide)).trans hI.2.2.2.1,
      (hpr xD (by decide)).trans hI.2.2.2.2.1,
      by rw [hpr xP (by decide), htm]; have := hI.2.2.2.2.2.1; omega,
      fun a ha => by rw [hmem, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.1 a ha,
      fun j hj => by rw [hmem, Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2 j hj⟩,
      by rw [hmem, Function.update_self], fun a ha => by rw [hmem, Function.update_of_ne ha],
      fun i hi => hpr i (by simpa), hBle⟩, ?_⟩
    set B1 := BStream hp 12 t0 (execs (wrScr slot r) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp only [wrScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
      Function.update_apply, ite_true, show (regHp : Fin numRegs) ≠ u5 by decide, ite_false,
      hI.2.2.1, true_and, and_true]; omega).len_eq rfl

private theorem jWrSlot (slot : Fin 12) (r : Fin numRegs) {o v : Nat} {s : Fin 12 → Nat}
    (hr : r ≠ u5 := by decide) (hb : BlockAt p o (wrScr slot r)) :
    JPT o 3 (fun c => JInv slot.val s c ∧ c.data.regs r = v)
      (fun c => JInv (slot.val + 1) (Function.update s slot v) c ∧ c.data.regs r = v) :=
  (jWrScr slot r le_rfl hr hb).mono (fun _ _ h => h.1)
    (fun _ _ _ ⟨_, hrv⟩ _ ⟨hI', hms, _, hri, hB⟩ =>
      ⟨⟨⟨hI'.1, hI'.2.1, hI'.2.2.1, hI'.2.2.2.1, hI'.2.2.2.2.1, hI'.2.2.2.2.2.1, hI'.2.2.2.2.2.2.1,
         fun j hj => by
           by_cases he : j = slot
           · subst he; rw [Function.update_self, hms, hrv]
           · rw [Function.update_of_ne he]
             exact hI'.2.2.2.2.2.2.2 j (by have : j.val ≠ slot.val := fun h => he (Fin.ext h); omega)⟩,
        (hri r hr).trans hrv⟩, hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

private theorem jWrKeep (slot : Fin 12) (r : Fin numRegs) {o k0 ptr : Nat} {s : Fin 12 → Nat}
    (hk : k0 ≤ slot.val) (hr : r ≠ u5 := by decide) (hb : BlockAt p o (wrScr slot r)) :
    JPT o 3 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) :=
  (jWrScr slot r hk hr hb).mono (fun _ _ h => h.1)
    (fun _ _ _ ⟨_, hu1⟩ _ ⟨hI', _, _, hri, hB⟩ => ⟨⟨hI', (hri u1 (by decide)).trans hu1⟩, hB⟩)
    (fun _ _ _ _ _ _ => le_rfl)

private theorem jOpt {α : Type} {P : Nat → α → Prop} {x? : Option α} {o lb k0 pOpt : Nat}
    {s : Fin 12 → Nat} {body : List (RAMInstr numRegs)}
    (hopt : OptAt P hp m0 pOpt x?)
    (hb : BlockAt p o ([.const u4 0] ++ whenNeZero u1 u4 body (o + 1))) (hl : body.length = lb)
    (hBody : ∀ x, x? = some x → 0 < pOpt → pOpt < hp → P (m0 pOpt) x →
      BlockAt p (o + 2) body →
      JPT (o + 2) lb (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s)) :
    JPT o (lb + 3) (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s) := by
  obtain ⟨hb0, hbW⟩ := blockAt_split_wp 1 hb rfl
  have s0 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 1) (P := fun c => c.data.regs u1 = pOpt)
    (Q := fun c => c.data.regs u1 = pOpt ∧ c.data.regs u4 = 0)
    [.const u4 0] hb0 rfl rfl rfl rfl
    (fun _ _ hu1 => ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1],
      by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  have s1 : JPT (o + 1) (lb + 2) (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt ∧ c.data.regs u4 = 0) (JInv k0 s) :=
    sWhenNe hbW hl (fun _ pc' ⟨hI, h1, h4⟩ => ⟨sInv_goto pc' hI, h1, h4⟩)
      (fun _ pc' hI => sInv_goto pc' hI) (fun _ h _ => h.1) fun hbB => by
        intro T c c' hpc ⟨⟨hI, hu1, hu4⟩, hne⟩ hc'
        have hne' : pOpt ≠ 0 := by rwa [hu1, hu4] at hne
        cases hx : x? with
        | none => rw [hx] at hopt; exact absurd hopt hne'
        | some x =>
          rw [hx] at hopt
          exact hBody x hx hopt.1 hopt.2.1 hopt.2.2 (by simpa [Nat.add_assoc] using hbB)
            T c c' (by omega) ⟨hI, hu1⟩ hc'
  exact sSeqL s0 s1 (by omega) (by omega)

/-- Unified list-loop combinator covering `linksLenLoop`, `emitPrevEntries`, and `emitLinksLoop`. -/
private theorem cellPtr_succ (m : Nat → Nat) : ∀ k p, m (cellPtr m p k + 1) = cellPtr m p (k + 1)
  | 0, _ => rfl
  | k + 1, p => cellPtr_succ m k (m (p + 1))

private theorem jListLoop {α : Type} {P : Nat → α → Prop} {xs : List α} {o lb k0 pList : Nat}
    {s : Fin 12 → Nat} (cellSlot remSlot : Fin 12) (rest : List (RAMInstr numRegs))
    (hcr : cellSlot.val + 1 = remSlot.val) (hk : k0 ≤ cellSlot.val)
    (hList : ListAt P w hp m0 pList xs)
    (hb : BlockAt p o (listInit cellSlot remSlot ++
      (.branch (.eq xS xE) ((o + 11) + (18 + lb) + 2) :: ((listPop cellSlot remSlot ++ rest) ++ [.jump (o + 11)]))))
    (hlr : rest.length = lb)
    (hRest : ∀ (idx : Nat), idx < xs.length → ∀ (s' : Fin 12 → Nat),
      s' cellSlot = cellPtr m0 (m0 (pList + 1)) (idx + 1) → s' remSlot = xs.length - (idx + 1) →
      (∀ j : Fin 12, j.val < k0 → s' j = s j) →
      BlockAt p (o + 30) rest →
      JPT (o + 30) lb
        (fun c => JInv (remSlot.val + 1) s' c ∧ c.data.regs u2 = m0 (cellPtr m0 (m0 (pList + 1)) idx))
        (fun c => JInv k0 s c ∧ c.data.mem (hp + cellSlot.val) = s' cellSlot ∧
          c.data.mem (hp + remSlot.val) = s' remSlot ∧ c.data.regs xS = s' remSlot ∧ c.data.regs xE = 0)) :
    JPT o (11 + (18 + lb + 2)) (fun c => JInv k0 s c ∧ c.data.regs u1 = pList) (JInv k0 s) := by
  have hcLt := cellSlot.isLt; have hrLt := remSlot.isLt
  obtain ⟨hpList, hmLen, _, hCells⟩ := hList
  obtain ⟨hbI, hbW⟩ := blockAt_split_wp 11 hb (by simp [listInit])
  let LInv (c : RAMCfg numRegs) : Prop :=
    JInv k0 s c ∧ c.data.regs xE = 0 ∧
    ∃ idx ≤ xs.length, c.data.regs xS = xs.length - idx ∧
      c.data.mem (hp + remSlot.val) = xs.length - idx ∧
      c.data.mem (hp + cellSlot.val) = cellPtr m0 (m0 (pList + 1)) idx
  have sInit : JPT o 11 (fun c => JInv k0 s c ∧ c.data.regs u1 = pList) LInv :=
    (MonoPT.simple (listInit cellSlot remSlot) hbI rfl fun c _ ⟨hI, hu1⟩ _ => by
      have htm : (execs (listInit cellSlot remSlot) c).time = c.time + 11 := rfl
      have hBle := bStream_mono hp 12 t0 c (execs (listInit cellSlot remSlot) c) (by omega)
      have hpr := execs_preserves sKeep (listInit cellSlot remSlot) c rfl
      have hsubR : hp + 12 - (12 - remSlot.val) = hp + remSlot.val := by omega
      have hsubC : hp + 12 - (12 - cellSlot.val) = hp + cellSlot.val := by omega
      have hmem : (execs (listInit cellSlot remSlot) c).data.mem =
          Function.update (Function.update c.data.mem (hp + remSlot.val) xs.length) (hp + cellSlot.val) (m0 (pList + 1)) := by
        simp +decide only [listInit, wrScr, step1, List.cons_append, List.nil_append, execs_cons, execs_nil,
          exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
          hI.2.2.1, hu1, hsubR, hsubC, hI.2.2.2.2.2.2.1 pList (by omega), hmLen,
          ite_eq_right (by omega : pList + 1 ≠ hp + remSlot.val), hI.2.2.2.2.2.2.1 (pList + 1) hpList]
      refine ⟨⟨⟨⟨by have := hI.1; omega, (hpr regFp (by decide)).trans hI.2.1,
        (hpr regHp (by decide)).trans hI.2.2.1, (hpr xW (by decide)).trans hI.2.2.2.1,
        (hpr xD (by decide)).trans hI.2.2.2.2.1,
        by rw [hpr xP (by decide), htm]; have := hI.2.2.2.2.2.1; omega,
        fun a ha => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.1 a ha,
        fun j hj => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2 j hj⟩,
        by simp +decide [listInit, wrScr, step1, execs_cons, execs_nil, exec, set_regs],
        0, Nat.zero_le _,
        by simp +decide [listInit, wrScr, step1, execs_cons, execs_nil, exec, set_regs, hu1, hI.2.2.2.2.2.2.1 pList (by omega), hmLen],
        by rw [hmem, Function.update_of_ne (by omega), Function.update_self]; omega,
        by rw [hmem, Function.update_self]; rfl⟩, hBle⟩, ?_⟩
      set B1 := BStream hp 12 t0 (execs (listInit cellSlot remSlot) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
      simp +decide only [listInit, wrScr, step1, List.cons_append, List.nil_append, InstrsTouchedBelow,
        InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
        ite_true, ite_false, true_and, and_true, hI.2.2.1, hu1, hsubR, hsubC]
      exact ⟨by omega, by omega, by omega, by omega⟩).len_eq rfl
  have sLoop : JPT (o + 11) (18 + lb + 2) LInv LInv :=
    MonoInv.rawWhileCondLe hbW (lb := 18 + lb) (by simp [listPop, hlr]; omega) rfl
      (fun _ pc' ⟨hI, hxE, hEx⟩ => ⟨sInv_goto pc' hI, hxE, hEx⟩) (bStream_goto hp 12 t0) fun hbB => by
        obtain ⟨hbP, hbR⟩ := blockAt_split_wp 18 hbB (by simp [listPop])
        intro T c c' hpc ⟨⟨hI, hxE, idx, hle, hxs, hmr, hmc⟩, hcnd⟩ hc'
        have hidx : idx < xs.length := by simp [condHolds, hxE, hxs] at hcnd; omega
        obtain ⟨hCell, _⟩ := hCells idx hidx
        set cp := cellPtr m0 (m0 (pList + 1)) idx
        have sPop : JPT (o + 12) 18 (fun c0 => c0 = c)
            (fun c1 => JInv k0 s c1 ∧ c1.data.mem (hp + cellSlot.val) = cellPtr m0 (m0 (pList + 1)) (idx + 1) ∧
              c1.data.mem (hp + remSlot.val) = xs.length - (idx + 1) ∧ c1.data.regs u2 = m0 cp) :=
          (MonoPT.simple (listPop cellSlot remSlot) (by simpa [Nat.add_assoc] using hbP) rfl fun c0 _ hEq _ => by
            rcases hEq.symm with rfl
            have htm : (execs (listPop cellSlot remSlot) c).time = c.time + 18 := rfl
            have hBle := bStream_mono hp 12 t0 c (execs (listPop cellSlot remSlot) c) (by omega)
            have hpr := execs_preserves sKeep (listPop cellSlot remSlot) c rfl
            have hsubR : hp + 12 - (12 - remSlot.val) = hp + remSlot.val := by omega
            have hsubC : hp + 12 - (12 - cellSlot.val) = hp + cellSlot.val := by omega
            have hmem : (execs (listPop cellSlot remSlot) c).data.mem =
                Function.update (Function.update c.data.mem (hp + cellSlot.val) (m0 (cp + 1))) (hp + remSlot.val) (xs.length - (idx + 1)) := by
              simp +decide only [listPop, rdScr, wrScr, step1, List.cons_append, List.nil_append, execs_cons, execs_nil,
                exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply, ite_true, ite_false,
                hI.2.2.1, hsubC, hsubR, hmc, hI.2.2.2.2.2.2.1 (cp + 1) hCell,
                ite_eq_right (by omega : hp + remSlot.val ≠ hp + cellSlot.val), hmr,
                show xs.length - idx - 1 = xs.length - (idx + 1) by omega]
            refine ⟨⟨⟨⟨by have := hI.1; omega, (hpr regFp (by decide)).trans hI.2.1,
              (hpr regHp (by decide)).trans hI.2.2.1, (hpr xW (by decide)).trans hI.2.2.2.1,
              (hpr xD (by decide)).trans hI.2.2.2.2.1,
              by rw [hpr xP (by decide), htm]; have := hI.2.2.2.2.2.1; omega,
              fun a ha => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.1 a ha,
              fun j hj => by rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hI.2.2.2.2.2.2.2 j hj⟩,
              by rw [hmem, Function.update_of_ne (by omega), Function.update_self]; exact cellPtr_succ m0 idx (m0 (pList + 1)),
              by rw [hmem, Function.update_self],
              by simp +decide [listPop, rdScr, wrScr, step1, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs,
                hI.2.2.1, hsubC, hmc, hI.2.2.2.2.2.2.1 cp (by omega)]⟩, hBle⟩, ?_⟩
            set B1 := BStream hp 12 t0 (execs (listPop cellSlot remSlot) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
            simp +decide only [listPop, rdScr, wrScr, step1, List.cons_append, List.nil_append, InstrsTouchedBelow,
              InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
              ite_true, ite_false, true_and, and_true, hI.2.2.1, hsubC, hsubR, hmc]
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩).len_eq rfl
        have sTail : JPT (o + 30) lb
            (fun c1 => JInv k0 s c1 ∧ c1.data.mem (hp + cellSlot.val) = cellPtr m0 (m0 (pList + 1)) (idx + 1) ∧
              c1.data.mem (hp + remSlot.val) = xs.length - (idx + 1) ∧ c1.data.regs u2 = m0 cp) LInv := by
          intro T1 c1 c2 hpc1 ⟨hI1, hmc1, hmr1, hu2⟩ hc2
          set s' := scrOfK hp 12 c1
          have hJ1 : JInv (remSlot.val + 1) s' c1 :=
            ⟨hI1.1, hI1.2.1, hI1.2.2.1, hI1.2.2.2.1, hI1.2.2.2.2.1, hI1.2.2.2.2.2.1, hI1.2.2.2.2.2.2.1, fun _ _ => rfl⟩
          obtain ⟨hpc2, ⟨⟨hI2, hmc2, hmr2, hxs2, hxE2⟩, hB2⟩, ht2⟩ :=
            hRest idx hidx s' hmc1 hmr1 (fun j hj => hI1.2.2.2.2.2.2.2 j hj)
              (by simpa [Nat.add_assoc] using hbR) T1 c1 c2 hpc1 ⟨hJ1, hu2⟩ hc2
          exact ⟨hpc2, ⟨⟨hI2, hxE2, idx + 1, by omega, hxs2.trans hmr1, hmr2.trans hmr1, hmc2.trans hmc1⟩, hB2⟩, ht2⟩
        exact (sSeq sPop sTail (by omega)) T c c' (by omega) rfl hc'
  exact sMono (sSeq sInit sLoop (by omega)) (fun _ h => h) (fun _ h => h.1)

/-! ## 2. Leaf Helpers & Length Evaluators -/

private theorem jLoadU64 {o k0 ptr : Nat} {s : Fin 12 → Nat} (hptr : ptr + 1 < hp)
    (hb : BlockAt p o loadU64) : JPT o 10 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) :=
  sMono (sPres (Q := fun _ => True) loadU64 hb rfl rfl rfl rfl (fun _ _ _ => trivial) fun c _ hu1 => by
    set B1 := BStream hp 12 t0 (execs loadU64 c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp +decide only [loadU64, m64Code, List.cons_append, List.nil_append, InstrsTouchedBelow,
      InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, Function.update_apply, ite_true, ite_false,
      true_and, and_true, hu1]; omega) (fun _ h => h) (fun _ h => h.1)

private theorem jCalcPrevLen {o k0 ptr : Nat} {s : Fin 12 → Nat}
    (hp1 : ptr + 1 < hp) (hm0 : m0 ptr < hp) (hm1 : m0 (ptr + 1) < hp) (hb : BlockAt p o calcPrevLen) :
    JPT o 16 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) :=
  sMono (sPres (Q := fun _ => True) calcPrevLen hb rfl rfl rfl rfl (fun _ _ _ => trivial) fun c hI hu1 => by
    set B1 := BStream hp 12 t0 (execs calcPrevLen c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
    simp +decide only [calcPrevLen, step1, lenBlob, List.cons_append, List.nil_append,
      InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem,
      Function.update_apply, ite_true, ite_false, true_and, and_true, hu1,
      hI.2.2.2.2.2.2.1 ptr (by omega), hI.2.2.2.2.2.2.1 (ptr + 1) hp1]
    exact ⟨by omega, by omega, by omega, by omega⟩) (fun _ h => h) (fun _ h => h.1)

private theorem jAddU32Len {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hptr : ptr + 1 < hp)
    (hb : BlockAt p o (addU32Len o)) : JPT o 21 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (maskLoad32 ++ ([.const xE 0] ++
      whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 11)) (o + 8))) := by
    simpa only [addU32Len, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 7 hb' rfl
  exact sSeqL (sMask32 hptr h1) (sCfg0_mono (len := 14) ([.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode 4) 1) hw
    (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, shiftCode_whenNeZero,
      shiftCode_varLenCode, Nat.add_assoc] using h2) rfl (by decide))

private theorem jAddI32Len {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hptr : ptr + 1 < hp)
    (hb : BlockAt p o (addI32Len o)) : JPT o 31 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (maskLoad32 ++ ([.const xE 0] ++
      whenNeZero xA xE (sext32Code ++ [.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 21)) (o + 8))) := by
    simpa only [addI32Len, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 7 hb' rfl
  exact sSeqL (sMask32 hptr h1) (sCfg0_mono (len := 24) ([.const xE 0] ++
    whenNeZero xA xE (sext32Code ++ [.const u5 1, .bin .add xF xF u5] ++ varLenCode 14) 1) hw
    (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, shiftCode_whenNeZero,
      shiftCode_varLenCode, shiftCode_of_simple _ sext32Code rfl, Nat.add_assoc] using h2) rfl (by decide))

private theorem jAddU64Len {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hptr : ptr + 1 < hp)
    (hb : BlockAt p o (addU64Len o)) : JPT o 24 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (loadU64 ++ ([.const xE 0] ++
      whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode (o + 14)) (o + 11))) := by
    simpa only [addU64Len, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 10 hb' rfl
  exact sSeqL (jLoadU64 hptr h1) (sCfg0_mono (len := 14) ([.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5] ++ varLenCode 4) 1) hw
    (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, shiftCode_whenNeZero,
      shiftCode_varLenCode, Nat.add_assoc] using h2) rfl (by decide))

private theorem jAddBytesLen {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hptr : ptr < hp)
    (hb : BlockAt p o (addBytesLen o)) : JPT o 27 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (lenBlob ++ ([.const xE 0] ++
      whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 17)) (o + 6))) := by
    simpa only [addBytesLen, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 5 hb' rfl
  exact sSeqL (sLenBlob hptr h1) (sCfg0_mono (len := 22) ([.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode 12) 1) hw
    (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, shiftCode_whenNeZero,
      shiftCode_varLenCode, shiftCode_of_simple _ m64Code rfl, Nat.add_assoc] using h2) rfl (by decide))

private theorem jAddPrevLen {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hp1 : ptr + 1 < hp) (hm0 : m0 ptr < hp) (hm1 : m0 (ptr + 1) < hp) (hb : BlockAt p o (addPrevLen o)) :
    JPT o 38 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (calcPrevLen ++ ([.const xE 0] ++
      whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode (o + 28)) (o + 17))) := by
    simpa only [addPrevLen, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 16 hb' rfl
  exact sSeqL (jCalcPrevLen hp1 hm0 hm1 h1) (sCfg0_mono (len := 22) ([.const xE 0] ++
    whenNeZero xA xE ([.const u5 1, .bin .add xF xF u5, .bin .add xF xF xA] ++ m64Code ++ varLenCode 12) 1) hw
    (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr, shiftCode_whenNeZero,
      shiftCode_varLenCode, shiftCode_of_simple _ m64Code rfl, Nat.add_assoc] using h2) rfl (by decide))

private theorem jParamsRawLen {o k0 ptr : Nat} {s : Fin 12 → Nat} {d : ParamsData}
    (hw : 16 ≤ w) (hk : k0 ≤ 11) (hd : ParamsAt hp m0 ptr d) (hb : BlockAt p o (paramsRawLen o)) :
    JPT o 53 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  refine sWeak hk s fun s0 => ?_
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ ([.const xF 0] ++ (step0 ++ (addU32Len (o + 5) ++
      ((rdScr slotTmp u1 ++ walkSeq [true]) ++ addU32Len (o + 32)))))) := by
    simpa only [paramsRawLen, walkSeq, List.append_assoc, List.append_nil] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨h4, hb4⟩ := blockAt_split_wp 21 hb3 (addU32Len_length _)
  obtain ⟨h5, h6⟩ := blockAt_split_wp 6 hb4 rfl
  let s1 := Function.update s0 slotTmp ptr
  have pz := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 12) (t0 := t0)
    (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u1 = ptr) (Q := fun c => c.data.regs u1 = ptr)
    [.const xF 0] h2 rfl rfl rfl rfl (fun _ _ hu1 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1])
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (jWrSlot slotTmp u1 (by decide) h1) pz)
    (sStep0 (by have := hd.1; omega) h3)) (jAddU32Len hw hd.2.1.1 (by simpa [Nat.add_assoc] using h4)))
    (jRdWalk slotTmp 6 [true] (by decide) (by simpa [walkOk, s1] using And.intro hd.1 trivial) (by simpa [Nat.add_assoc] using h5)))
    (jAddU32Len hw (by simpa [s1, walkPtr] using hd.2.2.1) (by simpa [Nat.add_assoc] using h6)))
    (fun _ h => h) (fun _ h => sInv_drop slotTmp ptr h)

private theorem jAddOptParamsLen {o k0 pOpt : Nat} {s : Fin 12 → Nat} {d? : Option ParamsData}
    (hw : 16 ≤ w) (hk : k0 ≤ 8) (hopt : OptAt (ParamsAt hp m0) hp m0 pOpt d?) (hb : BlockAt p o (addOptParamsLen o)) :
    JPT o 66 (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s) :=
  jOpt hopt hb (by simp [paramsRawLen_length]) fun _ _ _ hpLt hP hbB => by
    have hbB' : BlockAt p (o + 2) (wrScr slotDirPtr xF ++ (step0 ++ (paramsRawLen (o + 6) ++
        (rdScr slotDirPtr u3 ++ [.const u5 2, .bin .add xF xF u5, .bin .add xF xF u3])))) := by
      simpa only [List.append_assoc] using hbB
    obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hbB' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
    obtain ⟨h3, hb3⟩ := blockAt_split_wp 53 hb2 (paramsRawLen_length _); obtain ⟨h4, h5⟩ := blockAt_split_wp 3 hb3 rfl
    exact sSeqL (sSeq (sSeq (sSeq (jWrKeep slotDirPtr xF hk (by decide) h1) (sStep0 hpLt h2))
      (jParamsRawLen hw (by omega) hP (by simpa [Nat.add_assoc] using h3)))
      (jRdScrAny slotDirPtr u3 (by decide) (by simpa [Nat.add_assoc] using h4)))
      (sNoMem (len := 3) _ (by simpa [Nat.add_assoc] using h5) rfl rfl rfl rfl)

private theorem jDirRawLen {o ptr hb0 : Nat} {s : Fin 12 → Nat} {d : DirData}
    (hw : 16 ≤ w) (hd : DirAt w hb0 hp m0 ptr d) (hb : BlockAt p o (dirRawLen o)) :
    JPT o 107 (fun c => JInv 8 s c ∧ c.data.regs u1 = ptr) (JInv 9 (Function.update s slotDirPtr ptr)) := by
  obtain ⟨p1, p2, hp0, hp1, hp2, hm01, hm12, hU, hB, hL, hT⟩ := hd
  have hB_lt : m0 p1 < hp := by have := hB.1.2.2.1; omega
  have hT_lt : m0 (p2 + 1) < hp := by have := hT.1.2.2.1; omega
  have hb' : BlockAt p o (wrScr slotDirPtr u1 ++ ([.const xF 0] ++ (step0 ++ (addU32Len (o + 5) ++
      ((rdScr slotDirPtr u1 ++ walkSeq [true, false]) ++ (addBytesLen (o + 33) ++
      ((rdScr slotDirPtr u1 ++ walkSeq [true, true]) ++ addPrevLen (o + 69)))))))) := by
    simpa only [dirRawLen, walkSeq, List.append_assoc, List.append_nil] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨h4, hb4⟩ := blockAt_split_wp 21 hb3 (addU32Len_length _)
  obtain ⟨h5, hb5⟩ := blockAt_split_wp 7 hb4 rfl; obtain ⟨h6, hb6⟩ := blockAt_split_wp 27 hb5 (addBytesLen_length _)
  obtain ⟨h7, h8⟩ := blockAt_split_wp 9 hb6 rfl
  let s1 := Function.update s slotDirPtr ptr
  have pz := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 9) (t0 := t0)
    (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u1 = ptr) (Q := fun c => c.data.regs u1 = ptr)
    [.const xF 0] h2 rfl rfl rfl rfl (fun _ _ hu1 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1])
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (jWrSlot slotDirPtr u1 (by decide) h1) pz)
    (sStep0 (by omega) h3)) (jAddU32Len hw hU.1 (by simpa [Nat.add_assoc] using h4)))
    (jRdWalk slotDirPtr 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using h5)))
    (jAddBytesLen hw (by simpa [s1, hm01, walkPtr] using hB_lt) (by simpa [Nat.add_assoc] using h6)))
    (jRdWalk slotDirPtr 9 [true, true] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro hp1 trivial)) (by simpa [Nat.add_assoc] using h7)))
    (jAddPrevLen hw (by simpa [s1, hm01, hm12, walkPtr] using hp2)
      (by simpa [s1, hm01, hm12, walkPtr] using (by have := hL.1; omega : m0 p2 < hp))
      (by simpa [s1, hm01, hm12, walkPtr] using hT_lt) (by simpa [Nat.add_assoc] using h8))

private theorem jAddOptDirLen {o k0 pOpt hb0 : Nat} {s : Fin 12 → Nat} {d? : Option DirData}
    (hw : 16 ≤ w) (hk : k0 ≤ 8) (hopt : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?) (hb : BlockAt p o (addOptDirLen o)) :
    JPT o 137 (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s) :=
  jOpt hopt hb (by simp [dirRawLen_length, m64Code_length, varLenCode_length]) fun _ _ _ hpLt hD hbB => by
    refine sWeak hk s fun s0 => ?_
    have hbB' : BlockAt p (o + 2) (wrScr slotTmp xF ++ (step0 ++ (dirRawLen (o + 6) ++ (rdScr slotTmp u3 ++
        ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++ m64Code ++ varLenCode (o + 127)))))) := by
      simpa only [List.append_assoc] using hbB
    obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hbB' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
    obtain ⟨h3, hb3⟩ := blockAt_split_wp 107 hb2 (dirRawLen_length _); obtain ⟨h4, h5⟩ := blockAt_split_wp 3 hb3 rfl
    exact sSeqL (sSeq (sSeq (sSeq (jWrKeep slotTmp xF (by decide) (by decide) h1) (sStep0 hpLt h2))
      (sMono (jDirRawLen hw hD (by simpa [Nat.add_assoc] using h3)) (fun _ h => h) (fun _ h => sInv_drop slotDirPtr _ h)))
      (jRdScrAny slotTmp u3 (by decide) (by simpa [Nat.add_assoc] using h4)))
      (sCfg0_mono (len := 20) ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++ m64Code ++ varLenCode 11) hw
        (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr,
          shiftCode_of_simple _ m64Code rfl, shiftCode_varLenCode, Nat.add_assoc] using h5) rfl (by decide))

private theorem jLinkRawLen {o ptr hb0 : Nat} {s : Fin 12 → Nat} {lk : LinkData}
    (hw : 16 ≤ w) (hlk : LinkAt w hb0 hp m0 ptr lk) (hb : BlockAt p o (linkRawLen o)) :
    JPT o 285 (fun c => JInv 7 s c ∧ c.data.regs u1 = ptr) (JInv 8 (Function.update s slotLinkPtr ptr)) := by
  have hb' : BlockAt p o (wrScr slotLinkPtr u1 ++ ([.const xF 0] ++ (step0 ++ (addOptDirLen (o + 5) ++
      ((rdScr slotLinkPtr u1 ++ walkSeq [true]) ++ addOptDirLen (o + 148)))))) := by
    simpa only [linkRawLen, walkSeq, List.append_assoc, List.append_nil] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨h4, hb4⟩ := blockAt_split_wp 137 hb3 (addOptDirLen_length _)
  obtain ⟨h5, h6⟩ := blockAt_split_wp 6 hb4 rfl
  let s1 := Function.update s slotLinkPtr ptr
  have pz := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 8) (t0 := t0)
    (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u1 = ptr) (Q := fun c => c.data.regs u1 = ptr)
    [.const xF 0] h2 rfl rfl rfl rfl (fun _ _ hu1 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1])
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sSeqL (sSeq (sSeq (sSeq (sSeq (jWrSlot slotLinkPtr u1 (by decide) h1) pz)
    (sStep0 (by have := hlk.1; omega) h3)) (jAddOptDirLen hw le_rfl hlk.2.1 (by simpa [Nat.add_assoc] using h4)))
    (jRdWalk slotLinkPtr 6 [true] (by decide) (by simpa [walkOk, s1] using And.intro hlk.1 trivial) (by simpa [Nat.add_assoc] using h5)))
    (jAddOptDirLen hw le_rfl (by simpa [s1, walkPtr] using hlk.2.2) (by simpa [Nat.add_assoc] using h6))

private theorem jLinksLenLoop {o k0 pList hb0 : Nat} {s : Fin 12 → Nat} {lks : List LinkData}
    (hw : 16 ≤ w) (hk : k0 ≤ 4) (hL : ListAt (LinkAt w hb0 hp m0) w hp m0 pList lks)
    (hb : BlockAt p o (linksLenLoop o)) : JPT o 353 (fun c => JInv k0 s c ∧ c.data.regs u1 = pList) (JInv k0 s) := by
  let rest := [.copy u1 u2] ++ (linkRawLen (o + 34) ++ (rdScr slotChAcc u3 ++
    (([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++ m64Code ++ varLenCode (o + 333)) ++
      (wrScr slotChAcc xF ++ (rdScr slotLinkRem xS ++ [.const xE 0])))))
  have hrl : rest.length = 316 := by simp [rest, linkRawLen_length, m64Code_length, varLenCode_length]
  have hb' : BlockAt p o (wrScr slotChAcc xF ++ ((listInit slotLinkCell slotLinkRem ++
      (.branch (.eq xS xE) ((o + 3 + 11) + (18 + 316) + 2) :: ((listPop slotLinkCell slotLinkRem ++ rest) ++
        [.jump (o + 3 + 11)]))) ++ rdScr slotChAcc xF)) := by
    simpa only [rest, linksLenLoop, linksLenInit, linksLenWhile, linksLenBody, linksLenStepPre,
      linksLenStepPost, listInit, listPop, List.append_assoc, Nat.add_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl
  obtain ⟨h2, h3⟩ := blockAt_split_wp 347 hb1 (by simp [listInit, listPop, hrl])
  have sLoop := jListLoop (k0 := k0) (s := s) slotLinkCell slotLinkRem rest rfl (by change k0 ≤ 5; omega) hL h2 hrl fun idx hidx s' _ _ hsK hbR => by
    obtain ⟨r1, hbR1⟩ := blockAt_split_wp 1 hbR rfl
    obtain ⟨r2, hbR2⟩ := blockAt_split_wp 285 hbR1 (linkRawLen_length _)
    obtain ⟨r3, hbR3⟩ := blockAt_split_wp 3 hbR2 rfl
    obtain ⟨r4, hbR4⟩ := blockAt_split_wp 20 hbR3 (by simp [m64Code_length, varLenCode_length])
    obtain ⟨r5, hbR5⟩ := blockAt_split_wp 3 hbR4 rfl
    obtain ⟨r6, r7⟩ := blockAt_split_wp 3 hbR5 rfl
    have p1 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 7) (t0 := t0)
      (m0 := m0) (s := s') (len := 1) (P := fun c => c.data.regs u2 = m0 (cellPtr m0 (m0 (pList + 1)) idx))
      (Q := fun c => c.data.regs u1 = m0 (cellPtr m0 (m0 (pList + 1)) idx)) [.copy u1 u2] r1 rfl rfl rfl rfl
      (fun _ _ hu2 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu2])
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    have p2 : JPT (o + 3 + 30 + 1) 285
        (fun c => JInv 7 s' c ∧ c.data.regs u1 = m0 (cellPtr m0 (m0 (pList + 1)) idx)) (JInv 7 s') :=
      sMono (jLinkRawLen (spec := spec) (M := M) hw (hL.2.2.2 idx hidx).2 (by simpa [Nat.add_assoc] using r2))
        (fun _ h => h) (fun _ h => sInv_drop slotLinkPtr _ h)
    have p4 : JPT (o + 3 + 30 + 1 + 285 + 3) 20 (JInv 7 s') (JInv 7 s') := sCfg0_mono (k := 12) (k0 := 7) (s := s') (len := 20)
      ([.copy xA xF, .const u5 1, .bin .add xF xF u5, .bin .add xF xF u3] ++ m64Code ++ varLenCode 11) hw
      (by simpa [shiftCode_cons, shiftCode_append, shiftCode_nil, shiftInstr,
        shiftCode_of_simple _ m64Code rfl, shiftCode_varLenCode, Nat.add_assoc] using r4) rfl (by decide)
    have p5 : JPT (o + 3 + 30 + 1 + 285 + 3 + 20) 3 (JInv 7 s')
        (fun c => JInv k0 s c ∧ c.data.mem (hp + slotLinkCell.val) = s' slotLinkCell ∧ c.data.mem (hp + slotLinkRem.val) = s' slotLinkRem) :=
      (jWrScr slotChAcc xF hk (by decide) r5).mono
        (fun _ _ hI => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1,
          fun j hj => (hI.2.2.2.2.2.2.2 j (by omega)).trans (hsK j hj)⟩)
        (fun _ _ _ hI _ ⟨hI', _, hmo, _, hB⟩ =>
          ⟨⟨hI', (hmo _ (by change hp + 5 ≠ hp + 4; omega)).trans (hI.2.2.2.2.2.2.2 slotLinkCell (by decide)),
            (hmo _ (by change hp + 6 ≠ hp + 4; omega)).trans (hI.2.2.2.2.2.2.2 slotLinkRem (by decide))⟩, hB⟩)
        (fun _ _ _ _ _ _ => le_rfl)
    have p6 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := k0) (t0 := t0)
      (m0 := m0) (s := s) (len := 3)
      (P := fun c => c.data.mem (hp + slotLinkCell.val) = s' slotLinkCell ∧ c.data.mem (hp + slotLinkRem.val) = s' slotLinkRem)
      (Q := fun c => c.data.mem (hp + slotLinkCell.val) = s' slotLinkCell ∧ c.data.mem (hp + slotLinkRem.val) = s' slotLinkRem ∧
        c.data.regs xS = s' slotLinkRem) (rdScr slotLinkRem xS) r6 rfl rfl rfl rfl
      (fun c hI ⟨hmc, hmr⟩ => ⟨by rw [execs_noStore (rdScr slotLinkRem xS) c rfl]; exact hmc,
        by rw [execs_noStore (rdScr slotLinkRem xS) c rfl]; exact hmr,
        by simp +decide [rdScr, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hI.2.2.1,
          show hp + 12 - (12 - slotLinkRem.val) = hp + slotLinkRem.val by change hp + 12 - (12 - 6) = hp + 6; omega, hmr]⟩)
      (fun c hI _ => by
        set B1 := BStream hp 12 t0 (execs (rdScr slotLinkRem xS) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
        simp +decide only [rdScr, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMBinOp.eval, set_regs,
          Function.update_apply, ite_true, ite_false, true_and, and_true, hI.2.2.1]; omega)
    have p7 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := k0) (t0 := t0)
      (m0 := m0) (s := s) (len := 1)
      (P := fun c => c.data.mem (hp + slotLinkCell.val) = s' slotLinkCell ∧ c.data.mem (hp + slotLinkRem.val) = s' slotLinkRem ∧
        c.data.regs xS = s' slotLinkRem)
      (Q := fun c => c.data.mem (hp + slotLinkCell.val) = s' slotLinkCell ∧ c.data.mem (hp + slotLinkRem.val) = s' slotLinkRem ∧
        c.data.regs xS = s' slotLinkRem ∧ c.data.regs xE = 0) [.const xE 0] r7 rfl rfl rfl rfl
      (fun _ _ ⟨hmc, hmr, hxs⟩ => ⟨hmc, hmr, by simp +decide [execs_cons, execs_nil, exec, set_regs, hxs],
        by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    exact sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq p1 p2) (jRdScrAny slotChAcc u3 (by decide) r3)) p4) p5) p6) p7 (by omega) rfl
  exact sSeqL (sSeq (jWrKeep slotChAcc xF hk (by decide) h1) sLoop) (jRdScrAny slotChAcc xF (by decide) h3)

private theorem jVnRawLen {o ptr hb0 : Nat} {s : Fin 12 → Nat} {vn : VnData}
    (hw : 16 ≤ w) (hvn : VnAt w hb0 hp m0 ptr vn) (hb : BlockAt p o (vnRawLen o)) :
    JPT o 189 (fun c => JInv 3 s c ∧ c.data.regs u1 = ptr) (JInv 4 (Function.update s slotCur ptr)) := by
  obtain ⟨p1, p2, hp0, hp1, hp2, hm01, hm12, hB, hI1, hI2, hP⟩ := hvn
  have hB_lt : m0 ptr < hp := by have := hB.1.2.2.1; omega
  have hb' : BlockAt p o (wrScr slotCur u1 ++ ([.const xF 0] ++ (step0 ++ (addBytesLen (o + 5) ++
      ((rdScr slotCur u1 ++ walkSeq [true, false]) ++ (addI32Len (o + 39) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, false]) ++ (addI32Len (o + 80) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, true]) ++ addOptParamsLen (o + 123)))))))))) := by
    simpa only [vnRawLen, walkSeq, List.append_assoc, List.append_nil] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨h4, hb4⟩ := blockAt_split_wp 27 hb3 (addBytesLen_length _)
  obtain ⟨h5, hb5⟩ := blockAt_split_wp 7 hb4 rfl; obtain ⟨h6, hb6⟩ := blockAt_split_wp 31 hb5 (addI32Len_length _)
  obtain ⟨h7, hb7⟩ := blockAt_split_wp 10 hb6 rfl; obtain ⟨h8, hb8⟩ := blockAt_split_wp 31 hb7 (addI32Len_length _)
  obtain ⟨h9, h10⟩ := blockAt_split_wp 12 hb8 rfl
  let s1 := Function.update s slotCur ptr
  have pz := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 4) (t0 := t0)
    (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u1 = ptr) (Q := fun c => c.data.regs u1 = ptr)
    [.const xF 0] h2 rfl rfl rfl rfl (fun _ _ hu1 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1])
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (jWrSlot slotCur u1 (by decide) h1) pz)
    (sStep0 (by omega) h3)) (jAddBytesLen hw hB_lt (by simpa [Nat.add_assoc] using h4)))
    (jRdWalk slotCur 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using h5)))
    (jAddI32Len hw (by simpa [s1, hm01, walkPtr] using hI1.1) (by simpa [Nat.add_assoc] using h6)))
    (jRdWalk slotCur 10 [true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro (by omega : p2 < hp) trivial))) (by simpa [Nat.add_assoc] using h7)))
    (jAddI32Len hw (by simpa [s1, hm01, hm12, walkPtr] using hI2.1) (by simpa [Nat.add_assoc] using h8)))
    (jRdWalk slotCur 12 [true, true, true] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro hp2 trivial))) (by simpa [Nat.add_assoc] using h9)))
    (jAddOptParamsLen hw (by decide) (by simpa [s1, hm01, hm12, walkPtr] using hP) (by simpa [Nat.add_assoc] using h10))

private theorem jChRawLen {o ptr hb0 : Nat} {s : Fin 12 → Nat} {ch : ChainData}
    (hw : 16 ≤ w) (hch : ChainAt w hb0 hp m0 ptr ch) (hb : BlockAt p o (chRawLen o)) :
    JPT o 594 (fun c => JInv 3 s c ∧ c.data.regs u1 = ptr) (JInv 4 (Function.update s slotCur ptr)) := by
  obtain ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm01, hm12, hm23, hm34, hD, hE1, hL, hB, hE2, hP⟩ := hch
  have hB_lt : m0 p3 < hp := by have := hB.1.2.2.1; omega
  have hb' : BlockAt p o (wrScr slotCur u1 ++ ([.const xF 0] ++ (step0 ++ (addI32Len (o + 5) ++
      ((rdScr slotCur u1 ++ walkSeq [true, false]) ++ (addU64Len (o + 43) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, false]) ++ (linksLenLoop (o + 77) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, true, false]) ++ (addBytesLen (o + 443) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, false]) ++ (addU64Len (o + 486) ++
      ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, true]) ++ addOptParamsLen (o + 528)))))))))))))) := by
    have heq : chRawLen o = wrScr slotCur u1 ++ ([.const xF 0] ++ (step0 ++ (addI32Len (o + 5) ++
        ((rdScr slotCur u1 ++ walkSeq [true, false]) ++ (addU64Len (o + 43) ++
        ((rdScr slotCur u1 ++ walkSeq [true, true, false]) ++ (linksLenLoop (o + 77) ++
        ((rdScr slotCur u1 ++ walkSeq [true, true, true, false]) ++ (addBytesLen (o + 443) ++
        ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, false]) ++ (addU64Len (o + 486) ++
        ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, true]) ++ addOptParamsLen (o + 528))))))))))))) := by
      unfold chRawLen; simp only [walkSeq, List.append_nil, ← List.append_assoc]
    exact heq ▸ hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨h4, hb4⟩ := blockAt_split_wp 31 hb3 (addI32Len_length _)
  obtain ⟨h5, hb5⟩ := blockAt_split_wp 7 hb4 rfl; obtain ⟨h6, hb6⟩ := blockAt_split_wp 24 hb5 (addU64Len_length _)
  obtain ⟨h7, hb7⟩ := blockAt_split_wp 10 hb6 rfl; obtain ⟨h8, hb8⟩ := blockAt_split_wp 353 hb7 (linksLenLoop_length _)
  obtain ⟨h9, hb9⟩ := blockAt_split_wp 13 hb8 rfl; obtain ⟨h10, hb10⟩ := blockAt_split_wp 27 hb9 (addBytesLen_length _)
  obtain ⟨h11, hb11⟩ := blockAt_split_wp 16 hb10 rfl; obtain ⟨h12, hb12⟩ := blockAt_split_wp 24 hb11 (addU64Len_length _)
  obtain ⟨h13, h14⟩ := blockAt_split_wp 18 hb12 rfl
  let s1 := Function.update s slotCur ptr
  have pz := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 4) (t0 := t0)
    (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u1 = ptr) (Q := fun c => c.data.regs u1 = ptr)
    [.const xF 0] h2 rfl rfl rfl rfl (fun _ _ hu1 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu1])
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (jWrSlot slotCur u1 (by decide) h1) pz)
    (sStep0 (by omega) h3)) (jAddI32Len hw hD.1 (by simpa [Nat.add_assoc] using h4)))
    (jRdWalk slotCur 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using h5)))
    (jAddU64Len hw (by simpa [s1, hm01, walkPtr] using hE1.1) (by simpa [Nat.add_assoc] using h6)))
    (jRdWalk slotCur 10 [true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro (by omega : p2 < hp) trivial))) (by simpa [Nat.add_assoc] using h7)))
    (jLinksLenLoop hw le_rfl (by simpa [s1, hm01, hm12, walkPtr] using hL) (by simpa [Nat.add_assoc] using h8)))
    (jRdWalk slotCur 13 [true, true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro (by omega : p3 < hp) trivial)))) (by simpa [Nat.add_assoc] using h9)))
    (jAddBytesLen hw (by simpa [s1, hm01, hm12, hm23, walkPtr] using hB_lt) (by simpa [Nat.add_assoc] using h10)))
    (jRdWalk slotCur 16 [true, true, true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23, hm34] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro hp3 (And.intro (by omega : p4 < hp) trivial))))) (by simpa [Nat.add_assoc] using h11)))
    (jAddU64Len hw (by simpa [s1, hm01, hm12, hm23, hm34, walkPtr] using hE2.1) (by simpa [Nat.add_assoc] using h12)))
    (jRdWalk slotCur 18 [true, true, true, true, true] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23, hm34] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro hp3 (And.intro hp4 trivial))))) (by simpa [Nat.add_assoc] using h13)))
    (jAddOptParamsLen hw (by decide) (by simpa [s1, hm01, hm12, hm23, hm34, walkPtr] using hP) (by simpa [Nat.add_assoc] using h14))

/-! ## 3. Field, Sub-Message, and Top-Level Emitters -/

private theorem jEmitSubHdr (tag : BitVec 8) {o k0 : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emitSubHdr tag o)) : JPT o 64 (JInv k0 s) (JInv k0 s) := by
  have hb' : BlockAt p o (([.copy xA xF] ++ m64Code) ++ (emit1 tag ++ emitVar (o + 32))) := by
    simpa only [emitSubHdr, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 8 hb' rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 24 hb1 (emit1_length tag)
  exact sSeqL (sSeq (sNoMem (len := 8) _ h1 rfl rfl rfl rfl) (sEmit1 tag hw h2))
    (sEmitVar hw (by simpa [Nat.add_assoc] using h3))

private theorem jEmitU32Field (tag : BitVec 8) {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hptr : ptr + 1 < hp) (hb : BlockAt p o (emitU32Field tag o)) :
    JPT o 66 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (maskLoad32 ++ ([.const xE 0] ++ whenNeZero xA xE (emit1 tag ++ emitVar (o + 33)) (o + 8))) := by
    simpa only [emitU32Field, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 7 hb' rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 1 hb1 rfl
  exact sSeqL (sSeq (sMask32 hptr h1) (sNoMem (len := 1) _ h2 rfl rfl rfl rfl))
    (sWhenNeInv (lb := 56) (by simpa [whenNeZero, Nat.add_assoc] using h3) (by simp [emit1_length, emitVar_length]) fun hbB => by
      obtain ⟨ha, hbE⟩ := blockAt_split_wp 24 hbB (emit1_length tag)
      exact sSeqL (sEmit1 tag hw ha) (sEmitVar hw (by simpa [Nat.add_assoc] using hbE)))

private theorem jEmitI32Field (tag : BitVec 8) {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hptr : ptr + 1 < hp) (hb : BlockAt p o (emitI32Field tag o)) :
    JPT o 76 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (maskLoad32 ++ ([.const xE 0] ++ whenNeZero xA xE (sext32Code ++ (emit1 tag ++ emitVar (o + 43))) (o + 8))) := by
    simpa only [emitI32Field, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 7 hb' rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 1 hb1 rfl
  exact sSeqL (sSeq (sMask32 hptr h1) (sNoMem (len := 1) _ h2 rfl rfl rfl rfl))
    (sWhenNeInv (lb := 66) (by simpa [whenNeZero, Nat.add_assoc] using h3) (by simp [sext32Code_length, emit1_length, emitVar_length]) fun hbB => by
      obtain ⟨ha, hb1⟩ := blockAt_split_wp 10 hbB rfl; obtain ⟨hbE1, hbEV⟩ := blockAt_split_wp 24 hb1 (emit1_length tag)
      exact sSeqL (sSeq (sNoMem (len := 10) _ ha rfl rfl rfl rfl) (sEmit1 tag hw hbE1))
        (sEmitVar hw (by simpa [Nat.add_assoc] using hbEV)))

private theorem jEmitU64Field (tag : BitVec 8) {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hptr : ptr + 1 < hp) (hb : BlockAt p o (emitU64Field tag o)) :
    JPT o 69 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  have hb' : BlockAt p o (loadU64 ++ ([.const xE 0] ++ whenNeZero xA xE (emit1 tag ++ emitVar (o + 36)) (o + 11))) := by
    simpa only [emitU64Field, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 10 hb' rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 1 hb1 rfl
  exact sSeqL (sSeq (jLoadU64 hptr h1) (sNoMem (len := 1) _ h2 rfl rfl rfl rfl))
    (sWhenNeInv (lb := 56) (by simpa [whenNeZero, Nat.add_assoc] using h3) (by simp [emit1_length, emitVar_length]) fun hbB => by
      obtain ⟨ha, hbE⟩ := blockAt_split_wp 24 hbB (emit1_length tag)
      exact sSeqL (sEmit1 tag hw ha) (sEmitVar hw (by simpa [Nat.add_assoc] using hbE)))

private theorem jEmitBytesBody (tag : BitVec 8) {o ptr : Nat} {s : Fin 12 → Nat}
    (hw : 16 ≤ w) (hptr : ptr < hp) (hs : s slotTmp = ptr)
    (hb : BlockAt p o (m64Code ++ (emit1 tag ++ (emitVar (o + 31) ++ (rdScr slotTmp u1 ++ copyAll (o + 66)))))) :
    JPT o 110 (JInv 12 s) (JInv 12 s) := by
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 7 hb rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 24 hb1 (emit1_length tag)
  obtain ⟨h3, hb3⟩ := blockAt_split_wp 32 hb2 (emitVar_length _); obtain ⟨h4, h5⟩ := blockAt_split_wp 3 hb3 rfl
  exact sSeqL (sSeq (sSeq (sSeq (sNoMem (len := 7) _ h1 rfl rfl rfl rfl) (sEmit1 tag hw h2))
    (sEmitVar hw (by simpa [Nat.add_assoc] using h3)))
    (jRdScrVal slotTmp u1 (by decide) (by decide) (by simpa [Nat.add_assoc] using h4)))
    (sCopyAll hw (by rwa [hs]) (by simpa [Nat.add_assoc] using h5))

private theorem jEmitBytesUncond (tag : BitVec 8) {o k0 ptr : Nat} {s : Fin 12 → Nat}
    (hw : 16 ≤ w) (hk : k0 ≤ 11) (hptr : ptr < hp) (hb : BlockAt p o (emitBytesUncond tag o)) :
    JPT o 118 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  refine sWeak hk s fun s0 => ?_
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++
      (m64Code ++ (emit1 tag ++ (emitVar (o + 39) ++ (rdScr slotTmp u1 ++ copyAll (o + 74))))))) := by
    simpa only [emitBytesUncond, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 5 hb1 rfl
  exact sMono (sSeqL (sSeq (jWrSlot slotTmp u1 (by decide) h1) (sLenBlob hptr h2))
    (jEmitBytesBody tag hw hptr (by simp) (by simpa [Nat.add_assoc] using h3)))
    (fun _ h => h) (fun _ h => sInv_drop slotTmp ptr h)

private theorem jEmitBytesField (tag : BitVec 8) {o k0 ptr : Nat} {s : Fin 12 → Nat}
    (hw : 16 ≤ w) (hk : k0 ≤ 11) (hptr : ptr < hp) (hb : BlockAt p o (emitBytesField tag o)) :
    JPT o 121 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  refine sWeak hk s fun s0 => ?_
  have hb' : BlockAt p o (wrScr slotTmp u1 ++ (lenBlob ++ ([.const xE 0] ++
      whenNeZero xA xE (m64Code ++ emit1 tag ++ emitVar (o + 41) ++ rdScr slotTmp u1 ++ copyAll (o + 76)) (o + 9)))) := by
    simpa only [emitBytesField, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 3 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 5 hb1 rfl
  obtain ⟨h3, h4⟩ := blockAt_split_wp 1 hb2 rfl
  exact sMono (sSeqL (sSeq (sSeq (jWrSlot slotTmp u1 (by decide) h1) (sLenBlob hptr h2))
    (sNoMem (len := 1) _ h3 rfl rfl rfl rfl))
    (sWhenNeInv (by simpa [whenNeZero, Nat.add_assoc] using h4)
      (by simp [m64Code_length, emit1_length, emitVar_length, copyAll_length]) fun hbB =>
      jEmitBytesBody tag hw hptr (by simp) (by simpa [List.append_assoc, Nat.add_assoc] using hbB)))
    (fun _ h => h) (fun _ h => sInv_drop slotTmp ptr h)

private theorem jEmitOptParams (tag : BitVec 8) {o k0 pOpt : Nat} {s : Fin 12 → Nat}
    {d? : Option ParamsData} (hw : 16 ≤ w) (hk : k0 ≤ 8) (hopt : OptAt (ParamsAt hp m0) hp m0 pOpt d?)
    (hb : BlockAt p o (emitOptParams tag o)) : JPT o 266 (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s) :=
  jOpt hopt hb (by simp [paramsRawLen_length, emitSubHdr_length, emitU32Field_length]) fun _ _ _ hpLt hP hbB => by
    refine sWeak hk s fun s0 => ?_
    have hbB' : BlockAt p (o + 2) (step0 ++ (wrScr slotDirPtr u1 ++ (paramsRawLen (o + 6) ++
        (emitSubHdr tag (o + 59) ++ ((rdScr slotDirPtr u1 ++ walkSeq [false]) ++ (emitU32Field 0x08#8 (o + 127) ++
        ((rdScr slotDirPtr u1 ++ walkSeq [true]) ++ emitU32Field 0x10#8 (o + 199)))))))) := by
      simpa only [walkSeq, List.append_assoc, List.append_nil] using hbB
    obtain ⟨h1, hb1⟩ := blockAt_split_wp 1 hbB' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 3 hb1 rfl
    obtain ⟨h3, hb3⟩ := blockAt_split_wp 53 hb2 (paramsRawLen_length _); obtain ⟨h4, hb4⟩ := blockAt_split_wp 64 hb3 (emitSubHdr_length _ _)
    obtain ⟨h5, hb5⟩ := blockAt_split_wp 4 hb4 rfl; obtain ⟨h6, hb6⟩ := blockAt_split_wp 66 hb5 (emitU32Field_length _ _)
    obtain ⟨h7, h8⟩ := blockAt_split_wp 6 hb6 rfl
    let s1 := Function.update s0 slotDirPtr (m0 pOpt)
    exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq
      (sStep0 hpLt h1) (jWrSlot slotDirPtr u1 (by decide) h2))
      (jParamsRawLen hw (by decide) hP (by simpa [Nat.add_assoc] using h3)))
      (jEmitSubHdr tag hw (by simpa [Nat.add_assoc] using h4)))
      (jRdWalk slotDirPtr 4 [false] (by decide) (by simpa [walkOk, s1] using And.intro (by have := hP.1; omega : m0 pOpt < hp) trivial) (by simpa [Nat.add_assoc] using h5)))
      (jEmitU32Field 0x08#8 hw (by simpa [s1, walkPtr] using hP.2.1.1) (by simpa [Nat.add_assoc] using h6)))
      (jRdWalk slotDirPtr 6 [true] (by decide) (by simpa [walkOk, s1] using And.intro hP.1 trivial) (by simpa [Nat.add_assoc] using h7)))
      (jEmitU32Field 0x10#8 hw (by simpa [s1, walkPtr] using hP.2.2.1) (by simpa [Nat.add_assoc] using h8)))
      (fun _ h => h) (fun _ h => sInv_drop slotDirPtr _ h)

private theorem jEmitBeByte (sh : Nat) {o k0 : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w)
    (hb : BlockAt p o (emitBeByte sh)) : JPT o 23 (JInv k0 s) (JInv k0 s) := by
  have hb' : BlockAt p o ([.const u4 sh, .bin .shiftRight u3 xA u4] ++ (fixCode ++ (wrCode ++ [.const u5 9, .bin .add xP xP u5]))) := by
    simpa only [emitBeByte, List.append_assoc] using hb
  obtain ⟨h1, h2⟩ := blockAt_split_wp 2 hb' rfl
  exact sSeqL (sNoMem (len := 2) _ h1 rfl rfl rfl rfl)
    (sCfg0_mono (len := 21) (fixCode ++ (wrCode ++ [.const u5 9, .bin .add xP xP u5])) hw
      (by rwa [shiftCode_of_simple _ _ rfl]) rfl (by decide))

private theorem jEmitBe4 {o k0 : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hb : BlockAt p o emitBe4) :
    JPT o 92 (JInv k0 s) (JInv k0 s) := by
  have hb' : BlockAt p o (emitBeByte 24 ++ (emitBeByte 16 ++ (emitBeByte 8 ++ emitBeByte 0))) := by
    simpa only [emitBe4, List.append_assoc] using hb
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 23 hb' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 23 hb1 rfl
  obtain ⟨h3, h4⟩ := blockAt_split_wp 23 hb2 rfl
  exact sSeqL (sSeq (sSeq (jEmitBeByte 24 hw h1) (jEmitBeByte 16 hw h2)) (jEmitBeByte 8 hw h3)) (jEmitBeByte 0 hw h4)

private theorem jEmitKey32 {o k0 ptr : Nat} {s : Fin 12 → Nat} (hw : 16 ≤ w) (hptr : ptr < hp)
    (hb : BlockAt p o (emitKey32 o)) : JPT o 50 (fun c => JInv k0 s c ∧ c.data.regs u1 = ptr) (JInv k0 s) := by
  obtain ⟨h1, h2⟩ := blockAt_split_wp 6 hb rfl
  have sP := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := k0) (t0 := t0)
    (m0 := m0) (s := s) (len := 6) (P := fun c => c.data.regs u1 = ptr)
    (Q := fun c => c.data.regs xA ≤ hp ∧ c.data.regs xS ≤ 9 * (c.time - t0)) emitKey32Prep h1 rfl rfl rfl rfl
    (fun _ _ hu1 => ⟨by simp +decide [emitKey32Prep, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hu1]; omega,
      by simp +decide [emitKey32Prep, execs_cons, execs_nil, exec, set_regs]⟩)
    (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
  exact sMono (sSeqL sP (sConvLoop hw h2)) (fun _ h => h) (fun _ h => h.1)

private theorem jEmitPrevEntries {o k0 pList hb0 : Nat} {s : Fin 12 → Nat} {ents : List PrevEntry}
    (hw : 16 ≤ w) (hk : k0 ≤ 9) (hL : ListAt (PrevEntryAt w hb0 hp m0) w hp m0 pList ents)
    (hb : BlockAt p o (emitPrevEntries o)) : JPT o 195 (fun c => JInv k0 s c ∧ c.data.regs u1 = pList) (JInv k0 s) := by
  let rest := wrScr slotTmp u2 ++ ([.copy u1 u2] ++ (step0 ++ (maskLoad32 ++ (emitBe4 ++
    ((rdScr slotTmp u1 ++ walkSeq [true]) ++ (emitKey32 (o + 140) ++ (rdScr slotEntRem xS ++ [.const xE 0])))))))
  have hrl : rest.length = 164 := by simp [rest, walkSeq, emitBe4_length, emitKey32_length]
  have hb' : BlockAt p o (listInit slotEntCell slotEntRem ++
      (.branch (.eq xS xE) ((o + 11) + (18 + 164) + 2) :: ((listPop slotEntCell slotEntRem ++ rest) ++
        [.jump (o + 11)]))) := by
    simpa only [rest, walkSeq, emitPrevEntries, entInit, entWhile, entBody, entStepPre, listInit, listPop,
      List.append_assoc, List.append_nil, Nat.add_assoc] using hb
  exact jListLoop slotEntCell slotEntRem rest rfl hk hL hb' hrl fun idx hidx s' _ _ hsK hbR => by
    obtain ⟨hEp1, hU, hK⟩ := (hL.2.2.2 idx hidx).2
    have hK_lt : m0 (m0 (cellPtr m0 (m0 (pList + 1)) idx) + 1) < hp := by have := hK.2.2.1; omega
    obtain ⟨r1, hb1⟩ := blockAt_split_wp 3 hbR rfl; obtain ⟨r2, hb2⟩ := blockAt_split_wp 1 hb1 rfl
    obtain ⟨r3, hb3⟩ := blockAt_split_wp 1 hb2 rfl; obtain ⟨r4, hb4⟩ := blockAt_split_wp 7 hb3 rfl
    obtain ⟨r5, hb5⟩ := blockAt_split_wp 92 hb4 emitBe4_length; obtain ⟨r6, hb6⟩ := blockAt_split_wp 6 hb5 rfl
    obtain ⟨r7, hb7⟩ := blockAt_split_wp 50 hb6 (emitKey32_length _); obtain ⟨r8, r9⟩ := blockAt_split_wp 3 hb7 rfl
    set elem := m0 (cellPtr m0 (m0 (pList + 1)) idx)
    let s1 := Function.update s' slotTmp elem
    have p2 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 12) (t0 := t0)
      (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs u2 = elem) (Q := fun c => c.data.regs u1 = elem)
      [.copy u1 u2] r2 rfl rfl rfl rfl (fun _ _ hu2 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu2])
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    have p9 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 12) (t0 := t0)
      (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs xS = s1 slotEntRem)
      (Q := fun c => c.data.regs xS = s' slotEntRem ∧ c.data.regs xE = 0) [.const xE 0] r9 rfl rfl rfl rfl
      (fun _ _ hxs => ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hxs, s1],
        by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (jWrSlot slotTmp u2 (by decide) r1) p2)
      (sStep0 (by omega) r3)) (sMask32 hU.1 r4)) (jEmitBe4 hw r5))
      (jRdWalk slotTmp 6 [true] (by decide) (by simpa [walkOk, s1] using And.intro hEp1 trivial) (by simpa [Nat.add_assoc] using r6)))
      (jEmitKey32 hw (by simpa [s1, walkPtr] using hK_lt) (by simpa [Nat.add_assoc] using r7)))
      (jRdScrVal slotEntRem xS (by decide) (by decide) (by simpa [Nat.add_assoc] using r8))) p9)
      (fun _ h => h) fun _ ⟨hI, hxs, hxE⟩ =>
        ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1,
          fun j hj => (hI.2.2.2.2.2.2.2 j (by omega)).trans
            (by dsimp only [s1]; rw [Function.update_of_ne (by intro he; subst he; exact absurd hj (by change ¬ (11 < k0); omega))]; exact hsK j hj)⟩,
         (hI.2.2.2.2.2.2.2 slotEntCell (by decide)).trans (by dsimp only [s1]; exact Function.update_of_ne (by decide) _ _),
         (hI.2.2.2.2.2.2.2 slotEntRem (by decide)).trans (by dsimp only [s1]; exact Function.update_of_ne (by decide) _ _), hxs, hxE⟩

private theorem jEmitPrevField {o pDir p2 hb0 : Nat} {s : Fin 12 → Nat} {d : DirData}
    (hw : 16 ≤ w) (hs : s slotDirPtr = pDir) (hd : DirAt w hb0 hp m0 pDir d)
    (hp2Eq : p2 = m0 (m0 (pDir + 1) + 1)) (hb : BlockAt p o (emitPrevField o)) :
    JPT o 353 (fun c => JInv 9 s c ∧ c.data.regs u1 = p2) (JInv 9 s) := by
  obtain ⟨p1, p2', hp0, hp1, hp2, hm01, hm12, _, _, hL, hT⟩ := hd
  subst hp2Eq; rw [hm01, hm12]
  have hT_lt : m0 (p2' + 1) < hp := by have := hT.1.2.2.1; omega
  obtain ⟨h1, hb1⟩ := blockAt_split_wp 16 hb rfl; obtain ⟨h2, h3⟩ := blockAt_split_wp 1 hb1 rfl
  exact sSeqL (sSeq (jCalcPrevLen hp2 (by have := hL.1; omega) hT_lt h1) (sNoMem (len := 1) _ h2 rfl rfl rfl rfl))
    (sWhenNeInv (lb := 334) (by simpa [whenNeZero, Nat.add_assoc] using h3) (emitPrevBody_length o) fun hbB => by
      have hbB' : BlockAt p (o + 18) ([.copy xF xA] ++ (emitSubHdr 0x1a#8 (o + 19) ++
          ((rdScr slotDirPtr u1 ++ walkSeq [true, true, false]) ++ (emitPrevEntries (o + 93) ++
          ((rdScr slotDirPtr u1 ++ walkSeq [true, true, true]) ++ copyTake35 (o + 300)))))) := by
        simpa only [emitPrevBody, walkSeq, List.append_assoc, List.append_nil, Nat.add_assoc] using hbB
      obtain ⟨b1, bb1⟩ := blockAt_split_wp 1 hbB' rfl; obtain ⟨b2, bb2⟩ := blockAt_split_wp 64 bb1 (emitSubHdr_length _ _)
      obtain ⟨b3, bb3⟩ := blockAt_split_wp 10 bb2 rfl; obtain ⟨b4, bb4⟩ := blockAt_split_wp 195 bb3 (emitPrevEntries_length _)
      obtain ⟨b5, b6⟩ := blockAt_split_wp 12 bb4 rfl
      exact sSeqL (sSeq (sSeq (sSeq (sSeq (sNoMem (len := 1) _ b1 rfl rfl rfl rfl)
        (jEmitSubHdr 0x1a#8 hw (by simpa [Nat.add_assoc] using b2)))
        (jRdWalk slotDirPtr 10 [true, true, false] (by decide) (by simpa [walkOk, hs, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro (by omega : p2' < hp) trivial))) (by simpa [Nat.add_assoc] using b3)))
        (jEmitPrevEntries hw le_rfl (by simpa [hs, hm01, hm12, walkPtr] using hL) (by simpa [Nat.add_assoc] using b4)))
        (jRdWalk slotDirPtr 12 [true, true, true] (by decide) (by simpa [walkOk, hs, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro hp2 trivial))) (by simpa [Nat.add_assoc] using b5)))
        (sCopyClamp 35 1 hw (by simpa [hs, hm01, hm12, walkPtr] using hT_lt) (by simpa [copyTake35, Nat.add_assoc] using b6)))

private theorem jEmitOptDir (tag : BitVec 8) {o k0 pOpt hb0 : Nat} {s : Fin 12 → Nat}
    {d? : Option DirData} (hw : 16 ≤ w) (hk : k0 ≤ 8) (hopt : OptAt (DirAt w hb0 hp m0) hp m0 pOpt d?)
    (hb : BlockAt p o (emitOptDir tag o)) : JPT o 738 (fun c => JInv k0 s c ∧ c.data.regs u1 = pOpt) (JInv k0 s) :=
  jOpt hopt hb (by simp [dirRawLen_length, emitSubHdr_length, emitU32Field_length, emitBytesField_length, emitPrevField_length])
    fun d _ _ hpLt hD hbB => by
      have ⟨p1, p2, hp0, hp1, hp2, hm01, hm12, hU, hB, _, _⟩ := hD
      have hB_lt : m0 p1 < hp := by have := hB.1.2.2.1; omega
      refine sWeak hk s fun s0 => ?_
      have hbB' : BlockAt p (o + 2) (step0 ++ (wrScr slotDirPtr u1 ++ (dirRawLen (o + 6) ++
          (emitSubHdr tag (o + 113) ++ ((rdScr slotDirPtr u1 ++ walkSeq [false]) ++ (emitU32Field 0x08#8 (o + 181) ++
          ((rdScr slotDirPtr u1 ++ walkSeq [true, false]) ++ (emitBytesField 0x12#8 (o + 254) ++
          ((rdScr slotDirPtr u1 ++ walkSeq [true, true]) ++ emitPrevField (o + 384)))))))))) := by
        simpa only [walkSeq, List.append_assoc, List.append_nil] using hbB
      obtain ⟨h1, hb1⟩ := blockAt_split_wp 1 hbB' rfl; obtain ⟨h2, hb2⟩ := blockAt_split_wp 3 hb1 rfl
      obtain ⟨h3, hb3⟩ := blockAt_split_wp 107 hb2 (dirRawLen_length _); obtain ⟨h4, hb4⟩ := blockAt_split_wp 64 hb3 (emitSubHdr_length _ _)
      obtain ⟨h5, hb5⟩ := blockAt_split_wp 4 hb4 rfl; obtain ⟨h6, hb6⟩ := blockAt_split_wp 66 hb5 (emitU32Field_length _ _)
      obtain ⟨h7, hb7⟩ := blockAt_split_wp 7 hb6 rfl; obtain ⟨h8, hb8⟩ := blockAt_split_wp 121 hb7 (emitBytesField_length _ _)
      obtain ⟨h9, h10⟩ := blockAt_split_wp 9 hb8 rfl
      let s1 := Function.update s0 slotDirPtr (m0 pOpt)
      exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq
        (sStep0 hpLt h1) (sMono (jWrSlot slotDirPtr u1 (by decide) h2) (fun _ h => h) (fun _ ⟨hI, hu1⟩ => ⟨sInv_drop slotDirPtr _ hI, hu1⟩)))
        (jDirRawLen hw hD (by simpa [Nat.add_assoc] using h3)))
        (jEmitSubHdr tag hw (by simpa [Nat.add_assoc] using h4)))
        (jRdWalk slotDirPtr 4 [false] (by decide) (by simpa [walkOk, s1] using And.intro (by omega : m0 pOpt < hp) trivial) (by simpa [Nat.add_assoc] using h5)))
        (jEmitU32Field 0x08#8 hw (by simpa [s1, walkPtr] using hU.1) (by simpa [Nat.add_assoc] using h6)))
        (jRdWalk slotDirPtr 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using h7)))
        (jEmitBytesField 0x12#8 hw (by decide) (by simpa [s1, hm01, walkPtr] using hB_lt) (by simpa [Nat.add_assoc] using h8)))
        (jRdWalk slotDirPtr 9 [true, true] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro hp1 trivial)) (by simpa [Nat.add_assoc] using h9)))
        (jEmitPrevField hw (by simp) hD (by simp [walkPtr]) (by simpa [Nat.add_assoc] using h10)))
        (fun _ h => h) (fun _ h => sInv_drop slotDirPtr _ h)

private theorem jEmitLinksLoop {o k0 pList hb0 : Nat} {s : Fin 12 → Nat} {lks : List LinkData}
    (hw : 16 ≤ w) (hk : k0 ≤ 5) (hL : ListAt (LinkAt w hb0 hp m0) w hp m0 pList lks)
    (hb : BlockAt p o (emitLinksLoop o)) : JPT o 1871 (fun c => JInv k0 s c ∧ c.data.regs u1 = pList) (JInv k0 s) := by
  let rest := [.copy u1 u2] ++ (linkRawLen (o + 31) ++ (emitSubHdr 0x1a#8 (o + 316) ++
    ((rdScr slotLinkPtr u1 ++ walkSeq [false]) ++ (emitOptDir 0x0a#8 (o + 384) ++
    ((rdScr slotLinkPtr u1 ++ walkSeq [true]) ++ (emitOptDir 0x12#8 (o + 1128) ++
    (rdScr slotLinkRem xS ++ [.const xE 0])))))))
  have hrl : rest.length = 1840 := by simp [rest, walkSeq, linkRawLen_length, emitSubHdr_length, emitOptDir_length]
  have hb' : BlockAt p o (listInit slotLinkCell slotLinkRem ++
      (.branch (.eq xS xE) ((o + 11) + (18 + 1840) + 2) :: ((listPop slotLinkCell slotLinkRem ++ rest) ++
        [.jump (o + 11)]))) := by
    simpa only [rest, walkSeq, emitLinksLoop, emitLinksInit, emitLinksWhile, emitLinksBody,
      linksLenStepPre, listInit, listPop, List.append_assoc, List.append_nil, Nat.add_assoc] using hb
  exact jListLoop slotLinkCell slotLinkRem rest rfl hk hL hb' hrl fun idx hidx s' _ _ hsK hbR => by
    obtain ⟨hLk1, hD1, hD2⟩ := (hL.2.2.2 idx hidx).2
    obtain ⟨r1, hb1⟩ := blockAt_split_wp 1 hbR rfl; obtain ⟨r2, hb2⟩ := blockAt_split_wp 285 hb1 (linkRawLen_length _)
    obtain ⟨r3, hb3⟩ := blockAt_split_wp 64 hb2 (emitSubHdr_length _ _); obtain ⟨r4, hb4⟩ := blockAt_split_wp 4 hb3 rfl
    obtain ⟨r5, hb5⟩ := blockAt_split_wp 738 hb4 (emitOptDir_length _ _); obtain ⟨r6, hb6⟩ := blockAt_split_wp 6 hb5 rfl
    obtain ⟨r7, hb7⟩ := blockAt_split_wp 738 hb6 (emitOptDir_length _ _); obtain ⟨r8, r9⟩ := blockAt_split_wp 3 hb7 rfl
    set elem := m0 (cellPtr m0 (m0 (pList + 1)) idx)
    let s1 := Function.update s' slotLinkPtr elem
    have p1 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 7) (t0 := t0)
      (m0 := m0) (s := s') (len := 1) (P := fun c => c.data.regs u2 = elem) (Q := fun c => c.data.regs u1 = elem)
      [.copy u1 u2] r1 rfl rfl rfl rfl (fun _ _ hu2 => by simp +decide [execs_cons, execs_nil, exec, set_regs, hu2])
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    have p9 := sPres (spec := spec) (w := w) (M := M) (fp := fp) (hp := hp) (k := 12) (k0 := 8) (t0 := t0)
      (m0 := m0) (s := s1) (len := 1) (P := fun c => c.data.regs xS = s1 slotLinkRem)
      (Q := fun c => c.data.regs xS = s' slotLinkRem ∧ c.data.regs xE = 0) [.const xE 0] r9 rfl rfl rfl rfl
      (fun _ _ hxs => ⟨by simp +decide [execs_cons, execs_nil, exec, set_regs, hxs, s1],
        by simp +decide [execs_cons, execs_nil, exec, set_regs]⟩)
      (fun c _ _ => noMemSimpleAll_instrsTouchedBelow _ rfl c)
    exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq p1
      (jLinkRawLen hw (hL.2.2.2 idx hidx).2 (by simpa [Nat.add_assoc] using r2)))
      (jEmitSubHdr 0x1a#8 hw (by simpa [Nat.add_assoc] using r3)))
      (jRdWalk slotLinkPtr 4 [false] (by decide) (by simpa [walkOk, s1] using And.intro (by omega : elem < hp) trivial) (by simpa [Nat.add_assoc] using r4)))
      (jEmitOptDir 0x0a#8 hw le_rfl (by simpa [s1, walkPtr] using hD1) (by simpa [Nat.add_assoc] using r5)))
      (jRdWalk slotLinkPtr 6 [true] (by decide) (by simpa [walkOk, s1] using And.intro hLk1 trivial) (by simpa [Nat.add_assoc] using r6)))
      (jEmitOptDir 0x12#8 hw le_rfl (by simpa [s1, walkPtr] using hD2) (by simpa [Nat.add_assoc] using r7)))
      (jRdScrVal slotLinkRem xS (by decide) (by decide) (by simpa [Nat.add_assoc] using r8))) p9)
      (fun _ h => h) fun _ ⟨hI, hxs, hxE⟩ =>
        ⟨⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1, hI.2.2.2.2.2.2.1,
          fun j hj => (hI.2.2.2.2.2.2.2 j (by omega)).trans
            (by dsimp only [s1]; rw [Function.update_of_ne (by intro he; subst he; exact absurd hj (by change ¬ (7 < k0); omega))]; exact hsK j hj)⟩,
         (hI.2.2.2.2.2.2.2 slotLinkCell (by decide)).trans (by dsimp only [s1]; exact Function.update_of_ne (by decide) _ _),
         (hI.2.2.2.2.2.2.2 slotLinkRem (by decide)).trans (by dsimp only [s1]; exact Function.update_of_ne (by decide) _ _), hxs, hxE⟩

private theorem jSegVn {o hb0 : Nat} {s : Fin 12 → Nat} {vn? : Option VnData}
    (hw : 16 ≤ w) (hopt : OptAt (VnAt w hb0 hp m0) hp m0 (s slotVnOpt) vn?) (hb : BlockAt p o (segVn o)) :
    JPT o 832 (JInv 3 s) (JInv 3 s) := by
  have hb' : BlockAt p o (rdScr slotVnOpt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ vnRawLen (o + 6) ++ emitSubHdr 0x0a#8 (o + 195) ++
        rdScr slotCur u1 ++ step0 ++ emitBytesField 0x0a#8 (o + 263) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitI32Field 0x10#8 (o + 391) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitI32Field 0x18#8 (o + 477) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x22#8 (o + 565)) (o + 4))) := by
    simpa only [segVn, List.append_assoc] using hb
  obtain ⟨h0, hOpt⟩ := blockAt_split_wp 3 hb' rfl
  refine sSeqL (jRdScrVal slotVnOpt u1 (by decide) (by decide) h0)
    (jOpt (lb := 826) hopt (by simpa [Nat.add_assoc] using hOpt)
      (by simp [vnRawLen_length, emitSubHdr_length, emitBytesField_length, emitI32Field_length, emitOptParams_length])
      fun vn _ _ hpLt hVn hbB => by
        have ⟨p1, p2, hp0, hp1, hp2, hm01, hm12, hB, hI1, hI2, hP⟩ := hVn
        have hB_lt : m0 (m0 (s slotVnOpt)) < hp := by have := hB.1.2.2.1; omega
        have hbB' : BlockAt p (o + 5) (step0 ++ (vnRawLen (o + 6) ++ (emitSubHdr 0x0a#8 (o + 195) ++
            ((rdScr slotCur u1 ++ walkSeq [false]) ++ (emitBytesField 0x0a#8 (o + 263) ++
            ((rdScr slotCur u1 ++ walkSeq [true, false]) ++ (emitI32Field 0x10#8 (o + 391) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, false]) ++ (emitI32Field 0x18#8 (o + 477) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, true]) ++ emitOptParams 0x22#8 (o + 565))))))))))) := by
          simpa only [walkSeq, List.append_assoc, List.append_nil, Nat.add_assoc] using hbB
        obtain ⟨b1, bb1⟩ := blockAt_split_wp 1 hbB' rfl; obtain ⟨b2, bb2⟩ := blockAt_split_wp 189 bb1 (vnRawLen_length _)
        obtain ⟨b3, bb3⟩ := blockAt_split_wp 64 bb2 (emitSubHdr_length _ _); obtain ⟨b4, bb4⟩ := blockAt_split_wp 4 bb3 rfl
        obtain ⟨b5, bb5⟩ := blockAt_split_wp 121 bb4 (emitBytesField_length _ _); obtain ⟨b6, bb6⟩ := blockAt_split_wp 7 bb5 rfl
        obtain ⟨b7, bb7⟩ := blockAt_split_wp 76 bb6 (emitI32Field_length _ _); obtain ⟨b8, bb8⟩ := blockAt_split_wp 10 bb7 rfl
        obtain ⟨b9, bb9⟩ := blockAt_split_wp 76 bb8 (emitI32Field_length _ _); obtain ⟨b10, b11⟩ := blockAt_split_wp 12 bb9 rfl
        let s1 := Function.update s slotCur (m0 (s slotVnOpt))
        exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq
          (sStep0 hpLt b1) (jVnRawLen hw hVn (by simpa [Nat.add_assoc] using b2)))
          (jEmitSubHdr 0x0a#8 hw (by simpa [Nat.add_assoc] using b3)))
          (jRdWalk slotCur 4 [false] (by decide) (by simpa [walkOk, s1] using And.intro (by omega : m0 (s slotVnOpt) < hp) trivial) (by simpa [Nat.add_assoc] using b4)))
          (jEmitBytesField 0x0a#8 hw (by decide) (by simpa [s1, walkPtr] using hB_lt) (by simpa [Nat.add_assoc] using b5)))
          (jRdWalk slotCur 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using b6)))
          (jEmitI32Field 0x10#8 hw (by simpa [s1, hm01, walkPtr] using hI1.1) (by simpa [Nat.add_assoc] using b7)))
          (jRdWalk slotCur 10 [true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro (by omega : p2 < hp) trivial))) (by simpa [Nat.add_assoc] using b8)))
          (jEmitI32Field 0x18#8 hw (by simpa [s1, hm01, hm12, walkPtr] using hI2.1) (by simpa [Nat.add_assoc] using b9)))
          (jRdWalk slotCur 12 [true, true, true] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro hp2 trivial))) (by simpa [Nat.add_assoc] using b10)))
          (jEmitOptParams 0x22#8 hw (by decide) (by simpa [s1, hm01, hm12, walkPtr] using hP) (by simpa [Nat.add_assoc] using b11)))
          (fun _ h => h) (fun _ h => sInv_drop slotCur _ h))

private theorem jSegCh {o hb0 : Nat} {s : Fin 12 → Nat} {ch? : Option ChainData}
    (hw : 16 ≤ w) (hopt : OptAt (ChainAt w hb0 hp m0) hp m0 (s slotChOpt) ch?) (hb : BlockAt p o (segCh o)) :
    JPT o 3205 (JInv 3 s) (JInv 3 s) := by
  have hb' : BlockAt p o (rdScr slotChOpt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ chRawLen (o + 6) ++ emitSubHdr 0x12#8 (o + 600) ++
        rdScr slotCur u1 ++ step0 ++ emitI32Field 0x08#8 (o + 668) ++
        rdScr slotCur u1 ++ step1 ++ step0 ++ emitU64Field 0x10#8 (o + 751) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step0 ++ emitLinksLoop (o + 830) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitBytesField 0x22#8 (o + 2714) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ emitU64Field 0x28#8 (o + 2851) ++
        rdScr slotCur u1 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1 ++ emitOptParams 0x32#8 (o + 2938)) (o + 4))) := by
    simpa only [segCh, List.append_assoc] using hb
  obtain ⟨h0, hOpt⟩ := blockAt_split_wp 3 hb' rfl
  refine sSeqL (jRdScrVal slotChOpt u1 (by decide) (by decide) h0)
    (jOpt (lb := 3199) hopt (by simpa [Nat.add_assoc] using hOpt)
      (by simp [chRawLen_length, emitSubHdr_length, emitI32Field_length, emitU64Field_length,
        emitLinksLoop_length, emitBytesField_length, emitOptParams_length])
      fun ch _ _ hpLt hCh hbB => by
        have ⟨p1, p2, p3, p4, hp0, hp1, hp2, hp3, hp4, hm01, hm12, hm23, hm34, hD, hE1, hL, hB, hE2, hP⟩ := hCh
        have hB_lt : m0 p3 < hp := by have := hB.1.2.2.1; omega
        have hbB' : BlockAt p (o + 5) (step0 ++ (chRawLen (o + 6) ++ (emitSubHdr 0x12#8 (o + 600) ++
            ((rdScr slotCur u1 ++ walkSeq [false]) ++ (emitI32Field 0x08#8 (o + 668) ++
            ((rdScr slotCur u1 ++ walkSeq [true, false]) ++ (emitU64Field 0x10#8 (o + 751) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, false]) ++ (emitLinksLoop (o + 830) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, true, false]) ++ (emitBytesField 0x22#8 (o + 2714) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, false]) ++ (emitU64Field 0x28#8 (o + 2851) ++
            ((rdScr slotCur u1 ++ walkSeq [true, true, true, true, true]) ++ emitOptParams 0x32#8 (o + 2938))))))))))))))) := by
          simpa only [walkSeq, List.append_assoc, List.append_nil, Nat.add_assoc] using hbB
        obtain ⟨b1, bb1⟩ := blockAt_split_wp 1 hbB' rfl; obtain ⟨b2, bb2⟩ := blockAt_split_wp 594 bb1 (chRawLen_length _)
        obtain ⟨b3, bb3⟩ := blockAt_split_wp 64 bb2 (emitSubHdr_length _ _); obtain ⟨b4, bb4⟩ := blockAt_split_wp 4 bb3 rfl
        obtain ⟨b5, bb5⟩ := blockAt_split_wp 76 bb4 (emitI32Field_length _ _); obtain ⟨b6, bb6⟩ := blockAt_split_wp 7 bb5 rfl
        obtain ⟨b7, bb7⟩ := blockAt_split_wp 69 bb6 (emitU64Field_length _ _); obtain ⟨b8, bb8⟩ := blockAt_split_wp 10 bb7 rfl
        obtain ⟨b9, bb9⟩ := blockAt_split_wp 1871 bb8 (emitLinksLoop_length _); obtain ⟨b10, bb10⟩ := blockAt_split_wp 13 bb9 rfl
        obtain ⟨b11, bb11⟩ := blockAt_split_wp 121 bb10 (emitBytesField_length _ _); obtain ⟨b12, bb12⟩ := blockAt_split_wp 16 bb11 rfl
        obtain ⟨b13, bb13⟩ := blockAt_split_wp 69 bb12 (emitU64Field_length _ _); obtain ⟨b14, b15⟩ := blockAt_split_wp 18 bb13 rfl
        let s1 := Function.update s slotCur (m0 (s slotChOpt))
        exact sMono (sSeqL (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq (sSeq
          (sStep0 hpLt b1) (jChRawLen hw hCh (by simpa [Nat.add_assoc] using b2)))
          (jEmitSubHdr 0x12#8 hw (by simpa [Nat.add_assoc] using b3)))
          (jRdWalk slotCur 4 [false] (by decide) (by simpa [walkOk, s1] using And.intro (by omega : m0 (s slotChOpt) < hp) trivial) (by simpa [Nat.add_assoc] using b4)))
          (jEmitI32Field 0x08#8 hw (by simpa [s1, walkPtr] using hD.1) (by simpa [Nat.add_assoc] using b5)))
          (jRdWalk slotCur 7 [true, false] (by decide) (by simpa [walkOk, s1, hm01] using And.intro hp0 (And.intro (by omega : p1 < hp) trivial)) (by simpa [Nat.add_assoc] using b6)))
          (jEmitU64Field 0x10#8 hw (by simpa [s1, hm01, walkPtr] using hE1.1) (by simpa [Nat.add_assoc] using b7)))
          (jRdWalk slotCur 10 [true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12] using And.intro hp0 (And.intro hp1 (And.intro (by omega : p2 < hp) trivial))) (by simpa [Nat.add_assoc] using b8)))
          (jEmitLinksLoop hw (by decide) (by simpa [s1, hm01, hm12, walkPtr] using hL) (by simpa [Nat.add_assoc] using b9)))
          (jRdWalk slotCur 13 [true, true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro (by omega : p3 < hp) trivial)))) (by simpa [Nat.add_assoc] using b10)))
          (jEmitBytesField 0x22#8 hw (by decide) (by simpa [s1, hm01, hm12, hm23, walkPtr] using hB_lt) (by simpa [Nat.add_assoc] using b11)))
          (jRdWalk slotCur 16 [true, true, true, true, false] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23, hm34] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro hp3 (And.intro (by omega : p4 < hp) trivial))))) (by simpa [Nat.add_assoc] using b12)))
          (jEmitU64Field 0x28#8 hw (by simpa [s1, hm01, hm12, hm23, hm34, walkPtr] using hE2.1) (by simpa [Nat.add_assoc] using b13)))
          (jRdWalk slotCur 18 [true, true, true, true, true] (by decide) (by simpa [walkOk, s1, hm01, hm12, hm23, hm34] using And.intro hp0 (And.intro hp1 (And.intro hp2 (And.intro hp3 (And.intro hp4 trivial))))) (by simpa [Nat.add_assoc] using b14)))
          (jEmitOptParams 0x32#8 hw (by decide) (by simpa [s1, hm01, hm12, hm23, hm34, walkPtr] using hP) (by simpa [Nat.add_assoc] using b15)))
          (fun _ h => h) (fun _ h => sInv_drop slotCur _ h))

private theorem jSegV1 {o hb0 : Nat} {s : Fin 12 → Nat} {v1? : Option (List (BitVec 8))}
    (hw : 16 ≤ w) (hopt : OptAt (BytesAt w hb0 hp m0) hp m0 (s slotV1Opt) v1?) (hb : BlockAt p o (segV1 o)) :
    JPT o 125 (JInv 3 s) (JInv 3 s) := by
  have hb' : BlockAt p o (rdScr slotV1Opt u1 ++ ([.const u4 0] ++ whenNeZero u1 u4
      (step0 ++ emitBytesUncond 0x1a#8 (o + 6)) (o + 4))) := by
    simpa only [segV1, List.append_assoc] using hb
  obtain ⟨h0, hOpt⟩ := blockAt_split_wp 3 hb' rfl
  refine sSeqL (jRdScrVal slotV1Opt u1 (by decide) (by decide) h0)
    (jOpt (lb := 119) hopt (by simpa [Nat.add_assoc] using hOpt) (by simp [emitBytesUncond_length])
      fun bs _ _ hpLt hB hbB => by
        have hB_lt : m0 (s slotV1Opt) < hp := by have := hB.1.2.2.1; omega
        obtain ⟨b1, b2⟩ := blockAt_split_wp 1 hbB rfl
        exact sSeqL (sStep0 hpLt b1) (jEmitBytesUncond 0x1a#8 hw (by decide) hB_lt (by simpa [Nat.add_assoc] using b2)))

private theorem spqrJoinFin_exitsTouched (dst o : Nat) (hb : BlockAt p o (spqrJoinFin w dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (parts : PartsData)
    (L : PartsAt w fp hp hb0 dst m0 parts) (hw : 64 ≤ w) (hdst : fp + dst < hb0)
    (hfit : Fits w (hp + spqrJoinExtra parts)) :
    BlockExitsTouched (spec := spec) w M p o 4221 (ProPre fp hp m0 q0 f0)
      (fun _ => hp + spqrJoinExtra parts) := by
  intro T c0 c' hpc0 hP0 hc'
  set t0 := c0.time
  have hw16 : 16 ≤ w := by omega
  obtain ⟨_, hDet⟩ := spqrJoin_det (spec := spec) (M := M) dst o hb fp hp hb0 m0 q0 f0 parts L hw hdst hfit
  obtain ⟨hdst1, hhb, p0, p1, hp0, hp1, hmArg, hm01, hV1, hVn, hCh⟩ := L
  have hb' : BlockAt p o (openJoin w dst ++ (segVn (o + 32) ++ (segCh (o + 864) ++
      (segV1 (o + 4069) ++ closeClamp spqrJoinCap dst)))) := by
    simpa only [spqrJoinFin, List.append_assoc] using hb
  obtain ⟨hbOpen, hb1⟩ := blockAt_split_wp 32 hb' (openJoin_length w dst)
  obtain ⟨hbVn, hb2⟩ := blockAt_split_wp 832 hb1 (segVn_length _)
  obtain ⟨hbCh, hb3⟩ := blockAt_split_wp 3205 hb2 (segCh_length _)
  obtain ⟨hbV1, hbClamp⟩ := blockAt_split_wp 125 hb3 (segV1_length _)
  let sInit : Fin 12 → Nat := fun j =>
    if j.val = 0 then m0 p0 else if j.val = 1 then m0 p1 else if j.val = 2 then m0 (p1 + 1) else m0 (hp + j.val)
  have sOpen : SPT (spec := spec) w M p hp 12 t0 o 32 (fun c => c = c0) (SInv w fp hp 12 t0 m0 3 sInit) := by
    have hbO : BlockAt p o (initScr dst ++ ([.const u3 0] ++ Computational.Proofs.WordRAM.Compile.Templates.BlobCopy.setupCode w)) := by
      simpa only [openJoin, openOut, List.append_assoc] using hbOpen
    obtain ⟨hInit, hbO1⟩ := blockAt_split_wp 18 hbO rfl; obtain ⟨hZ, hSetup⟩ := blockAt_split_wp 1 hbO1 rfl
    have pInit : SPT (spec := spec) w M p hp 12 t0 o 18 (fun c => c = c0)
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + 12 ∧
          ∀ a < hp + 12, c.data.mem a = mscrK m0 hp 12 sInit a) :=
      (MonoPT.simple (initScr dst) hInit rfl fun c _ hEq _ => by
        subst hEq; have hF := hP0.2.1; have hH := hP0.2.2.1; have hm := hP0.2.2.2.1
        have hBle := bStream_mono hp 12 t0 c (execs (initScr dst) c) (by rw [execs_time]; omega)
        refine ⟨⟨⟨by rw [execs_time]; omega,
          by simp +decide [initScr, ldArg, step1, execs_cons, execs_nil, exec, set_regs, hF],
          by simp +decide [initScr, ldArg, step1, execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, hH],
          fun a ha => by
            simp +decide only [initScr, ldArg, step1, List.cons_append, List.nil_append,
              execs_cons, execs_nil, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
              ite_true, ite_false, hF, hH, hm, hmArg, hm01,
              ite_eq_right (by omega : p0 + 1 ≠ hp), ite_eq_right (by omega : p1 ≠ hp),
              ite_eq_right (by omega : p1 + 1 ≠ hp), ite_eq_right (by omega : p1 + 1 ≠ hp + 1)]
            by_cases hlt : a < hp
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), mscrK_lt hlt]
            · let j : Fin 12 := ⟨a - hp, by omega⟩
              have hj : a = hp + j.val := by dsimp [j]; omega
              rw [hj, mscrK_slot]; dsimp only [sInit, j]
              by_cases h0 : a - hp = 0
              · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h0]
              · by_cases h1 : a - hp = 1
                · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right h0, ite_eq_left h1]
                · by_cases h2 : a - hp = 2
                  · rw [ite_eq_left (by omega), ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
                  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                      ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]⟩, hBle⟩, ?_⟩
        set B1 := BStream hp 12 t0 (execs (initScr dst) c); have : hp + 15 ≤ B1 := by dsimp only [B1, BStream]; omega
        simp +decide only [initScr, ldArg, step1, List.cons_append, List.nil_append, InstrsTouchedBelow,
          InstrTouchedBelow, exec, RAMBinOp.eval, set_regs, set_mem, Function.update_apply,
          ite_true, ite_false, true_and, and_true, hF, hH, hm, hmArg, hm01,
          ite_eq_right (by omega : p0 + 1 ≠ hp), ite_eq_right (by omega : p1 ≠ hp),
          ite_eq_right (by omega : p1 + 1 ≠ hp), ite_eq_right (by omega : p1 + 1 ≠ hp + 1)]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩).len_eq rfl
    have pZ : SPT (spec := spec) w M p hp 12 t0 (o + 18) 1
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + 12 ∧ ∀ a < hp + 12, c.data.mem a = mscrK m0 hp 12 sInit a)
        (fun c => t0 ≤ c.time ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp + 12 ∧ ∀ a < hp + 12, c.data.mem a = mscrK m0 hp 12 sInit a) :=
      (MonoPT.simple [.const u3 0] hZ rfl fun c _ ⟨ht, hF, hH, hm⟩ _ =>
        ⟨⟨⟨by simp; omega, by simp +decide [execs_cons, execs_nil, exec, set_regs, hF],
          by simp +decide [execs_cons, execs_nil, exec, set_regs, hH], hm⟩,
         bStream_mono hp 12 t0 _ _ (by simp)⟩, noMemSimpleAll_instrsTouchedBelow _ rfl c⟩).len_eq rfl
    exact sSeqL (sSeq pInit pZ) ((sSetupCode (k := 12) (k0 := 3) (s := sInit) hSetup).mono
      (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1, h.2.2.2.2.2⟩) (fun _ _ _ _ _ _ => le_rfl))
  have hMono := (MonoPT.seq (sSeq (sSeq (sSeq sOpen
    (jSegVn hw16 (by simpa [sInit, slotVnOpt] using hVn) (by simpa [Nat.add_assoc] using hbVn)))
    (jSegCh hw16 (by simpa [sInit, slotChOpt] using hCh) (by simpa [Nat.add_assoc] using hbCh)))
    (jSegV1 hw16 (by simpa [sInit, slotV1Opt] using hV1) (by simpa [Nat.add_assoc] using hbV1)))
    (sCloseClamp spqrJoinCap dst hw16 (by omega) (by simpa [Nat.add_assoc] using hbClamp)) (by omega)
    (fun _ _ _ _ _ h => h.1) (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h1 h2 => le_trans h1.2 h2)).len_eq rfl
  exact MonoPT.toExitsTouched_of_detB_time (Pre := fun c => c = c0 ∧ ProPre fp hp m0 q0 f0 c)
    (B0 := fun _ => hp + spqrJoinExtra parts)
    (hDet.mono' (Q' := fun _ _ => True) (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
    hMono (fun _ _ h => h.1)
    (fun c c1 _ ⟨hEq, _⟩ _ _ htm => by subst hEq; dsimp only [t0, BStream, spqrJoinExtra] at htm ⊢; omega)
    T c0 c' hpc0 ⟨rfl, hP0⟩ hc'

end JoinComb

section TableOKT

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

theorem gen_spqrStateJoin_OKT {w B : Nat} {M : RAMMacros}
    {Γ : List (Ty (atomicSig ℓ Pt))} (hw : 64 ≤ w)
    (a : Expr (atomicPureOps ℓ Pt) Γ ((atomicPureOps ℓ Pt).dom AtomicPureOp.spqrStateJoin))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat)
    (hA : GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B ga la ra Xa a) :
    GenOKT w M (@sEnc (atomicSig ℓ Pt) _) B (codeSpqrStateJoin w ga la) (la + 4221) (opReq ra)
      (fun ρ => Xa ρ + spqrJoinExtra (partsDataOf (a.eval ρ)))
      (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) := by
  refine GenOKT.of_genOK (gen_spqrStateJoin ℓ Pt hw a ga la ra Xa hA.toGenOK) ?_
  refine genTouched_un (Expr.op (O := atomicPureOps ℓ Pt) AtomicPureOp.spqrStateJoin a) a
    (fun _ dst oF => spqrJoinFin w dst oF) 4221
    (fun ρ => spqrJoinExtra (partsDataOf (a.eval ρ))) hA le_rfl
    (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1) ?_
  intro p _ dst room oP hrf hblk ρ hb_base ι spec _ _ T c c' hpc ⟨hFP, _, hR⟩ hc'
  obtain ⟨_, _, _, hdr, hbh, hfit, _⟩ := hFP
  have hParts : PartsAt w (c.data.regs regFp) (c.data.regs regHp) hb_base dst c.data.mem
      (partsDataOf (a.eval ρ)) :=
    extract_partsAt ℓ Pt hw (by omega) hbh (a.eval ρ) hR
  exact spqrJoinFin_exitsTouched (spec := spec) dst (oP + la) hblk
    (c.data.regs regFp) (c.data.regs regHp) hb_base c.data.mem c.queries (c.data.regs xF)
    (partsDataOf (a.eval ρ)) hParts hw (by omega) hfit T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc'

theorem spqrStateJoinOp_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineOp.OKT w (@sEnc (atomicSig ℓ Pt) _) B (spqrStateJoinOp ℓ Pt w) :=
  fun _ _ a ga la ra Xa hA => gen_spqrStateJoin_OKT ℓ Pt hw a ga la ra Xa hA

theorem atomicSpqrStateJoinTbl_OKT (w B : Nat) (hw : 64 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicSpqrStateJoinTbl ℓ Pt w) := by
  intro o io h
  cases o <;> simp only [atomicSpqrStateJoinTbl, reduceCtorEq, Option.some.injEq] at h
  subst h; exact spqrStateJoinOp_OKT ℓ Pt w B hw

end TableOKT

end Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateJoin
