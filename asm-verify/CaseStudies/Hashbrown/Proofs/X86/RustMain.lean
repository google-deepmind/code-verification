/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RustMainDefs

import CaseStudies.Hashbrown.Generated.X86.HbRustMainCerts
import ProofLib.Core.ABI.RodataRelocCore
import ProofLib.Core.V5.MidProg.Rules
import ProofLib.Core.V5.MidProg.Tactics
import ProofLib.X86.Sep.Tactics

/-!
# ProofLib V5 Machine-Code Proof of `hashbrown_cli::main` (x86-64)

Proves `hbRustMain_fnSpecAt` over the kernel-verified 4-shard `hashbrown_cli::main` certificate
(`HbRustMainCerts`), decomposed into modular per-block/per-arm theorems:
- Exit & Vec teardown (`rmBlk7_ok`, `rmBlk6_ok`, `rmBlk5_ok`)
- Line-too-long error exit (`rmBlk47_ok`) and map teardown (`rmBlk45_ok`)
- All 9 command switch arms (`rmArmNone_ok` .. `rmArmClear_ok`) and `rmBlk30_ok`
- Main command loop (`rmCmdLoop_ok`, `rmBlk20_ok`) and prescan loop (`rmPrescan_ok`)
- Whole-atom entry theorem `hbRustMain_fnSpecAt`
-/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded x86RelocArch)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Generated.X86.HbRustMainCerts
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

private abbrev rmCert : X86AtomCert := rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert
private abbrev rmFn : V4Fn := rmCert.toMidFn.fn

local macro "norm_rm" : tactic =>
  `(tactic| (dsimp only [x86V4Arch, x86V4ArchWith, x86IpmLogic, AtomSep.IPM.IpmLogic.Entails,
               AtomSep.IPM.IpmLogic.sepConj, envGet, envGetList, Val.as64, Val.encodeLE,
               Val.decodeLE, Val.asInt];
             simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
               List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
               Option.getD_some, ↓reduceDIte, W.bits,
               show ∀ x : BitVec 64, AsmCore.word64OfBytesLE (AsmCore.leBytes64 x) 0 = x from
                 ProofLib.X86.V4.word64OfBytesLE_leBytes64,
               show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero];
             try change _ ⊢ _))

local macro "sep_perm_v4" : tactic =>
  `(tactic| (change _ ⊢ _; sep_perm))

private theorem wpOps_store_bupd_head {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → X86.SepProp} {a : BitVec 64} {C F : X86.SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hRec : C ⊢ |==> X86.ptsToUninit a w.bytes)
    (hCont : (X86.ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps x86V4Arch .erased envCtx cfg ab onExit rest env k) :
    (C ∗ F) ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_store_bupd_entails_erased (A := x86V4Arch) X86.Entails.rfl hAddr hRec hCont

private theorem wpOps_call_erased_args {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {k : List Val → X86.SepProp} {P F : X86.SepProp}
    {spec : V4CallSpec X86.SepProp}
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ (spec.pre argVals ∗ F))
    (hCont : ∀ rets : List Val,
      (spec.post argVals rets ∗ F) ⊢
        wpOps x86V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  rw [← hArgs] at hPre hCont
  exact ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit hCall hPre hCont

private theorem getElem_drop_eq_of_eq_take {α : Type _} {stdin core : List α} {off j : Nat}
    (hTake : core = stdin.take core.length) (hLt : off + j < core.length)
    (hSt : off + j < stdin.length) :
    stdin[off + j]'hSt = (core.drop off)[j]'(by rw [List.length_drop]; omega) := by
  rw [List.getElem_drop]
  have h1 : (stdin.take core.length)[off + j]'(by rw [List.length_take]; omega) = stdin[off + j]'hSt :=
    List.getElem_take
  rw [← h1]
  congr 1
  exact hTake.symm

private theorem bv64_add_neg_one {n : Nat} (hPos : 0 < n) (hLt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - 1) := by
  have h1 : (0xffffffffffffffff#64 : BitVec 64) = -(1#64) := by decide +kernel
  rw [h1, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv_sub_not_eq {a b : Nat} (hLt : b < a) (hBd : a < 2 ^ 64) :
    BitVec.ofNat 64 a + ~~~BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  have hSub : a + (2 ^ 64 - 1 - b) = (a - b - 1) + 2 ^ 64 := by omega
  rw [hSub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wpOps_undef_w64_erased {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → X86.SepProp} {P : X86.SepProp}
    (hCont : ∀ v : BitVec 64,
      P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit (.undef (.int .w64) :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun x hx => ?_
  cases x with
  | int w v =>
    cases w with
    | w64 => exact hCont v
    | _ => simp [Val.ty] at hx
  | _ => simp [Val.ty] at hx

private theorem wpTerm_switch_erased_idx {envCtx : ProofLib.X86.V4.X86EnvCtx}
    {blkId tgt : BlockId} {jump : BlockId → List Val → X86.SepProp}
    {post tailPost : List Val → X86.SepProp} {scrut : VarId}
    {arms : List (BlockId × List VarId)} {defTgt : Option (BlockId × List VarId)}
    {argVars : List VarId} {env : List Val} {P : X86.SepProp} {idx : Nat}
    (hIdx : (envGet env scrut).asNat = idx)
    (hArm : arms[idx]? = some (tgt, argVars))
    (hCont : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm x86V4Arch .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env := by
  dsimp only [wpTerm]
  rw [hIdx, hArm]
  exact X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj P).symm)
    (X86.sepConj_mono X86.Entails.rfl hCont)

/-! ## 1. Switch Table Extraction, `X86AtomEnvExtOk`, & Frame Alignment -/

private theorem rustMain_switchTable_ok (pl : LinkPlacement) :
    ∀ sw ∈ rmCert.switchSites,
      pl.isUndefWeakTarget sw.target = false ∧
      ∀ (i : Nat) (hi : i < sw.armOffs.length),
        RODataAtomLoaded rustMainSwitchTableAtom pl ⊢
          X86.ptsTo
            (pl.targetBase sw.target + BitVec.ofInt 64 sw.addend + BitVec.ofNat 64 (8 * i))
            .discarded
            (AsmCore.leBytes64
              (pl.atomAddr rmCert.atom.id + BitVec.ofNat 64 (sw.armOffs[i]'hi))) := by
  intro sw hsw
  simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_singleton] at hsw
  subst hsw
  refine ⟨by rfl, fun i hi => ?_⟩
  have hAux : ∀ (off : Nat) (armOff : Nat),
      AtomSep.ObjLink.relocSiteAtFor x86RelocArch (x86RelocArch.dataRelocs rustMainSwitchTableAtom) off =
        some (x86RelocArch.mkReloc off X86.Obj.RelocKind.abs64 (.atom rustMainAtom.id 0) (armOff : Int)) →
      RODataAtomLoaded rustMainSwitchTableAtom pl ⊢
        X86.ptsTo (pl.atomAddr rustMainSwitchTableAtom.id + BitVec.ofNat 64 off) .discarded
          (AsmCore.leBytes64 (pl.atomAddr rustMainAtom.id + BitVec.ofNat 64 armOff)) := by
    intro off armOff hRel
    have h := AtomSep.ObjLink.roDataAtomLoadedG_extract_abs64 (Prop_ := X86.SepProp)
      x86RelocArch rustMainSwitchTableAtom pl off X86.Obj.RelocKind.abs64
      (.atom rustMainAtom.id 0) (armOff : Int) rfl (by decide) hRel
    dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.ptsTo, X86.ObjLink.instIpmLogicX86] at h
    simpa [RODataAtomLoaded, X86.ObjLink.LinkPlacement.resolveTarget,
      X86.ObjLink.LinkPlacement.targetBase, BitVec.ofInt_natCast] using h
  simp only [List.length_cons, List.length_nil] at hi
  dsimp only [X86.ObjLink.LinkPlacement.targetBase]
  simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  match i, hi with
  | 0, _ => exact hAux 0 458 (by decide)
  | 1, _ => exact hAux 8 625 (by decide)
  | 2, _ => exact hAux 16 570 (by decide)
  | 3, _ => exact hAux 24 318 (by decide)
  | 4, _ => exact hAux 32 555 (by decide)
  | 5, _ => exact hAux 40 648 (by decide)
  | 6, _ => exact hAux 48 731 (by decide)
  | 7, _ => exact hAux 56 604 (by decide)
  | 8, _ => exact hAux 64 752 (by decide)

private theorem rustMain_envCtx_ext_ok {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {M : HbAllocModel} {netBudget : Nat} {stdin : List (BitVec 8)}
    (ops : HashbrownX86MapOps runCfg pl ctx M tls)
    (io : RustMainIO runCfg pl ctx M netBudget stdin tls)
    (hClearStack : max 32 (24 + 8 + ops.clearMemsetStackNeed) ≤ 16000)
    (hDropStack : ops.dropStackNeed ≤ 16000)
    (hWithCapStack : max 64 (64 + max ops.withCapAllocStackNeed ops.withCapMemsetStackNeed) ≤ 16000)
    (hInsertStack : ops.insertStackNeed ≤ 16000)
    (hCode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hSwitchTable : ctx ⊢ RODataAtomLoaded rustMainSwitchTableAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hStdinDef : pl.isUndefWeakTarget (.sym stdinSym false) = false)
    (_hReadDef : pl.isUndefWeakTarget (.sym stdinReadToEndSym false) = false)
    (_hErrDropDef : pl.isUndefWeakTarget (.sym ioErrCustomDropSym false) = false)
    (_hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (_hNewDef : pl.isUndefWeakTarget (.sym "hashbrown_new" false) = false)
    (_hRemoveDef : pl.isUndefWeakTarget (.sym "hashbrown_remove" false) = false)
    (_hStderrWDef : pl.isUndefWeakTarget (.sym stderrWriteAllSym false) = false)
    (_hContainsDef : pl.isUndefWeakTarget (.sym "hashbrown_contains_key" false) = false)
    (_hGetDef : pl.isUndefWeakTarget (.sym "hashbrown_get" false) = false)
    (_hIsEmptyDef : pl.isUndefWeakTarget (.sym "hashbrown_is_empty" false) = false)
    (_hInsertDef : pl.isUndefWeakTarget (.sym "hashbrown_insert" false) = false)
    (_hDropDef : pl.isUndefWeakTarget (.sym "hashbrown_drop" false) = false)
    (_hWithCapDef : pl.isUndefWeakTarget (.sym "hashbrown_with_capacity" false) = false)
    (_hLenDef : pl.isUndefWeakTarget (.sym "hashbrown_len" false) = false)
    (_hClearDef : pl.isUndefWeakTarget (.sym "hashbrown_clear" false) = false)
    (_hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hStderrInstDef : pl.isUndefWeakTarget (.sym stderrInstanceSym false) = false) :
    X86AtomEnvExtOk runCfg .erased tls ctx pl (rustMainEnvCtx (M := M) io)
      (rustMainCalleeStack ops io) rmCert := by
  have hLookupSysv6 : x86CertCallConvTable.lookup ccSysv6 = some sysv6Cc := rfl
  have hLookupRet2 : x86CertCallConvTable.lookup ccSysv6Ret2 = some sysv6Ret2Cc := rfl
  refine
    { codeLoaded := hCode
      noExtern := hNoExt
      calleeAddrs := ?_
      calleeSound := ?_
      calleeGotSlots := ?_
      calleeStacks := ?_
      dataRefAddrs := ?_
      dataRefGotSlots := ?_
      callIndSound := fun h => by simp [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert] at h
      switchTables := fun sw hsw => by
        have ⟨hDef, hArms⟩ := rustMain_switchTable_ok pl sw hsw
        exact ⟨hDef, fun i hi => X86.Entails.trans hSwitchTable (hArms i hi)⟩ }
  · intro c hc
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨?_, ?_⟩
       · first
         | exact hStdinDef
         | exact hReadDef
         | exact hErrDropDef
         | exact hDeallocDef
         | exact hNewDef
         | exact hRemoveDef
         | exact hStderrWDef
         | exact hContainsDef
         | exact hGetDef
         | exact hIsEmptyDef
         | exact hInsertDef
         | exact hDropDef
         | exact hWithCapDef
         | exact hLenDef
         | exact hClearDef
         | exact hPrintDef
         | rfl
       · dsimp [rustMainEnvCtx, X86.ObjLink.LinkPlacement.codeTargetBase, X86.ObjLink.LinkPlacement.targetBase]
         simp [BitVec.add_zero]
         try rfl)
  · intro c hc cc' spec hLk hCall
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      dsimp only [rustMainEnvCtx, rustMainCalleeStack] at hCall ⊢
      rcases hCall with
        ⟨hS, hC, rfl⟩ | ⟨hS, hC, hPtr, vPtr, rfl⟩ | ⟨hS, hC, bufPtr, vecCap, rfl⟩ |
        ⟨hS, hC, mapPtr, R, rfl⟩ | ⟨hS, hC, mapPtr, k, entries, m, rfl⟩ |
        ⟨hS, hC, outPtr, linePtr, line, rfl⟩ |
        ⟨hS, hC, selfPtr, bufPtr, bufLen, bs, err, hMsg, rfl⟩ |
        ⟨hS, hC, mapPtr, k, entries, m, rfl⟩ | ⟨hS, hC, mapPtr, k, entries, m, rfl⟩ |
        ⟨hS, hC, v, out, sc, lu, lt, rfl⟩ | ⟨hS, hC, mapPtr, entries, m, rfl⟩ |
        ⟨hS, hC, b, out, sc, lu, lt, rfl⟩ | ⟨hS, hC, mapPtr, k, v, entries, m, lu, sc, rfl⟩ |
        ⟨hS, hC, mapPtr, entries, m, lu, sc, rfl⟩ | ⟨hS, hC, mapPtr, cap, lu, sc, rfl⟩ |
        ⟨hS, hC, mapPtr, entries, m, rfl⟩ | ⟨hS, hC, mapPtr, entries, m, rfl⟩ |
        ⟨hS, hC, out, sc, lu, lt, rfl⟩
      all_goals try exact absurd hS (by decide)
      all_goals
        first
        | (rw [hLookupSysv6] at hLk; cases hLk)
        | (rw [hLookupRet2] at hLk; cases hLk)
      all_goals
        first
        | exact io.hStdin
        | exact io.hReadToEnd hPtr vPtr
        | exact fnSpecAt_bupdPre (fnSpecAt_ret1 rfl (io.hVecDealloc bufPtr vecCap))
        | exact fnSpecAt_frameBupd R (ops.hNew mapPtr)
        | exact ops.hRemove mapPtr k entries m
        | exact fnSpecAt_bupdPre (io.hParseCmd outPtr linePtr line)
        | exact io.hStderrWrite selfPtr bufPtr bufLen bs err hMsg
        | exact ops.hContainsKey mapPtr k entries m
        | exact ops.hGet mapPtr k entries m
        | exact fnSpecAt_ret1 rfl (io.hPrintU64 v out sc lu lt)
        | exact ops.hIsEmpty mapPtr entries m
        | exact io.hPrintBool b out sc lu lt
        | exact ops.hInsert mapPtr k v entries m netBudget lu sc
        | exact fnSpecAt_ret1 rfl (ops.hDrop mapPtr entries m netBudget lu sc)
        | exact ops.hWithCapacity mapPtr cap netBudget lu sc
        | exact ops.hLen mapPtr entries m
        | exact fnSpecAt_ret1 rfl (ops.hClear mapPtr entries m)
        | exact io.hPrintNone out sc lu lt
  · intro c hc hGot
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases hGot
  · intro c hc
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    have := io.hStdinStack
    have := io.hReadStack
    have := io.hDeallocStack
    have := io.hPrintU64Stack
    have := io.hPrintNoneStack
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [rustMainCalleeStack, rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert,
         Bool.false_eq_true, ↓reduceIte]; omega)
  · intro d hd
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
      (refine ⟨?_, ?_⟩
       · first | exact hStderrInstDef | rfl
       · dsimp [rustMainEnvCtx, X86.ObjLink.LinkPlacement.codeTargetBase,
           X86.ObjLink.LinkPlacement.targetBase, X86DataRefSite.effAddend]
         simp [BitVec.add_zero]
         try rfl)
  · intro d hd hGot
    simp only [rmCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, List.mem_cons, List.not_mem_nil,
      or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> cases hGot

private theorem ab0_align16_of_abPred {ab : AllocaId → BitVec 64}
    (hPred : rmCert.toMidFn.abPred ab) :
    (ab 0).toNat % 16 = 0 ∧ ab 0 ≠ 0#64 := by
  simp only [rmCert, X86AtomCert.toMidFn, X86AtomCert.abPred, certAllocaSize,
    rNvCsbrTBXTtLVdp_13hashbrown_cli4mainCert, rNvCsbrTBXTtLVdp_13hashbrown_cli4mainL1Fn,
    show (136 = 0) = False by decide] at hPred
  rcases hPred with hF | ⟨hAl, hNe⟩
  · exact hF.elim
  refine ⟨?_, hNe (Or.inl (by decide))⟩
  have h192 : (BitVec.ofNat 64 (184 + 8)).toNat = 192 := by decide
  rw [BitVec.toNat_add, h192] at hAl
  have hLt : (ab 0).toNat < 2 ^ 64 := (ab 0).isLt
  by_cases hOv : (ab 0).toNat + 192 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hOv] at hAl; omega
  · have hSub : ((ab 0).toNat + 192) % 2 ^ 64 = (ab 0).toNat + 192 - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hSub] at hAl; omega

/-! ## 2. Exit & Vec Teardown Blocks (`B07`, `B06`, `B05`, `B47`, `B45`) -/

private theorem rmBlk7_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {Rest : X86.SepProp} {vecCap stdinLen : Nat} {bufPtr codeVal : BitVec 64} {exitCode : BitVec 8}
    (hCodeEq : codeVal.truncate 8 = exitCode)
    (hPostB : ∀ v : BitVec 64, v.truncate 8 = exitCode →
      |==> (X86.ptsToUninit (ab 0) 136 ∗ Rest) ⊢ PostB [.int .w64 v]) :
    (rmVecHdrRes ab vecCap bufPtr stdinLen ∗ rmScratchFree ab ∗ (|==> Rest)) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 7 [.int .w64 codeVal] := by
  prog_steps_block
  have hTr : ((codeVal.truncate 32).zeroExtend 64).truncate 8 = exitCode := by
    rw [← hCodeEq]; bv_omega
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (rmVecHdrRes ab vecCap bufPtr stdinLen ∗ rmScratchFree ab) ∗ (|==> Rest)) ?_
  refine X86.Entails.trans (X86.sepConj_mono (rmReclaimAll ab vecCap bufPtr stdinLen) X86.Entails.rfl) ?_
  exact X86.Entails.trans (X86.bupd_sepConj _ _) (hPostB _ hTr)

private theorem rmBlk6_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {QBufExit : Nat → BitVec 64 → X86.SepProp} {QEnd Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap : Nat} {bufPtr codeVal : BitVec 64} {rcxAny : Val} {exitCode : BitVec 8}
    (hStdinLeCap : stdin.length ≤ vecCap) (hVecCap64 : vecCap < 2 ^ 64)
    (hCapPos : 0 < vecCap) (_hCodeEq : codeVal.truncate 8 = exitCode)
    (hDeallocCall : envCtx.calls 4 ccSysv6 (bupdPreV4Spec (ret1V4Spec (rustVecDeallocV4Spec bufPtr vecCap QBufExit QEnd))))
    (hBlk7 : (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 7 [.int .w64 codeVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
      rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
      rmScratchFree ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 6
        [rcxAny, .int .w64 codeVal, .int .w64 (BitVec.ofNat 64 vecCap)] := by
  dsimp only [rmVecHdrRes, rmVecBufRes, X86.ptsToU64]
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := bupdPreV4Spec (ret1V4Spec (rustVecDeallocV4Spec bufPtr vecCap QBufExit QEnd)))
    hDeallocCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ Rest) ?_ ?_
  · dsimp only [bupdPreV4Spec, ret1V4Spec, rustVecDeallocV4Spec, X86.ptsToU64]
    norm_rm
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, X86.ptsToU64]; sep_perm : _ ⊢
      ((X86.ptsTo bufPtr .full stdin ∗
        X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length)) ∗
        (|==> QBufExit vecCap bufPtr)) ∗
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ Rest)) ?_
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    refine X86.Entails.trans (bupd_pair (bupd_reclaim_vecBuf bufPtr stdin vecCap hStdinLeCap hVecCap64) X86.Entails.rfl) ?_
    refine X86.bupd_mono ?_
    exact X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hCapPos⟩ (by sep_perm)
  · intro retsD
    dsimp only [bupdPreV4Spec, ret1V4Spec, rustVecDeallocV4Spec]
    change ((⌜∃ v : BitVec 64, retsD = [.int .w64 v]⌝ ∗ QEnd) ∗ _) ⊢ _
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hRD⟩ => ?_
    subst hRD
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
    change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 7 [.int .w64 codeVal]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (QEnd ∗ Rest) ∗ (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (X86.bupd_intro _) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) hBlk7

private theorem rmBlk5_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {QBufExit : Nat → BitVec 64 → X86.SepProp} {QEnd Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap : Nat} {bufPtr codeVal : BitVec 64} {rcxAny : Val}
    (hStdinLeCap : stdin.length ≤ vecCap) (hVecCap64 : vecCap < 2 ^ 64)
    (hQBufZero : QBufExit 0 bufPtr ⊢ |==> QEnd)
    (hBlk7 : (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 7 [.int .w64 codeVal])
    (hBlk6 : ∀ rcx6 : Val, 0 < vecCap →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 6
        [rcx6, .int .w64 codeVal, .int .w64 (BitVec.ofNat 64 vecCap)]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
      rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
      rmScratchFree ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 5
        [rcxAny, .int .w64 codeVal] := by
  dsimp only [rmVecHdrRes, X86.ptsToU64]
  prog_steps_block
  by_cases hCap0 : vecCap = 0
  · subst hCap0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    have hStdin0 : stdin = [] := List.eq_nil_of_length_eq_zero (by omega)
    dsimp only [rmVecBufRes]
    simp only [hStdin0, List.length_nil, Nat.sub_zero, X86.ptsTo_nil, X86.ptsToUninit_zero, X86.emp_sepConj]
    have hEnd : (|==> QBufExit 0 bufPtr) ⊢ |==> QEnd :=
      X86.Entails.trans (X86.bupd_mono hQBufZero) (X86.bupd_idemp _)
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, X86.ptsToU64]; sep_perm : _ ⊢
      ((|==> QBufExit 0 bufPtr) ∗ Rest) ∗ (rmVecHdrRes ab 0 bufPtr 0 ∗ rmScratchFree ab)) ?_
    refine X86.Entails.trans (X86.sepConj_mono
      (X86.Entails.trans (X86.sepConj_mono hEnd X86.Entails.rfl) (X86.bupd_frame_r _ _)) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmVecHdrRes ab 0 bufPtr 0 ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) ?_
    simpa [hStdin0] using hBlk7
  · have hCapPos : 0 < vecCap := by omega
    have hNe0 : (BitVec.ofNat 64 vecCap == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hVecCap64] at this
      omega
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, X86.ptsToU64]; sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ Rest) (hBlk6 _ hCapPos)

private theorem rmBlk47_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {QBuf : Nat → BitVec 64 → X86.SepProp} {StderrRes : List (BitVec 8) → X86.SepProp}
    {Rest : X86.SepProp} {stdin : List (BitVec 8)} {vecCap : Nat}
    {bufPtr rcxAny stderrInst lineTooLongAddr : BitVec 64}
    (hSym8 : envCtx.symAddr 8 = stderrInst)
    (hSym23 : envCtx.symAddr 23 = lineTooLongAddr)
    (hStderrCall : envCtx.calls 10 ccSysv6
      (stderrWriteAllV4Spec (ab 0 + 0x40#64) lineTooLongAddr 21#64
        (X86.ptsToU64 (ab 0 + 0x40#64) .full stderrInst ∗ StderrRes [])
        (fun ret => ⌜ret = 0#64⌝ ∗ X86.ptsToU64 (ab 0 + 0x40#64) .full stderrInst ∗
          StderrRes ([] ++ AsmCore.Process.bytesOfString "error: line too long\n"))))
    (hBlk5 : ∀ (rcx5 : Val) (code5 : BitVec 64), code5.truncate 8 = 1#8 →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ StderrRes (AsmCore.Process.bytesOfString "error: line too long\n") ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 5
        [rcx5, .int .w64 code5]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      rmScratchFreePre ab ∗ StderrRes [] ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 47 [.int .w64 rcxAny] := by
  dsimp only [rmScratchFreePre]
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0 + 0x40#64) 8) ∗ _)
    (wpOps_store_bupd_head (w := .w64) (a := ab 0 + 0x40#64) (by norm_rm) X86.Entails.rfl ?_)
  conv => lhs; dsimp only [x86V4Arch, x86V4ArchWith, envGet, Val.encodeLE, Val.as64, Val.asInt]; simp only [List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hSym8]
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := stderrWriteAllV4Spec (ab 0 + 0x40#64) lineTooLongAddr 21#64
      (X86.ptsToU64 (ab 0 + 0x40#64) .full stderrInst ∗ StderrRes [])
      (fun ret => ⌜ret = 0#64⌝ ∗ X86.ptsToU64 (ab 0 + 0x40#64) .full stderrInst ∗
        StderrRes ([] ++ AsmCore.Process.bytesOfString "error: line too long\n")))
    hStderrCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
      (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗ (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗ Rest) ?_ ?_
  · dsimp only [stderrWriteAllV4Spec, X86.ptsToU64, Val.encodeLE, Val.asInt]
    norm_rm
    rw [hSym23]
    change _ ⊢ (_ ∗ _)
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, rfl, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsW
    dsimp only [stderrWriteAllV4Spec]
    change ((∃ₛ ret : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun retW => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜retsW = [.int .w64 retW]⌝ ∗ ⌜retW = 0#64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRW => ?_
    refine X86.pure_sepConj_elim_left fun hRet0 => ?_
    subst hRW; subst hRet0
    prog_steps_block; prog_steps_block
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (ab 0 + 0x40#64) .full stderrInst ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 _ _) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by dsimp only [rmScratchFreePre]; sep_perm : _ ⊢
      rmScratchFreePre ab ∗
        (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
          StderrRes (AsmCore.Process.bytesOfString "error: line too long\n") ∗ Rest)) ?_
    refine X86.Entails.trans (X86.sepConj_mono (rmPreToFree ab) X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ StderrRes (AsmCore.Process.bytesOfString "error: line too long\n") ∗ Rest) ?_
    dsimp only [evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt]
    refine hBlk5 _ _ ?_
    rw [bvInsertBits_0_8_truncate]; rfl

private theorem rmBlk45_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBufPool QBufExit : Nat → BitVec 64 → X86.SepProp} {QEnd Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap netBudget : Nat} {sc : Bool} {bufPtr : BitVec 64}
    {rcxAny rdxAny : Val} {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true)
    (hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true)
    (hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true)
    (hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true)
    (hAb0Ne : ab 0 ≠ 0#64) (hMap0Al8 : (ab 0).toNat % 8 = 0) (hMap0Bd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hStdinLeCap : stdin.length ≤ vecCap) (hVecCap64 : vecCap < 2 ^ 64)
    (hLiveLe : M.liveCost entries ≤ netBudget)
    (hPoolToExit : (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 sc) ⊢ |==> QBufExit vecCap bufPtr)
    (hQBufZero : QBufExit 0 bufPtr ⊢ |==> QEnd)
    (hDropCall : envCtx.calls 17 ccSysv6
      (ret1V4Spec (hbDropV4Spec M (ab 0) entries m netBudget (M.liveCost entries) sc)))
    (hBlk7 : (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 7 [.int .w64 0#64])
    (hBlk6 : ∀ rcx6 : Val, 0 < vecCap →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 6
        [rcx6, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 vecCap)]) :
    (rmLoopFrame ab QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 45 [rcxAny, rdxAny] := by
  refine X86.Entails.trans (by sep_perm : _ ⊢
    U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
    (rmLoopFrame ab QBufPool vecCap bufPtr stdin ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest)) ?_
  dsimp only [U64MapOwn]
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hMap => ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, _, _, hInvM, hRefM⟩ => ?_
  rw [rawMapHdrOwn_eq_two16 (ab 0 + 0x40#64) hMap]
  dsimp only [rmLoopFrame]
  have hA50 : ab 0 + 0x40#64 + 0x10#64 = ab 0 + 0x50#64 := by bv_omega
  rw [hA50]
  prog_enter
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          hAl40]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗ _) ?_
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0 + 0x40#64) (dq := .full)
    (bs := AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) (off := 0)
    (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  change (X86.ptsTo (ab 0 + 0x40#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          hAl50]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗ _) ?_
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0 + 0x50#64) (dq := .full)
    (bs := AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) (off := 0)
    (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  change (X86.ptsTo (ab 0 + 0x50#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
          hAl10]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗ _)
    (wpOps_store_bupd_head (w := .w128) (a := ab 0 + 0x10#64) (by norm_rm) X86.Entails.rfl ?_)
  change (X86.ptsTo (ab 0 + 0x10#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by norm_rm; simpa [Val.asBool_bool, BitVec.add_zero] using hAl0) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0) 16) ∗ _)
    (wpOps_store_bupd_head (w := .w128) (a := ab 0) (by norm_rm) X86.Entails.rfl ?_)
  change (X86.ptsTo (ab 0) .full _ ∗ _) ⊢ _
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  simp only [Val.encodeLE, Val.decodeLE, MemW.bytes, List.drop_zero,
    show (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask).take 16 =
      AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask by rfl,
    show (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items).take 16 =
      AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items by rfl,
    envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Val.as128, leBytes128_eq_leBytes64_append]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    (X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
     X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items)) ∗ _) ?_
  rw [← hA50]
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_rawMapHdrOwn16 (ab 0 + 0x40#64) hMap) X86.Entails.rfl) ?_
  have hPack0 :
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
       X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
       TableBackingOwn M.Block hMap entries) ⊢
      U64MapOwn M.Block (ab 0) entries m := by
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ hMap)
    rw [rawMapHdrOwn_eq_two16 (ab 0) hMap]
    exact X86.pure_sepConj_intro_left ⟨hAb0Ne, hMap0Al8, hMap0Bd, hInvM, hRefM⟩ (by sep_perm)
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := ret1V4Spec (hbDropV4Spec M (ab 0) entries m netBudget (M.liveCost entries) sc)) hDropCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBufPool vecCap bufPtr stdin ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
      (|==> X86.ptsToUninit (ab 0 + 0x40#64) 32) ∗ (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗ Rest) ?_ ?_
  · dsimp only [ret1V4Spec, hbDropV4Spec]
    norm_rm
    change _ ⊢ (_ ∗ _)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
        X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
        TableBackingOwn M.Block hMap entries) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc) ∗ _) ?_
    refine X86.sepConj_mono ?_ (by sep_perm)
    exact X86.pure_sepConj_intro_left ⟨trivial, Nat.le_refl _, hLiveLe⟩
      (X86.sepConj_mono hPack0 X86.Entails.rfl)
  · intro retsDr
    dsimp only [ret1V4Spec, hbDropV4Spec]
    rw [Nat.sub_self]
    change ((⌜∃ v : BitVec 64, retsDr = [.int .w64 v]⌝ ∗ X86.ptsToUninit (ab 0) 32 ∗
      M.Pool netBudget 0 0 sc) ∗ _) ⊢ _
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hRDr⟩ => ?_
    subst hRDr
    rw [ptsToUninit_32_split16 (ab 0)]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0) 16 ∗ X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono
      (X86.sepConj_mono (X86.bupd_intro _) (X86.bupd_intro _)) X86.Entails.rfl) ?_
    dsimp only [rmVecHdrRes, rmVecBufRes, X86.ptsToU64]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 sc) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono hPoolToExit X86.Entails.rfl) ?_
    prog_steps_block
    by_cases hCap0 : vecCap = 0
    · subst hCap0
      rw [ite_eq_right (by decide)]
      prog_steps_block
      have hStdin0 : stdin = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [hStdin0, List.length_nil, Nat.sub_zero, X86.ptsTo_nil,
        X86.ptsToUninit_zero, X86.emp_sepConj]
      have hEnd : (|==> QBufExit 0 bufPtr) ⊢ |==> QEnd :=
        X86.Entails.trans (X86.bupd_mono hQBufZero) (X86.bupd_idemp _)
      refine X86.Entails.trans (by sep_perm : _ ⊢ ((|==> QBufExit 0 bufPtr) ∗ Rest) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono
        (X86.Entails.trans (X86.sepConj_mono hEnd X86.Entails.rfl) (X86.bupd_frame_r _ _)) X86.Entails.rfl) ?_
      refine X86.Entails.trans (by dsimp only [rmVecHdrRes, rmScratchFree, X86.ptsToU64]; sep_perm : _ ⊢
        rmVecHdrRes ab 0 bufPtr 0 ∗ rmScratchFree ab ∗ (|==> (QEnd ∗ Rest))) ?_
      rw [hStdin0] at hBlk7
      exact hBlk7
    · have hCapPos : 0 < vecCap := by omega
      have hNe0 : (BitVec.ofNat 64 vecCap == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr fun h => ?_
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hVecCap64] at this
        omega
      rw [ite_eq_left (by dsimp only [L2.cmpPredInvert, evalCmpPred, bne]; rw [hNe0]; rfl)]
      refine X86.Entails.trans (by dsimp only [rmVecHdrRes, rmVecBufRes, rmScratchFree, X86.ptsToU64]; sep_perm : _ ⊢
        rmVecHdrRes ab vecCap bufPtr stdin.length ∗
          rmVecBufRes (fun vc bp => |==> QBufExit vc bp) vecCap bufPtr stdin ∗
          rmScratchFree ab ∗ Rest) (hBlk6 _ hCapPos)

/-! ## 3. Switch Arm Proofs (`B31`, `B40`, `B36`, `B21`, `B35`, `B41`, `B42`, `B38`, `B43`) -/

private theorem rmArmNone_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {QBuf : Nat → BitVec 64 → X86.SepProp} {StderrRes : List (BitVec 8) → X86.SepProp}
    {Rest : X86.SepProp} {stdin : List (BitVec 8)} {vecCap : Nat}
    {bufPtr stderrInst invalidCmdAddr : BitVec 64} {err : List (BitVec 8)}
    {doneVal remLenVal remPtrVal : BitVec 64}
    (hSym8 : envCtx.symAddr 8 = stderrInst)
    (hSym9 : envCtx.symAddr 9 = invalidCmdAddr)
    (hStderrCall : envCtx.calls 10 ccSysv6
      (stderrWriteAllV4Spec (ab 0 + 0x80#64) invalidCmdAddr 23#64
        (X86.ptsToU64 (ab 0 + 0x80#64) .full stderrInst ∗ StderrRes err)
        (fun ret => ⌜ret = 0#64⌝ ∗ X86.ptsToU64 (ab 0 + 0x80#64) .full stderrInst ∗
          StderrRes (err ++ AsmCore.Process.bytesOfString "error: invalid command\n"))))
    (hCont22 : ∀ rcx22 rdx22,
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        StderrRes (err ++ AsmCore.Process.bytesOfString "error: invalid command\n") ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ StderrRes err ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 31
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  dsimp only [rmLoopFrame]
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗ _)
    (wpOps_store_bupd_head (w := .w64) (a := ab 0 + 0x80#64) (by norm_rm) X86.Entails.rfl ?_)
  conv => lhs; dsimp only [x86V4Arch, x86V4ArchWith, envGet, Val.encodeLE, Val.as64, Val.asInt]; simp only [List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hSym8]
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := stderrWriteAllV4Spec (ab 0 + 0x80#64) invalidCmdAddr 23#64
      (X86.ptsToU64 (ab 0 + 0x80#64) .full stderrInst ∗ StderrRes err)
      (fun ret => ⌜ret = 0#64⌝ ∗ X86.ptsToU64 (ab 0 + 0x80#64) .full stderrInst ∗
        StderrRes (err ++ AsmCore.Process.bytesOfString "error: invalid command\n")))
    hStderrCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
      (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗ (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ Rest) ?_ ?_
  · dsimp only [stderrWriteAllV4Spec, X86.ptsToU64, Val.encodeLE, Val.asInt]
    norm_rm
    rw [hSym9]
    change _ ⊢ (_ ∗ _)
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, rfl, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsW
    dsimp only [stderrWriteAllV4Spec]
    change ((∃ₛ ret : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun retW => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜retsW = [.int .w64 retW]⌝ ∗ ⌜retW = 0#64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRW => ?_
    refine X86.pure_sepConj_elim_left fun hRet0 => ?_
    subst hRW; subst hRet0
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToU64 (ab 0 + 0x80#64) .full stderrInst ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 _ _) X86.Entails.rfl) ?_
    prog_steps_block 4; prog_term
    refine X86.Entails.trans (by dsimp only [rmLoopFrame]; sep_perm : _ ⊢
      rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        StderrRes (err ++ AsmCore.Process.bytesOfString "error: invalid command\n") ∗ Rest) (hCont22 _ _)

private theorem rmArmInsert_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap netBudget L : Nat} {sc : Bool}
    {bufPtr k v doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hBudOk : HashbrownPoolBudgetOk M netBudget L)
    (hLiveLe : M.liveCost entries ≤ netBudget)
    (hWeight : Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ L + 1)
    (hInsertCall : envCtx.calls 16 ccSysv6Ret2
      (hbInsertV4Spec M (ab 0 + 0x40#64) k v entries m netBudget (M.liveCost entries) sc))
    (hCont22 : ∀ rcx22 rdx22 entries',
      entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted →
      M.liveCost entries' ≤ netBudget →
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' (CaseStudies.Hashbrown.cliMapInsert k v m) ∗
        M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.insert k v)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 40
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  have hA68 : ab 0 + 0x60#64 + 8#64 = ab 0 + 0x68#64 := by bv_omega
  have hA70 : ab 0 + 0x60#64 + 16#64 = ab 0 + 0x70#64 := by bv_omega
  dsimp only [cliCmdSretOwn, X86.ptsToU64]
  rw [hA68, hA70]
  prog_steps_block
  refine X86.Entails.trans (by
    dsimp only [cliCmdSretOwn, X86.ptsToU64]; rw [hA68, hA70]; sep_perm : _ ⊢
    cliCmdSretOwn (ab 0 + 0x60#64) (some (.insert k v)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some (.insert k v))) X86.Entails.rfl) ?_
  have hMapFacts : U64MapOwn M.Block (ab 0 + 0x40#64) entries m ⊢
      ⌜∃ gr it, SwissTableInv16 entries gr it ∧ Pure.RefinesAssocMap entries m⌝ ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m := by
    dsimp only [U64MapOwn]
    refine X86.sepExists_elim fun hM => ?_
    refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, hInv, hRef⟩ => ?_
    refine X86.pure_sepConj_intro_left ⟨hM.growthLeft.toNat, hM.items.toNat, hInv, hRef⟩ ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ hM)
    exact X86.pure_sepConj_intro_left ⟨h1, h2, h3, hInv, hRef⟩ X86.Entails.rfl
  refine X86.Entails.trans (by sep_perm : _ ⊢ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono hMapFacts X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, _, hInvM, hRefM⟩ => ?_
  have hInsOk := insertBudgetOk16_of_weightInv hBudOk hInvM hRefM hLiveLe hWeight
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbInsertV4Spec M (ab 0 + 0x40#64) k v entries m netBudget (M.liveCost entries) sc)
    hInsertCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ Rest) ?_ ?_
  · dsimp only [hbInsertV4Spec, rmLoopFrame]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, trivial, trivial, hInsOk⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsI
    dsimp only [hbInsertV4Spec]
    change ((∃ₛ tag prev : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun tag => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun prev => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun entries' => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRI, hDelLe, hLiveLe', _⟩ => ?_
    subst hRI
    rw [Nat.sub_self, Nat.zero_add] at hLiveLe' ⊢
    prog_steps_block 1; prog_term
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' (CaseStudies.Hashbrown.cliMapInsert k v m) ∗
        M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc ∗ Rest)
      (hCont22 _ _ entries' hDelLe hLiveLe')

private theorem rmArmGet_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp}
    {StdoutRes : Bool → List (BitVec 8) → X86.SepProp} {Rest : X86.SepProp}
    {stdin out : List (BitVec 8)} {vecCap netBudget printU64StackNeed : Nat} {sc : Bool}
    {tls : Option (BitVec 64)}
    {bufPtr k noneStrAddr doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hSym21 : envCtx.symAddr 21 = noneStrAddr)
    (hGetCall : envCtx.calls 12 ccSysv6Ret2 (hbGetV4Spec M.Block (ab 0 + 0x40#64) k entries m))
    (hPrintNoneCall : envCtx.calls 22 ccSysv6
      (rustPrintLitV4Spec noneStrAddr (AsmCore.Process.bytesOfString "none\n")
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ AsmCore.Process.bytesOfString "none\n") ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)))
    (hPrintU64Call : ∀ v, envCtx.calls 13 ccSysv6
      (ret1V4Spec (printU64FnSpec v
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)
        printU64StackNeed tls).spec))
    (hCont22 : ∀ rcx22 rdx22,
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
        StdoutRes false (out ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m)) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.get k)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 36
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  have hA68 : ab 0 + 0x60#64 + 8#64 = ab 0 + 0x68#64 := by bv_omega
  dsimp only [cliCmdSretOwn, X86.ptsToU64]
  rw [hA68]
  prog_steps_block
  refine X86.Entails.trans (by
    dsimp only [cliCmdSretOwn, X86.ptsToU64]; rw [hA68]; sep_perm : _ ⊢
    cliCmdSretOwn (ab 0 + 0x60#64) (some (.get k)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some (.get k))) X86.Entails.rfl) ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbGetV4Spec M.Block (ab 0 + 0x40#64) k entries m) hGetCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ?_ ?_
  · dsimp only [hbGetV4Spec, rmLoopFrame]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsG
    dsimp only [hbGetV4Spec]
    change ((∃ₛ tag val : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun tag => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun val => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRG, hMatch⟩ => ?_
    subst hRG
    prog_steps_block
    rw [assocLookup_eq_core] at hMatch
    cases hLk : CaseStudies.Hashbrown.cliMapLookup k m with
    | none =>
      rw [hLk] at hMatch
      subst hMatch
      rw [ite_eq_left (by decide)]
      prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := rustPrintLitV4Spec noneStrAddr (AsmCore.Process.bytesOfString "none\n")
          (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
          (StdoutRes false (out ++ AsmCore.Process.bytesOfString "none\n") ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false))
        hPrintNoneCall
        (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ?_ ?_
      · dsimp only [rustPrintLitV4Spec]
        norm_rm
        rw [hSym21]
        refine X86.Entails.trans ?_ (X86.sepConj_mono
          (X86.pure_sepConj_intro_left ⟨rfl, by decide⟩ X86.Entails.rfl) X86.Entails.rfl)
        sep_perm
      · intro retsPr
        dsimp only [rustPrintLitV4Spec]
        change ((⌜∃ v, retsPr = [v]⌝ ∗ StdoutRes false _ ∗ M.Pool _ _ _ false) ∗ _) ⊢ _
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨_, hvPr⟩ => ?_
        subst hvPr
        prog_steps_block 3; prog_term
        have hOut : out ++ AsmCore.Process.bytesOfString "none\n" =
            out ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m) := by
          simp [hLk, CaseStudies.Hashbrown.formatGetResult]
        rw [hOut]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            StdoutRes false (out ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m)) ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest)
          (hCont22 _ _)
    | some vFound =>
      rw [hLk] at hMatch
      rcases hMatch with ⟨hTag1, hValEq⟩
      subst hTag1; rw [hValEq]
      rw [ite_eq_right (by decide)]
      prog_steps_block
      refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
        (spec := ret1V4Spec (printU64FnSpec vFound
          (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
          (StdoutRes false (out ++ AsmCore.formatDecimalNat vFound.toNat ++ [0x0a#8]) ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)
          printU64StackNeed tls).spec)
        (hPrintU64Call vFound)
        (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ?_ ?_
      · dsimp only [ret1V4Spec, printU64FnSpec]
        norm_rm
        refine X86.Entails.trans ?_ (X86.sepConj_mono
          (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) X86.Entails.rfl)
        sep_perm
      · intro retsPr
        dsimp only [ret1V4Spec, printU64FnSpec]
        change ((⌜∃ v : BitVec 64, retsPr = [.int .w64 v]⌝ ∗ StdoutRes false _ ∗ M.Pool _ _ _ false) ∗ _) ⊢ _
        refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
        refine X86.pure_sepConj_elim_left fun ⟨_, hvPr⟩ => ?_
        subst hvPr
        repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22 _
        have hOut : out ++ AsmCore.formatDecimalNat vFound.toNat ++ [0x0a#8] =
            out ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m) := by
          simp only [hLk, CaseStudies.Hashbrown.formatGetResult, List.append_assoc]; rfl
        rw [hOut]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            StdoutRes false (out ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m)) ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest)
          (hCont22 _ _)

private theorem rmArmRemove_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap : Nat}
    {bufPtr k doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hRemoveCall : envCtx.calls 6 ccSysv6Ret2 (hbRemoveV4Spec M.Block (ab 0 + 0x40#64) k entries m))
    (hCont22 : ∀ rcx22 rdx22 entries',
      (m.map Prod.fst).Nodup →
      entries'.length = entries.length →
      entries'.countP Pure.BucketEntry.isDeleted ≤
        entries.countP Pure.BucketEntry.isDeleted + (if (Pure.assocLookup k m).isSome then 1 else 0) →
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' (CaseStudies.Hashbrown.cliMapErase k m) ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.remove k)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 21
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  have hMapNd : U64MapOwn M.Block (ab 0 + 0x40#64) entries m ⊢
      ⌜(m.map Prod.fst).Nodup⌝ ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m := by
    dsimp only [U64MapOwn]
    refine X86.sepExists_elim fun hM => ?_
    refine X86.pure_sepConj_elim_left fun ⟨h1, h2, h3, hInv, hRef⟩ => ?_
    refine X86.pure_sepConj_intro_left hRef.1 ?_
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ hM)
    exact X86.pure_sepConj_intro_left ⟨h1, h2, h3, hInv, hRef⟩ X86.Entails.rfl
  refine X86.Entails.trans (by sep_perm : _ ⊢ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono hMapNd X86.Entails.rfl) ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hNd => ?_
  have hA68 : ab 0 + 0x60#64 + 8#64 = ab 0 + 0x68#64 := by bv_omega
  dsimp only [cliCmdSretOwn, X86.ptsToU64]
  rw [hA68]
  prog_steps_block
  refine X86.Entails.trans (by
    dsimp only [cliCmdSretOwn, X86.ptsToU64]; rw [hA68]; sep_perm : _ ⊢
    cliCmdSretOwn (ab 0 + 0x60#64) (some (.remove k)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some (.remove k))) X86.Entails.rfl) ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbRemoveV4Spec M.Block (ab 0 + 0x40#64) k entries m) hRemoveCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ Rest) ?_ ?_
  · dsimp only [hbRemoveV4Spec, rmLoopFrame]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsRm
    dsimp only [hbRemoveV4Spec]
    change ((∃ₛ tag val : BitVec 64, ∃ₛ entries' : List Pure.BucketEntry, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun tag => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun val => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun entries' => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRRm, hLenEq, hDelLe, _⟩ => ?_
    subst hRRm
    prog_steps_block 1; prog_term
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' (CaseStudies.Hashbrown.cliMapErase k m) ∗ Rest)
      (hCont22 _ _ entries' hNd hLenEq hDelLe)

private theorem rmArmContains_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp}
    {StdoutRes : Bool → List (BitVec 8) → X86.SepProp} {Rest : X86.SepProp}
    {stdin out : List (BitVec 8)} {vecCap netBudget : Nat} {sc : Bool}
    {bufPtr k doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hContainsCall : envCtx.calls 11 ccSysv6 (hbContainsKeyV4Spec M.Block (ab 0 + 0x40#64) k entries m))
    (hPrintBoolCall : ∀ b, envCtx.calls 15 ccSysv6
      (cliPrintBoolV4Spec b
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ formatBoolOut b) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)))
    (hCont22 : ∀ rcx22 rdx22,
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
        StdoutRes false (out ++ CaseStudies.Hashbrown.formatBoolResult (CaseStudies.Hashbrown.cliMapLookup k m).isSome) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.contains k)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 35
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  have hA68 : ab 0 + 0x60#64 + 8#64 = ab 0 + 0x68#64 := by bv_omega
  dsimp only [cliCmdSretOwn, X86.ptsToU64]
  rw [hA68]
  prog_steps_block
  refine X86.Entails.trans (by
    dsimp only [cliCmdSretOwn, X86.ptsToU64]; rw [hA68]; sep_perm : _ ⊢
    cliCmdSretOwn (ab 0 + 0x60#64) (some (.contains k)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some (.contains k))) X86.Entails.rfl) ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbContainsKeyV4Spec M.Block (ab 0 + 0x40#64) k entries m) hContainsCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ?_ ?_
  · dsimp only [hbContainsKeyV4Spec, rmLoopFrame]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsC
    dsimp only [hbContainsKeyV4Spec]
    change ((∃ₛ r : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rC => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRC, hTrC⟩ => ?_
    subst hRC
    prog_steps_block
    let bRes := (CaseStudies.Hashbrown.cliMapLookup k m).isSome
    have hTr32 : (BitVec.zeroExtend 64 (BitVec.truncate 8 rC)).truncate 32 =
        (if bRes then 1#32 else 0#32) := by
      rw [hTrC, assocLookup_eq_core]
      have hBool : ∀ b : Bool, BitVec.truncate 32 (BitVec.zeroExtend 64 (if b = true then 1#8 else 0#8)) =
          if b = true then 1#32 else 0#32 := by intro b; cases b <;> decide
      exact hBool bRes
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      (spec := cliPrintBoolV4Spec bRes
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ formatBoolOut bRes) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false))
      (hPrintBoolCall bRes)
      (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ?_ ?_
    · dsimp only [cliPrintBoolV4Spec]
      norm_rm
      refine X86.Entails.trans ?_ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left hTr32 X86.Entails.rfl) X86.Entails.rfl)
      sep_perm
    · intro retsPb
      dsimp only [cliPrintBoolV4Spec]
      change ((⌜∃ v, retsPb = [v]⌝ ∗ StdoutRes false _ ∗ M.Pool _ _ _ false) ∗ _) ⊢ _
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, hvPb⟩ => ?_
      subst hvPb
      prog_steps_block 3; prog_term
      have hFmt : formatBoolOut bRes = CaseStudies.Hashbrown.formatBoolResult bRes := rfl
      rw [hFmt]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          StdoutRes false (out ++ CaseStudies.Hashbrown.formatBoolResult bRes) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) (hCont22 _ _)

private theorem rmArmWithCap_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap netBudget : Nat} {sc : Bool}
    {bufPtr cap doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true)
    (hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true)
    (hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true)
    (hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true)
    (hAb0Ne : ab 0 ≠ 0#64) (hMap0Al8 : (ab 0).toNat % 8 = 0) (hMap0Bd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hMap40Ne : ab 0 + 0x40#64 ≠ 0#64) (hMap40Al8 : (ab 0 + 0x40#64).toNat % 8 = 0)
    (hMap40Bd : (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (hLiveLe : M.liveCost entries ≤ netBudget)
    (hCapLe : cap.toNat ≤ CaseStudies.Hashbrown.MaxWithCapacity)
    (hCapBud : M.liveCost (List.replicate (capacityToBuckets cap.toNat) Pure.BucketEntry.empty) ≤ netBudget)
    (hDropCall : envCtx.calls 17 ccSysv6
      (ret1V4Spec (hbDropV4Spec M (ab 0) entries m netBudget (M.liveCost entries) sc)))
    (hWithCapCall : envCtx.calls 18 ccSysv6 (hbWithCapacityV4Spec M (ab 0) cap netBudget 0 sc))
    (hCont22 : ∀ rcx22 rdx22,
      let entries' := List.replicate (capacityToBuckets cap.toNat) Pure.BucketEntry.empty
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' [] ∗
        M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.withCapacity cap)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 41
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  have hA68 : ab 0 + 0x60#64 + 8#64 = ab 0 + 0x68#64 := by bv_omega
  have hA50 : ab 0 + 0x40#64 + 0x10#64 = ab 0 + 0x50#64 := by bv_omega
  refine X86.Entails.trans (by sep_perm : _ ⊢ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ _) ?_
  dsimp only [U64MapOwn]
  rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hMap => ?_
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun ⟨_, _, _, hInvM, hRefM⟩ => ?_
  rw [rawMapHdrOwn_eq_two16 (ab 0 + 0x40#64) hMap, hA50]
  dsimp only [cliCmdSretOwn, X86.ptsToU64]
  rw [hA68]
  prog_enter
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x68#64) .full (AsmCore.leBytes64 cap) ∗ _) ?_
  prog_steps_block
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ _)
    (wpOps_store_bupd_head (w := .w64) (a := ab 0 + 0x78#64) (by norm_rm) X86.Entails.rfl ?_)
  change (X86.ptsTo (ab 0 + 0x78#64) .full (Val.encodeLE .w64 (.int .w64 cap)) ∗ _) ⊢ _
  repeat prog_pure
  refine X86.Entails.trans (by
    dsimp only [cliCmdSretOwn, X86.ptsToU64]; rw [hA68]; sep_perm : _ ⊢
    cliCmdSretOwn (ab 0 + 0x60#64) (some (.withCapacity cap)) ∗ _) ?_
  refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some (.withCapacity cap))) X86.Entails.rfl) ?_
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAl40]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗ _) ?_
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0 + 0x40#64) (dq := .full)
    (bs := AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) (off := 0)
    (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  change (X86.ptsTo (ab 0 + 0x40#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAl50]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢
    X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗ _) ?_
  refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0 + 0x50#64) (dq := .full)
    (bs := AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) (off := 0)
    (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
  change (X86.ptsTo (ab 0 + 0x50#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAl10]) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗ _)
    (wpOps_store_bupd_head (w := .w128) (a := ab 0 + 0x10#64) (by norm_rm) X86.Entails.rfl ?_)
  change (X86.ptsTo (ab 0 + 0x10#64) .full _ ∗ _) ⊢ _
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
    (by norm_rm; simpa [Val.asBool_bool, BitVec.add_zero] using hAl0) ?_
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> X86.ptsToUninit (ab 0) 16) ∗ _)
    (wpOps_store_bupd_head (w := .w128) (a := ab 0) (by norm_rm) X86.Entails.rfl ?_)
  change (X86.ptsTo (ab 0) .full _ ∗ _) ⊢ _
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  simp only [Val.encodeLE, Val.decodeLE, MemW.bytes, List.drop_zero,
    show (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask).take 16 =
      AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask by rfl,
    show (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items).take 16 =
      AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items by rfl,
    envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Val.as128, leBytes128_eq_leBytes64_append]
  have hPack0 :
      (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
       X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
       TableBackingOwn M.Block hMap entries) ⊢
      U64MapOwn M.Block (ab 0) entries m := by
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ hMap)
    rw [rawMapHdrOwn_eq_two16 (ab 0) hMap]
    exact X86.pure_sepConj_intro_left ⟨hAb0Ne, hMap0Al8, hMap0Bd, hInvM, hRefM⟩ (by sep_perm)
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := ret1V4Spec (hbDropV4Spec M (ab 0) entries m netBudget (M.liveCost entries) sc)) hDropCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
      X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
      X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
      X86.ptsTo (ab 0 + 0x78#64) .full (Val.encodeLE .w64 (.int .w64 cap)) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗ Rest) ?_ ?_
  · dsimp only [ret1V4Spec, hbDropV4Spec]
    norm_rm
    change _ ⊢ (_ ∗ _)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
        X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
        TableBackingOwn M.Block hMap entries) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc) ∗ _) ?_
    refine X86.sepConj_mono ?_ (by sep_perm)
    exact X86.pure_sepConj_intro_left ⟨trivial, Nat.le_refl _, hLiveLe⟩
      (X86.sepConj_mono hPack0 X86.Entails.rfl)
  · intro retsDr
    dsimp only [ret1V4Spec, hbDropV4Spec]
    rw [Nat.sub_self]
    change ((⌜∃ v : BitVec 64, retsDr = [.int .w64 v]⌝ ∗ X86.ptsToUninit (ab 0) 32 ∗
      M.Pool netBudget 0 0 sc) ∗ _) ⊢ _
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hRDr⟩ => ?_
    subst hRDr
    conv => lhs; dsimp only [Val.encodeLE, Val.as64, Val.asInt]
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x78#64) .full (AsmCore.leBytes64 cap) ∗ _) ?_
    prog_steps_block
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x78#64) .full (AsmCore.leBytes64 cap) ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 (ab 0 + 0x78#64) cap) X86.Entails.rfl) ?_
    have hCap7 : cap.toNat ≤ 7 * 2 ^ 27 := by
      dsimp only [CaseStudies.Hashbrown.MaxWithCapacity] at hCapLe; omega
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      (spec := hbWithCapacityV4Spec M (ab 0) cap netBudget 0 sc) hWithCapCall
      (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
        X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗
        X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗
        (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
        (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗ Rest) ?_ ?_
    · dsimp only [hbWithCapacityV4Spec]
      norm_rm
      change _ ⊢ (_ ∗ _)
      refine X86.Entails.trans ?_ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left ⟨trivial, trivial, hAb0Ne, hMap0Al8, hMap0Bd, hCap7,
          by simpa [Nat.zero_add] using hCapBud⟩ X86.Entails.rfl)
        X86.Entails.rfl)
      sep_perm
    · intro retsWC
      dsimp only [hbWithCapacityV4Spec]
      let entries' := List.replicate (capacityToBuckets cap.toNat) Pure.BucketEntry.empty
      rw [Nat.zero_add]
      change ((⌜retsWC = [.int .w64 (ab 0)]⌝ ∗ U64MapOwn M.Block (ab 0) entries' [] ∗
        M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc) ∗ _) ⊢ _
      refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜retsWC = [.int .w64 (ab 0)]⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun hRWC => ?_
      subst hRWC
      refine X86.Entails.trans (by sep_perm : _ ⊢ U64MapOwn M.Block (ab 0) entries' [] ∗ _) ?_
      dsimp only [U64MapOwn]
      rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun hNew => ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        ⌜ab 0 ≠ 0#64 ∧ (ab 0).toNat % 8 = 0 ∧ (ab 0).toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv16 entries' hNew.growthLeft.toNat hNew.items.toNat ∧
          Pure.RefinesAssocMap entries' []⌝ ∗ _) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, _, _, hInvN, hRefN⟩ => ?_
      rw [rawMapHdrOwn_eq_two16 (ab 0) hNew]
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) ∗ _) ?_
      refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0) (dq := .full)
        (bs := AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) (off := 0)
        (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
      change (X86.ptsTo (ab 0) .full _ ∗ _) ⊢ _
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items) ∗ _) ?_
      refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w128) (base := ab 0 + 0x10#64) (dq := .full)
        (bs := AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items) (off := 0)
        (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
      change (X86.ptsTo (ab 0 + 0x10#64) .full _ ∗ _) ⊢ _
      repeat prog_pure
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAl50]) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items) ∗ _)
        (wpOps_store_bupd_head (w := .w128) (a := ab 0 + 0x50#64) (by norm_rm)
          (by simpa [List.length_append, AsmCore.leBytes64, MemW.bytes] using
            X86.ptsTo_to_uninit (ab 0 + 0x50#64) (AsmCore.leBytes64 hMap.growthLeft ++ AsmCore.leBytes64 hMap.items)) ?_)
      change (X86.ptsTo (ab 0 + 0x50#64) .full _ ∗ _) ⊢ _
      repeat prog_pure
      refine ProofLib.V4.Tactics.wpOps_assert_erased (A := x86V4Arch)
        (by simp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, hAl40]) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask) ∗ _)
        (wpOps_store_bupd_head (w := .w128) (a := ab 0 + 0x40#64) (by norm_rm)
          (by simpa [List.length_append, AsmCore.leBytes64, MemW.bytes] using
            X86.ptsTo_to_uninit (ab 0 + 0x40#64) (AsmCore.leBytes64 hMap.ctrl ++ AsmCore.leBytes64 hMap.bucketMask)) ?_)
      change (X86.ptsTo (ab 0 + 0x40#64) .full _ ∗ _) ⊢ _
      prog_steps_block 3; prog_term
      simp only [Val.encodeLE, Val.decodeLE, MemW.bytes, List.drop_zero,
        show (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask).take 16 =
          AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask by rfl,
        show (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items).take 16 =
          AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items by rfl,
        List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        Val.as128, leBytes128_eq_leBytes64_append]
      have hRec0 : X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) ⊢
          |==> X86.ptsToUninit (ab 0) 16 := by
        simpa [List.length_append, AsmCore.leBytes64] using
          X86.ptsTo_to_uninit (ab 0) (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask)
      have hRec10 : X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items) ⊢
          |==> X86.ptsToUninit (ab 0 + 0x10#64) 16 := by
        simpa [List.length_append, AsmCore.leBytes64] using
          X86.ptsTo_to_uninit (ab 0 + 0x10#64) (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items)
      refine X86.Entails.trans (by sep_perm : _ ⊢
        (X86.ptsTo (ab 0) .full (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) ∗
         X86.ptsTo (ab 0 + 0x10#64) .full (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items)) ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (X86.sepConj_mono hRec0 hRec10) X86.Entails.rfl) ?_
      have hPack40 :
          (X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) ∗
           X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items) ∗
           TableBackingOwn M.Block hNew entries') ⊢
          U64MapOwn M.Block (ab 0 + 0x40#64) entries' [] := by
        refine X86.Entails.trans ?_ (X86.sepExists_intro _ hNew)
        rw [rawMapHdrOwn_eq_two16 (ab 0 + 0x40#64) hNew, hA50]
        exact X86.pure_sepConj_intro_left ⟨hMap40Ne, hMap40Al8, hMap40Bd, hInvN, hRefN⟩ (by sep_perm)
      refine X86.Entails.trans (by dsimp only [rmLoopFrame]; sep_perm : _ ⊢
        (X86.ptsTo (ab 0 + 0x40#64) .full (AsmCore.leBytes64 hNew.ctrl ++ AsmCore.leBytes64 hNew.bucketMask) ∗
         X86.ptsTo (ab 0 + 0x50#64) .full (AsmCore.leBytes64 hNew.growthLeft ++ AsmCore.leBytes64 hNew.items) ∗
         TableBackingOwn M.Block hNew entries') ∗
        (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
          M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc ∗ Rest)) ?_
      refine X86.Entails.trans (X86.sepConj_mono hPack40 X86.Entails.rfl) ?_
      refine X86.Entails.trans (by sep_perm : _ ⊢
        rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries' [] ∗
          M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc ∗ Rest)
        (hCont22 _ _)

private theorem rmArmLen_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp}
    {StdoutRes : Bool → List (BitVec 8) → X86.SepProp} {Rest : X86.SepProp}
    {stdin out : List (BitVec 8)} {vecCap netBudget printU64StackNeed : Nat} {sc : Bool}
    {tls : Option (BitVec 64)}
    {bufPtr doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hmLt64 : m.length < 2 ^ 64)
    (hLenCall : envCtx.calls 19 ccSysv6 (hbLenV4Spec M.Block (ab 0 + 0x40#64) entries m))
    (hPrintU64Call : envCtx.calls 13 ccSysv6
      (ret1V4Spec (printU64FnSpec (BitVec.ofNat 64 m.length)
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ AsmCore.formatDecimalNat (BitVec.ofNat 64 m.length).toNat ++ [0x0a#8]) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)
        printU64StackNeed tls).spec))
    (hCont22 : ∀ rcx22 rdx22,
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
        StdoutRes false (out ++ AsmCore.formatDecimalNat m.length ++ [0x0a#8]) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 42
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbLenV4Spec M.Block (ab 0 + 0x40#64) entries m) hLenCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ?_ ?_
  · dsimp only [hbLenV4Spec]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsL
    dsimp only [hbLenV4Spec]
    change ((⌜retsL = [.int .w64 (BitVec.ofNat 64 m.length)]⌝ ∗ _) ∗ _) ⊢ _
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun hRL => ?_
    subst hRL
    prog_steps_block
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      (spec := ret1V4Spec (printU64FnSpec (BitVec.ofNat 64 m.length)
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ AsmCore.formatDecimalNat (BitVec.ofNat 64 m.length).toNat ++ [0x0a#8]) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)
        printU64StackNeed tls).spec) hPrintU64Call
      (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ?_ ?_
    · dsimp only [ret1V4Spec, printU64FnSpec]
      norm_rm
      refine X86.Entails.trans ?_ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) X86.Entails.rfl)
      sep_perm
    · intro retsPr
      dsimp only [ret1V4Spec, printU64FnSpec]
      change ((⌜∃ v : BitVec 64, retsPr = [.int .w64 v]⌝ ∗ StdoutRes false _ ∗ M.Pool _ _ _ false) ∗ _) ⊢ _
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, hvPr⟩ => ?_
      subst hvPr
      repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
      change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22 _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmLt64]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          StdoutRes false (out ++ AsmCore.formatDecimalNat m.length ++ [0x0a#8]) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) (hCont22 _ _)

private theorem rmArmIsEmpty_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp}
    {StdoutRes : Bool → List (BitVec 8) → X86.SepProp} {Rest : X86.SepProp}
    {stdin out : List (BitVec 8)} {vecCap netBudget : Nat} {sc : Bool}
    {bufPtr doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hIsEmptyCall : envCtx.calls 14 ccSysv6 (hbIsEmptyV4Spec M.Block (ab 0 + 0x40#64) entries m))
    (hPrintBoolCall : envCtx.calls 15 ccSysv6
      (cliPrintBoolV4Spec m.isEmpty
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ formatBoolOut m.isEmpty) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false)))
    (hCont22 : ∀ rcx22 rdx22,
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
        StdoutRes false (out ++ CaseStudies.Hashbrown.formatBoolResult m.isEmpty) ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 38
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := hbIsEmptyV4Spec M.Block (ab 0 + 0x40#64) entries m) hIsEmptyCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ Rest) ?_ ?_
  · dsimp only [hbIsEmptyV4Spec]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsE
    dsimp only [hbIsEmptyV4Spec]
    change ((∃ₛ r : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rE => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRE, hTrE⟩ => ?_
    subst hRE
    prog_steps_block
    have hTr32 : (BitVec.zeroExtend 64 (BitVec.truncate 8 rE)).truncate 32 =
        (if m.isEmpty then 1#32 else 0#32) := by
      rw [hTrE]; cases m.isEmpty <;> decide
    refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
      (spec := cliPrintBoolV4Spec m.isEmpty
        (StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc)
        (StdoutRes false (out ++ formatBoolOut m.isEmpty) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false))
      hPrintBoolCall
      (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ?_ ?_
    · dsimp only [cliPrintBoolV4Spec]
      norm_rm
      refine X86.Entails.trans ?_ (X86.sepConj_mono
        (X86.pure_sepConj_intro_left hTr32 X86.Entails.rfl) X86.Entails.rfl)
      sep_perm
    · intro retsPb
      dsimp only [cliPrintBoolV4Spec]
      change ((⌜∃ v, retsPb = [v]⌝ ∗ StdoutRes false _ ∗ M.Pool _ _ _ false) ∗ _) ⊢ _
      refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
      refine X86.pure_sepConj_elim_left fun ⟨_, hvPb⟩ => ?_
      subst hvPb
      prog_steps_block 3; prog_term
      have hFmt : formatBoolOut m.isEmpty = CaseStudies.Hashbrown.formatBoolResult m.isEmpty := rfl
      rw [hFmt]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          StdoutRes false (out ++ CaseStudies.Hashbrown.formatBoolResult m.isEmpty) ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) false ∗ Rest) (hCont22 _ _)

private theorem rmArmClear_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin : List (BitVec 8)} {vecCap : Nat}
    {bufPtr doneVal remLenVal remPtrVal : BitVec 64}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hClearCall : envCtx.calls 20 ccSysv6 (ret1V4Spec (hbClearV4Spec M.Block (ab 0 + 0x40#64) entries m)))
    (hCont22 : ∀ rcx22 rdx22 entries',
      entries'.length = entries.length →
      entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted →
      (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' [] ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal]) :
    (rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 43
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 remPtrVal, .int .w64 doneVal, .int .w64 remLenVal] := by
  prog_steps_block
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := ret1V4Spec (hbClearV4Spec M.Block (ab 0 + 0x40#64) entries m)) hClearCall
    (F := rmLoopFrame ab QBuf vecCap bufPtr stdin ∗ Rest) ?_ ?_
  · dsimp only [ret1V4Spec, hbClearV4Spec]
    norm_rm
    refine X86.Entails.trans ?_ (X86.sepConj_mono
      (X86.pure_sepConj_intro_left rfl X86.Entails.rfl) X86.Entails.rfl)
    sep_perm
  · intro retsCl
    dsimp only [ret1V4Spec, hbClearV4Spec]
    change ((⌜∃ v : BitVec 64, retsCl = [.int .w64 v]⌝ ∗ ∃ₛ entries' : List Pure.BucketEntry, _) ∗ _) ⊢ _
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨_, hRCl⟩ => ?_
    subst hRCl
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun entries' => ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hLenEq, hDelLe⟩ => ?_
    repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
    change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22 _
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmLoopFrame ab QBuf vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' [] ∗ Rest) (hCont22 _ _ entries' hLenEq hDelLe)

/-! ## 4. Block 30 Dispatch (`parse_command` + 9-Arm Switch) & Main Command Loop (`B20..B29`) -/

private theorem rmBlk30_ok {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} {M : HbAllocModel} {netBudget : Nat}
    {stdin core : List (BitVec 8)} {io : RustMainIO runCfg pl ctx M netBudget stdin tls}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {vecCap off lineLen off' : Nat} {sc done' : Bool}
    {bufPtr doneVal : BitVec 64} {rcx30 : Val}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    {out err outExp errExp : List (BitVec 8)}
    (_hDoneEq : doneVal.truncate 8 = if done' then 1#8 else 0#8)
    (hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true)
    (hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true)
    (hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true)
    (hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true)
    (hAb0Ne : ab 0 ≠ 0#64) (hMap0Al8 : (ab 0).toNat % 8 = 0) (hMap0Bd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hMap40Ne : ab 0 + 0x40#64 ≠ 0#64) (hMap40Al8 : (ab 0 + 0x40#64).toNat % 8 = 0)
    (hMap40Bd : (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (hCmd60Bd : (ab 0 + 0x60#64).toNat + 24 ≤ 2 ^ 64)
    (hBufNe0 : bufPtr ≠ 0#64) (hBufBd : bufPtr.toNat + stdin.length < 2 ^ 64)
    (hCoreEqTake : core = stdin.take core.length) (hCoreLenLe : core.length ≤ stdin.length)
    (hLineBd : off + lineLen ≤ core.length) (_hOff' : off' ≤ core.length)
    (hOff'Eq : done' = false → off' = off + lineLen + 1)
    (hBudOk : HashbrownPoolBudgetOk M netBudget stdin.length)
    (hLiveLe : M.liveCost entries ≤ netBudget)
    (hSc : sc = out.isEmpty)
    (hWeight : Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ off)
    (_hLinesEq : CaseStudies.Hashbrown.splitLines stdin = CaseStudies.Hashbrown.splitOnByte 0x0a#8 core)
    (hSplitEq : CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off) =
      (core.drop off).take lineLen ::
        (if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')))
    (hFold : ((CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off)).foldl evalCoreStep (m, out, err)).2 =
      (outExp, errExp))
    (hCont22 : ∀ rcx22 rdx22 entries' m' (sc' : Bool) out' err',
      M.liveCost entries' ≤ netBudget →
      sc' = out'.isEmpty →
      (done' = false →
        Pure.assocMapWeight m' + 20 * entries'.countP Pure.BucketEntry.isDeleted ≤ off') →
      ((if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')).foldl
        evalCoreStep (m', out', err')).2 = (outExp, errExp) →
      (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗
        U64MapOwn M.Block (ab 0 + 0x40#64) entries' m' ∗
        M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc' ∗
        io.StdoutRes sc' out' ∗ io.StderrRes err') ⊢
      wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB onExit 22
        [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 (bufPtr + BitVec.ofNat 64 off'),
         .int .w64 doneVal,
         .int .w64 (BitVec.ofNat 64 (core.length - off'))]) :
    (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
      io.StdoutRes sc out ∗ io.StderrRes err) ⊢
      wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB onExit 30
        [rcx30, .int .w64 (BitVec.ofNat 64 lineLen),
         .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 (bufPtr + BitVec.ofNat 64 off),
         .int .w64 (bufPtr + BitVec.ofNat 64 off'),
         .int .w64 doneVal,
         .int .w64 (BitVec.ofNat 64 (core.length - off'))] := by
  let envCtx := rustMainEnvCtx (M := M) io
  let cfg := mkCallCfg tls
  let line := (core.drop off).take lineLen
  have hLineEqStdin : line = (stdin.drop off).take lineLen := by
    dsimp only [line]; rw [hCoreEqTake, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hLineLenEq : line.length = lineLen := by
    simp [line, List.length_take, List.length_drop, Nat.min_eq_left (by omega : lineLen ≤ core.length - off)]
  have hLinePtrNe : bufPtr + BitVec.ofNat 64 off ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + off < 2 ^ 64)] at this
    exact hBufNe0 (BitVec.eq_of_toNat_eq (by simp; omega))
  have hLinePtrBd : (bufPtr + BitVec.ofNat 64 off).toNat + line.length < 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bufPtr.toNat + off < 2 ^ 64), hLineLenEq]
    omega
  have hStdinSplit : stdin = stdin.take off ++ line ++ stdin.drop (off + lineLen) := by
    rw [hLineEqStdin]
    have h1 := (List.take_append_drop off stdin).symm
    have h2 := (List.take_append_drop lineLen (stdin.drop off)).symm
    rw [List.drop_drop] at h2
    rw [List.append_assoc, ← h2, ← h1]
  have hTakeLen : (stdin.take off).length = off := by rw [List.length_take]; omega
  have hPtsSplit : X86.ptsTo bufPtr .full stdin =
      (X86.ptsTo bufPtr .full (stdin.take off) ∗
       X86.ptsTo (bufPtr + BitVec.ofNat 64 off) .full line ∗
       X86.ptsTo (bufPtr + BitVec.ofNat 64 (off + lineLen)) .full (stdin.drop (off + lineLen))) := by
    have hPreLen : (stdin.take off ++ line).length = off + lineLen := by
      rw [List.length_append, hTakeLen, hLineLenEq]
    conv => lhs; rw [hStdinSplit]
    rw [X86.ptsTo_append (by rw [hPreLen, List.length_drop]; omega),
        X86.ptsTo_append (by rw [hTakeLen, hLineLenEq]; omega),
        hPreLen, hTakeLen]
    exact X86.sepConj_assoc _ _ _
  prog_enter
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  dsimp only [rmLoopFrame, rmVecBufRes]
  rw [hPtsSplit]
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := bupdPreV4Spec (cliParseCommandV4Spec (ab 0 + 0x60#64) (bufPtr + BitVec.ofNat 64 off) .full line))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x60#64, bufPtr + BitVec.ofNat 64 off, line, rfl⟩))))))
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ X86.ptsTo bufPtr .full (stdin.take off) ∗
      X86.ptsTo (bufPtr + BitVec.ofNat 64 (off + lineLen)) .full (stdin.drop (off + lineLen)) ∗
      X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length) ∗
      io.QBufPool vecCap bufPtr ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
      M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
      io.StdoutRes sc out ∗ io.StderrRes err) ?_ ?_
  · dsimp only [bupdPreV4Spec, cliParseCommandV4Spec]
    norm_rm
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ((|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
        X86.ptsTo (bufPtr + BitVec.ofNat 64 off) .full line) ∗ _) ?_
    refine X86.sepConj_mono ?_ X86.Entails.rfl
    refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
    exact X86.pure_sepConj_intro_left
      ⟨rfl, rfl, by rw [BitVec.toNat_ofNat, hLineLenEq, Nat.mod_eq_of_lt (by omega)],
        hLinePtrNe, hCmd60Bd, hLinePtrBd, by omega⟩
      (by sep_perm)
  · intro retsP
    dsimp only [bupdPreV4Spec, cliParseCommandV4Spec]
    change ((⌜retsP = [.int .w64 (ab 0 + 0x60#64)]⌝ ∗ cliCmdSretOwn (ab 0 + 0x60#64) (parseCliCommand line) ∗
      X86.ptsTo (bufPtr + BitVec.ofNat 64 off) .full line) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜retsP = [.int .w64 (ab 0 + 0x60#64)]⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRP => ?_
    subst hRP
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsTo bufPtr .full (stdin.take off) ∗
       X86.ptsTo (bufPtr + BitVec.ofNat 64 off) .full line ∗
       X86.ptsTo (bufPtr + BitVec.ofNat 64 (off + lineLen)) .full (stdin.drop (off + lineLen))) ∗ _) ?_
    rw [← hPtsSplit]
    rw [hSplitEq] at hFold
    simp only [List.foldl_cons] at hFold
    change ((if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')).foldl
      evalCoreStep (evalCoreStep (m, out, err) line)).2 = (outExp, errExp) at hFold
    have hWeightRO : done' = false →
        Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ off' := fun hDF => by
      rw [hOff'Eq hDF, ← hLineLenEq]
      exact Pure.weightInv_step_readonly hWeight (Nat.le_refl _) line.length
    have hCmdBridge := parseCliCommand_eq_core line
    cases hCmd : Pure.parseCliCommand line with
    | none =>
      have hCoreNone : CaseStudies.Hashbrown.parseCommand line = none := by rw [← hCmdBridge, hCmd]; rfl
      simp only [evalCoreStep, hCoreNone] at hFold
      dsimp only [cliCmdSretOwn, X86.ptsToU64]
      repeat prog_pure
      refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 0xffffffffffffffff#64) ∗ _) ?_
      refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
        (bs := AsmCore.leBytes64 0xffffffffffffffff#64) (off := 0)
        (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
      change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
      repeat prog_pure
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
      refine wpTerm_switch_erased_idx (idx := 0) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
      change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 31
        [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
         .int .w64 (BitVec.ofNat 64 (core.length - off'))]
      refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm : _ ⊢ cliCmdSretOwn (ab 0 + 0x60#64) none ∗ _) ?_
      refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) none) X86.Entails.rfl) ?_
      refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
        rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ io.StderrRes err ∗
          (U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ io.StdoutRes sc out)) ?_
      exact rmArmNone_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr) (stdin := stdin)
        (Rest := U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗ io.StdoutRes sc out) rfl rfl
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, ab 0 + 0x80#64, pl.atomAddr cliInvalidCmdStrAtom.id, 23#64,
            AsmCore.Process.bytesOfString "error: invalid command\n", err, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩)))))))
        (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
          (hCont22 rcx22 rdx22 entries m sc out _ hLiveLe hSc hWeightRO hFold))
    | some cmd =>
      cases cmd with
      | insert k v =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.insert k v) := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 0#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 0#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 1) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 40
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64, rmVecBufRes]; sep_perm : _ ⊢
          rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBufPool vecCap bufPtr stdin ∗
          (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
          X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.insert k v)) ∗
          (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
          U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
          (io.StdoutRes sc out ∗ io.StderrRes err)) ?_
        exact rmArmInsert_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap)
          (bufPtr := bufPtr) (Rest := io.StdoutRes sc out ∗ io.StderrRes err)
          hBudOk hLiveLe (by omega)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, k, v, entries, m,
              M.liveCost entries, sc, rfl⟩)))))))))))))
          (fun rcx22 rdx22 entries' hDelLe hLiveLe' => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 entries' (CaseStudies.Hashbrown.cliMapInsert k v m) sc out err
              hLiveLe' hSc
              (fun hDF => by
                rw [hOff'Eq hDF, ← hLineLenEq, ← cliMapInsert_eq_core]
                exact Pure.weightInv_step_insert hWeight hCmd hDelLe)
              hFold))
      | get k =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.get k) := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 1#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 1#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 2) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 36
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64, rmVecBufRes]; sep_perm : _ ⊢
          rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBufPool vecCap bufPtr stdin ∗
          (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
          X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.get k)) ∗
          (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
          U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          io.StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
          io.StderrRes err) ?_
        exact rmArmGet_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin) (Rest := io.StderrRes err)
          (printU64StackNeed := io.printU64StackNeed) (tls := tls) rfl
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, k, entries, m, rfl⟩)))))))))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨rfl, rfl, out, sc, M.liveCost entries, liveTableCount entries, rfl⟩)))))))))))))))))
          (fun v => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, v, out, sc, M.liveCost entries, liveTableCount entries, rfl⟩))))))))))
          (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 entries m false _ err hLiveLe
              (by
                cases CaseStudies.Hashbrown.cliMapLookup k m with
                | none => simp [CaseStudies.Hashbrown.formatGetResult, AsmCore.Process.bytesOfString]
                | some v => simp [CaseStudies.Hashbrown.formatGetResult, AsmCore.Process.bytesOfString])
              hWeightRO hFold))
      | remove k =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.remove k) := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 2#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 2#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 3) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 21
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64, rmVecBufRes]; sep_perm : _ ⊢
          rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBufPool vecCap bufPtr stdin ∗
          (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
          X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.remove k)) ∗
          (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
          U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          (M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StdoutRes sc out ∗ io.StderrRes err)) ?_
        exact rmArmRemove_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin)
          (Rest := M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StdoutRes sc out ∗ io.StderrRes err)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, k, entries, m, rfl⟩)))))
          (fun rcx22 rdx22 entries' hNd hLenEq hDelLe => by
            have hLC := liveCost_of_length_eq M hLenEq
            have hLT := liveTableCount_of_length_eq hLenEq
            rw [← hLC, ← hLT]
            refine X86.Entails.trans (by sep_perm)
              (hCont22 rcx22 rdx22 entries' (CaseStudies.Hashbrown.cliMapErase k m) sc out err
                (by rw [hLC]; exact hLiveLe) hSc
                (fun hDF => by
                  rw [hOff'Eq hDF, ← hLineLenEq, ← cliMapErase_eq_core]
                  exact Pure.weightInv_step_remove hNd hWeight hCmd hDelLe)
                hFold))
      | contains k =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.contains k) := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 3#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 3#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 4) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 35
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64, rmVecBufRes]; sep_perm : _ ⊢
          rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBufPool vecCap bufPtr stdin ∗
          (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
          X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.contains k)) ∗
          (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
          U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          io.StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
          io.StderrRes err) ?_
        exact rmArmContains_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin) (Rest := io.StderrRes err)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, k, entries, m, rfl⟩))))))))
          (fun b => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, rfl, b, out, sc, M.liveCost entries, liveTableCount entries, rfl⟩))))))))))))
          (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 entries m false _ err hLiveLe
              (by
                cases (CaseStudies.Hashbrown.cliMapLookup k m).isSome <;>
                  simp [CaseStudies.Hashbrown.formatBoolResult, AsmCore.Process.bytesOfString])
              hWeightRO hFold))
      | withCapacity cap =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.withCapacity cap) := by
          rw [← hCmdBridge, hCmd]; rfl
        have hCapLe := parseCommand_withCapacity_le hCoreCmd
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 4#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 4#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 5) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 41
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64, rmVecBufRes]; sep_perm : _ ⊢
          rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBufPool vecCap bufPtr stdin ∗
          (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
          X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗ cliCmdSretOwn (ab 0 + 0x60#64) (some (.withCapacity cap)) ∗
          (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
          U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
          (io.StdoutRes sc out ∗ io.StderrRes err)) ?_
        have hCapBud := withCapacity_cost16_le_netBudget hBudOk hCapLe
        exact rmArmWithCap_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin) (Rest := io.StdoutRes sc out ∗ io.StderrRes err)
          hAl0 hAl10 hAl40 hAl50 hAb0Ne hMap0Al8 hMap0Bd hMap40Ne hMap40Al8 hMap40Bd
          hLiveLe hCapLe hCapBud
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, entries, m, M.liveCost entries, sc, rfl⟩))))))))))))))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, cap, 0, sc, rfl⟩)))))))))))))))
          (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 _ [] sc out err hCapBud hSc
              (fun hDF => by
                rw [hOff'Eq hDF, ← hLineLenEq, Pure.countP_isDeleted_replicate_empty]
                exact Pure.weightInv_step_withCapacity off line.length)
              hFold))
      | len =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some .len := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 5#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 5#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 6) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 42
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm : _ ⊢ cliCmdSretOwn (ab 0 + 0x60#64) (some .len) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some .len)) X86.Entails.rfl) ?_
        refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
          rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            io.StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StderrRes err) ?_
        have hmLt64 : m.length < 2 ^ 64 := by
          have h11 := Pure.assocMapWeight_ge_eleven_mul m
          have hMax := hBudOk.1
          dsimp only [Pure.PureMaxStdin] at hMax
          omega
        have hFold' : ((if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')).foldl
            evalCoreStep (m, out ++ AsmCore.formatDecimalNat m.length ++ [0x0a#8], err)).2 = (outExp, errExp) := by
          simpa [AsmCore.Process.bytesOfString] using hFold
        exact rmArmLen_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin) (Rest := io.StderrRes err)
          (printU64StackNeed := io.printU64StackNeed) (tls := tls) hmLt64
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, entries, m, rfl⟩))))))))))))))))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, BitVec.ofNat 64 m.length, out, sc, M.liveCost entries, liveTableCount entries, rfl⟩))))))))))
          (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 entries m false _ err hLiveLe
              (by simp) hWeightRO hFold'))
      | isEmpty =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some .isEmpty := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 6#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 6#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 7) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 38
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm : _ ⊢ cliCmdSretOwn (ab 0 + 0x60#64) (some .isEmpty) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some .isEmpty)) X86.Entails.rfl) ?_
        refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
          rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            io.StdoutRes sc out ∗ M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StderrRes err) ?_
        exact rmArmIsEmpty_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin) (Rest := io.StderrRes err)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, entries, m, rfl⟩)))))))))))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, rfl, m.isEmpty, out, sc, M.liveCost entries, liveTableCount entries, rfl⟩))))))))))))
          (fun rcx22 rdx22 => X86.Entails.trans (by sep_perm)
            (hCont22 rcx22 rdx22 entries m false _ err hLiveLe
              (by
                cases m.isEmpty <;>
                  simp [CaseStudies.Hashbrown.formatBoolResult, AsmCore.Process.bytesOfString])
              hWeightRO hFold))
      | clear =>
        have hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some .clear := by
          rw [← hCmdBridge, hCmd]; rfl
        simp only [evalCoreStep, hCoreCmd] at hFold
        dsimp only [cliCmdSretOwn, X86.ptsToU64]
        repeat prog_pure
        refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x60#64) .full (AsmCore.leBytes64 7#64) ∗ _) ?_
        refine wpOps_load_slice_erased (A := x86V4Arch) (w := .w64) (base := ab 0 + 0x60#64) (dq := .full)
          (bs := AsmCore.leBytes64 7#64) (off := 0) (by norm_rm) (by simp [AsmCore.leBytes64, MemW.bytes]) ?_
        change (X86.ptsTo (ab 0 + 0x60#64) .full _ ∗ _) ⊢ _
        repeat prog_pure
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
        refine wpTerm_switch_erased_idx (idx := 8) (by norm_rm; dsimp only [evalCorePureOp, evalBinOp, Val.asNat, Val.as64, Val.decodeLE, MemW.bytes, List.drop_zero]; decide) rfl ?_
        change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 43
          [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off'), .int .w64 doneVal,
           .int .w64 (BitVec.ofNat 64 (core.length - off'))]
        refine X86.Entails.trans (by dsimp only [cliCmdSretOwn, X86.ptsToU64]; sep_perm : _ ⊢ cliCmdSretOwn (ab 0 + 0x60#64) (some .clear) ∗ _) ?_
        refine X86.Entails.trans (X86.sepConj_mono (bupd_reclaim_cliCmdSret (ab 0 + 0x60#64) (some .clear)) X86.Entails.rfl) ?_
        refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
          rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            (M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
              io.StdoutRes sc out ∗ io.StderrRes err)) ?_
        exact rmArmClear_ok (envCtx := envCtx) (cfg := cfg) (QBuf := io.QBufPool) (vecCap := vecCap) (bufPtr := bufPtr)
          (stdin := stdin)
          (Rest := M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StdoutRes sc out ∗ io.StderrRes err)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, entries, m, rfl⟩)))))))))))))))))
          (fun rcx22 rdx22 entries' hLenEq hDelLe => by
            have hLC := liveCost_of_length_eq M hLenEq
            have hLT := liveTableCount_of_length_eq hLenEq
            rw [← hLC, ← hLT]
            refine X86.Entails.trans (by sep_perm)
              (hCont22 rcx22 rdx22 entries' [] sc out err (by rw [hLC]; exact hLiveLe) hSc
                (fun hDF => by
                  rw [hOff'Eq hDF, ← hLineLenEq]
                  exact Pure.weightInv_step_clear hWeight hDelLe line.length)
                hFold))

private theorem rmCmdLoop_ok {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} {M : HbAllocModel} {netBudget : Nat}
    {stdin core : List (BitVec 8)} {io : RustMainIO runCfg pl ctx M netBudget stdin tls}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {vecCap : Nat} {bufPtr : BitVec 64}
    {outExp errExp : List (BitVec 8)}
    (hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true)
    (hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true)
    (hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true)
    (hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true)
    (hAb0Ne : ab 0 ≠ 0#64) (hMap0Al8 : (ab 0).toNat % 8 = 0) (hMap0Bd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hMap40Ne : ab 0 + 0x40#64 ≠ 0#64) (hMap40Al8 : (ab 0 + 0x40#64).toNat % 8 = 0)
    (hMap40Bd : (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (hCmd60Bd : (ab 0 + 0x60#64).toNat + 24 ≤ 2 ^ 64)
    (hStdinLt64 : stdin.length < 2 ^ 64) (hStdinLeCap : stdin.length ≤ vecCap) (hVecCap64 : vecCap < 2 ^ 64)
    (hBufNe0 : bufPtr ≠ 0#64) (hBufBd : bufPtr.toNat + stdin.length < 2 ^ 64)
    (hCoreEqTake : core = stdin.take core.length) (hCoreLenLe : core.length ≤ stdin.length)
    (hBudOk : HashbrownPoolBudgetOk M netBudget stdin.length)
    (hLinesEq : CaseStudies.Hashbrown.splitLines stdin = CaseStudies.Hashbrown.splitOnByte 0x0a#8 core)
    (hBlk7 : (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗
      (|==> (io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp))) ⊢
      wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB onExit 7 [.int .w64 0#64])
    (hBlk6 : ∀ rcx6 : Val, 0 < vecCap →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> io.QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp) ⊢
      wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB onExit 6
        [rcx6, .int .w64 0#64, .int .w64 (BitVec.ofNat 64 vecCap)]) :
    ∀ (fuel off : Nat) (rcxAny : Val) (r14Any : BitVec 64) (entries : List Pure.BucketEntry)
      (m : CaseStudies.Hashbrown.CliMap) (sc : Bool) (out err : List (BitVec 8)),
      off ≤ core.length →
      core.length - off + 1 ≤ fuel →
      M.liveCost entries ≤ netBudget →
      sc = out.isEmpty →
      Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ off →
      ((CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off)).foldl evalCoreStep (m, out, err)).2 =
        (outExp, errExp) →
      (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
        M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
        io.StdoutRes sc out ∗ io.StderrRes err) ⊢
        wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB onExit 23
          [rcxAny, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
           .int .w64 (bufPtr + BitVec.ofNat 64 off), .int .w64 r14Any,
           .int .w64 (BitVec.ofNat 64 (core.length - off))] := by
  let envCtx := rustMainEnvCtx (M := M) io
  let cfg := mkCallCfg tls
  intro fuel
  induction fuel with
  | zero => intro off _ _ _ _ _ _ _ _ _ hFuel; omega
  | succ fuel' ih23 =>
    intro off rcxAny' r14Any' entries m sc out err hOff hFuel hLiveLe hSc hWeight hFold
    have hBlk22 : ∀ (done' : Bool) (doneVal : BitVec 64) (off' : Nat) (rcx22 rdx22 : Val)
        (entries' : List Pure.BucketEntry) (m' : CaseStudies.Hashbrown.CliMap)
        (sc' : Bool) (out' err' : List (BitVec 8)),
        doneVal.truncate 8 = (if done' then 1#8 else 0#8) →
        off' ≤ core.length →
        (if done' then 0 else core.length - off' + 1) ≤ fuel' →
        M.liveCost entries' ≤ netBudget →
        sc' = out'.isEmpty →
        (done' = false →
          Pure.assocMapWeight m' + 20 * entries'.countP Pure.BucketEntry.isDeleted ≤ off') →
        ((if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')).foldl
          evalCoreStep (m', out', err')).2 = (outExp, errExp) →
        (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries' m' ∗
          M.Pool netBudget (M.liveCost entries') (liveTableCount entries') sc' ∗
          io.StdoutRes sc' out' ∗ io.StderrRes err') ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 22
            [rcx22, rdx22, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
             .int .w64 (bufPtr + BitVec.ofNat 64 off'),
             .int .w64 doneVal,
             .int .w64 (BitVec.ofNat 64 (core.length - off'))] := by
      intro done' doneVal off' rcx22 rdx22 entries' m' sc' out' err' hDoneEq hOff' hFuel' hLiveLe' hSc' hWeight' hFold'
      cases done' with
      | true =>
        simp only [↓reduceIte] at hDoneEq
        simp only [↓reduceIte, List.foldl_nil, Prod.mk.injEq] at hFold'
        rcases hFold' with ⟨hOutEq, hErrEq⟩
        rw [hOutEq] at hSc' ⊢
        rw [hErrEq]
        subst hSc'
        prog_steps_block
        change _ ⊢ if (evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w8
            (BitVec.truncate W.w8.bits doneVal &&& BitVec.truncate W.w8.bits doneVal) 0#8 = true) then _ else _
        rw [ite_eq_left (by simp [W.bits, hDoneEq, evalCmpPred, L2.cmpPredInvert])]
        refine X86.Entails.trans (by sep_perm : _ ⊢
          rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries' m' ∗
            M.Pool netBudget (M.liveCost entries') (liveTableCount entries') outExp.isEmpty ∗
            (io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp)) ?_
        exact rmBlk45_ok (envCtx := envCtx) (cfg := cfg) hAl0 hAl10 hAl40 hAl50
          hAb0Ne hMap0Al8 hMap0Bd hStdinLeCap hVecCap64 hLiveLe'
          (io.hPoolToExit vecCap bufPtr outExp.isEmpty) (io.hQBufExitZero bufPtr)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, entries', m', M.liveCost entries', outExp.isEmpty, rfl⟩))))))))))))))
          (X86.Entails.trans (by sep_perm) hBlk7)
          (fun rcx6 hPos => X86.Entails.trans (by sep_perm) (hBlk6 rcx6 hPos))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hDoneEq hFuel' hFold'
        prog_steps_block
        change _ ⊢ if (evalCmpPred (L2.cmpPredInvert CmpPred.eq) W.w8
            (BitVec.truncate W.w8.bits doneVal &&& BitVec.truncate W.w8.bits doneVal) 0#8 = true) then _ else _
        rw [ite_eq_right (by simp [W.bits, hDoneEq, evalCmpPred, L2.cmpPredInvert])]
        exact ih23 off' _ doneVal entries' m' sc' out' err' hOff' hFuel' hLiveLe' hSc' (hWeight' rfl) hFold'
    have hTo30 : ∀ (done' : Bool) (doneVal : BitVec 64) (lineLen off' : Nat) (rcx30 : Val),
        doneVal.truncate 8 = (if done' then 1#8 else 0#8) →
        off + lineLen ≤ core.length → off' ≤ core.length →
        (done' = false → off' = off + lineLen + 1) →
        (if done' then 0 else core.length - off' + 1) ≤ fuel' →
        CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off) =
          (core.drop off).take lineLen ::
            (if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')) →
        (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
          M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
          io.StdoutRes sc out ∗ io.StderrRes err) ⊢
          wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 30
            [rcx30, .int .w64 (BitVec.ofNat 64 lineLen),
             .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
             .int .w64 (bufPtr + BitVec.ofNat 64 off),
             .int .w64 (bufPtr + BitVec.ofNat 64 off'),
             .int .w64 doneVal,
             .int .w64 (BitVec.ofNat 64 (core.length - off'))] :=
      fun done' doneVal lineLen off' rcx30 hDE hLB hO' hO'Eq hF' hSp =>
        rmBlk30_ok hDE hAl0 hAl10 hAl40 hAl50 hAb0Ne hMap0Al8 hMap0Bd hMap40Ne hMap40Al8 hMap40Bd
          hCmd60Bd hBufNe0 hBufBd hCoreEqTake hCoreLenLe hLB hO' hO'Eq hBudOk hLiveLe hSc hWeight hLinesEq hSp hFold
          (fun rcx22 rdx22 entries' m' sc' out' err' hL' hSc' hW' hFo' =>
            hBlk22 done' doneVal off' rcx22 rdx22 entries' m' sc' out' err' hDE hO' hF' hL' hSc' hW' hFo')
    prog_steps_block
    by_cases hRem0 : core.length - off = 0
    · have hOffEq : off = core.length := by omega
      have hDropNil : core.drop off = [] := by rw [hOffEq, List.drop_length]
      rw [hRem0, ite_eq_left (by decide)]
      prog_steps_block
      have hSp : CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off) =
          (core.drop off).take 0 :: [] := by rw [hDropNil]; rfl
      have h30 := hTo30 true (bvInsertBits 0 8 r14Any' (BitVec.zeroExtend 64 1#8)) 0 off rcxAny'
        (by rw [bvInsertBits_0_8_truncate]; rfl) (by omega) hOff (fun h => by cases h) (by simp) (by simpa using hSp)
      rw [hRem0] at h30
      exact h30
    · have hRemPos : 0 < core.length - off := by omega
      have hRemNe0 : (BitVec.ofNat 64 (core.length - off) == 0#64) = false := by
        refine beq_eq_false_iff_ne.mpr fun h => ?_
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [BitVec.and_self, ite_eq_right (by simp [hRemNe0])]
      prog_steps_block
      have hScan25 : ∀ (remScan j : Nat) (rcxScan : Val),
          j + remScan = core.length - off → (hJ : j < core.length - off) →
          (∀ i, (hi : i < j) → (core.drop off)[i]'(by rw [List.length_drop]; omega) ≠ 0x0a#8) →
          (rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
            M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
            io.StdoutRes sc out ∗ io.StderrRes err) ⊢
            wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 25
              [rcxScan, .int .w64 (BitVec.ofNat 64 j),
               .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
               .int .w64 (bufPtr + BitVec.ofNat 64 off),
               .int .w64 (bvInsertBits 0 8 r14Any' (BitVec.zeroExtend 64 1#8)),
               .int .w64 (BitVec.ofNat 64 (core.length - off))] := by
        intro remScan
        induction remScan with
        | zero => intro j rcxScan hEq hLt; omega
        | succ rs ihScan =>
          intro j rcxScan hEq hLt hNoPrev
          have hByteEq : stdin[off + j]'(by omega) = (core.drop off)[j]'(by rw [List.length_drop]; omega) :=
            getElem_drop_eq_of_eq_take hCoreEqTake (by omega) (by omega)
          dsimp only [rmLoopFrame, rmVecBufRes]
          prog_enter
          repeat prog_pure
          refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo bufPtr .full stdin ∗ _) ?_
          have hAddrJ : (bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
              bufPtr + BitVec.ofNat 64 (off + j) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          refine wpOps_load_slice_u8_erased (A := x86V4Arch) (base := bufPtr) (dq := .full) (bs := stdin)
            (off := off + j) (by norm_rm; rw [hAddrJ]) (by omega) ?_
          change (X86.ptsTo bufPtr .full stdin ∗ _) ⊢ _
          prog_steps_block
          refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
            rmLoopFrame ab io.QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) entries m ∗
              M.Pool netBudget (M.liveCost entries) (liveTableCount entries) sc ∗
              io.StdoutRes sc out ∗ io.StderrRes err) ?_
          by_cases hIsNl : stdin[off + j]'(by omega) = 0x0a#8
          · rw [ite_eq_left (by simp [hIsNl])]
            prog_steps_block
            have hOff'Le : off + j + 1 ≤ core.length := by omega
            have hNewRem : BitVec.ofNat 64 (core.length - off) + ~~~BitVec.ofNat 64 j =
                BitVec.ofNat 64 (core.length - (off + j + 1)) := by
              simpa [show core.length - off - j - 1 = core.length - (off + j + 1) by omega] using
                bv_sub_not_eq (a := core.length - off) (b := j) (by omega) (by omega)
            have hNewPtr : (bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j + 1#64 =
                bufPtr + BitVec.ofNat 64 (off + j + 1) := by
              rw [BitVec.add_assoc, BitVec.add_assoc,
                show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
            have hSp := (splitOnByte_prefix_no_nl (core.drop off) j (by rw [List.length_drop]; omega) hNoPrev).1
              (by rw [List.length_drop]; omega) (by rw [← hByteEq]; exact hIsNl)
            rw [List.drop_drop, ← Nat.add_assoc] at hSp
            change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 30
              [rcxScan, .int .w64 (BitVec.ofNat 64 j), .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
               .int .w64 (bufPtr + BitVec.ofNat 64 off),
               .int .w64 ((bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j + 1#64),
               .int .w64 0#64,
               .int .w64 (BitVec.ofNat 64 (core.length - off) + ~~~BitVec.ofNat 64 j)]
            rw [hNewRem, hNewPtr]
            exact hTo30 false _ j (off + j + 1) _ (by rfl) (by omega) hOff'Le (fun _ => rfl) (by simp; omega) (by simpa using hSp)
          · have hSubNe0 : (stdin[off + j]'(by omega) == 0x0a#8) = false :=
              beq_eq_false_iff_ne.mpr hIsNl
            rw [ite_eq_right (by simp [hSubNe0])]
            prog_steps_block
            have hNextJ : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
            rw [hNextJ]
            have hNoNext : ∀ i, (hi : i < j + 1) → (core.drop off)[i]'(by rw [List.length_drop]; omega) ≠ 0x0a#8 := by
              intro i hi
              by_cases hlt : i < j
              · exact hNoPrev i hlt
              · have heq : i = j := by omega
                subst heq; rw [← hByteEq]; exact hIsNl
            by_cases hEnd : j + 1 = core.length - off
            · rw [ite_eq_right (by dsimp only [L2.cmpPredInvert, evalCmpPred, bne]; simp [hEnd])]
              prog_steps_block
              have hSp := (splitOnByte_prefix_no_nl (core.drop off) (core.length - off)
                (by simp) (by simpa [hEnd] using hNoNext)).2 (by simp)
              have hTakeAll : (core.drop off).take (core.length - off) = core.drop off := by
                rw [List.take_of_length_le]; simp
              refine hTo30 true _ (core.length - off) off _ ?_ (by omega) hOff (fun h => by cases h) (by simp)
                (by simpa [hTakeAll] using hSp)
              rw [bvInsertBits_0_8_truncate]; rfl
            · have hNeEnd : (BitVec.ofNat 64 (core.length - off) == BitVec.ofNat 64 (j + 1)) = false := by
                refine beq_eq_false_iff_ne.mpr fun h => ?_
                have := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
                omega
              rw [ite_eq_left (by dsimp only [L2.cmpPredInvert, evalCmpPred, bne]; rw [hNeEnd]; rfl)]
              exact ihScan (j + 1) _ (by omega) (by omega) hNoNext
      exact hScan25 (core.length - off) 0 _ (by omega) hRemPos (fun _ h => by omega)

private theorem rmBlk20_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {M : HbAllocModel} {QBuf QBufPool : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin core : List (BitVec 8)} {vecCap netBudget : Nat} {bufPtr : BitVec 64}
    {rcxAny rdxAny rsiAny : Val}
    (hMap40Ne : ab 0 + 0x40#64 ≠ 0#64) (hMap40Al8 : (ab 0 + 0x40#64).toNat % 8 = 0)
    (hMap40Bd : (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (hQBufToPool : QBuf vecCap bufPtr ⊢ |==> (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true))
    (hNewCall : envCtx.calls 5 ccSysv6
      (frameBupdV4Spec (hbNewV4Spec M.Block (ab 0 + 0x40#64))
        (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true)))
    (hBlk23 : ∀ (rcx23 : Val) (r14_23 : BitVec 64),
      (rmLoopFrame ab QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) [] [] ∗
        M.Pool netBudget 0 0 true ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 23
        [rcx23, .int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x60#64),
         .int .w64 bufPtr, .int .w64 r14_23, .int .w64 (BitVec.ofNat 64 core.length)]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
      rmScratchFreePre ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 20
        [rcxAny, rdxAny, rsiAny, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)] := by
  dsimp only [rmScratchFreePre, rmVecBufRes]
  prog_enter
  repeat prog_pure
  repeat refine wpOps_undef_w64_erased fun _ => ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx cfg ab onExit
    (spec := frameBupdV4Spec (hbNewV4Spec M.Block (ab 0 + 0x40#64))
      (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true)) hNewCall
    (F := rmVecHdrRes ab vecCap bufPtr stdin.length ∗ X86.ptsTo bufPtr .full stdin ∗
      X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length) ∗
      (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
      X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
      (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
      (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      Rest) ?_ ?_
  · dsimp only [frameBupdV4Spec, hbNewV4Spec]
    norm_rm
    change _ ⊢ (_ ∗ _)
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (((|==> X86.ptsToUninit (ab 0 + 0x40#64) 8) ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24) ∗
        QBuf vecCap bufPtr) ∗ _) ?_
    refine X86.sepConj_mono ?_ (by sep_perm)
    refine X86.Entails.trans (bupd_pair
      (X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by
        rw [← ptsToUninit_32_split8_24 (ab 0 + 0x40#64)]
        exact X86.pure_sepConj_intro_left ⟨trivial, hMap40Ne, hMap40Al8, hMap40Bd⟩ X86.Entails.rfl)))
      hQBufToPool) X86.Entails.rfl
  · intro retsN
    dsimp only [frameBupdV4Spec, hbNewV4Spec]
    change (((⌜retsN = [.int .w64 (ab 0 + 0x40#64)]⌝ ∗ U64MapOwn M.Block (ab 0 + 0x40#64) [] []) ∗
      (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true)) ∗ _) ⊢ _
    refine X86.Entails.trans (by sep_perm : _ ⊢ ⌜retsN = [.int .w64 (ab 0 + 0x40#64)]⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun hRN => ?_
    subst hRN
    repeat prog_pure
    repeat refine wpOps_undef_w64_erased fun _ => ?_
    prog_steps_block 1; prog_term
    refine X86.Entails.trans (by dsimp only [rmLoopFrame, rmVecBufRes]; sep_perm : _ ⊢
      rmLoopFrame ab QBufPool vecCap bufPtr stdin ∗ U64MapOwn M.Block (ab 0 + 0x40#64) [] [] ∗
        M.Pool netBudget 0 0 true ∗ Rest)
      (hBlk23 _ _)

/-! ## 5. Prescan Loop (`B10..B18`) & Whole-Atom Entry Proof (`hbRustMain_fnSpecAt`) -/

private theorem rmPrescan_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {QBuf : Nat → BitVec 64 → X86.SepProp} {Rest : X86.SepProp}
    {stdin core : List (BitVec 8)} {vecCap : Nat} {bufPtr : BitVec 64} {tooLong : Bool}
    (hStdinLt64 : stdin.length < 2 ^ 64)
    (hCoreEqTake : core = stdin.take core.length) (hCoreLenLe : core.length ≤ stdin.length)
    (hBlk47 : ∀ rcx47, tooLong = true →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        rmScratchFreePre ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 47 [.int .w64 rcx47])
    (hBlk20 : ∀ rcx20 rdx20 rsi20, tooLong = false →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        rmScratchFreePre ab ∗ Rest) ⊢
      wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 20
        [rcx20, rdx20, rsi20, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)]) :
    ∀ (fuel : Nat) (doneFlag : Bool) (off : Nat) (rsiAny : Val),
      off ≤ core.length →
      (if doneFlag then 0 else core.length - off + 1) ≤ fuel →
      tooLong = (if doneFlag then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off)).any
        (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length) →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
        rmScratchFreePre ab ∗ Rest) ⊢
        wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 12
          [.int .w64 (bufPtr + BitVec.ofNat 64 off),
           .int .w64 (BitVec.ofNat 64 (core.length - off)),
           .int .w64 (if doneFlag then 1#64 else 0#64),
           rsiAny,
           .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)] := by
  intro fuel
  induction fuel with
  | zero =>
    intro doneFlag off rsiAny hOff hFuel hTL
    cases doneFlag with
    | false => simp at hFuel
    | true =>
      simp only [↓reduceIte, List.any_nil] at hTL ⊢
      prog_steps_block
      rw [ite_eq_left (by simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        evalCmpPred, L2.cmpPredInvert]; decide)]
      exact hBlk20 _ _ _ hTL
  | succ fuel' ihP =>
    intro doneFlag off rsiAny hOff hFuel hTL
    cases doneFlag with
    | true =>
      simp only [↓reduceIte, List.any_nil] at hTL ⊢
      prog_steps_block
      rw [ite_eq_left (by simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        evalCmpPred, L2.cmpPredInvert]; decide)]
      exact hBlk20 _ _ _ hTL
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hFuel hTL ⊢
      prog_steps_block
      rw [ite_eq_right (by simp only [L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        evalCmpPred, L2.cmpPredInvert]; decide)]
      have hBlk11 : ∀ (done' : Bool) (lineLen off' : Nat),
          off + lineLen ≤ core.length → off' ≤ core.length →
          (if done' then 0 else core.length - off' + 1) ≤ fuel' →
          CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off) =
            (core.drop off).take lineLen ::
              (if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')) →
          (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
            rmScratchFreePre ab ∗ Rest) ⊢
            wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 11
              [.int .w64 (bufPtr + BitVec.ofNat 64 off'),
               .int .w64 (BitVec.ofNat 64 (core.length - off')),
               .int .w64 (if done' then 1#64 else 0#64),
               .int .w64 (BitVec.ofNat 64 lineLen),
               .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)] := by
        intro done' lineLen off' hLineBd hOff' hFuel' hSpEq
        have hTakeLen : ((core.drop off).take lineLen).length = lineLen := by
          simp [List.length_take, List.length_drop, Nat.min_eq_left (by omega : lineLen ≤ core.length - off)]
        rw [hSpEq, List.any_cons, hTakeLen] at hTL
        prog_steps_block
        by_cases hGt : CaseStudies.Hashbrown.MaxLineLen < lineLen
        · have hTLT : tooLong = true := by rw [hTL]; simp [hGt]
          have hCondT : evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64 (BitVec.ofNat 64 lineLen) 0x1000#64 = true := by
            dsimp only [CaseStudies.Hashbrown.MaxLineLen] at hGt
            dsimp only [L2.cmpPredInvert, evalCmpPred]
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              show (0x1000#64 : BitVec 64).toNat = 4096 by decide,
              Nat.mod_eq_of_lt (by omega : lineLen < 2 ^ 64), decide_eq_true_eq]
            omega
          rw [ite_eq_left hCondT]
          exact hBlk47 _ hTLT
        · have hTLNext : tooLong =
              (if done' then [] else CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off')).any
                (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length) := by
            rw [hTL]; simp [hGt]
          have hCondF : evalCmpPred (L2.cmpPredInvert CmpPred.ule) W.w64 (BitVec.ofNat 64 lineLen) 0x1000#64 = false := by
            dsimp only [CaseStudies.Hashbrown.MaxLineLen] at hGt
            dsimp only [L2.cmpPredInvert, evalCmpPred]
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              show (0x1000#64 : BitVec 64).toNat = 4096 by decide,
              Nat.mod_eq_of_lt (by omega : lineLen < 2 ^ 64), decide_eq_false_iff_not]
            omega
          rw [ite_eq_right (by simp [hCondF])]
          exact ihP done' off' _ hOff' hFuel' hTLNext
      prog_steps_block
      by_cases hRem0 : core.length - off = 0
      · have hOffEq : off = core.length := by omega
        have hDropNil : core.drop off = [] := by rw [hOffEq, List.drop_length]
        rw [hRem0, ite_eq_left (by decide)]
        prog_steps_block
        rw [show bvInsertBits 0 8 (0#64) (BitVec.zeroExtend 64 1#8) = 1#64 by decide]
        have hSp : CaseStudies.Hashbrown.splitOnByte 0x0a#8 (core.drop off) =
            (core.drop off).take 0 :: [] := by rw [hDropNil]; rfl
        have h11 := hBlk11 true 0 off (by omega) hOff (by simp) (by simpa using hSp)
        rw [hRem0] at h11
        exact h11
      · have hRemPos : 0 < core.length - off := by omega
        have hRemNe0 : (BitVec.ofNat 64 (core.length - off) == 0#64) = false := by
          refine beq_eq_false_iff_ne.mpr fun h => ?_
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this
          omega
        rw [BitVec.and_self, ite_eq_right (by simp [hRemNe0])]
        prog_steps_block
        rw [show bvInsertBits 0 8 (0#64) (BitVec.zeroExtend 64 1#8) = 1#64 by decide]
        have hScan15 : ∀ (remScan j : Nat),
            j + remScan = core.length - off → (hJ : j < core.length - off) →
            (∀ i, (hi : i < j) → (core.drop off)[i]'(by rw [List.length_drop]; omega) ≠ 0x0a#8) →
            (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
              rmScratchFreePre ab ∗ Rest) ⊢
              wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 15
                [.int .w64 (bufPtr + BitVec.ofNat 64 off),
                 .int .w64 (BitVec.ofNat 64 (core.length - off)),
                 .int .w64 1#64, .int .w64 (BitVec.ofNat 64 j),
                 .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)] := by
          intro remScan
          induction remScan with
          | zero => intro j hEq hLt; omega
          | succ rs ihScan =>
            intro j hEq hLt hNoPrev
            have hByteEq : stdin[off + j]'(by omega) = (core.drop off)[j]'(by rw [List.length_drop]; omega) :=
              getElem_drop_eq_of_eq_take hCoreEqTake (by omega) (by omega)
            dsimp only [rmVecBufRes]
            prog_enter
            repeat prog_pure
            refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo bufPtr .full stdin ∗ _) ?_
            have hAddrJ : (bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j =
                bufPtr + BitVec.ofNat 64 (off + j) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            refine wpOps_load_slice_u8_erased (A := x86V4Arch) (base := bufPtr) (dq := .full) (bs := stdin)
              (off := off + j) (by norm_rm; rw [hAddrJ]) (by omega) ?_
            change (X86.ptsTo bufPtr .full stdin ∗ _) ⊢ _
            prog_steps_block
            refine X86.Entails.trans (by dsimp only [rmVecBufRes]; sep_perm : _ ⊢
              rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
                rmScratchFreePre ab ∗ Rest) ?_
            by_cases hIsNl : stdin[off + j]'(by omega) = 0x0a#8
            · rw [ite_eq_left (by simp [hIsNl])]
              prog_steps_block
              have hOff'Le : off + j + 1 ≤ core.length := by omega
              have hNewRem : BitVec.ofNat 64 (core.length - off) + ~~~BitVec.ofNat 64 j =
                  BitVec.ofNat 64 (core.length - (off + j + 1)) := by
                simpa [show core.length - off - j - 1 = core.length - (off + j + 1) by omega] using
                  bv_sub_not_eq (a := core.length - off) (b := j) (by omega) (by omega)
              have hNewPtr : ((bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) + 1#64 =
                  bufPtr + BitVec.ofNat 64 (off + j + 1) := by
                rw [BitVec.add_assoc, BitVec.add_assoc,
                  show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
                  ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
              have hSp := (splitOnByte_prefix_no_nl (core.drop off) j (by rw [List.length_drop]; omega) hNoPrev).1
                (by rw [List.length_drop]; omega) (by rw [← hByteEq]; exact hIsNl)
              rw [List.drop_drop, ← Nat.add_assoc] at hSp
              change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 11
                [.int .w64 ((bufPtr + BitVec.ofNat 64 off) + BitVec.ofNat 64 j + 1#64),
                 .int .w64 (BitVec.ofNat 64 (core.length - off) + ~~~BitVec.ofNat 64 j),
                 .int .w64 0#64, .int .w64 (BitVec.ofNat 64 j),
                 .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)]
              rw [hNewRem, hNewPtr]
              exact hBlk11 false j (off + j + 1) (by omega) hOff'Le (by simp; omega) (by simpa using hSp)
            · have hSubNe0 : (stdin[off + j]'(by omega) == 0x0a#8) = false :=
                beq_eq_false_iff_ne.mpr hIsNl
              rw [ite_eq_right (by simp [hSubNe0])]
              prog_steps_block
              have hNextJ : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
                rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
              rw [hNextJ]
              have hNoNext : ∀ i, (hi : i < j + 1) → (core.drop off)[i]'(by rw [List.length_drop]; omega) ≠ 0x0a#8 := by
                intro i hi
                by_cases hlt : i < j
                · exact hNoPrev i hlt
                · have heq : i = j := by omega
                  subst heq; rw [← hByteEq]; exact hIsNl
              by_cases hEnd : j + 1 = core.length - off
              · rw [ite_eq_right (by dsimp only [L2.cmpPredInvert, evalCmpPred, bne]; simp [hEnd])]
                prog_steps_block
                have hSp := (splitOnByte_prefix_no_nl (core.drop off) (core.length - off)
                  (by simp) (by simpa [hEnd] using hNoNext)).2 (by simp)
                have hTakeAll : (core.drop off).take (core.length - off) = core.drop off := by
                  rw [List.take_of_length_le]; simp
                exact hBlk11 true (core.length - off) off (by omega) hOff (by simp)
                  (by simpa [hTakeAll] using hSp)
              · have hNeEnd : (BitVec.ofNat 64 (core.length - off) == BitVec.ofNat 64 (j + 1)) = false := by
                  refine beq_eq_false_iff_ne.mpr fun h => ?_
                  have := congrArg BitVec.toNat h
                  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
                  omega
                rw [ite_eq_left (by dsimp only [L2.cmpPredInvert, evalCmpPred, bne]; rw [hNeEnd]; rfl)]
                exact ihScan (j + 1) (by omega) (by omega) hNoNext
        exact hScan15 (core.length - off) 0 (by omega) hRemPos (fun _ h => by omega)

private theorem rmBlk0_tail_ok {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {v0 : Val} {envTail : List Val} {P : X86.SepProp}
    (hCont : P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 8 []) :
    P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit
      (rmFn.blocks[0]!.ops.drop 31) (v0 :: .int .w64 0#64 :: envTail)
      (fun env' => wpTerm x86V4Arch .erased envCtx 0
        (wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit) PostB PostB
        rmFn.blocks[0]!.term env') := by
  have hTail : rmFn.blocks[0]!.ops.drop 31 =
      [.pure (.bin .and .w64) [1, 1], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0]] := by
    decide +kernel
  have hTerm : rmFn.blocks[0]!.term = .condBr 0 8 [] 1 [3] := by
    decide +kernel
  rw [hTail, hTerm]
  repeat prog_pure
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
  dsimp only [wpTerm, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
    Val.asBool_bool, BitVec.and_self, beq_self_eq_true, ↓reduceIte, envGetList, List.map]
  refine X86.Entails.trans (X86.Entails.of_eq (X86.emp_sepConj _).symm)
    (X86.sepConj_mono X86.Entails.rfl ?_)
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 8 []
  exact hCont

private theorem rmBlk0_enter_split {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {args : List Val} {P : X86.SepProp}
    (h : ∀ (k : List Val → X86.SepProp),
      (∀ v0 envTail Q,
        (Q ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 8 []) →
        Q ⊢ k (v0 :: .int .w64 0#64 :: envTail)) →
      P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit
        [.pure (.allocaAddr 0 0) [], .pure (.const .w64 0x28#64) [], .pure (.bin .add .w64) [1, 0],
         .pure (.const .w64 0#64) [], .store .w64 1 0,
         .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x30#64) [], .pure (.bin .add .w64) [1, 0],
         .pure (.const .w64 1#64) [], .store .w64 1 0,
         .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x38#64) [], .pure (.bin .add .w64) [1, 0],
         .pure (.const .w64 0#64) [], .store .w64 1 0,
         .call 1 0 [17, 16, 15, 14, 13, 12],
         .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x40#64) [], .pure (.bin .add .w64) [1, 0],
         .store .w64 0 3,
         .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x40#64) [], .pure (.bin .add .w64) [1, 0],
         .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x28#64) [], .pure (.bin .add .w64) [1, 0],
         .undef (.int .w64), .undef (.int .w64), .undef (.int .w64), .undef (.int .w64),
         .call 2 10 [7, 4, 3, 2, 1, 0]]
        args.reverse k) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 0 args := by
  have hLen : 0 < rmFn.blocks.length := by decide +kernel
  have hB0 : rmFn.blocks[0]? = some rmFn.blocks[0]! := by
    rw [List.getElem?_eq_getElem hLen, getElem!_pos rmFn.blocks 0 hLen]
  have hPre : rmFn.blocks[0]!.ops.take 31 =
      [.pure (.allocaAddr 0 0) [], .pure (.const .w64 0x28#64) [], .pure (.bin .add .w64) [1, 0],
       .pure (.const .w64 0#64) [], .store .w64 1 0,
       .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x30#64) [], .pure (.bin .add .w64) [1, 0],
       .pure (.const .w64 1#64) [], .store .w64 1 0,
       .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x38#64) [], .pure (.bin .add .w64) [1, 0],
       .pure (.const .w64 0#64) [], .store .w64 1 0,
       .call 1 0 [17, 16, 15, 14, 13, 12],
       .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x40#64) [], .pure (.bin .add .w64) [1, 0],
       .store .w64 0 3,
       .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x40#64) [], .pure (.bin .add .w64) [1, 0],
       .pure (.allocaAddr 0 0) [], .pure (.const .w64 0x28#64) [], .pure (.bin .add .w64) [1, 0],
       .undef (.int .w64), .undef (.int .w64), .undef (.int .w64), .undef (.int .w64),
       .call 2 10 [7, 4, 3, 2, 1, 0]] := by decide +kernel
  refine wpBlockTerm_enter_erased_eq (A := x86V4Arch) hB0 rfl ?_
  rw [← List.take_append_drop 31 rmFn.blocks[0]!.ops]
  change P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit
    (rmFn.blocks[0]!.ops.take 31 ++ rmFn.blocks[0]!.ops.drop 31) _ _
  rw [ProofLib.V4.wpOps_append x86V4Arch .erased envCtx cfg ab onExit, hPre]
  exact h _ (fun _ _ _ hC => rmBlk0_tail_ok hC)

private theorem rmBlk9_enter {envCtx : ProofLib.X86.V4.X86EnvCtx} {cfg : X86CallCfg}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect x86V4Arch.DivW) → Prop}
    {args : List Val} {P : X86.SepProp}
    (h : P ⊢ wpOps x86V4Arch .erased envCtx cfg ab onExit
      [.pure (.allocaAddr 0 0) [], .pure (.const .w64 0x30#64) [], .pure (.bin .add .w64) [1, 0],
       .load .w64 0,
       .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.bin .add .w64) [5, 0],
       .pure (.bin .add .w64) [2, 6],
       .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.bin .add .w64) [1, 0],
       .load .w8 0,
       .pure (.const .w8 0x0a#8) [], .pure (.cmp .ne .w8) [1, 0],
       .pure (.select (.int .w64)) [0, 12, 6],
       .pure (.const .w64 0#64) [], .undef (.int .w64)]
      args.reverse
      (fun env' => wpTerm x86V4Arch .erased envCtx 9
        (wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit) PostB PostB
        (.br 12 [11, 2, 1, 0, 11, 2]) env')) :
    P ⊢ wpBlockTerm x86V4Arch .erased envCtx cfg rmFn ab PostB PostB onExit 9 args := by
  have hLen : 9 < rmFn.blocks.length := by decide +kernel
  have hB9 : rmFn.blocks[9]? = some rmFn.blocks[9]! := by
    rw [List.getElem?_eq_getElem hLen, getElem!_pos rmFn.blocks 9 hLen]
  have hOps : rmFn.blocks[9]!.ops =
      [.pure (.allocaAddr 0 0) [], .pure (.const .w64 0x30#64) [], .pure (.bin .add .w64) [1, 0],
       .load .w64 0,
       .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.bin .add .w64) [5, 0],
       .pure (.bin .add .w64) [2, 6],
       .pure (.const .w64 0xffffffffffffffff#64) [], .pure (.bin .add .w64) [1, 0],
       .load .w8 0,
       .pure (.const .w8 0x0a#8) [], .pure (.cmp .ne .w8) [1, 0],
       .pure (.select (.int .w64)) [0, 12, 6],
       .pure (.const .w64 0#64) [], .undef (.int .w64)] := by decide +kernel
  have hTerm : rmFn.blocks[9]!.term = .br 12 [11, 2, 1, 0, 11, 2] := by decide +kernel
  refine wpBlockTerm_enter_erased_eq (A := x86V4Arch) hB9 rfl ?_
  rw [hOps, hTerm]
  exact h

private theorem rmBlk8_ok {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} {M : HbAllocModel} {netBudget : Nat}
    {stdin : List (BitVec 8)} {io : RustMainIO runCfg pl ctx M netBudget stdin tls}
    {ab : AllocaId → BitVec 64} {PostB : List Val → X86.SepProp}
    {vecCap : Nat} {bufPtr : BitVec 64}
    (hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true)
    (hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true)
    (hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true)
    (hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true)
    (hAb0Ne : ab 0 ≠ 0#64) (hMap0Al8 : (ab 0).toNat % 8 = 0) (hMap0Bd : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hMap40Ne : ab 0 + 0x40#64 ≠ 0#64) (hMap40Al8 : (ab 0 + 0x40#64).toNat % 8 = 0)
    (hMap40Bd : (ab 0 + 0x40#64).toNat + 32 ≤ 2 ^ 64)
    (hCmd60Bd : (ab 0 + 0x60#64).toNat + 24 ≤ 2 ^ 64)
    (hStdinLt64 : stdin.length < 2 ^ 64) (hStdinLeCap : stdin.length ≤ vecCap)
    (hVecCap64 : vecCap < 2 ^ 64)
    (hBufAddr : 0 < stdin.length → bufPtr ≠ 0#64 ∧ bufPtr.toNat + stdin.length < 2 ^ 64)
    (hBudOk : HashbrownPoolBudgetOk M netBudget stdin.length)
    (hFinishBupd :
      let lines := CaseStudies.Hashbrown.splitLines stdin
      let tooLong := lines.any (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length)
      let exitCode : BitVec 8 := if tooLong then 1#8 else 0#8
      let outExp : List (BitVec 8) := if tooLong then [] else (CaseStudies.Hashbrown.evalLines lines).1
      let errExp : List (BitVec 8) :=
        if tooLong then AsmCore.Process.bytesOfString "error: line too long\n"
        else (CaseStudies.Hashbrown.evalLines lines).2
      ∀ (v : BitVec 64), v.truncate 8 = exitCode →
        |==> (X86.ptsToUninit (ab 0) 136 ∗
          io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp) ⊢
        PostB [.int .w64 v]) :
    (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBuf vecCap bufPtr stdin ∗
      rmScratchFreePre ab ∗ io.StdoutRes true [] ∗ io.StderrRes []) ⊢
      wpBlockTerm x86V4Arch .erased (rustMainEnvCtx (M := M) io) (mkCallCfg tls) rmFn ab PostB PostB
        (fun o _ => runCfg.onExit o) 8 [] := by
  let lines := CaseStudies.Hashbrown.splitLines stdin
  let tooLong := lines.any (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length)
  let exitCode : BitVec 8 := if tooLong then 1#8 else 0#8
  let outExp : List (BitVec 8) := if tooLong then [] else (CaseStudies.Hashbrown.evalLines lines).1
  let errExp : List (BitVec 8) :=
    if tooLong then AsmCore.Process.bytesOfString "error: line too long\n"
    else (CaseStudies.Hashbrown.evalLines lines).2
  let envCtx : ProofLib.X86.V4.X86EnvCtx := rustMainEnvCtx (M := M) io
  let callCfg : X86CallCfg := mkCallCfg tls
  have hBlk7 : ∀ codeVal : BitVec 64, codeVal.truncate 8 = exitCode →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmScratchFree ab ∗
        (|==> (io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp))) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg rmFn ab PostB PostB (fun o _ => runCfg.onExit o) 7
        [.int .w64 codeVal] :=
    fun codeVal hCodeEq => rmBlk7_ok hCodeEq hFinishBupd
  have hBlk6 : ∀ (rcx6 : Val) (codeVal : BitVec 64), 0 < vecCap → codeVal.truncate 8 = exitCode →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> io.QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg rmFn ab PostB PostB (fun o _ => runCfg.onExit o) 6
        [rcx6, .int .w64 codeVal, .int .w64 (BitVec.ofNat 64 vecCap)] :=
    fun rcx6 codeVal hCapPos hCodeEq =>
      rmBlk6_ok hStdinLeCap hVecCap64 hCapPos hCodeEq
        (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bufPtr, vecCap, rfl⟩)))
        (hBlk7 codeVal hCodeEq)
  have hBlk5 : ∀ (rcx5 : Val) (codeVal : BitVec 64), codeVal.truncate 8 = exitCode →
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗
        rmVecBufRes (fun vc bp => |==> io.QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp) ⊢
      wpBlockTerm x86V4Arch .erased envCtx callCfg rmFn ab PostB PostB (fun o _ => runCfg.onExit o) 5
        [rcx5, .int .w64 codeVal] :=
    fun rcx5 codeVal hCodeEq =>
      rmBlk5_ok hStdinLeCap hVecCap64 (io.hQBufExitZero bufPtr) (hBlk7 codeVal hCodeEq)
        (fun rcx6 hPos => hBlk6 rcx6 codeVal hPos hCodeEq)
  dsimp only [rmVecHdrRes, X86.ptsToU64]
  prog_steps_block
  by_cases hEmp : stdin = []
  · have hLen0 : stdin.length = 0 := by simp [hEmp]
    have hLines0 : lines = [] := by simp [lines, CaseStudies.Hashbrown.splitLines, hEmp]
    have hTooLongF : tooLong = false := by simp [tooLong, hLines0]
    have hExit0 : exitCode = 0#8 := by simp [exitCode, hTooLongF]
    have hOut0 : outExp = [] := by simp [outExp, hTooLongF, hLines0, CaseStudies.Hashbrown.evalLines]
    have hErr0 : errExp = [] := by simp [errExp, hTooLongF, hLines0, CaseStudies.Hashbrown.evalLines]
    rw [hLen0, ite_eq_left (by decide)]
    prog_steps_block
    rw [hOut0, hErr0, hLen0] at hBlk5
    simp only [List.isEmpty_nil] at hBlk5
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, rmVecBufRes, X86.ptsToU64]; sep_perm : _ ⊢
      rmScratchFreePre ab ∗ io.QBuf vecCap bufPtr ∗
        (rmVecHdrRes ab vecCap bufPtr 0 ∗ X86.ptsTo bufPtr .full stdin ∗
         X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length) ∗
         io.StdoutRes true [] ∗ io.StderrRes [])) ?_
    refine X86.Entails.trans (X86.sepConj_mono (rmPreToFree ab)
      (X86.sepConj_mono (io.hQBufToExit vecCap bufPtr) X86.Entails.rfl)) ?_
    refine X86.Entails.trans (by dsimp only [rmVecBufRes]; sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr 0 ∗
        rmVecBufRes (fun vc bp => |==> io.QBufExit vc bp) vecCap bufPtr stdin ∗
        rmScratchFree ab ∗ io.StdoutRes true [] ∗ io.StderrRes []) ?_
    exact hBlk5 _ 0#64 (by simp [hExit0])
  · have hLenPos : 0 < stdin.length := by
      cases stdin with | nil => exact absurd rfl hEmp | cons _ _ => simp
    have hLenNe0 : (BitVec.ofNat 64 stdin.length == 0#64) = false := by
      refine beq_eq_false_iff_ne.mpr fun h => ?_
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hStdinLt64] at this
      omega
    obtain ⟨hBufNe0, hBufBd⟩ := hBufAddr hLenPos
    rw [ite_eq_right (by simp [hLenNe0])]
    dsimp only [rmVecBufRes]
    refine rmBlk9_enter ?_
    repeat prog_pure
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo (ab 0 + 0x30#64) .full (AsmCore.leBytes64 bufPtr) ∗ _) ?_
    prog_steps_block
    refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsTo bufPtr .full stdin ∗ _) ?_
    have hPred64 : BitVec.ofNat 64 stdin.length + 0xffffffffffffffff#64 =
        BitVec.ofNat 64 (stdin.length - 1) :=
      bv64_add_neg_one hLenPos hStdinLt64
    have hLastOff : bufPtr + BitVec.ofNat 64 stdin.length + 0xffffffffffffffff#64 =
        bufPtr + BitVec.ofNat 64 (stdin.length - 1) := by
      rw [BitVec.add_assoc, hPred64]
    refine wpOps_load_slice_u8_erased (A := x86V4Arch) (base := bufPtr) (dq := .full) (bs := stdin)
      (off := stdin.length - 1)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; exact hLastOff)
      (by omega) ?_
    change (X86.ptsTo bufPtr .full stdin ∗ _) ⊢ _
    repeat prog_pure
    refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
    dsimp only [wpTerm, envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    let core : List (BitVec 8) :=
      if stdin[stdin.length - 1]'(by omega) == 0x0a#8 then stdin.dropLast else stdin
    have hCoreEqTake : core = stdin.take core.length := by
      dsimp only [core]
      by_cases hNl : stdin[stdin.length - 1]'(by omega) = 0x0a#8
      · simp only [hNl, beq_self_eq_true, ↓reduceIte, dropLast_eq_take_pred stdin hLenPos,
          List.length_take, Nat.min_eq_left (by omega : stdin.length - 1 ≤ stdin.length)]
      · have hF : (stdin[stdin.length - 1]'(by omega) == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hNl
        simp only [hF, Bool.false_eq_true, ↓reduceIte, List.take_length]
    have hCoreLenLe : core.length ≤ stdin.length := by
      dsimp only [core]; split <;> simp [List.length_dropLast]
    have hCoreLenEq : (if (stdin[stdin.length - 1]'(by omega) != 0x0a#8) = true then
        BitVec.ofNat 64 stdin.length else BitVec.ofNat 64 stdin.length + 0xffffffffffffffff#64) =
        BitVec.ofNat 64 core.length := by
      dsimp only [core, bne]
      by_cases hNl : stdin[stdin.length - 1]'(by omega) = 0x0a#8
      · simp only [hNl, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_dropLast]
        exact hPred64
      · have hF : (stdin[stdin.length - 1]'(by omega) == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hNl
        simp only [hF, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    have hLinesEq : lines = CaseStudies.Hashbrown.splitOnByte 0x0a#8 core := by
      dsimp only [lines, CaseStudies.Hashbrown.splitLines, core]
      have hNotEmp : stdin.isEmpty = false := by
        cases stdin with | nil => exact absurd rfl hEmp | cons _ _ => rfl
      rw [ite_eq_right (by simp [hNotEmp]), getLast?_eq_getElem_pred hLenPos]
      by_cases hNl : stdin[stdin.length - 1]'(by omega) = 0x0a#8
      · simp [hNl]
      · have hF : (stdin[stdin.length - 1]'(by omega) == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hNl
        have hSF : (some (stdin[stdin.length - 1]'(by omega)) == some 0x0a#8) = false :=
          beq_eq_false_iff_ne.mpr fun h => hNl (Option.some.inj h)
        simp [hF, hSF]
    rw [hCoreLenEq]
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, rmVecBufRes, X86.ptsToU64]; sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBuf vecCap bufPtr stdin ∗
        rmScratchFreePre ab ∗ (io.StdoutRes true [] ∗ io.StderrRes [])) ?_
    refine (by
      have hSub0 : core.length - 0 = core.length := Nat.sub_zero _
      have hAdd0 : bufPtr + BitVec.ofNat 64 0 = bufPtr := BitVec.add_zero _
      have hStart := fun rsiAny => rmPrescan_ok (envCtx := envCtx) (cfg := callCfg) (ab := ab)
        (PostB := PostB) (onExit := fun o _ => runCfg.onExit o)
        (QBuf := io.QBuf) (Rest := io.StdoutRes true [] ∗ io.StderrRes [])
        (stdin := stdin) (core := core) (vecCap := vecCap) (bufPtr := bufPtr) (tooLong := tooLong)
        hStdinLt64 hCoreEqTake hCoreLenLe
        (fun rcx47 hTL => by
          have hExit1 : exitCode = 1#8 := by simp [exitCode, hTL]
          have hOut1 : outExp = [] := by simp [outExp, hTL]
          have hErr1 : errExp = AsmCore.Process.bytesOfString "error: line too long\n" := by simp [errExp, hTL]
          refine X86.Entails.trans (by dsimp only [rmVecBufRes]; sep_perm : _ ⊢
            io.QBuf vecCap bufPtr ∗
              (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ X86.ptsTo bufPtr .full stdin ∗
               X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length) ∗
               rmScratchFreePre ab ∗ io.StderrRes [] ∗ io.StdoutRes true [])) ?_
          refine X86.Entails.trans (X86.sepConj_mono (io.hQBufToExit vecCap bufPtr) X86.Entails.rfl) ?_
          refine X86.Entails.trans (by dsimp only [rmVecBufRes]; sep_perm : _ ⊢
            rmVecHdrRes ab vecCap bufPtr stdin.length ∗
              rmVecBufRes (fun vc bp => |==> io.QBufExit vc bp) vecCap bufPtr stdin ∗
              rmScratchFreePre ab ∗ io.StderrRes [] ∗ io.StdoutRes true []) ?_
          exact rmBlk47_ok rfl rfl
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨rfl, rfl, ab 0 + 0x40#64, pl.atomAddr cliLineTooLongStrAtom.id, 21#64,
                AsmCore.Process.bytesOfString "error: line too long\n", [], Or.inr ⟨rfl, rfl, rfl⟩, rfl⟩)))))))
            (fun rcx5 code5 hC5 => by
              have hBlk5' := hBlk5 rcx5 code5 (by rw [hC5, hExit1])
              rw [hOut1, hErr1] at hBlk5'
              simp only [List.isEmpty_nil] at hBlk5'
              exact X86.Entails.trans (by sep_perm) hBlk5'))
        (fun rcx20 rdx20 rsi20 hTLF => by
          have hExit0 : exitCode = 0#8 := by simp [exitCode, hTLF]
          have hOutEq : outExp = (CaseStudies.Hashbrown.evalLines lines).1 := by simp [outExp, hTLF]
          have hErrEq : errExp = (CaseStudies.Hashbrown.evalLines lines).2 := by simp [errExp, hTLF]
          exact rmBlk20_ok (M := M) (core := core) (netBudget := netBudget)
            hMap40Ne hMap40Al8 hMap40Bd (io.hQBufToPool vecCap bufPtr)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64,
              io.QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true, rfl⟩))))
            (fun rcx23 rbx23 => by
              have hLoop := rmCmdLoop_ok (M := M) (core := core) (io := io) (outExp := outExp) (errExp := errExp)
                hAl0 hAl10 hAl40 hAl50 hAb0Ne hMap0Al8 hMap0Bd hMap40Ne hMap40Al8 hMap40Bd hCmd60Bd
                hStdinLt64 hStdinLeCap hVecCap64 hBufNe0 hBufBd hCoreEqTake hCoreLenLe hBudOk hLinesEq
                (hBlk7 0#64 (by simp [hExit0])) (fun rcx6 hPos => hBlk6 rcx6 0#64 hPos (by simp [hExit0]))
                (core.length + 1) 0 rcx23 rbx23 [] [] true [] []
                (Nat.zero_le _) (by simp) (by simp [HbAllocModel.liveCost]) rfl
                (by simp)
                (by simp [hLinesEq, hOutEq, hErrEq, evalLines_eq_foldl])
              rw [Nat.sub_zero, BitVec.add_zero] at hLoop
              simp only [HbAllocModel.liveCost, liveTableCount, List.isEmpty_nil, ↓reduceIte] at hLoop
              exact X86.Entails.trans (by sep_perm) hLoop))
        (core.length + 1) false 0 rsiAny (Nat.zero_le _) (by simp) (by simp [tooLong, hLinesEq])
      have hInit12 : ∀ rsiAny,
          (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBuf vecCap bufPtr stdin ∗
            rmScratchFreePre ab ∗ (io.StdoutRes true [] ∗ io.StderrRes [])) ⊢
          wpBlockTerm x86V4Arch .erased envCtx callCfg rmFn ab PostB PostB (fun o _ => runCfg.onExit o) 12
            [.int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length), .int .w64 0#64, rsiAny,
             .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 core.length)] := fun rsiAny => by
        have h := hStart rsiAny
        rw [hSub0, hAdd0] at h
        exact h
      exact hInit12 _)

/-- Whole-atom ProofLib V5 proof of `hashbrown_cli::main` (`CaseStudies.Hashbrown.X86.RustMain`),
    composing `HashbrownX86MapOps` (all 10 verified `U64Map` operations) and single-heap
    `RustMainIO`, and matching `Main.rustMainFnSpec` and `Spec.Core`'s `splitLines` / `evalLines`
    specification under `HashbrownPoolBudgetOk`. -/
public theorem hbRustMain_fnSpecAt {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (stdin : List (BitVec 8)) (netBudget : Nat)
    (ops : HashbrownX86MapOps runCfg pl ctx M tls)
    (io : RustMainIO runCfg pl ctx M netBudget stdin tls)
    (hBudOk : HashbrownPoolBudgetOk M netBudget stdin.length)
    (hClearStack : max 32 (24 + 8 + ops.clearMemsetStackNeed) ≤ 16000)
    (hDropStack : ops.dropStackNeed ≤ 16000)
    (hWithCapStack : max 64 (64 + max ops.withCapAllocStackNeed ops.withCapMemsetStackNeed) ≤ 16000)
    (hInsertStack : ops.insertStackNeed ≤ 16000)
    (hCode : ctx ⊢ CodeAtomLoaded rustMainAtom pl)
    (hSwitchTable : ctx ⊢ RODataAtomLoaded rustMainSwitchTableAtom pl)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hStdinDef : pl.isUndefWeakTarget (.sym stdinSym false) = false)
    (hReadDef : pl.isUndefWeakTarget (.sym stdinReadToEndSym false) = false)
    (hErrDropDef : pl.isUndefWeakTarget (.sym ioErrCustomDropSym false) = false)
    (hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (hNewDef : pl.isUndefWeakTarget (.sym "hashbrown_new" false) = false)
    (hRemoveDef : pl.isUndefWeakTarget (.sym "hashbrown_remove" false) = false)
    (hStderrWDef : pl.isUndefWeakTarget (.sym stderrWriteAllSym false) = false)
    (hContainsDef : pl.isUndefWeakTarget (.sym "hashbrown_contains_key" false) = false)
    (hGetDef : pl.isUndefWeakTarget (.sym "hashbrown_get" false) = false)
    (hIsEmptyDef : pl.isUndefWeakTarget (.sym "hashbrown_is_empty" false) = false)
    (hInsertDef : pl.isUndefWeakTarget (.sym "hashbrown_insert" false) = false)
    (hDropDef : pl.isUndefWeakTarget (.sym "hashbrown_drop" false) = false)
    (hWithCapDef : pl.isUndefWeakTarget (.sym "hashbrown_with_capacity" false) = false)
    (hLenDef : pl.isUndefWeakTarget (.sym "hashbrown_len" false) = false)
    (hClearDef : pl.isUndefWeakTarget (.sym "hashbrown_clear" false) = false)
    (hPrintDef : pl.isUndefWeakTarget (.sym printSym false) = false)
    (hStderrInstDef : pl.isUndefWeakTarget (.sym stderrInstanceSym false) = false) :
    let lines := CaseStudies.Hashbrown.splitLines stdin
    let tooLong := lines.any (fun l => CaseStudies.Hashbrown.MaxLineLen < l.length)
    let exitCode : BitVec 8 := if tooLong then 1#8 else 0#8
    let outExp : List (BitVec 8) := if tooLong then [] else (CaseStudies.Hashbrown.evalLines lines).1
    let errExp : List (BitVec 8) :=
      if tooLong then AsmCore.Process.bytesOfString "error: line too long\n"
      else (CaseStudies.Hashbrown.evalLines lines).2
    FnSpecAt runCfg (pl.atomAddr rustMainAtom.id) ctx
      (rustMainFnSpec
        (io.PStdin ∗ io.StdoutRes true [] ∗ io.StderrRes [])
        (io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp)
        16384 exitCode tls) := by
  intro lines tooLong exitCode outExp errExp
  have hStdinLt64 : stdin.length < 2 ^ 64 := by
    have hMax := hBudOk.1
    dsimp only [Pure.PureMaxStdin] at hMax
    omega
  have hExt := rustMain_envCtx_ext_ok ops io hClearStack hDropStack hWithCapStack hInsertStack
    hCode hSwitchTable hNoExt hStdinDef hReadDef hErrDropDef hDeallocDef hNewDef hRemoveDef
    hStderrWDef hContainsDef hGetDef hIsEmptyDef hInsertDef hDropDef hWithCapDef hLenDef
    hClearDef hPrintDef hStderrInstDef
  have hLower := rNvCsbrTBXTtLVdp_13hashbrown_cli4mainLowerCert hExt
  refine FnSpec.of_wpFnTerm_ctx hLower fun ab args hAbPred => ?_
  let envCtx : ProofLib.X86.V4.X86EnvCtx := rustMainEnvCtx (M := M) io
  let callCfg : X86CallCfg := mkCallCfg tls
  let Post : List Val → X86.SepProp := fun rets =>
    ⌜∃ v : BitVec 64, rets = [.int .w64 v] ∧ v.truncate 8 = exitCode⌝ ∗
    io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp
  let PostB : List Val → X86.SepProp := fun rets =>
    |==> (midAllocaRes x86V4Arch.logic rmFn.allocas ab ∗ Post rets)
  have hAlRes : midAllocaRes x86V4Arch.logic rmFn.allocas ab =
      (⌜(ab 0).toNat + 136 ≤ 2 ^ 64⌝ ∗ X86.ptsToUninit (ab 0) 136 ∗ X86.emp) := rfl
  obtain ⟨hAb0Al16, hAb0Ne⟩ := ab0_align16_of_abPred hAbPred
  dsimp only [rustMainFnSpec]
  conv => lhs; rw [hAlRes]
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 136 ≤ 2 ^ 64⌝ ∗
    (X86.ptsToUninit (ab 0) 136 ∗
      io.PStdin ∗ io.StdoutRes true [] ∗ io.StderrRes [])) ?_
  refine X86.pure_sepConj_elim_left fun hAb0Bd => ?_
  obtain ⟨⟨hMap40Ne, hMap40Al8, hMap40Bd⟩, ⟨_, hMap0Al8, hMap0Bd⟩, hCmd60Bd⟩ :=
    ab0_sub_bounds hAb0Al16 hAb0Ne hAb0Bd
  have hAl0 : ((ab 0 + 0#64) &&& 15#64 == 0#64) = true := align16_add_mul16_eq_zero hAb0Al16 0#64 rfl
  have hAl10 : ((ab 0 + 0x10#64) &&& 15#64 == 0#64) = true := align16_add_mul16_eq_zero hAb0Al16 0x10#64 rfl
  have hAl40 : ((ab 0 + 0x40#64) &&& 15#64 == 0#64) = true := align16_add_mul16_eq_zero hAb0Al16 0x40#64 rfl
  have hAl50 : ((ab 0 + 0x50#64) &&& 15#64 == 0#64) = true := align16_add_mul16_eq_zero hAb0Al16 0x50#64 rfl
  have hFinishBupd : ∀ (v : BitVec 64), v.truncate 8 = exitCode →
      |==> (X86.ptsToUninit (ab 0) 136 ∗
        io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp) ⊢
      PostB [.int .w64 v] := by
    intro v hv
    dsimp only [PostB, Post]
    rw [hAlRes]
    refine X86.bupd_mono ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0) 136 ∗ X86.emp) ∗
      (io.QEnd ∗ io.StdoutRes outExp.isEmpty outExp ∗ io.StderrRes errExp)) ?_
    exact X86.sepConj_mono (X86.pure_sepConj_intro_left hAb0Bd X86.Entails.rfl)
      (X86.pure_sepConj_intro_left ⟨v, rfl, hv⟩ X86.Entails.rfl)
  dsimp only [wpFnTerm]
  change _ ⊢ wpBlockTerm x86V4Arch .erased envCtx callCfg rmFn ab PostB PostB (fun o _ => runCfg.onExit o) 0 args
  conv => lhs; rw [ptsToUninit_136_split (ab 0), ptsToUninit_32_split8_24 (ab 0 + 0x40#64)]
  refine rmBlk0_enter_split fun k hk => ?_
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 0x28#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64) (a := ab 0 + 0x28#64)
    (by norm_rm) ?_
  change (X86.ptsTo (ab 0 + 0x28#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ _) ⊢ _
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 0x30#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64) (a := ab 0 + 0x30#64)
    (by norm_rm) ?_
  change (X86.ptsTo (ab 0 + 0x30#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗ _) ⊢ _
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 0x38#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64) (a := ab 0 + 0x38#64)
    (by norm_rm) ?_
  change (X86.ptsTo (ab 0 + 0x38#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗ _) ⊢ _
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule x86V4Arch envCtx callCfg ab (fun o _ => runCfg.onExit o)
    (spec := rustMainStdinV4Spec io.stdinHandle io.PStdin io.PRead)
    (Or.inl ⟨rfl, rfl, rfl⟩)
    (F := X86.ptsToU64 (ab 0 + 0x28#64) .full 0#64 ∗
          X86.ptsToU64 (ab 0 + 0x30#64) .full 1#64 ∗
          X86.ptsToU64 (ab 0 + 0x38#64) .full 0#64 ∗
          X86.ptsToUninit (ab 0) 32 ∗ X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
          X86.ptsToUninit (ab 0 + 0x40#64) 8 ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
          X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗ X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
          X86.ptsToUninit (ab 0 + 0x80#64) 8 ∗
          io.StdoutRes true [] ∗ io.StderrRes [])
    (by dsimp only [rustMainStdinV4Spec, X86.ptsToU64, Val.encodeLE, Val.as64, Val.asInt]; change _ ⊢ (_ ∗ _); sep_perm) ?_
  intro rets1
  dsimp only [rustMainStdinV4Spec]
  change ((⌜rets1 = [.int .w64 io.stdinHandle]⌝ ∗ io.PRead) ∗ _) ⊢ _
  refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
  refine X86.pure_sepConj_elim_left fun hRets1 => ?_
  subst hRets1
  repeat prog_pure
  refine X86.Entails.trans (by sep_perm : _ ⊢ X86.ptsToUninit (ab 0 + 0x40#64) 8 ∗ _) ?_
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := x86V4Arch) (w := .w64) (a := ab 0 + 0x40#64)
    (by norm_rm) ?_
  change (X86.ptsTo (ab 0 + 0x40#64) .full (Val.encodeLE .w64 (.int .w64 io.stdinHandle)) ∗ _) ⊢ _
  repeat prog_pure
  repeat refine ProofLib.V4.Tactics.wpOps_undef_erased (A := x86V4Arch) fun _ _ => ?_
  repeat prog_pure
  let specRead := rustMainReadToEndV4Spec (ab 0 + 0x40#64) (ab 0 + 0x28#64) io.stdinHandle
    0 1#64 [] stdin io.PRead io.QBuf
  refine wpOps_call_erased_args
    (argVals := [.int .w64 (ab 0 + 0x40#64), .int .w64 (ab 0 + 0x28#64), _, _, _, _])
    (spec := specRead) rfl
    (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 0x40#64, ab 0 + 0x28#64, rfl⟩))
    (F := X86.ptsToUninit (ab 0) 32 ∗ X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
          X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
          X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗ X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
          X86.ptsToUninit (ab 0 + 0x80#64) 8 ∗
          io.StdoutRes true [] ∗ io.StderrRes []) ?_ ?_
  · dsimp only [specRead, rustMainReadToEndV4Spec]
    have hA30 : ab 0 + 0x28#64 + 8#64 = ab 0 + 0x30#64 := by bv_omega
    have hA38 : ab 0 + 0x28#64 + 16#64 = ab 0 + 0x38#64 := by bv_omega
    rw [hA30, hA38]
    simp only [List.length_nil, Nat.sub_zero, X86.ptsTo_nil, X86.ptsToUninit_zero, X86.emp_sepConj]
    refine X86.Entails.trans ?_ (X86.sepConj_mono (X86.pure_sepConj_intro_left ⟨trivial, trivial⟩ X86.Entails.rfl) X86.Entails.rfl)
    dsimp only [X86.ptsToU64, Val.encodeLE, Val.as64, Val.asInt]
    sep_perm
  · intro rets2
    dsimp only [specRead, rustMainReadToEndV4Spec]
    have hA30 : ab 0 + 0x28#64 + 8#64 = ab 0 + 0x30#64 := by bv_omega
    have hA38 : ab 0 + 0x28#64 + 16#64 = ab 0 + 0x38#64 := by bv_omega
    conv => lhs; rw [hA30, hA38]; simp only [List.length_nil, Nat.zero_add, List.nil_append]
    change ((∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64, _) ∗ _) ⊢ _
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun vecCap => ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun bufPtr => ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      ⌜rets2 = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 stdin.length)] ∧
        stdin.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗ _) ?_
    refine X86.pure_sepConj_elim_left fun ⟨hRets2, hStdinLeCap, hVecCap64⟩ => ?_
    subst hRets2
    refine X86.Entails.trans (by sep_perm : _ ⊢ io.QBuf vecCap bufPtr ∗ _) ?_
    refine X86.Entails.trans (X86.sepConj_mono (io.hQBufAddr vecCap bufPtr hStdinLeCap) X86.Entails.rfl) ?_
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.pure_sepConj_elim_left fun hBufAddr => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := x86V4Arch) ?_
    refine hk _ _ _ ?_
    have hInitPre :
        (X86.ptsToUninit (ab 0) 32 ∗ X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
         X86.ptsToU64 (ab 0 + 0x40#64) .full io.stdinHandle ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
         X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗ X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
         X86.ptsToUninit (ab 0 + 0x80#64) 8) ⊢ rmScratchFreePre ab := by
      dsimp only [rmScratchFreePre]
      rw [ptsToUninit_32_split16 (ab 0)]
      refine X86.Entails.trans (by sep_perm : _ ⊢
        X86.ptsToUninit (ab 0) 16 ∗ X86.ptsToUninit (ab 0 + 0x10#64) 16 ∗
        X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
        X86.ptsToU64 (ab 0 + 0x40#64) .full io.stdinHandle ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
        X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗ X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x80#64) 8) ?_
      exact X86.sepConj_mono (X86.bupd_intro _)
        (X86.sepConj_mono (X86.bupd_intro _)
          (X86.sepConj_mono X86.Entails.rfl
            (X86.sepConj_mono (ptsToU64_to_uninit8 _ _)
              (X86.sepConj_mono X86.Entails.rfl
                (X86.sepConj_mono (X86.bupd_intro _)
                  (X86.sepConj_mono (X86.bupd_intro _) (X86.bupd_intro _)))))))
    refine X86.Entails.trans (by dsimp only [rmVecHdrRes, rmVecBufRes, X86.ptsToU64]; sep_perm : _ ⊢
      (X86.ptsToUninit (ab 0) 32 ∗ X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
       X86.ptsToU64 (ab 0 + 0x40#64) .full io.stdinHandle ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
       X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗ X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
       X86.ptsToUninit (ab 0 + 0x80#64) 8) ∗
      (rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBuf vecCap bufPtr stdin ∗
        io.StdoutRes true [] ∗ io.StderrRes [])) ?_
    refine X86.Entails.trans (X86.sepConj_mono hInitPre X86.Entails.rfl) ?_
    refine X86.Entails.trans (by sep_perm : _ ⊢
      rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes io.QBuf vecCap bufPtr stdin ∗
        rmScratchFreePre ab ∗ io.StdoutRes true [] ∗ io.StderrRes []) ?_
    exact rmBlk8_ok hAl0 hAl10 hAl40 hAl50 hAb0Ne hMap0Al8 hMap0Bd hMap40Ne hMap40Al8 hMap40Bd
      hCmd60Bd hStdinLt64 hStdinLeCap hVecCap64 hBufAddr hBudOk hFinishBupd

end CaseStudies.Hashbrown.X86
