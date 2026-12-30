/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves
import LibsignalBinary.Proofs.Cli.MainRun1b
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRun1
import LibsignalBinary.Proofs.Common.FastSep
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli::run` `Call::Init` Helpers, Error-Unwind Chain, & `me = none` Arm (`Cli.MainRunInit1`)

ProofLib V5 helpers for `Call::Init`:
- ROData accessors, `bupd` slot-forgetting helpers, and `SpeDetached6` packing;
- SROA error-cleanup chain `B287 → B288 → B289..B291 → B292..B294 → B295..B296 → B297..B299 → B300..B301 → B302`
  over `MainRun1a.cliRunFnSplit` and `MainRunEpilogue.run_b302_ok`;
- `Call::Init` `me = none` early-exit arm (`B52 → B69 → B302`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunInit1
open scoped LibsignalBinary.Proofs.Common.FastSep
open scoped LibsignalBinary.Proofs.Common.IpmBalance

open Arm64
open Arm64.Process (ProcessOutcome)
open ProofLib.V4 (AllocaId Val W Op Term wpOps)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit ptsTo_append ptsToUninit_add bupd_mono sepConj_mono sepConj_mono_left
  sepConj_mono_right pure_sepConj_intro_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded ObjDataAtom)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.LinkBase (CliAllLoadedCtx cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own SignalProtocolErrorAnyOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliCallOwn CliRunResultOwn StoresState StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx CliMainDataCtxPart1 CliMainDataCtxPart2)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (CliStoresDropPlacement CliStoresDropLoadedCtx)
open LibsignalBinary.Proofs.Cli.MainRunDefs (VecU8Tail)
open LibsignalBinary.Proofs.Cli.MainRunReloc (SpeDetached SpeDetached6 speAnyOwn_reattach6)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero
  bupd_vecTail_to_raw elimUninit_pack_err_sret)
open LibsignalBinary.Proofs.Cli.MainRun1a (cliRunFnSplit runWpBlock runWpOps RunAbOk)
open LibsignalBinary.Proofs.Cli.MainRun1b (sepExists_l pure_l exists_intro_r bupd_elim_l
  bupd_merge bupd_forget_u64 bupd_forget_u32 bupd_forget_bytes
  elimBupd_runWpBlock_of_head_ok elimBupd_runWpOps_of_pureThenBupd
  elimUninit_runWpBlock_of_head_load
  cliAddressOwn_split_w128 cliAddressOwn_of_w128 bupd_cliAddressOwn_to_drop_hdr)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (run_b302_ok run_call_dealloc run_call_drop_spe)
open LibsignalBinary.Proofs.Cli.MainRun1 (hrm_to_main_data1 hrm_to_main_data2 extract_ro_pts_bnd)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_54Atom
  lanon_003f00a79e91920624d59726495b7b90_50Atom
  lanon_003f00a79e91920624d59726495b7b90_13Atom
  lanon_003f00a79e91920624d59726495b7b90_34Atom
  lanon_003f00a79e91920624d59726495b7b90_35Atom
  lanon_003f00a79e91920624d59726495b7b90_61Atom
  lanon_003f00a79e91920624d59726495b7b90_62Atom
  lanon_003f00a79e91920624d59726495b7b90_65Atom
  lanon_003f00a79e91920624d59726495b7b90_67Atom
  cst16_offa0Atom cst4_offcAtom
)

/-! ## 1. ROData Extractors & Basic Frame/Heap Helpers -/

theorem hrm_to_memcpy {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

theorem hrm_to_io {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ IoLoadedCtx pl :=
  Entails.trans (cliAllLoadedCtx_to_mainCore h) (by unfold CliMainCoreLoadedCtx; sep_cancel)

theorem hrm_ro_50 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_50Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_13 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_13Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_34 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_34Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_35 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_35Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_61 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_61Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_62 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_62Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)

theorem hrm_ro_a0 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cst16_offa0Atom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_0c {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded cst4_offcAtom pl :=
  Entails.trans (hrm_to_main_data1 h) (by unfold CliMainDataCtxPart1; sep_cancel)

theorem hrm_ro_65 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_65Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)

theorem hrm_ro_67 {pl : LinkPlacement} {ctx : SepProp} (h : ctx ⊢ CliAllLoadedCtx pl) :
    ctx ⊢ RODataAtomLoaded lanon_003f00a79e91920624d59726495b7b90_67Atom pl :=
  Entails.trans (hrm_to_main_data2 h) (by unfold CliMainDataCtxPart2; sep_cancel)

theorem bupd_forget_u64_2 (p : BitVec 64) {p1 : BitVec 64} (w0 w1 : BitVec 64)
    (hp1 : p + 8#64 = p1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
    (ptsToU64 p .full w0 ∗ ptsToU64 p1 .full w1) ⊢ |==> ptsToUninit p 16 := by
  subst hp1
  refine Entails.trans (sepConj_mono (bupd_forget_u64 p w0) (bupd_forget_u64 (p + 8#64) w1))
    (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]
  exact Entails.rfl

theorem bupd_forget_u64_3 (p : BitVec 64) {p1 p2 : BitVec 64} (w0 w1 w2 : BitVec 64)
    (hp1 : p + 8#64 = p1 := by simp only [BitVec.add_assoc, BitVec.reduceAdd])
    (hp2 : p + 16#64 = p2 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]) :
    (ptsToU64 p .full w0 ∗ ptsToU64 p1 .full w1 ∗ ptsToU64 p2 .full w2) ⊢
      |==> ptsToUninit p 24 := by
  subst hp1 hp2
  refine Entails.trans (sepConj_mono (bupd_forget_u64 p w0)
    (sepConj_mono (bupd_forget_u64 (p + 8#64) w1) (bupd_forget_u64 (p + 16#64) w2)))
    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_)))
  rw [ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem bupd_reclaim_init_call56 (callPtr : BitVec 64) (q0 q1 : BitVec 128) (w4 w5 w6 : BitVec 64) :
    (ptsToU128 callPtr .full q0 ∗ ptsToU128 (callPtr + 16#64) .full q1 ∗
      ptsToU64 (callPtr + 32#64) .full w4 ∗ ptsToU64 (callPtr + 40#64) .full w5 ∗
      ptsToU64 (callPtr + 48#64) .full w6) ⊢ |==> ptsToUninit callPtr 56 := by
  refine Entails.trans
    (sepConj_mono (bupd_forget_bytes callPtr (leBytes128 q0) (n := 16) (by simp))
      (sepConj_mono (bupd_forget_bytes (callPtr + 16#64) (leBytes128 q1) (n := 16) (by simp))
        (bupd_forget_u64_3 (callPtr + 32#64) w4 w5 w6)))
    (Entails.trans (sepConj_mono_right _ (bupd_merge _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_)))
  have hEq : ptsToUninit callPtr 56 =
      ptsToUninit callPtr 16 ∗ ptsToUninit (callPtr + 16#64) 16 ∗ ptsToUninit (callPtr + 32#64) 24 := by
    rw [ptsToUninit_add (addr := callPtr) (m := 16) (n := 40) (by decide),
        ptsToUninit_add (addr := callPtr + 16#64) (m := 16) (n := 24) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq hEq.symm

theorem pack_spe_copy_detached6 (block : BitVec 64 → Nat → SepProp)
    {tag : Nat} (hcopy : Protocol.DefsLayout.isSpeCopyTag tag = true)
    (w1 w2 w3 w4 w5 : BitVec 64) :
    emp ⊢ SpeDetached6 block (Protocol.DefsLayout.speTagBaseWord + BitVec.ofNat 64 tag) w1 w2 w3 w4 w5 := by
  dsimp only [SpeDetached6]; unfold SpeDetached
  refine Entails.trans ?_
    (sepExists_intro _ (.copy tag (leBytes64 w1 ++ leBytes64 w2 ++ leBytes64 w3 ++ leBytes64 w4 ++ leBytes64 w5)))
  dsimp only
  exact pure_sepConj_intro_left ⟨hcopy, rfl, rfl, rfl⟩ Entails.rfl

theorem elimUninit_b302 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} (storesPtr bCapW bPtr : BitVec 64) :
    AtomSep.IPM.ElimUninit (runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 302
      [Val.int .w64 storesPtr, Val.int .w64 bCapW, Val.int .w64 bPtr]) := by
  dsimp only [runWpBlock]
  have hStep := ProofLib.V4.wpBlockTerm_eq_step (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
    .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
    retPost tailPost (fun o _ => onExit o) 302
    [Val.int .w64 storesPtr, Val.int .w64 bCapW, Val.int .w64 bPtr]
  rw [hStep]
  dsimp only [ProofLib.V4.wpBlockStep]
  have hB302 : cliRunFnSplit.blocks[302]? = some
      { params := [.int .w64, .int .w64, .int .w64],
        ops := [Op.pure (.const .w64 0#64) [], Op.pure (.cmp .eq .w64) [2, 0]],
        term := .condBr 0 304 [4] 303 [4, 3, 2] } := by decide
  rw [hB302]
  change AtomSep.IPM.ElimUninit (emp ∗ emp ∗
    (if (bCapW == 0#64) = true then
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 304 [Val.int .w64 storesPtr]
    else
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 303
        [Val.int .w64 storesPtr, Val.int .w64 bCapW, Val.int .w64 bPtr]))
  rw [AtomSep.emp_sepConj, AtomSep.emp_sepConj]
  by_cases h0 : (bCapW == 0#64) = true
  · simp only [h0, ↓reduceIte]
    exact elimUninit_runWpBlock_of_head_load 304 (by decide) [Val.int .w64 storesPtr]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    dsimp only [runWpBlock]
    have hStep303 := ProofLib.V4.wpBlockTerm_eq_step (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
      retPost tailPost (fun o _ => onExit o) 303
      [Val.int .w64 storesPtr, Val.int .w64 bCapW, Val.int .w64 bPtr]
    rw [hStep303]
    dsimp only [ProofLib.V4.wpBlockStep]
    have hB303 : cliRunFnSplit.blocks[303]? = some
        { params := [.int .w64, .int .w64, .int .w64],
          ops := [Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 1],
                  Op.pure (.const .w64 0#64) [], Op.pure (.bin .or .w64) [0, 4],
                  Op.pure (.const .w32 1#32) [], Op.pure (.zext .w32 .w64) [0],
                  Op.call 6 5 [4, 2, 0]],
          term := .br 304 [8] } := by decide
    rw [hB303]
    change AtomSep.IPM.ElimUninit (emp ∗ runWpOps (onExit := onExit) pl ctx maxCallee ab
      [.call 6 5 [4, 2, 0]] _ _)
    rw [AtomSep.emp_sepConj]
    exact MainRun1a.run_wpOps_elimUninit_call (by decide)

/-! ## 2. SROA Bitvector Reassembly for `B300` (`+0x2bf0`) -/

@[expose] def SroaSpeV5 (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16
    w0 w1 w2 w3 w4 w5 : BitVec 64) : Prop :=
  v12 = w0 ∧
  v9.truncate 32 = w1.truncate 32 ∧
  v23.truncate 32 = (w1 >>> 32).truncate 32 ∧
  (v27 &&& 0x00ffffffffffffff#64) = (w2 &&& 0x00ffffffffffffff#64) ∧
  v16.truncate 8 = (w2 >>> 56).truncate 8 ∧
  v22.truncate 8 = w3.truncate 8 ∧
  v15.truncate 24 = (w3 >>> 8).truncate 24 ∧
  v14.truncate 24 = (w3 >>> 32).truncate 24 ∧
  v28.truncate 8 = (w3 >>> 56).truncate 8 ∧
  v11 = w4 ∧
  v13 = w5

private theorem mask56_bit : ∀ j : Fin 64, (0x00ffffffffffffff#64 : BitVec 64)[j.1] = decide (j.1 < 56) := by decide
private theorem mask8_bit : ∀ j : Fin 64, (255#64 : BitVec 64)[j.1] = decide (j.1 < 8) := by decide
private theorem mask24_bit64 : ∀ j : Fin 64, (16777215#64 : BitVec 64)[j.1] = decide (j.1 < 24) := by decide

private theorem sroa_v5_w1 {v9 v23 w1 : BitVec 64}
    (h9 : v9.truncate 32 = w1.truncate 32) (h23 : v23.truncate 32 = (w1 >>> 32).truncate 32) :
    BitVec.zeroExtend 64 (v9.truncate 32) ||| (v23 <<< 32) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h9' := congrArg (fun v => v.getLsbD i) h9
  have h23' := congrArg (fun v => v.getLsbD (i - 32)) h23
  by_cases h32 : i < 32
  · simp [hi, h32] at h9' ⊢; exact h9'
  · have hge : 32 ≤ i := by omega
    have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hi, h32, hge, hsub, hadd] at h23' ⊢; exact h23'

private theorem sroa_v5_w2 {v27 v16 w2 : BitVec 64}
    (h27 : v27 &&& 0x00ffffffffffffff#64 = w2 &&& 0x00ffffffffffffff#64)
    (h16 : v16.truncate 8 = (w2 >>> 56).truncate 8) :
    ProofLib.V4.bvInsertBits 56 8 v27 v16 = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [ProofLib.V4.bvInsertBits_getLsbD 56 8 v27 v16 hi]
  have h27' := congrArg (fun v => v.getLsbD i) h27
  have h16' := congrArg (fun v => v.getLsbD (i - 56)) h16
  have m56 := mask56_bit ⟨i, hi⟩
  by_cases h56 : i < 56
  · have hno : ¬(56 ≤ i ∧ i < 56 + 8) := by omega
    simp [hno]; simp [hi, h56, m56] at h27'; exact h27'
  · have hyes : 56 ≤ i ∧ i < 56 + 8 := by omega
    have hs8 : i - 56 < 8 := by omega
    have hadd : 56 + (i - 56) = i := by omega
    simp [hyes]; simp [hi, hs8, hadd] at h16'; exact h16'

private theorem sroa_v5_w3 {v22 v15 v14 v28 w3 : BitVec 64}
    (h22 : v22.truncate 8 = w3.truncate 8)
    (h15 : v15.truncate 24 = (w3 >>> 8).truncate 24)
    (h14 : v14.truncate 24 = (w3 >>> 32).truncate 24)
    (h28 : v28.truncate 8 = (w3 >>> 56).truncate 8) :
    ((BitVec.zeroExtend 64 (v14.truncate 32 &&& 16777215#32) <<< 32) ||| (v28 <<< 56)) |||
      ProofLib.V4.bvInsertBits 0 8 (BitVec.zeroExtend 64 (v15.truncate 32 <<< 8)) v22 = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, ProofLib.V4.bvInsertBits_getLsbD 0 8 _ v22 hi]
  have h22' := congrArg (fun v => v.getLsbD i) h22
  have h15' := congrArg (fun v => v.getLsbD (i - 8)) h15
  have h14' := congrArg (fun v => v.getLsbD (i - 32)) h14
  have h28' := congrArg (fun v => v.getLsbD (i - 56)) h28
  by_cases h8 : i < 8
  · have h32 : i < 32 := by omega
    have h56 : i < 56 := by omega
    simp [hi, h8, h32, h56] at h22' ⊢; exact h22'
  · by_cases h32 : i < 32
    · have h56 : i < 56 := by omega
      have s24 : i - 8 < 24 := by omega
      have a8 : 8 + (i - 8) = i := by omega
      simp [hi, h8, h32, h56, s24, a8] at h15' ⊢; exact h15'
    · by_cases h56 : i < 56
      · have g32 : 32 ≤ i := by omega
        have s24 : i - 32 < 24 := by omega
        have s32 : i - 32 < 32 := by omega
        have s64 : i - 32 < 64 := by omega
        have a32 : 32 + (i - 32) = i := by omega
        have m24 := mask24_bit64 ⟨i - 32, s64⟩
        simp [hi, h8, h32, h56, g32, s24, s32, a32, m24] at h14' ⊢; exact h14'
      · have g32 : 32 ≤ i := by omega
        have ns24 : ¬(i - 32 < 24) := by omega
        have s32 : i - 32 < 32 := by omega
        have s64 : i - 32 < 64 := by omega
        have s8 : i - 56 < 8 := by omega
        have a56 : 56 + (i - 56) = i := by omega
        have m24 := mask24_bit64 ⟨i - 32, s64⟩
        simp [hi, h8, h32, h56, g32, ns24, s32, s8, a56, m24] at h28' ⊢; exact h28'

/-! ## 3. Shared `Call::Init` Error-Unwind Chain (`B69`, `B300..B301`, `B297..B299`, `B295..B296`, `B292..B294`, `B287..B291`) -/

theorem runWpBlock_congr_args {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : ProofLib.V4.BlockId}
    {P : SepProp} {args₁ args₂ : List Val} (hEq : args₁ = args₂)
    (h : P ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost bid args₂) :
    P ⊢ runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost bid args₁ :=
  hEq ▸ h

/-- `B69` (`+0x0860`): writes `-1` to `sretPtr` and jumps to `B302` (`MainRunEpilogue.run_b302_ok`). -/
theorem run_b69_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr bPtr pPtr : BitVec 64) (bCap pCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit sretPtr 344 ∗
      RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 69
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 bCap), Val.int .w64 bPtr] := by
  have hSplitSret : ptsToUninit sretPtr 344 ⊢ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 336 :=
    Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide))
  refine Entails.trans (sepConj_mono_left _ hSplitSret) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ _)
    (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
      (elimUninit_b302 storesPtr (BitVec.ofNat 64 bCap) bPtr) hsret ?_)
  refine Entails.trans (by sep_perm)
    (run_b302_ok m storesPtr bPtr pPtr bCap pCap pa sa st
      (CliRunResultOwn pl m.Block sretPtr none ∗ F)
      hpl_d hctx_d hrt hm hStack hb63 hp63 ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (ab 0 + 680#64) .full pPtr) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 672#64) (BitVec.ofNat 64 pCap) pPtr)) ?_
  refine bupd_elim_l (Entails.trans (by sep_perm) hRet)

/-- `B300..B301` (`+0x2bf0..+0x2c54`): reassembles `SpeDetached6` at `ab 0 + 1232`, drops `SPE`,
writes `-1` to `sretPtr`, frees `lPtr` (`B301`), and jumps to `B302`. -/
theorem run_b300_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr lPtr bPtr pPtr : BitVec 64) (lCap bCap pCap : Nat)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit (ab 0 + 440#64) 24 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 300
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 v27, Val.int .w64 v23, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v22,
         Val.int .w64 v12, Val.int .w64 v11, Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15,
         Val.int .w64 v16] := by
  rcases hsroa with ⟨hv12, hv9, hv23, hv27, hv16, hv22, hv15, hv14, hv28, hv11, hv13⟩
  have h1232Bnd : (ab 0 + 1232#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (1232#64 : BitVec 64).toNat = 1232 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hSplit48 : ptsToUninit (ab 0 + 1232#64) 48 ⊢
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
    have hEq : ptsToUninit (ab 0 + 1232#64) 48 =
        ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 8 ∗ ptsToUninit (ab 0 + 1272#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := (ab 0 + 1232#64) + 8#64) (m := 8) (n := 32) (by decide),
          ptsToUninit_add (addr := ((ab 0 + 1232#64) + 8#64) + 8#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := (((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 16) (by decide),
          ptsToUninit_add (addr := ((((ab 0 + 1232#64) + 8#64) + 8#64) + 8#64) + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq
  have hSplitSret : ptsToUninit sretPtr 344 ⊢ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 336 :=
    Entails.of_eq (ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide))
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToUninit sretPtr 344 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit48 (sepConj_mono_left _ hSplitSret)) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (prog_steps 36)
  -- Reattach `SpeDetached6` at `ab 0 + 1232..1280` using `sroa_v5_w{1,2,3}`.
  have hw1 := sroa_v5_w1 hv9 hv23
  have hw2 := sroa_v5_w2 hv27 hv16
  have hw3 := sroa_v5_w3 hv22 hv15 hv14 hv28
  have hReattach : (ptsToU64 (ab 0 + 1232#64) .full v12 ∗
      ptsToU64 (ab 0 + 1240#64) .full (BitVec.zeroExtend 64 (v9.truncate 32) ||| (v23 <<< 32)) ∗
      ptsToU64 (ab 0 + 1248#64) .full (ProofLib.V4.bvInsertBits 56 8 v27 v16) ∗
      ptsToU64 (ab 0 + 1256#64) .full (((BitVec.zeroExtend 64 (v14.truncate 32 &&& 16777215#32) <<< 32) |||
        (v28 <<< 56)) ||| ProofLib.V4.bvInsertBits 0 8 (BitVec.zeroExtend 64 (v15.truncate 32 <<< 8)) v22) ∗
      ptsToU64 (ab 0 + 1264#64) .full v11 ∗
      ptsToU64 (ab 0 + 1272#64) .full v13 ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5) ⊢
      SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full := by
    rw [hv12, hw1, hw2, hw3, hv11, hv13]
    have hre := speAnyOwn_reattach6 m.Block (dst := ab 0 + 1232#64)
      (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (w4 := w4) (w5 := w5) h1232Bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hre
    exact Entails.trans (by sep_perm) hre
  refine Entails.trans (by dsimp only [Val.encodeLE]; sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full v12 ∗
        ptsToU64 (ab 0 + 1240#64) .full (BitVec.zeroExtend 64 (v9.truncate 32) ||| (v23 <<< 32)) ∗
        ptsToU64 (ab 0 + 1248#64) .full (ProofLib.V4.bvInsertBits 56 8 v27 v16) ∗
        ptsToU64 (ab 0 + 1256#64) .full (((BitVec.zeroExtend 64 (v14.truncate 32 &&& 16777215#32) <<< 32) |||
          (v28 <<< 56)) ||| ProofLib.V4.bvInsertBits 0 8 (BitVec.zeroExtend 64 (v15.truncate 32 <<< 8)) v22) ∗
        ptsToU64 (ab 0 + 1264#64) .full v11 ∗ ptsToU64 (ab 0 + 1272#64) .full v13 ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hReattach) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64) .full ∗
        m.Heap pa sa ∗ _) ?_
  refine run_call_drop_spe m (ab 0 + 1232#64) pa sa _ hpl_d hctx_d hrt hm (by omega) rfl fun _ => ?_
  dsimp only [runWpOps]
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  have hl64 : lCap < 2 ^ 64 := Nat.lt_trans hl63 (by decide)
  by_cases hl0 : lCap = 0
  · subst hl0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    rw [rawHeapBuf_zero]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ _)
      (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
        (elimUninit_b302 storesPtr (BitVec.ofNat 64 bCap) bPtr) hsret ?_)
    refine Entails.trans (by sep_perm)
      (run_b302_ok m storesPtr bPtr pPtr bCap pCap pa sa st
        (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hb63 hp63 ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 440#64) .full lPtr ∗
            ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (ab 0 + 456#64) .full bPtr) ∗
          (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (ab 0 + 680#64) .full pPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 440#64) lPtr (BitVec.ofNat 64 bCap) bPtr)
        (bupd_forget_u64_2 (ab 0 + 672#64) (BitVec.ofNat 64 pCap) pPtr)) (bupd_merge _ _))) ?_
    exact bupd_elim_l (Entails.trans (by sep_perm) hRet)
  · have hNe : (BitVec.ofNat 64 lCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64] at hNat; exact hl0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗ _)
      (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
        (elimUninit_runWpBlock_of_head_load 301 (by decide) _) hsret ?_)
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block lCap lPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block lPtr hl0))) ?_
    refine pure_l fun hlPtrNe => ?_
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit lPtr lCap ∗ m.Block lPtr lCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m lPtr lCap pa sa _ hpl_d hrt hm (by omega) hlPtrNe
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]; rfl) ?_
    dsimp only [runWpOps, wpOps]; prog_term
    refine Entails.trans (by sep_perm)
      (run_b302_ok m storesPtr bPtr pPtr bCap pCap pa sa st
        (ptsToUninit (ab 0 + 1232#64) 48 ∗ ptsToU64 (ab 0 + 440#64) .full lPtr ∗
          ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗ ptsToU64 (ab 0 + 456#64) .full bPtr ∗
          CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hb63 hp63 ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 440#64) .full lPtr ∗
            ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
            ptsToU64 (ab 0 + 456#64) .full bPtr) ∗
          (ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
            ptsToU64 (ab 0 + 680#64) .full pPtr)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64_3 (ab 0 + 440#64) lPtr (BitVec.ofNat 64 bCap) bPtr)
        (bupd_forget_u64_2 (ab 0 + 672#64) (BitVec.ofNat 64 pCap) pPtr)) (bupd_merge _ _))) ?_
    exact bupd_elim_l (Entails.trans (by sep_perm) hRet)

/-- `B297..B299` (`+0x2b78..+0x2bf0`): frees `rPtr` (`ab 0 + 408/416`) if `rCap ≠ 0` and jumps to `B300`. -/
theorem run_b297_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr rPtr lPtr bPtr pPtr : BitVec 64) (rCap lCap bCap pCap : Nat)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
        ptsToUninit (ab 0 + 408#64) 56 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block rCap rPtr ∗ RawHeapBuf m.Block lCap lPtr ∗
      RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 297
        [Val.int .w64 v22, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v23,
         Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12, Val.int .w64 v11,
         Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15, Val.int .w64 v16] := by
  have hRejoin408 : (ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToUninit (ab 0 + 440#64) 24) ⊢ ptsToUninit (ab 0 + 408#64) 56 := by
    have hEq : ptsToUninit (ab 0 + 408#64) 56 =
        ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 ∗ ptsToUninit (ab 0 + 440#64) 24 := by
      rw [ptsToUninit_add (addr := ab 0 + 408#64) (m := 16) (n := 40) (by decide),
          ptsToUninit_add (addr := (ab 0 + 408#64) + 16#64) (m := 16) (n := 24) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have hr64 : rCap < 2 ^ 64 := Nat.lt_trans hr63 (by decide)
  by_cases hr0 : rCap = 0
  · subst hr0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    rw [rawHeapBuf_zero]
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    have hsroa' : SroaSpeV5 v27 v23 (BitVec.zeroExtend 64 (v9.truncate 32)) v28
        (BitVec.zeroExtend 64 (v22.truncate 32)) v12 v11 v13 v14 v15 v16
        w0 w1 w2 w3 w4 w5 := by
      rcases hsroa with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨h1, ?_, h3, h4, h5, ?_, h7, h8, h9, h10, h11⟩
      · simpa using h2
      · have htr : (BitVec.zeroExtend 64 (v22.truncate 32)).truncate 8 = v22.truncate 8 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
        rw [htr]; exact h6
    refine Entails.trans (by sep_perm)
      (run_b300_ok m storesPtr sretPtr lPtr bPtr pPtr lCap bCap pCap
        v27 v23 _ v28 _ v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
        (ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 408#64) .full 0#64 ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToUninit (ab 0 + 424#64) 16 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hl63 hb63 hp63 hsroa' ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 408#64) .full 0#64 ∗ ptsToU64 (ab 0 + 416#64) .full rPtr) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 408#64) 0#64 rPtr)) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 ∗
          ptsToUninit (ab 0 + 440#64) 24) ∗ _) ?_)
    exact Entails.trans (sepConj_mono_left _ hRejoin408) (Entails.trans (by sep_perm) hRet)
  · have hNe : (BitVec.ofNat 64 rCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64] at hNat; exact hr0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block rCap rPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block rPtr hr0))) ?_
    refine pure_l fun hrPtrNe => ?_
    have hSplit424 : ptsToUninit (ab 0 + 424#64) 16 ⊢
        ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 424#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit424) ?_
    prog_enter
    v5_ipm_do (prog_steps 29)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit rPtr rCap ∗ m.Block rPtr rCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m rPtr rCap pa sa _ hpl_d hrt hm (by omega) hrPtrNe rfl ?_
    dsimp only [runWpOps]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    -- Forget temporary spill slots `ab 0 + 376, 392, 424, 432` before calling `run_b300_ok`.
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 376#64) .full v9 ∗ ptsToU64 (ab 0 + 392#64) .full v22 ∗
          (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 lCap) ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ∗ _) ?_
    have hForgSpill : (ptsToU64 (ab 0 + 376#64) .full v9 ∗ ptsToU64 (ab 0 + 392#64) .full v22 ∗
        (ptsToU64 (ab 0 + 424#64) .full (BitVec.ofNat 64 lCap) ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ⊢
        |==> (ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 376#64) v9)
        (sepConj_mono (bupd_forget_u64 (ab 0 + 392#64) v22)
          (bupd_forget_u64_2 (ab 0 + 424#64) (BitVec.ofNat 64 lCap) v23)))
        (Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _))
    refine Entails.trans (sepConj_mono_left _ hForgSpill) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 300 (by decide) _) ?_
    refine Entails.trans (by sep_perm)
      (run_b300_ok m storesPtr sretPtr lPtr bPtr pPtr lCap bCap pCap
        v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
        (ptsToUninit (ab 0 + 376#64) 8 ∗ ptsToUninit (ab 0 + 392#64) 8 ∗
          ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr ∗
          ptsToUninit (ab 0 + 424#64) 16 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hl63 hb63 hp63 hsroa ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗ ptsToU64 (ab 0 + 416#64) .full rPtr) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 408#64) (BitVec.ofNat 64 rCap) rPtr)) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 408#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 ∗
          ptsToUninit (ab 0 + 440#64) 24) ∗ _) ?_)
    exact Entails.trans (sepConj_mono_left _ hRejoin408) (Entails.trans (by sep_perm) hRet)

/-- `B295..B296` (`+0x2b28..+0x2b78`): frees `sPtr` (`ab 0 + 360/368`) if `sCap ≠ 0` and jumps to `B297`. -/
theorem run_b295_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64) (sCap rCap lCap bCap pCap : Nat)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63)
    (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 72 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 16 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 295
        [Val.int .w64 v22, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v23,
         Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12, Val.int .w64 v11,
         Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15, Val.int .w64 v16] := by
  have hSplit392 : ptsToUninit (ab 0 + 392#64) 16 ⊢
      ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 392#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  have hRejoin360 : (ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 8) ⊢
      ptsToUninit (ab 0 + 360#64) 24 := by
    have hEq : ptsToUninit (ab 0 + 360#64) 24 =
        ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 360#64) (m := 16) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  have hRejoin392 : (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
      ptsToUninit (ab 0 + 408#64) 56) ⊢ ptsToUninit (ab 0 + 392#64) 72 := by
    have hEq : ptsToUninit (ab 0 + 392#64) 72 =
        ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 408#64) 56 := by
      rw [ptsToUninit_add (addr := ab 0 + 392#64) (m := 8) (n := 64) (by decide),
          ptsToUninit_add (addr := (ab 0 + 392#64) + 8#64) (m := 8) (n := 56) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have hs64 : sCap < 2 ^ 64 := Nat.lt_trans hs63 (by decide)
  by_cases hs0 : sCap = 0
  · subst hs0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    rw [rawHeapBuf_zero]
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 392#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit392) ?_
    refine Entails.trans (by sep_perm)
      (run_b297_ok m storesPtr sretPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap
        v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
        (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full 0#64 ∗
          ptsToUninit (ab 0 + 400#64) 8 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hr63 hl63 hb63 hp63 hsroa ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full 0#64) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 360#64) sPtr 0#64)) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 8) ∗
          (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
            ptsToUninit (ab 0 + 408#64) 56) ∗ _) ?_)
    exact Entails.trans (sepConj_mono hRejoin360 (sepConj_mono_left _ hRejoin392))
      (Entails.trans (by sep_perm) hRet)
  · have hNe : (BitVec.ofNat 64 sCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64] at hNat; exact hs0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block sCap sPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block sPtr hs0))) ?_
    refine pure_l fun hsPtrNe => ?_
    have hSplit424 : ptsToUninit (ab 0 + 424#64) 16 ⊢
        ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (ab 0 + 392#64) 16 ∗ ptsToUninit (ab 0 + 424#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono hSplit392 (sepConj_mono_left _ hSplit424)) ?_
    prog_enter
    v5_ipm_do (prog_steps 24)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit sPtr sCap ∗ m.Block sPtr sCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m sPtr sCap pa sa _ hpl_d hrt hm (by omega) hsPtrNe rfl ?_
    dsimp only [runWpOps]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 392#64) .full v22 ∗ ptsToU64 (ab 0 + 400#64) .full v11) ∗
          (ptsToU64 (ab 0 + 424#64) .full v28 ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64_2 (ab 0 + 392#64) v22 v11)
        (bupd_forget_u64_2 (ab 0 + 424#64) v28 v23)) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 297 (by decide) _) ?_
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 392#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit392) ?_
    refine Entails.trans (by sep_perm)
      (run_b297_ok m storesPtr sretPtr rPtr lPtr bPtr pPtr rCap lCap bCap pCap
        v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa
        (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
          ptsToUninit (ab 0 + 400#64) 8 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hr63 hl63 hb63 hp63 hsroa ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 360#64) .full sPtr ∗ ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64_2 (ab 0 + 360#64) sPtr (BitVec.ofNat 64 sCap))) ?_
    refine bupd_elim_l (Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 360#64) 16 ∗ ptsToUninit (ab 0 + 376#64) 8) ∗
          (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 ∗
            ptsToUninit (ab 0 + 408#64) 56) ∗ _) ?_)
    exact Entails.trans (sepConj_mono hRejoin360 (sepConj_mono_left _ hRejoin392))
      (Entails.trans (by sep_perm) hRet)

/-- `B292..B294` (`+0x2adc..+0x2b28`): frees `kPtr` (`kCap`) if `kCap ≠ 0`, loads `v22` from `ab 0 + 392`,
and jumps to `B295`. -/
theorem run_b292_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (kCap sCap rCap lCap bCap pCap : Nat)
    (v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 72 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToU64 (ab 0 + 392#64) .full v22 ∗
      ptsToUninit (ab 0 + 400#64) 8 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToUninit (ab 0 + 424#64) 16 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 292
        [Val.int .w64 (BitVec.ofNat 64 kCap), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 kPtr, Val.int .w64 v27,
         Val.int .w64 v23, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v12,
         Val.int .w64 v11, Val.int .w64 v13, Val.int .w64 v14, Val.int .w64 v15,
         Val.int .w64 v16] := by
  have hJoin392 : (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8) ⊢
      ptsToUninit (ab 0 + 392#64) 16 := by
    have hEq : ptsToUninit (ab 0 + 392#64) 16 =
        ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 := by
      rw [ptsToUninit_add (addr := ab 0 + 392#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  have hk64 : kCap < 2 ^ 64 := Nat.lt_trans hk63 (by decide)
  by_cases hk0 : kCap = 0
  · subst hk0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    rw [rawHeapBuf_zero]
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 392#64) .full v22 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 (ab 0 + 392#64) v22)) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 295 (by decide) _) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hJoin392) ?_
    exact Entails.trans (by sep_perm)
      (run_b295_ok m storesPtr sretPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap
        v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hs63 hr63 hl63 hb63 hp63 hsroa hRet)
  · have hNe : (BitVec.ofNat 64 kCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hNat; exact hk0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block kCap kPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block kPtr hk0))) ?_
    refine pure_l fun hkPtrNe => ?_
    have hSplit424 : ptsToUninit (ab 0 + 424#64) 16 ⊢
        ptsToUninit (ab 0 + 424#64) 8 ∗ ptsToUninit (ab 0 + 432#64) 8 :=
      Entails.of_eq (by
        rw [ptsToUninit_add (addr := ab 0 + 424#64) (m := 8) (n := 8) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd])
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 424#64) 16 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hSplit424) ?_
    prog_enter
    v5_ipm_do (prog_steps 21)
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit kPtr kCap ∗ m.Block kPtr kCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m kPtr kCap pa sa _ hpl_d hrt hm (by omega) hkPtrNe
      (by simp only [ProofLib.V4.envGetList, List.map, ProofLib.V4.envGet]; rfl) ?_
    dsimp only [runWpOps]
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load)); dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0 + 392#64) .full v22 ∗ ptsToU64 (ab 0 + 400#64) .full v11) ∗
          (ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (Entails.trans (sepConj_mono (bupd_forget_u64_2 (ab 0 + 392#64) v22 v11)
        (bupd_forget_u64_2 (ab 0 + 424#64) v13 v23)) (bupd_merge _ _))) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 295 (by decide) _) ?_
    exact Entails.trans (by sep_perm)
      (run_b295_ok m storesPtr sretPtr sPtr rPtr lPtr bPtr pPtr sCap rCap lCap bCap pCap
        v27 v23 v9 v28 v22 v12 v11 v13 v14 v15 v16 w0 w1 w2 w3 w4 w5 st pa sa F
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hs63 hr63 hl63 hb63 hp63 hsroa hRet)

/-- `B289..B291` (`+0x2aa8..+0x2adc`): frees `oPtr` (`ab 0 + 272/288`) if `oCap ≠ 0`, reloads `kCap/kPtr`
and SROA words from `ab 0 + 284, 296, 336, 344, 400, 424, 432`, and jumps to `B292`. -/
theorem run_b289_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap pCap : Nat)
    (v27 v15 v14 v28 v11 v12 v22 v16 v13 v23 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (v9_32 : BitVec 32) (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63)
    (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 v23 (BitVec.zeroExtend 64 v9_32) v28 v22 v12 v11 v13 v14 v15 v16
      w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 72 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToU32 (ab 0 + 284#64) .full v9_32 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗
      ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full v12 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToU64 (ab 0 + 392#64) .full v22 ∗
      ptsToU64 (ab 0 + 400#64) .full v16 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗
      ptsToU64 (ab 0 + 432#64) .full v23 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 289
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
         Val.int .w64 v27, Val.int .w64 v15, Val.int .w64 v14,
         Val.int .w64 v28, Val.int .w64 v11] := by
  have hB291 :
      (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
        ptsToU32 (ab 0 + 284#64) .full v9_32 ∗
        ptsToU64 (ab 0 + 288#64) .full oPtr ∗
        ptsToU64 (ab 0 + 296#64) .full kPtr ∗
        ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
        ptsToU64 (ab 0 + 344#64) .full v12 ∗
        ptsToU64 (ab 0 + 360#64) .full sPtr ∗
        ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
        ptsToUninit (ab 0 + 376#64) 8 ∗
        ptsToU64 (ab 0 + 392#64) .full v22 ∗
        ptsToU64 (ab 0 + 400#64) .full v16 ∗
        ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 416#64) .full rPtr ∗
        ptsToU64 (ab 0 + 424#64) .full v13 ∗
        ptsToU64 (ab 0 + 432#64) .full v23 ∗
        ptsToU64 (ab 0 + 440#64) .full lPtr ∗
        ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
        ptsToU64 (ab 0 + 456#64) .full bPtr ∗
        ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (ab 0 + 680#64) .full pPtr ∗
        SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
        RawHeapBuf m.Block kCap kPtr ∗ RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 291
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
           Val.int .w64 v27, Val.int .w64 v15, Val.int .w64 v14,
           Val.int .w64 v28, Val.int .w64 v11] := by
    dsimp only [runWpBlock]; prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hForg : (ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
        ptsToU32 (ab 0 + 284#64) .full v9_32 ∗
        (ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr) ∗
        (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (ab 0 + 344#64) .full v12) ∗
        ptsToU64 (ab 0 + 400#64) .full v16 ∗
        (ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ⊢
        |==> (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
          ptsToUninit (ab 0 + 400#64) 8 ∗ ptsToUninit (ab 0 + 424#64) 16) := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 (ab 0 + 272#64) (BitVec.ofNat 64 oCap))
        (sepConj_mono (bupd_forget_u32 (ab 0 + 284#64) v9_32)
          (sepConj_mono (bupd_forget_u64_2 (ab 0 + 288#64) oPtr kPtr)
            (sepConj_mono (bupd_forget_u64_2 (ab 0 + 336#64) (BitVec.ofNat 64 kCap) v12)
              (sepConj_mono (bupd_forget_u64 (ab 0 + 400#64) v16)
                (bupd_forget_u64_2 (ab 0 + 424#64) v13 v23)))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (bupd_merge _ _))))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (bupd_merge _ _)))) ?_
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_merge _ _))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (bupd_merge _ _)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
          ptsToU32 (ab 0 + 284#64) .full v9_32 ∗
          (ptsToU64 (ab 0 + 288#64) .full oPtr ∗ ptsToU64 (ab 0 + 296#64) .full kPtr) ∗
          (ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (ab 0 + 344#64) .full v12) ∗
          ptsToU64 (ab 0 + 400#64) .full v16 ∗
          (ptsToU64 (ab 0 + 424#64) .full v13 ∗ ptsToU64 (ab 0 + 432#64) .full v23)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hForg) ?_
    refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 292 (by decide) _) ?_
    exact Entails.trans (by sep_perm)
      (run_b292_ok m storesPtr sretPtr kPtr sPtr rPtr lPtr bPtr pPtr
        kCap sCap rCap lCap bCap pCap
        v27 v23 (BitVec.zeroExtend 64 v9_32) v28 v22 v12 v11 v13 v14 v15 v16
        w0 w1 w2 w3 w4 w5 st pa sa
        (ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
          ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗ F)
        hpl_d hctx_d hrt hm hAbBnd hsret hStack hk63 hs63 hr63 hl63 hb63 hp63 hsroa
        (Entails.trans (by sep_perm) hRet))
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  have ho64 : oCap < 2 ^ 64 := Nat.lt_trans ho63 (by decide)
  by_cases ho0 : oCap = 0
  · subst ho0
    simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
    rw [rawHeapBuf_zero]
    exact Entails.trans (by sep_perm) hB291
  · have hNe : (BitVec.ofNat 64 oCap == 0#64) = false := by
      refine beq_false_of_ne ?_; intro h
      have hNat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho64] at hNat; exact ho0 hNat
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block oCap oPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (rawHeapBuf_ne_zero m.Block oPtr ho0))) ?_
    refine pure_l fun hoPtrNe => ?_
    prog_enter; v5_ipm_do (repeat (first | prog_pure | prog_load))
    refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit oPtr oCap ∗ m.Block oPtr oCap ∗ m.Heap pa sa ∗ _) ?_
    refine run_call_dealloc m oPtr oCap pa sa _ hpl_d hrt hm (by omega) hoPtrNe rfl ?_
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm) hB291

/-- `B288` (`+0x2a8c`): packs `v9_32`, `v23`, `v16`, `v22` into spill slots and jumps to `B289`. -/
theorem run_b288_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap pCap : Nat)
    (v8 v27 v15 v14 v9 v28 v11 v12 v13 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63)
    (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 (v8 >>> 32)
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v28 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v12 v11 v13 v14 v15 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 72 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗
      ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToU64 (ab 0 + 344#64) .full v12 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 16 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗
      ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 288
        [Val.int .w64 v8, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v15,
         Val.int .w64 v14, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v11] := by
  have hSplit392 : ptsToUninit (ab 0 + 392#64) 16 ⊢
      ptsToUninit (ab 0 + 392#64) 8 ∗ ptsToUninit (ab 0 + 400#64) 8 :=
    Entails.of_eq (by
      rw [ptsToUninit_add (addr := ab 0 + 392#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd])
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 392#64) 16 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplit392) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  exact Entails.trans (by dsimp only [Val.encodeLE]; sep_perm)
    (run_b289_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr
      oCap kCap sCap rCap lCap bCap pCap
      v27 v15 v14 v28 v11 v12
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v13 (v8 >>> 32)
      w0 w1 w2 w3 w4 w5 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)) st pa sa F
      hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsroa hRet)

/-- `B287` (`+0x2a88`): stores `v9` (`w0`) to `ab 0 + 344` and jumps to `B288`. -/
theorem run_b287_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr : BitVec 64)
    (oCap kCap sCap rCap lCap bCap pCap : Nat)
    (v8 v27 v15 v14 v9 v28 v11 v13 w0 w1 w2 w3 w4 w5 : BitVec 64)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (ho63 : oCap < 2 ^ 63) (hk63 : kCap < 2 ^ 63) (hs63 : sCap < 2 ^ 63)
    (hr63 : rCap < 2 ^ 63) (hl63 : lCap < 2 ^ 63) (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsroa : SroaSpeV5 v27 (v8 >>> 32)
      (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v28 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      v9 v11 v13 v14 v15 (BitVec.zeroExtend 64 (v8.truncate 32 ||| (v9.truncate 32 &&& 255#32)))
      w0 w1 w2 w3 w4 w5)
    (hRet : (ptsToUninit (ab 0 + 1232#64) 48 ∗
        ptsToUninit (ab 0 + 272#64) 8 ∗ ptsToUninit (ab 0 + 284#64) 4 ∗
        ptsToUninit (ab 0 + 288#64) 16 ∗ ptsToUninit (ab 0 + 336#64) 16 ∗
        ptsToUninit (ab 0 + 360#64) 24 ∗ ptsToUninit (ab 0 + 392#64) 72 ∗
        ptsToUninit (ab 0 + 672#64) 16 ∗
        CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢
        retPost []) :
    (ptsToUninit (ab 0 + 1232#64) 48 ∗
      ptsToU64 (ab 0 + 272#64) .full (BitVec.ofNat 64 oCap) ∗
      ptsToUninit (ab 0 + 284#64) 4 ∗
      ptsToU64 (ab 0 + 288#64) .full oPtr ∗
      ptsToU64 (ab 0 + 296#64) .full kPtr ∗
      ptsToU64 (ab 0 + 336#64) .full (BitVec.ofNat 64 kCap) ∗
      ptsToUninit (ab 0 + 344#64) 8 ∗
      ptsToU64 (ab 0 + 360#64) .full sPtr ∗
      ptsToU64 (ab 0 + 368#64) .full (BitVec.ofNat 64 sCap) ∗
      ptsToUninit (ab 0 + 376#64) 8 ∗
      ptsToUninit (ab 0 + 392#64) 16 ∗
      ptsToU64 (ab 0 + 408#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 416#64) .full rPtr ∗
      ptsToU64 (ab 0 + 424#64) .full v13 ∗
      ptsToUninit (ab 0 + 432#64) 8 ∗
      ptsToU64 (ab 0 + 440#64) .full lPtr ∗
      ptsToU64 (ab 0 + 448#64) .full (BitVec.ofNat 64 bCap) ∗
      ptsToU64 (ab 0 + 456#64) .full bPtr ∗
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗
      ptsToU64 (ab 0 + 680#64) .full pPtr ∗
      SpeDetached6 m.Block w0 w1 w2 w3 w4 w5 ∗
      RawHeapBuf m.Block oCap oPtr ∗ RawHeapBuf m.Block kCap kPtr ∗
      RawHeapBuf m.Block sCap sPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
      ptsToUninit sretPtr 344 ∗ StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 287
        [Val.int .w64 v8, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
         Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 v27, Val.int .w64 v15,
         Val.int .w64 v14, Val.int .w64 v9, Val.int .w64 v28, Val.int .w64 v11] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  exact Entails.trans (by sep_perm)
    (run_b288_ok m storesPtr sretPtr oPtr kPtr sPtr rPtr lPtr bPtr pPtr
      oCap kCap sCap rCap lCap bCap pCap
      v8 v27 v15 v14 v9 v28 v11 v9 v13 w0 w1 w2 w3 w4 w5 st pa sa F
      hpl_d hctx_d hrt hm hAbBnd hsret hStack ho63 hk63 hs63 hr63 hl63 hb63 hp63 hsroa hRet)

/-! ## 4. `Call::Init` `me = none` Early-Exit Arm (`B52 → B69 → B302`) -/

/-- `Call::Init` when `me = none` (`lCapW = vecNoneNicheWord`): unpacks `CliCallOwn`,
frees `bundleDir` and `rName`, writes `-1` to `sretPtr`, drops `StoresOwn`, and returns. -/
theorem run_b52_init_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl)
    (sretPtr callPtr storesPtr lPtr : BitVec 64)
    (rName bundleDir : List (BitVec 8)) (rDev : BitVec 8)
    (st : StoresState) (pa sa : Nat) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (ptsToUninit (ab 0) 10736 ∗ CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit callPtr 56 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsToUninit (ab 0) 10736 ∗ ptsToUninit sretPtr 344 ∗
      CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 52
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
         Val.int .w64 callPtr, Val.int .w64 lPtr] := by
  have h672Bnd : (ab 0 + 672#64).toNat + 32 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (672#64 : BitVec 64).toNat = 672 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hSplitAb0 : ptsToUninit (ab 0) 10736 ⊢
      ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
      ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032 := by
    have hEq : ptsToUninit (ab 0) 10736 =
        ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032 := by
      rw [ptsToUninit_add (addr := ab 0) (m := 672) (n := 10064) (by decide),
          ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 10048) (by decide),
          ptsToUninit_add (addr := (ab 0 + 672#64) + 16#64) (m := 16) (n := 10032) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq
  have hRejoinAb0 : (ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
      ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032) ⊢
      ptsToUninit (ab 0) 10736 := by
    have hEq : ptsToUninit (ab 0) 10736 =
        ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032 := by
      rw [ptsToUninit_add (addr := ab 0) (m := 672) (n := 10064) (by decide),
          ptsToUninit_add (addr := ab 0 + 672#64) (m := 16) (n := 10048) (by decide),
          ptsToUninit_add (addr := (ab 0 + 672#64) + 16#64) (m := 16) (n := 10032) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq hEq.symm
  -- Open `CliCallOwn`: split `CliAddressOwn` at `callPtr` into two `u128`s and open `RustVecU8Own` at `callPtr + 32`.
  refine Entails.trans (by sep_perm :
    _ ⊢ CliCallOwn m.Block callPtr .full (.init rName rDev bundleDir) ∗ ptsToUninit (ab 0) 10736 ∗ _) ?_
  dsimp only [CliCallOwn]
  refine pure_l fun _ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ CliAddressOwn m.Block callPtr .full rName rDev ∗
        RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗ ptsToUninit (ab 0) 10736 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block callPtr rName rDev)) ?_
  refine sepExists_l fun pCap => sepExists_l fun pPtr => sepExists_l fun pad7 =>
    pure_l fun ⟨_, hpLe, hp63, hpNe, _, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (callPtr + 32#64) .full bundleDir ∗ ptsToUninit (ab 0) 10736 ∗ _) ?_
  refine Entails.trans (sepConj_mono (MainRunDefs.rustVecU8Own_open_slice m.Block (callPtr + 32#64) .full bundleDir)
    (sepConj_mono_left _ hSplitAb0)) ?_
  refine sepExists_l fun bCap => sepExists_l fun bPtr =>
    pure_l fun ⟨_, hbLe, hb63, hbNe, _⟩ => ?_
  have hTail16Len : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7).length = 16 := by
    simp [hpad7]
  set q0 : BitVec 128 := pPtr ++ BitVec.ofNat 64 pCap
  set q1 : BitVec 128 := word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) 0
  have hq1Eq : leBytes128 q1 = leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7 := by
    dsimp only [q1]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have hTail16ToU128 : ptsTo (callPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) ⊢
      ptsToU128 (callPtr + 16#64) .full q1 := by
    dsimp only [ptsToU128]; rw [hq1Eq]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (callPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ pad7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hTail16ToU128) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd, show vecNoneNicheWord = 0xffffffffffffffff#64 from rfl]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  dsimp only [wpOps]; prog_term
  simp only [show (0xffffffffffffffff#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]
  -- Split `ptsToU128 (ab 0 + 672) .full q0` into two `u64`s, forget `ab 0 + 688` (16 B),
  -- reclaim `callPtr` (56 B), and convert both `bundleDir` and `rName` to `RawHeapBuf`.
  have hSplitQ0 : ptsToU128 (ab 0 + 672#64) .full q0 ⊢
      ptsToU64 (ab 0 + 672#64) .full (BitVec.ofNat 64 pCap) ∗ ptsToU64 (ab 0 + 680#64) .full pPtr := by
    have hEq : leBytes128 q0 = leBytes64 (BitVec.ofNat 64 pCap) ++ leBytes64 pPtr :=
      MainRunBundleLeaves.le128_append64 pPtr (BitVec.ofNat 64 pCap)
    dsimp only [ptsToU128, ptsToU64]
    rw [hEq, ptsTo_append (addr := ab 0 + 672#64) (by simp)]
    simp only [AtomSep.length_leBytes64, BitVec.add_assoc]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU128 (ab 0 + 672#64) .full q0 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hSplitQ0) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU128 callPtr .full q0 ∗ ptsToU128 (callPtr + 16#64) .full q1 ∗
          ptsToU64 (callPtr + 32#64) .full (BitVec.ofNat 64 bCap) ∗
          ptsToU64 (callPtr + 40#64) .full bPtr ∗
          ptsToU64 (callPtr + 48#64) .full (BitVec.ofNat 64 bundleDir.length)) ∗
        (ptsTo bPtr .full bundleDir ∗ VecU8Tail m.Block bCap bPtr .full bundleDir) ∗
        (ptsTo pPtr .full rName ∗ VecU8Tail m.Block pCap pPtr .full rName) ∗
        ptsToU128 (ab 0 + 688#64) .full q1) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono
      (bupd_reclaim_init_call56 callPtr q0 q1 (BitVec.ofNat 64 bCap) bPtr (BitVec.ofNat 64 bundleDir.length))
      (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block bCap bPtr bundleDir hbLe hbNe)
        (Entails.trans (sepConj_mono (bupd_vecTail_to_raw m.Block pCap pPtr rName hpLe hpNe)
          (bupd_forget_bytes (ab 0 + 688#64) (leBytes128 q1) (n := 16) (by simp)))
          (bupd_merge _ _)))
        (bupd_merge _ _))) (bupd_merge _ _))) ?_
  refine @bupd_elim_l _ _ _ (elimBupd_runWpBlock_of_head_ok 69 (by decide) _) ?_
  refine Entails.trans (by sep_perm)
    (run_b69_ok m storesPtr sretPtr bPtr pPtr bCap pCap pa sa st
      (ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032 ∗
        ptsToUninit callPtr 56 ∗ F)
      hpl_d hctx_d hrt hm hsret hStack hb63 hp63 ?_)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0) 672 ∗ ptsToUninit (ab 0 + 672#64) 16 ∗
        ptsToUninit (ab 0 + 688#64) 16 ∗ ptsToUninit (ab 0 + 704#64) 10032) ∗ _) ?_
  exact Entails.trans (sepConj_mono_left _ hRejoinAb0) (Entails.trans (by sep_perm) hRet)

end LibsignalBinary.Proofs.Cli.MainRunInit1
