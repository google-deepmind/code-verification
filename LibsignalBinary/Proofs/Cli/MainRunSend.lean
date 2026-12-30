/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.LinkBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRun1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunEpilogue1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunEpilogue
import LibsignalBinary.Proofs.Cli.MainRunReloc3
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDropRec
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `libsignal_cli::run` `Call::Send` Arm (`Cli.MainRunSend`)

ProofLib V5 symbolic-execution proofs for the `Call::Send` arm (`B36..B49`, `B68`,
`B81..B85`, `B117`, `B120`) of `libsignal_cli::run`, parametrized directly by
`ratchetEncryptSpec` (`sym = 24, ccId = 14`, with 12-byte outgoing stack arguments at
`ab 0 + 0..12`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunSend

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_mono bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val wpOps)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open LibsignalBinary.Proofs.LinkBase (
  CliAllPlacement CliAllLoadedCtx
  cliAllLoadedCtx_to_parse cliAllLoadedCtx_to_storesDrop
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn SignalMessageOwn
  SignalProtocolErrorAnyOwn PublicKeyAt
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn CiphertextMessageVal CiphertextMessageOwn
  PollReadyCiphertextResultOwn StoresState StoresOwn CliRunResultOwn
  PreKeySignalMessageOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement ratchetEncryptSym)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.HrmSpecs (CliHrmModelOps ratchetEncryptSpec)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_51Atom cst8Atom
)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (
  cliSliceConcatAtom cliSliceConcat2Spec cliSliceConcat2ExactSpec
  cli_slice_concat2_atom_ok optAllocPhysCost optAllocSlotsCost
)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  cliDropGluePreKeySignalMessageAtom
)
open LibsignalBinary.Proofs.Cli.StoresDropRec (
  dropGluePreKeySignalMessageSpec cli_drop_glue_pre_key_signal_message_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice rustVecU8Own_close_slice
  cmSerializedLen encodeSendWire
  optAllocPhysCost_le_bound optAllocSlotsCost_le_32
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue1 (
  RawHeapBuf rawHeapBuf_zero rawHeapBuf_ne_zero
  bupd_vecTail_to_raw bupd_open_vec_raw bupd_open_boxSlice_raw
  elimUninit_pack_err_sret
)
open LibsignalBinary.Proofs.Cli.MainRun1a (
  cliRunHintsSplit cliRunFnSplit runSymAddr
  runWpBlock runWpOps RunAbOk runRegsOfGprs runRegsOfSretAtSp
  run_wp_abi_0 run_wp_abi_1 run_wp_abi_sret_atSp run_ab0_add_ne_zero
  instRunElimBupdWpOpsPure instRunElimBupdWpOpsLoad instRunElimBupdWpOpsStore instRunElimBupdWpOpsNil
  instRunElimUninitWpOpsLoad run_wpOps_elimBupd_call run_wpOps_elimUninit_call
)
open LibsignalBinary.Proofs.Cli.MainRunEpilogue (
  run_call_dealloc run_call_drop_spe
  run_b307_ok run_b306_ok run_b121_ok
)
open LibsignalBinary.Proofs.Cli.MainRunReloc3 (
  CmDetached cmOwn_detach cmOwn_reattach
  leBytes64_readSlice0 leBytes128_readSlice0
  ptsTo_join_slice64 ptsTo_join_slice128
)
open LibsignalBinary.Generated.Cli (
  rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtomId
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtomId
  lanon_003f00a79e91920624d59726495b7b90_34AtomId
  lanon_003f00a79e91920624d59726495b7b90_35AtomId
)

/-! ## 1. Small Framing, Forgetting, & 248-Byte Copy Helpers -/

private theorem sepExists_l {α : Type} {Φ : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]; exact sepExists_elim h

private theorem pure_l {p : Prop} {A B Q : SepProp}
    (h : p → ((A ∗ B) ⊢ Q)) : ((⌜p⌝ ∗ A) ∗ B) ⊢ Q := by
  rw [sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem exists_intro_r {α : Sort _} {P : SepProp} {Φ : α → SepProp} (x : α) (h : P ⊢ Φ x) :
    P ⊢ (∃ₛ y, Φ y) :=
  Entails.trans h (sepExists_intro Φ x)

private theorem bupd_elim_l {A B Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B) ⊢ Q) : (|==> A ∗ B) ⊢ Q :=
  Entails.trans (AtomSep.bupd_frame_r A B)
    (Entails.trans (bupd_mono h) (AtomSep.IPM.ElimBupd.elim_bupd (Q := Q)))

local instance instElimBupdRunWpOpsCall6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {ccId : ProofLib.V4.CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    AtomSep.IPM.ElimBupd (wpOps (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} ab
      (fun o _ => onExit o) (ProofLib.V4.Op.call 6 ccId argVars :: rest) env k) :=
  run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (sym := 6) (cc := ccId) (argVars := argVars)
    (rest := rest) (env := env) (k := k) (by decide)

private def opsStartsWithPureThenBupd : List ProofLib.V4.Op → Bool
  | .load _ _ :: _ | .store _ _ _ :: _ => true
  | .call sym _ _ :: _ => sym != 77
  | .pure _ _ :: rest => opsStartsWithPureThenBupd rest
  | _ => false

private theorem elimBupd_runWpOps_of_pureThenBupd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val),
      opsStartsWithPureThenBupd ops = true →
      AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | .load _ _ :: _, _, _ => MainRun1a.instRunElimBupdWpOpsLoad
  | .store _ _ _ :: _, _, _ => MainRun1a.instRunElimBupdWpOpsStore
  | .call sym cc argVars :: rest, env, h => by
      have hNe77 : sym ≠ 77 := by simpa [opsStartsWithPureThenBupd, bne_iff_ne] using h
      exact run_wpOps_elimBupd_call (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (sym := sym) (cc := cc) (argVars := argVars)
        (rest := rest) (env := env) (k := k) hNe77
  | .pure pop argVars :: rest, env, h =>
      @MainRun1a.instRunElimBupdWpOpsPure onExit pl ctx maxCallee ab pop argVars rest env k
        (elimBupd_runWpOps_of_pureThenBupd (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest
          (ProofLib.V4.evalCorePureOp (MainRun1a.runSymAddr pl) ab 0#64 pop
            (ProofLib.V4.envGetList env argVars) :: env) h)
  | [], _, h => by simp [opsStartsWithPureThenBupd] at h
  | .callInd _ _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenBupd] at h

private def opsAllPure : List ProofLib.V4.Op → Bool
  | [] => true
  | .pure _ _ :: rest => opsAllPure rest
  | _ => false

private theorem elimBupd_runWpOps_of_allPure {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val),
      opsAllPure ops = true →
      (∀ env', AtomSep.IPM.ElimBupd (k env')) →
      AtomSep.IPM.ElimBupd (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | [], env, _, hk =>
      @MainRun1a.instRunElimBupdWpOpsNil onExit pl ctx maxCallee ab env k (hk env)
  | .pure pop argVars :: rest, env, h, hk =>
      @MainRun1a.instRunElimBupdWpOpsPure onExit pl ctx maxCallee ab pop argVars rest env k
        (elimBupd_runWpOps_of_allPure (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest
          (ProofLib.V4.evalCorePureOp (MainRun1a.runSymAddr pl) ab 0#64 pop
            (ProofLib.V4.envGetList env argVars) :: env) h hk)
  | .load _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .store _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .call _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .callInd _ _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .syscall _ _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .undef _ :: _, _, h, _ => by simp [opsAllPure] at h
  | .assert _ :: _, _, h, _ => by simp [opsAllPure] at h

private def blkElimBupdFuel : Nat → ProofLib.V4.BlockId → Bool
  | fuel, bid =>
    match cliRunFnSplit.blocks[bid]? with
    | none => false
    | some blk =>
      if opsStartsWithPureThenBupd blk.ops then true
      else match fuel with
        | 0 => false
        | fuel' + 1 =>
          if opsAllPure blk.ops then
            match blk.term with
            | .br tgt _ => blkElimBupdFuel fuel' tgt
            | .condBr _ tb _ eb _ => blkElimBupdFuel fuel' tb && blkElimBupdFuel fuel' eb
            | _ => false
          else false

private theorem elimBupd_runWpBlock_fuel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} :
    ∀ (fuel : Nat) (bid : ProofLib.V4.BlockId) (args : List Val),
      blkElimBupdFuel fuel bid = true →
      AtomSep.IPM.ElimBupd (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
        .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
        retPost tailPost (fun o _ => onExit o) bid args)
  | fuel, bid, args, hFuel => by
    have hStep := ProofLib.V4.wpBlockTerm_eq_step (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
      retPost tailPost (fun o _ => onExit o) bid args
    rw [hStep]
    dsimp only [ProofLib.V4.wpBlockStep]
    cases hB : cliRunFnSplit.blocks[bid]? with
    | none => simp [blkElimBupdFuel, hB] at hFuel
    | some blk =>
      change AtomSep.IPM.ElimBupd
        (emp ∗ runWpOps (onExit := onExit) pl ctx maxCallee ab blk.ops args.reverse _)
      rw [AtomSep.emp_sepConj]
      by_cases hHead : opsStartsWithPureThenBupd blk.ops = true
      · exact elimBupd_runWpOps_of_pureThenBupd blk.ops args.reverse hHead
      · cases fuel with
        | zero => unfold blkElimBupdFuel at hFuel; simp [hB, hHead] at hFuel
        | succ fuel' =>
          unfold blkElimBupdFuel at hFuel
          simp only [hB, hHead, Bool.false_eq_true, ↓reduceIte] at hFuel
          by_cases hPure : opsAllPure blk.ops = true
          · simp only [hPure, ↓reduceIte] at hFuel
            refine elimBupd_runWpOps_of_allPure (onExit := onExit) (pl := pl) (ctx := ctx)
              (maxCallee := maxCallee) (ab := ab) blk.ops args.reverse hPure fun env' => ?_
            cases hT : blk.term with
            | br tgt argVars =>
              simp only [hT] at hFuel
              exact @ProofLib.Core.V5.instElimBupdWpTermBr SepProp _ _ _ _ _ _ tgt argVars env'
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' tgt (ProofLib.V4.envGetList env' argVars) hFuel)
            | condBr condVar tb tArgs eb eArgs =>
              simp only [hT, Bool.and_eq_true] at hFuel
              exact @ProofLib.Core.V5.instElimBupdWpTermCondBr SepProp _ _ _ _ _ _ condVar tb tArgs eb eArgs env'
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' tb (ProofLib.V4.envGetList env' tArgs) hFuel.1)
                (elimBupd_runWpBlock_fuel (onExit := onExit) (pl := pl) (ctx := ctx)
                  (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
                  fuel' eb (ProofLib.V4.envGetList env' eArgs) hFuel.2)
            | _ => simp [hT] at hFuel
          · simp [hPure] at hFuel

private theorem elimBupd_runWpBlock_of_head_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} (bid : ProofLib.V4.BlockId)
    (hHeadOk : blkElimBupdFuel 2 bid = true) :
    ∀ (args : List Val),
      AtomSep.IPM.ElimBupd (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
        .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
        retPost tailPost (fun o _ => onExit o) bid args) :=
  fun args => elimBupd_runWpBlock_fuel 2 bid args hHeadOk

private def opsStartsWithPureThenLoad : List ProofLib.V4.Op → Bool
  | .load _ _ :: _ => true
  | .pure _ _ :: rest => opsStartsWithPureThenLoad rest
  | _ => false

private theorem elimUninit_runWpOps_of_pureThenLoad {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {k : List Val → SepProp} :
    ∀ (ops : List ProofLib.V4.Op) (env : List Val),
      opsStartsWithPureThenLoad ops = true →
      AtomSep.IPM.ElimUninit (runWpOps (onExit := onExit) pl ctx maxCallee ab ops env k)
  | .load _ _ :: _, _, _ => MainRun1a.instRunElimUninitWpOpsLoad
  | .pure pop argVars :: rest, env, h =>
      @ProofLib.Arm64.V5.instElimUninitArm64MidWpOpsPure
        (MainRun1a.runChProg (onExit := onExit) pl ctx maxCallee ab)
        (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab)
        { tlsBase := 0#64 } ab (fun o _ => onExit o) pop argVars rest env k
        (elimUninit_runWpOps_of_pureThenLoad (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (k := k) rest _ h)
  | [], _, h => by simp [opsStartsWithPureThenLoad] at h
  | .store _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .call _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .callInd _ _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .syscall _ _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .undef _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h
  | .assert _ :: _, _, h => by simp [opsStartsWithPureThenLoad] at h

/-- Any block of `cliRunFnSplit` starting with zero or more `.pure` ops followed by `.load`
    satisfies `ElimUninit`. -/
private theorem elimUninit_runWpBlock_of_head_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp} {bid : ProofLib.V4.BlockId} {args : List Val}
    (hHeadLoad : (cliRunFnSplit.blocks[bid]?.map fun b => opsStartsWithPureThenLoad b.ops) = some true) :
    AtomSep.IPM.ElimUninit (ProofLib.V4.wpBlockTerm (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
      .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
      retPost tailPost (fun o _ => onExit o) bid args) := by
  have hStep := ProofLib.V4.wpBlockTerm_eq_step (MainRun1a.runArch (onExit := onExit) pl ctx maxCallee ab)
    .erased (MainRun1a.runExtEnv (onExit := onExit) pl ctx maxCallee ab) {} cliRunFnSplit ab
    retPost tailPost (fun o _ => onExit o) bid args
  rw [hStep]
  dsimp only [ProofLib.V4.wpBlockStep]
  cases hB : cliRunFnSplit.blocks[bid]? with
  | none => rw [hB] at hHeadLoad; cases hHeadLoad
  | some blk =>
    rw [hB] at hHeadLoad
    change AtomSep.IPM.ElimUninit
      (emp ∗ runWpOps (onExit := onExit) pl ctx maxCallee ab blk.ops args.reverse _)
    rw [AtomSep.emp_sepConj]
    exact elimUninit_runWpOps_of_pureThenLoad blk.ops args.reverse (by simpa using hHeadLoad)

private theorem bupd_merge (A B : SepProp) : (|==> A ∗ |==> B) ⊢ |==> (A ∗ B) :=
  bupd_elim_l (Entails.trans (by sep_perm : (A ∗ |==> B) ⊢ |==> B ∗ A)
    (bupd_elim_l (Entails.trans (by sep_perm : (B ∗ A) ⊢ A ∗ B) (bupd_intro _))))

private theorem bupd_elim_2 {A B R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ R) ⊢ Q) : ((|==> A ∗ |==> B) ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left _ (bupd_merge A B))
    (bupd_elim_l (Entails.trans (Entails.of_eq (sepConj_assoc A B R)) h))

private theorem bupd_elim_3 {A B C R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ C ∗ R) ⊢ Q) : ((|==> A ∗ |==> B ∗ |==> C) ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_right _ (bupd_merge B C)) (bupd_merge A (B ∗ C))))
    (bupd_elim_l (Entails.trans (by sep_perm : ((A ∗ B ∗ C) ∗ R) ⊢ A ∗ B ∗ C ∗ R) h))

private theorem bupd_elim_5 {A B C D E R Q : SepProp} [AtomSep.IPM.ElimBupd Q]
    (h : (A ∗ B ∗ C ∗ D ∗ E ∗ R) ⊢ Q) :
    ((|==> A ∗ |==> B ∗ |==> C ∗ |==> D ∗ |==> E) ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left _
    (Entails.trans (sepConj_mono_right _
      (Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (bupd_merge D E))
          (bupd_merge C (D ∗ E))))
        (bupd_merge B (C ∗ D ∗ E))))
      (bupd_merge A (B ∗ C ∗ D ∗ E))))
    (bupd_elim_l (Entails.trans (by sep_perm : ((A ∗ B ∗ C ∗ D ∗ E) ∗ R) ⊢ A ∗ B ∗ C ∗ D ∗ E ∗ R) h))

private theorem bupd_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) {n : Nat}
    (hlen : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hlen; exact AtomSep.IPM.ptsTo_reclaim (addr := p) (bs := bs)

private theorem bupd_forget_u64 (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  unfold ptsToU64; exact bupd_forget_bytes p (leBytes64 v) (by simp [leBytes64])

private theorem bupd_forget_u32 (p : BitVec 64) (v : BitVec 32) :
    ptsToU32 p .full v ⊢ |==> ptsToUninit p 4 := by
  unfold ptsToU32; exact bupd_forget_bytes p (leBytes32 v) (by simp [leBytes32])

private theorem bupd_forget_u8 (p : BitVec 64) (v : BitVec 8) :
    ptsToU8 p .full v ⊢ |==> ptsToUninit p 1 := by
  unfold ptsToU8; exact bupd_forget_bytes p [v] rfl

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  have hlo : (hi ++ lo).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64]
  have hhi : (hi ++ lo).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi64
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    have hge : ¬ (64 + i < 64) := by omega
    have hsub : 64 + i - 64 = i := by omega
    simp [hi64, hge, hsub]
  simp [leBytes128, hlo, hhi]

private theorem bupd_rawHeapBuf_to_uninit (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hNe : BitVec.ofNat 64 cap ≠ 0#64) (h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr ⊢ ⌜0 < cap ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap := by
  have hCapNe : cap ≠ 0 := by intro h; subst h; exact hNe rfl
  rw [rawHeapBuf_ne_zero block ptr hCapNe]
  refine pure_sepConj_elim_left fun hPtr => ?_
  exact pure_sepConj_intro_left ⟨Nat.pos_of_ne_zero hCapNe, hPtr⟩ Entails.rfl

private theorem rawHeapBuf_eq_emp_of_zero (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) (hZ : BitVec.ofNat 64 cap = 0#64) (h63 : cap < 2 ^ 63) :
    RawHeapBuf block cap ptr = emp := by
  have hCap : cap = 0 := by
    have h := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_ofNat] at h
    omega
  subst hCap; exact rawHeapBuf_zero block ptr

private theorem uninit_split {p : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  Entails.of_eq (ptsToUninit_add (addr := p) (m := m) (n := n) h)

private theorem rustBoxSliceOwn_open_live (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr .full bs ⊢
      ∃ₛ sPtr : BitVec 64,
        ⌜hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
          sPtr ≠ 0#64 ∧ sPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full sPtr ∗
        ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo sPtr .full bs ∗
        (if bs.length ≠ 0 then block sPtr bs.length else emp) := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun sPtr => pure_sepConj_elim_left fun hp => ?_
  refine exists_intro_r sPtr (pure_sepConj_intro_left hp ?_)
  by_cases h0 : bs.length = 0
  · have hNil : bs = [] := List.eq_nil_of_length_eq_zero h0
    subst hNil; simp only [List.length_nil, ↓reduceIte, ne_eq, not_true_eq_false, AtomSep.ptsTo_nil]; sep_perm
  · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]; exact Entails.rfl

private theorem rustBoxSliceOwn_close_live (block : BitVec 64 → Nat → SepProp)
    {hdrPtr sPtr : BitVec 64} {bs : List (BitVec 8)}
    (h16 : hdrPtr.toNat + 16 ≤ 2 ^ 64) (h63 : bs.length < 2 ^ 63)
    (hNe : sPtr ≠ 0#64) (hBnd : sPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full sPtr ∗
      ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo sPtr .full bs ∗
      (if bs.length ≠ 0 then block sPtr bs.length else emp)) ⊢
      RustBoxSliceOwn block hdrPtr .full bs := by
  unfold RustBoxSliceOwn
  refine exists_intro_r sPtr (pure_sepConj_intro_left ⟨h16, h63, hNe, hBnd⟩ ?_)
  by_cases h0 : bs.length = 0
  · have hNil : bs = [] := List.eq_nil_of_length_eq_zero h0
    subst hNil; simp only [List.length_nil, ↓reduceIte, ne_eq, not_true_eq_false, AtomSep.ptsTo_nil]; sep_perm
  · simp only [h0, ↓reduceIte, ne_eq, not_false_eq_true]; exact Entails.rfl

private theorem runSymAddr_22 (pl : LinkPlacement) :
    runSymAddr pl 22 = pl.atomAddr sessionStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 22) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 22) =
    some { sym := 22, target := .atom lanon_003f00a79e91920624d59726495b7b90_34AtomId 0,
           addend := 0 } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_23 (pl : LinkPlacement) :
    runSymAddr pl 23 = pl.atomAddr identityStoreVtAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 23) = none by decide]
  rw [show (cliRunHintsSplit.syms.find? fun s => s.sym == 23) =
    some { sym := 23, target := .atom lanon_003f00a79e91920624d59726495b7b90_35AtomId 0,
           addend := 0 } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_24 (pl : LinkPlacement) :
    runSymAddr pl 24 = pl.symAddr ratchetEncryptSym := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 24) =
    some { sym := 24, target := .sym ratchetEncryptSym false,
           addend := 0, ccId := 14, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_sym_zero pl ratchetEncryptSym false

private theorem runSymAddr_25 (pl : LinkPlacement) :
    runSymAddr pl 25 = pl.atomAddr cliSliceConcatAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 25) =
    some { sym := 25,
           target := .atom rNvXs0_NtCshlmZ2E5RoO1_5alloc5sliceSRShINtB5_6ConcathE6concatCs1I412x8Eqqt_13libsignal_cliAtomId 0,
           addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

private theorem runSymAddr_37 (pl : LinkPlacement) :
    runSymAddr pl 37 = pl.atomAddr cliDropGluePreKeySignalMessageAtom.id := by
  unfold runSymAddr
  rw [show (cliRunHintsSplit.callees.find? fun c => c.sym == 37) =
    some { sym := 37,
           target := .atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtCsaH01afIOROt_18libsignal_protocol8protocol19PreKeySignalMessageECs1I412x8Eqqt_13libsignal_cliAtomId 0,
           addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv } by decide]
  exact LinkPlacement.resolveTarget_atom_zero pl _

/-- Split a 248-byte `ptsTo src .full bs` into `w0` at `+0` and 15 × 16-byte chunks at `+8..+232`. -/
private theorem ptsTo_split_248 {src : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : src.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    ptsTo src .full bs ⊢
      ptsToU64 src .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (src + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (src + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (src + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (src + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (src + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (src + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (src + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (src + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (src + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (src + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (src + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (src + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (src + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (src + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (src + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0) := by
  have h248 : bs = bs.take 248 := by rw [List.take_of_length_le (by omega)]
  conv_lhs => rw [h248]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 232) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 216) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 200) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 184) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 168) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 152) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 136) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 120) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 104) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 88) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 72) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 56) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 40) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 24) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := src) (bs := bs) (off := 8) (by omega) (by omega)]
  rw [← ptsTo_join_slice64 (dst := src) (bs := bs) (off := 0) (by omega) (by omega)]
  simp only [List.take_zero, AtomSep.ptsTo_nil, BitVec.add_zero]
  sep_perm

private theorem ptsTo_join_248 {dst : BitVec 64} {bs : List (BitVec 8)}
    (hbnd : dst.toNat + 248 ≤ 2 ^ 64) (hlen : bs.length = 248) :
    (ptsToU64 dst .full (word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0) ∗
      ptsToU128 (dst + 8#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 8 16) 0) ∗
      ptsToU128 (dst + 24#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 24 16) 0) ∗
      ptsToU128 (dst + 40#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 40 16) 0) ∗
      ptsToU128 (dst + 56#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 56 16) 0) ∗
      ptsToU128 (dst + 72#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 72 16) 0) ∗
      ptsToU128 (dst + 88#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 88 16) 0) ∗
      ptsToU128 (dst + 104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 104 16) 0) ∗
      ptsToU128 (dst + 120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 120 16) 0) ∗
      ptsToU128 (dst + 136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 136 16) 0) ∗
      ptsToU128 (dst + 152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 152 16) 0) ∗
      ptsToU128 (dst + 168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 168 16) 0) ∗
      ptsToU128 (dst + 184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 184 16) 0) ∗
      ptsToU128 (dst + 200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 200 16) 0) ∗
      ptsToU128 (dst + 216#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 216 16) 0) ∗
      ptsToU128 (dst + 232#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs 232 16) 0)) ⊢
      ptsTo dst .full bs := by
  have h248 : bs = bs.take 248 := by rw [List.take_of_length_le (by omega)]
  conv_rhs => rw [h248]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 232) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 216) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 200) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 184) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 168) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 152) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 136) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 120) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 104) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 88) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 72) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 56) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 40) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 24) (by omega) (by omega)]
  rw [← ptsTo_join_slice128 (dst := dst) (bs := bs) (off := 8) (by omega) (by omega)]
  rw [← ptsTo_join_slice64 (dst := dst) (bs := bs) (off := 0) (by omega) (by omega)]
  simp only [List.take_zero, AtomSep.ptsTo_nil, BitVec.add_zero]
  sep_perm

private theorem ptsToUninit_split_248 (dst : BitVec 64) :
    ptsToUninit dst 248 ⊢
      ptsToUninit dst 8 ∗
      ptsToUninit (dst + 8#64) 16 ∗ ptsToUninit (dst + 24#64) 16 ∗
      ptsToUninit (dst + 40#64) 16 ∗ ptsToUninit (dst + 56#64) 16 ∗
      ptsToUninit (dst + 72#64) 16 ∗ ptsToUninit (dst + 88#64) 16 ∗
      ptsToUninit (dst + 104#64) 16 ∗ ptsToUninit (dst + 120#64) 16 ∗
      ptsToUninit (dst + 136#64) 16 ∗ ptsToUninit (dst + 152#64) 16 ∗
      ptsToUninit (dst + 168#64) 16 ∗ ptsToUninit (dst + 184#64) 16 ∗
      ptsToUninit (dst + 200#64) 16 ∗ ptsToUninit (dst + 216#64) 16 ∗
      ptsToUninit (dst + 232#64) 16 := by
  have step : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit (dst + BitVec.ofNat 64 k) (m + n) =
        (ptsToUninit (dst + BitVec.ofNat 64 k) m ∗
         ptsToUninit (dst + BitVec.ofNat 64 (k + m)) n) := fun k m n h => by
    rw [ptsToUninit_add (addr := dst + BitVec.ofNat 64 k) (m := m) (n := n) h,
      BitVec.add_assoc, ← BitVec.ofNat_add]
  have h0 : ptsToUninit dst 248 = (ptsToUninit dst 8 ∗ ptsToUninit (dst + 8#64) 240) :=
    ptsToUninit_add (addr := dst) (m := 8) (n := 240) (by omega)
  rw [h0]
  rw [step 8 16 224 (by omega), step 24 16 208 (by omega), step 40 16 192 (by omega),
    step 56 16 176 (by omega), step 72 16 160 (by omega), step 88 16 144 (by omega),
    step 104 16 128 (by omega), step 120 16 112 (by omega), step 136 16 96 (by omega),
    step 152 16 80 (by omega), step 168 16 64 (by omega), step 184 16 48 (by omega),
    step 200 16 32 (by omega), step 216 16 16 (by omega)]
  exact Entails.rfl

private theorem word64_readSlice0_eq (bs : List (BitVec 8)) (_hlen : 8 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  have hget : ∀ i < 8, (AtomSep.Pure.readSlice bs 0 8).getD i 0#8 = bs.getD i 0#8 := fun i hi => by
    unfold AtomSep.Pure.readSlice
    simp only [List.drop_zero, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  unfold word64OfBytesLE word32OfBytesLE
  simp only [Nat.zero_add, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega),
    hget 3 (by omega), hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]

/-- Split `CliAddressOwn` at `ptr` into two 16-byte chunks (`lo128`, `hi16`) plus heap tail. -/
private theorem cliAddressOwn_split_w128 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr .full name dev ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (pad7 : List (BitVec 8)),
        ⌜ptr.toNat + 32 ≤ 2 ^ 64 ∧ name.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
        ptsToU128 ptr .full (bufPtr ++ BitVec.ofNat 64 cap) ∗
        ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        ptsTo bufPtr .full name ∗
        VecU8Tail block cap bufPtr .full name := by
  unfold CliAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨hp32, hpad7⟩ => ?_
  refine Entails.trans (sepConj_mono_left _ (rustVecU8Own_open_slice block ptr .full name)) ?_
  refine sepExists_l fun cap => sepExists_l fun bufPtr =>
    pure_l fun ⟨_, hle, hc63, hne, hbnd, _⟩ => ?_
  refine exists_intro_r cap (exists_intro_r bufPtr (exists_intro_r pad7 ?_))
  refine pure_sepConj_intro_left ⟨hp32, hle, hc63, hne, hbnd, hpad7⟩ ?_
  have hlo : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr) ⊢
      ptsToU128 ptr .full (bufPtr ++ BitVec.ofNat 64 cap) := by
    unfold ptsToU128 ptsToU64
    rw [leBytes128_append64, ptsTo_append (by simp [leBytes64])]
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact Entails.rfl
  have hhi : (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7) ⊢
      ptsTo (ptr + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr) ∗
      (ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7) ∗
      ptsTo bufPtr .full name ∗ VecU8Tail block cap bufPtr .full name) ?_
  exact sepConj_mono hlo (sepConj_mono hhi Entails.rfl)

/-- Reassemble `CliAddressOwn` at `dst` from `(cap, bufPtr)` at `+0..+16`, `tail16` at `+16..+32`, and heap tail. -/
private theorem cliAddressOwn_of_parts (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst .full name dev := by
  unfold CliAddressOwn
  refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_)
  have hhi : ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ⊢
      ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (dst + 24#64) .full dev ∗ ptsTo (dst + 25#64) .full pad7 := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsTo bufPtr .full name ∗ VecU8Tail block cap bufPtr .full name)) ?_
  refine Entails.trans (sepConj_mono_left _ hhi) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 name.length) ∗
        ptsTo bufPtr .full name ∗ VecU8Tail block cap bufPtr .full name) ∗
      ptsToU8 (dst + 24#64) .full dev ∗ ptsTo (dst + 25#64) .full pad7) ?_
  exact sepConj_mono_left _ (rustVecU8Own_close_slice block (by omega) hle hc63 hne hbnd)

/-- Reassemble `CliAddressOwn` at `dst` from `ptsToU128 dst` (`bufPtr ++ cap`) and `ptsTo (dst + 16)` (`tail16`). -/
private theorem cliAddressOwn_of_w128 (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU128 dst .full (bufPtr ++ BitVec.ofNat 64 cap) ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst .full name dev := by
  have hlo : ptsToU128 dst .full (bufPtr ++ BitVec.ofNat 64 cap) ⊢
      ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr := by
    unfold ptsToU128 ptsToU64
    rw [leBytes128_append64, ptsTo_append (by simp [leBytes64])]
    simp only [leBytes64, List.length_cons, List.length_nil]
    exact Entails.rfl
  exact Entails.trans (sepConj_mono_left _ hlo)
    (Entails.trans (by sep_perm) (cliAddressOwn_of_parts block hdst hle hc63 hne hbnd hpad7))

/-- Deconstruct `CliAddressOwn` at `ptr` into `cap`/`bufPtr` header words, `RawHeapBuf`, and `16` B uninit tail. -/
private theorem bupd_cliAddressOwn_to_drop_hdr (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (name : List (BitVec 8)) (dev : BitVec 8) :
    CliAddressOwn block ptr .full name dev ⊢
      |==> ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        RawHeapBuf block cap bufPtr ∗
        ptsToUninit (ptr + 16#64) 16 := by
  unfold CliAddressOwn
  refine sepExists_elim fun pad7 => pure_sepConj_elim_left fun ⟨_, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own block ptr .full name ∗ (ptsToU8 (ptr + 24#64) .full dev ∗ ptsTo (ptr + 25#64) .full pad7)) ?_
  refine Entails.trans (sepConj_mono (bupd_open_vec_raw block ptr name)
    (sepConj_mono (bupd_forget_u8 _ _) (bupd_forget_bytes _ _ hpad7))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) ?_
  refine Entails.trans (bupd_merge _ _) ?_
  refine Entails.trans (bupd_mono ?_) (Entails.of_eq (AtomSep.bupd_trans _))
  refine sepExists_l fun cap => sepExists_l fun bufPtr =>
    pure_l fun ⟨_, _, hc63, _, _⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 name.length) ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        RawHeapBuf block cap bufPtr ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7)) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_forget_u64 _ _)) ?_
  refine bupd_elim_l ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine exists_intro_r cap (exists_intro_r bufPtr (pure_sepConj_intro_left hc63 ?_))
  have h16 : (ptsToUninit (ptr + 16#64) 8 ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7) ⊢
      ptsToUninit (ptr + 16#64) 16 := by
    have h1 := ptsToUninit_add (addr := ptr + 24#64) (m := 1) (n := 7) (by decide)
    have h2 := ptsToUninit_add (addr := ptr + 16#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    conv_rhs => rw [show (16 : Nat) = 8 + 8 by rfl, h2, show (8 : Nat) = 1 + 7 by rfl, h1]
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        RawHeapBuf block cap bufPtr) ∗
      (ptsToUninit (ptr + 16#64) 8 ∗ ptsToUninit (ptr + 24#64) 1 ∗ ptsToUninit (ptr + 25#64) 7)) ?_
  exact Entails.trans (sepConj_mono_right _ h16) (by sep_perm)

/-- Borrow `CliAddressOwn` at half-fraction `dqHalf := .own AtomSep.Qp.full.div2` while retaining
    exact `(cap, bufPtr)` identity and full `VecU8Tail` ownership in the frame. -/
private abbrev dqHalf : Dfrac := .own AtomSep.Qp.full.div2

private theorem dqHalf_ne_full : dqHalf ≠ .full := by
  intro h
  have hq : AtomSep.Qp.full.div2 = AtomSep.Qp.full := Dfrac.own.inj h
  have hv := congrArg AtomSep.Qp.val hq
  dsimp only [AtomSep.Qp.div2, AtomSep.Qp.full] at hv
  grind

private theorem ptsTo_halve_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs = (ptsTo addr dqHalf bs ∗ ptsTo addr dqHalf bs) :=
  AtomSep.ptsTo_halve addr AtomSep.Qp.full bs

private theorem ptsToU64_halve_full (addr w : BitVec 64) :
    ptsToU64 addr .full w = (ptsToU64 addr dqHalf w ∗ ptsToU64 addr dqHalf w) :=
  ptsTo_halve_full addr (leBytes64 w)

private theorem ptsToU64_rejoin_half (addr w1 w2 : BitVec 64) :
    (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢ (⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2) := by
  have hag : (ptsToU64 addr dqHalf w1 ∗ ptsToU64 addr dqHalf w2) ⊢ ⌜w1 = w2⌝ := by
    refine Entails.trans (AtomSep.ptsTo_agree (by simp [leBytes64])) (AtomSep.pure_elim fun h => AtomSep.pure_intro ?_)
    have h1 := congrArg (fun bs => word64OfBytesLE bs 0) h
    simpa [AtomSep.word64OfBytesLE_leBytes64] using h1
  refine Entails.trans (AtomSep.assert_pure_left hag) (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  rw [← ptsToU64_halve_full]
  exact pure_sepConj_intro_left rfl Entails.rfl

private theorem ptsTo_rejoin_half (addr : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr dqHalf bs1 ∗ ptsTo addr dqHalf bs2) ⊢ (⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2) := by
  have hag : (ptsTo addr dqHalf bs1 ∗ ptsTo addr dqHalf bs2) ⊢ ⌜bs1 = bs2⌝ :=
    AtomSep.ptsTo_agree hlen
  refine Entails.trans (AtomSep.assert_pure_left hag) (pure_sepConj_elim_left fun hEq => ?_)
  subst hEq
  rw [← ptsTo_halve_full]
  exact pure_sepConj_intro_left rfl Entails.rfl

/-- Split full `CliAddressOwn` components at `dst` into a `dqHalf` `CliAddressOwn` borrow plus retained half. -/
private theorem cliAddressOwn_borrow_half (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hdst : dst.toNat + 32 ≤ 2 ^ 64) (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) (hpad7 : pad7.length = 7) :
    (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      ptsTo bufPtr .full name ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      CliAddressOwn block dst dqHalf name dev ∗
      (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name) := by
  rw [ptsToU64_halve_full dst, ptsToU64_halve_full (dst + 8#64),
    ptsTo_halve_full (dst + 16#64)]
  have hBuf : ptsTo bufPtr .full name ⊢
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) := by
    by_cases h0 : cap = 0
    · subst h0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil; simp only [↓reduceIte, AtomSep.ptsTo_nil]; sep_perm
    · simp only [h0, ↓reduceIte]
      rw [ptsTo_halve_full]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo bufPtr .full name ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hBuf) ?_
  have hBuild :
      (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ⊢
      CliAddressOwn block dst dqHalf name dev := by
    unfold CliAddressOwn RustVecU8Own
    refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨hdst, hpad7⟩ ?_)
    have hhi : ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ⊢
        ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7 := by
      unfold ptsToU64 ptsToU8
      rw [ptsTo_append (by simp [leBytes64, hpad7]), ptsTo_append (by simp [leBytes64])]
      have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
      simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hhi) ?_
    simp only [dqHalf_ne_full, ↓reduceIte, AtomSep.sepConj_emp]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
          ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
          ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
          (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7) ?_
    exact sepConj_mono_left _ (exists_intro_r cap (exists_intro_r bufPtr
      (pure_sepConj_intro_left ⟨by omega, hle, hc63, hne, hbnd⟩ Entails.rfl)))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
        ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name)) ∗ _) ?_
  exact sepConj_mono hBuild (by sep_perm)

/-- Rejoin a returned `dqHalf` `CliAddressOwn` with the retained half to recover
    `ptsToUninit dst 32 ∗ RawHeapBuf block cap bufPtr` with the exact original `(cap, bufPtr)`. -/
private theorem bupd_cliAddressOwn_rejoin_half (block : BitVec 64 → Nat → SepProp)
    {dst bufPtr : BitVec 64} {cap : Nat} {name pad7 : List (BitVec 8)} {dev : BitVec 8}
    (hle : name.length ≤ cap) (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hpad7 : pad7.length = 7) :
    (CliAddressOwn block dst dqHalf name dev ∗
      ptsToU64 dst dqHalf (BitVec.ofNat 64 cap) ∗
      ptsToU64 (dst + 8#64) dqHalf bufPtr ∗
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7) ∗
      (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
      VecU8Tail block cap bufPtr .full name) ⊢
      |==> (ptsToUninit dst 32 ∗ RawHeapBuf block cap bufPtr) := by
  unfold CliAddressOwn RustVecU8Own
  refine sepExists_l fun pad7' => pure_l fun ⟨_, hpad7'⟩ => ?_
  rw [sepConj_assoc, sepConj_assoc]
  refine sepExists_l fun cap' => sepExists_l fun bufPtr' =>
    pure_l fun ⟨_, _, hc63', _, _⟩ => ?_
  -- Agree on `cap' = cap` and `bufPtr' = bufPtr`.
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst dqHalf (BitVec.ofNat 64 cap') ∗ ptsToU64 dst dqHalf (BitVec.ofNat 64 cap)) ∗
      (ptsToU64 (dst + 8#64) dqHalf bufPtr' ∗ ptsToU64 (dst + 8#64) dqHalf bufPtr) ∗ _) ?_
  refine Entails.trans (sepConj_mono (ptsToU64_rejoin_half dst _ _)
    (sepConj_mono (ptsToU64_rejoin_half (dst + 8#64) _ _) Entails.rfl)) ?_
  refine pure_l fun hCapBv => ?_
  have hCapEq : cap' = cap := by
    have h := congrArg BitVec.toNat hCapBv
    simp only [BitVec.toNat_ofNat] at h
    omega
  rcases hCapEq.symm with rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (⌜bufPtr' = bufPtr⌝ ∗ ptsToU64 (dst + 8#64) .full bufPtr) ∗ _) ?_
  refine pure_l fun hPtrEq => ?_
  rcases hPtrEq.symm with rfl
  -- Rejoin `dst + 16..32` (`16` B).
  have hhi' : (ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
      ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') ⊢
      ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') := by
    unfold ptsToU64 ptsToU8
    rw [ptsTo_append (by simp [leBytes64, hpad7']), ptsTo_append (by simp [leBytes64])]
    have h16 : (leBytes64 (BitVec.ofNat 64 name.length)).length = 8 := by simp [leBytes64]
    simp only [List.length_append, h16, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm
  have hLen16 : (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7').length =
      (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7).length := by
    simp [leBytes64, hpad7, hpad7']
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (dst + 16#64) dqHalf (BitVec.ofNat 64 name.length) ∗
        ptsToU8 (dst + 24#64) dqHalf dev ∗ ptsTo (dst + 25#64) dqHalf pad7') ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hhi') ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7') ∗
        ptsTo (dst + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_rejoin_half (dst + 16#64) _ _ hLen16)) ?_
  refine pure_l fun _ => ?_
  -- Rejoin `bufPtr` backing -> `RawHeapBuf block cap bufPtr`.
  have hRaw :
      ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ (if dqHalf = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block bufPtr cap
          else emp)) ∗
        (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
        VecU8Tail block cap bufPtr .full name) ⊢ |==> RawHeapBuf block cap bufPtr := by
    by_cases h0 : cap = 0
    · subst h0
      have hNil : name = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hNil
      simp only [↓reduceIte, AtomSep.emp_sepConj]
      have hPts : emp ⊢ ptsTo bufPtr .full ([] : List (BitVec 8)) := by
        rw [AtomSep.ptsTo_nil]; exact Entails.rfl
      exact Entails.trans (by sep_perm : VecU8Tail block 0 bufPtr .full [] ⊢ emp ∗ VecU8Tail block 0 bufPtr .full [])
        (Entails.trans (sepConj_mono_left _ hPts) (bupd_vecTail_to_raw block 0 bufPtr [] (by omega) hne))
    · simp only [h0, dqHalf_ne_full, ↓reduceIte, AtomSep.sepConj_emp]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo bufPtr dqHalf name ∗ ptsTo bufPtr dqHalf name) ∗ VecU8Tail block cap bufPtr .full name) ?_
      rw [← ptsTo_halve_full]
      exact bupd_vecTail_to_raw block cap bufPtr name hle hne
  -- Forget `dst + 0..32` (`8 + 8 + 16 = 32` B).
  have hTailLen16 : (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7).length = 16 := by
    simp [leBytes64, hpad7]
  have hUninit32 :
      (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
        ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ⊢
      |==> ptsToUninit dst 32 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes _ _ hTailLen16))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_merge _ _)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have h16 := ptsToUninit_add (addr := dst) (m := 8) (n := 8) (by decide)
    have h32 := ptsToUninit_add (addr := dst) (m := 16) (n := 16) (by decide)
    rw [h32, h16]; sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
          ptsTo (dst + 16#64) .full (leBytes64 (BitVec.ofNat 64 name.length) ++ [dev] ++ pad7)) ∗
        ((if cap = 0 then emp else ptsTo bufPtr dqHalf name ∗ (if dqHalf = .full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 name.length) (cap - name.length) ∗ block bufPtr cap
            else emp)) ∗
          (if cap = 0 then emp else ptsTo bufPtr dqHalf name) ∗
          VecU8Tail block cap bufPtr .full name)) ?_
  exact Entails.trans (sepConj_mono hUninit32 hRaw) (bupd_merge _ _)

/-! ## 2. Error-Path Blocks (`B84`, `B82`, `B68`, `B81`) -/

/-- `B84 -> B307 | B85 -> B306 -> B307 -> B308`: drops `remote.name` at `ab 0 + 800/808`, then `Stores`. -/
private theorem run_b84_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (storesPtr rPtr : BitVec 64) (rCap pa sa : Nat)
    (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hr63 : rCap < 2 ^ 63)
    (hRet : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗ F) ⊢ retPost []) :
    (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 84
        [Val.int .w64 storesPtr] := by
  have hForget16 :
      (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr) ⊢ |==> ptsToUninit (ab 0 + 800#64) 16 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  have hRet' : (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ F) ⊢ retPost [] := by
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr) ∗ (m.Heap pa sa ∗ ptsToUninit storesPtr 320 ∗ F)) ?_
    exact Entails.trans (sepConj_mono_left _ hForget16) (bupd_elim_l (Entails.trans (by sep_perm) hRet))
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 rCap = 0#64
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = true := beq_iff_eq.mpr hZ
    simp only [hBeq, ↓reduceIte]
    rw [rawHeapBuf_eq_emp_of_zero m.Block rCap rPtr hZ hr63]
    exact Entails.trans (by sep_perm)
      (run_b307_ok m storesPtr st pa sa
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ F)
        hpl_d hctx_d hrt hm hStack (Entails.trans (by sep_perm) hRet'))
  · have hBeq : (BitVec.ofNat 64 rCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block rCap rPtr ∗
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block rCap rPtr hZ hr63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    exact Entails.trans (by sep_perm)
      (run_b306_ok m rPtr storesPtr rCap pa sa st
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ F)
        hpl_d hctx_d hrt hm hStack hNe (Entails.trans (by sep_perm) hRet'))

/-- `B82 -> B84 | B83 -> B84`: writes `-1` into `sretPtr`, drops `l` (`lCap/lPtr`), then `B84`. -/
private theorem run_b82_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗ F) ⊢ retPost []) :
    (ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 82
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 lPtr] := by
  refine Entails.trans (sepConj_mono_left _ (uninit_split (p := sretPtr) (m := 8) (n := 336) (by decide))) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  by_cases hZ : BitVec.ofNat 64 lCap = 0#64
  · simp only [hZ, beq_self_eq_true, ↓reduceIte]
    have := elimUninit_runWpBlock_of_head_load (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
      (bid := 84) (args := [Val.int .w64 storesPtr]) (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
        (RawHeapBuf m.Block lCap lPtr ∗ ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
      (elimUninit_pack_err_sret pl m.Block sretPtr hsret ?_)
    rw [rawHeapBuf_eq_emp_of_zero m.Block lCap lPtr hZ hl63]
    exact Entails.trans (by sep_perm)
      (run_b84_ok m storesPtr rPtr rCap pa sa st
        (CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))
  · have hBeq : (BitVec.ofNat 64 lCap == 0#64) = false := beq_false_of_ne hZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
        (RawHeapBuf m.Block lCap lPtr ∗ ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
      (@elimUninit_pack_err_sret pl m.Block sretPtr _ _
        (run_wpOps_elimUninit_call (by decide : (6 : ProofLib.V4.SymId) ≠ 77)) hsret ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ RawHeapBuf m.Block lCap lPtr ∗
        (CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F)) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block lCap lPtr hZ hl63)) ?_
    refine pure_l fun ⟨_, hNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m lPtr lCap pa sa
        (CliRunResultOwn pl m.Block sretPtr none ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st ∗ F)
        hpl_d hrt hm (by omega) hNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm)
      (run_b84_ok m storesPtr rPtr rCap pa sa st
        (CliRunResultOwn pl m.Block sretPtr none ∗ F)
        hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))

/-- `B68 -> B84`: writes `-1` into `sretPtr`, then drops `remote.name` and `Stores`. -/
private theorem run_b68_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr rPtr : BitVec 64)
    (rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hr63 : rCap < 2 ^ 63)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗ F) ⊢ retPost []) :
    (ptsToUninit sretPtr 344 ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 68
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr] := by
  refine Entails.trans (sepConj_mono_left _ (uninit_split (p := sretPtr) (m := 8) (n := 336) (by decide))) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_store))
  dsimp only [wpOps]; prog_term
  have := elimUninit_runWpBlock_of_head_load (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    (bid := 84) (args := [Val.int .w64 storesPtr]) (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToUninit (sretPtr + 8#64) 336 ∗
      (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F))
    (elimUninit_pack_err_sret pl m.Block sretPtr hsret ?_)
  exact Entails.trans (by sep_perm)
    (run_b84_ok m storesPtr rPtr rCap pa sa st
      (CliRunResultOwn pl m.Block sretPtr none ∗ F)
      hpl_d hctx_d hrt hm hStack hr63 (Entails.trans (by sep_perm) hRet))

/-- `B81 -> B82`: drops `SignalProtocolError` at `ab 0 + 1240`, then runs `B82`. -/
private theorem run_b81_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee) (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit storesPtr 320 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗
        ptsToUninit (ab 0 + 1240#64) 48 ∗ F) ⊢ retPost []) :
    (SignalProtocolErrorAnyOwn m.Block (ab 0 + 1240#64) .full ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 81
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 lPtr, Val.int .w64 (ab 0 + 1232#64)] := by
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure)
  refine Entails.trans (by sep_perm)
    (run_call_drop_spe m (ab 0 + 1240#64) pa sa
      (ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st ∗ F)
      hpl_d hctx_d hrt hm (by omega) rfl fun _ => ?_)
  dsimp only [runWpOps, wpOps]; prog_term
  exact Entails.trans (by sep_perm)
    (run_b82_ok m sretPtr storesPtr lPtr rPtr lCap rCap pa sa st
      (ptsToUninit (ab 0 + 1240#64) 48 ∗ F)
      hpl_d hctx_d hrt hm hsret hStack hl63 hr63 (Entails.trans (by sep_perm) hRet))

/-! ## 3. Serialization & Drop Blocks (`B41..B49 -> B120 -> B121`, `B117 -> B121`, `B39..B40`) -/

/-- `B48 -> B121 | B49 -> B120 -> B121`: drops `sm.serialized`, then runs `B121`. -/
private theorem run_b48_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr sPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st' : StoresState) (ser : List (BitVec 8)) (F : SepProp)
    (hpl_hrm : CliHrmPlacement pl) (hpl_d : CliStoresDropPlacement pl)
    (hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63) (hs63 : ser.length < 2 ^ 63) (hsNe : sPtr ≠ 0#64)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 800#64) 16 ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', 2#8 :: ser)) ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa ∗ F) ⊢ retPost []) :
    (ptsTo sPtr .full ser ∗
      (if ser.length ≠ 0 then m.Block sPtr ser.length else emp) ∗
      RustVecU8Own m.Block (ab 0 + 520#64) .full (2#8 :: ser) ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 48
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 ser.length), Val.int .w64 lPtr] := by
  have hB121 : (RustVecU8Own m.Block (ab 0 + 520#64) .full (2#8 :: ser) ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 121
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr,
          Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 lPtr] := by
    have hForgetR16 :
        (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr) ⊢ |==> ptsToUninit (ab 0 + 800#64) 16 := by
      refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
        (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
      have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 8) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
      exact Entails.of_eq hEq.symm
    exact Entails.trans (by sep_perm)
      (run_b121_ok m sretPtr storesPtr lPtr rPtr lCap rCap pa sa st' (2#8 :: ser) F
        hpl_hrm hpl_d hctx_mc hrt hm hAbBnd hsret hstores hStack hl63 hr63
        (Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
              ptsToU64 (ab 0 + 808#64) .full rPtr) ∗ _)
          (Entails.trans (sepConj_mono_left _ hForgetR16)
            (bupd_elim_l (Entails.trans (by sep_perm) hRet)))))
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure)
  dsimp only [wpOps]; prog_term
  by_cases hSZ : BitVec.ofNat 64 ser.length = 0#64
  · simp only [hSZ, beq_self_eq_true, ↓reduceIte]
    have hs0 : ser.length = 0 := by
      have h := congrArg BitVec.toNat hSZ
      simp only [BitVec.toNat_ofNat] at h; omega
    have hsNil : ser = [] := List.eq_nil_of_length_eq_zero hs0
    rw [hs0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    have hNilPts : ptsTo sPtr .full ser = emp := by rw [hsNil]; exact AtomSep.ptsTo_nil _ _
    rw [hNilPts]
    exact Entails.trans (by sep_perm) hB121
  · have hBeq : (BitVec.ofNat 64 ser.length == 0#64) = false := beq_false_of_ne hSZ
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hsPos : ser.length ≠ 0 := by intro h; rw [h] at hSZ; exact hSZ rfl
    simp only [show (ser.length ≠ 0) ↔ True from iff_true_intro hsPos, ↓reduceIte]
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    prog_enter; v5_ipm_do (repeat prog_pure)
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo sPtr .full ser ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_forget_bytes sPtr ser rfl)) (bupd_elim_l ?_)
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m sPtr ser.length pa sa _ hpl_d hrt hm hStack hsNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    exact Entails.trans (by sep_perm) hB121

set_option maxHeartbeats 600000 in
/-- `B41..B49 -> B120 -> B121 -> B308`: concatenates `[2#8]` with `sm.serialized`, drops `sm`,
    then runs `B121` to finish `Ok((st', 2#8 :: sm.serialized))`. -/
private theorem run_b41_signal_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st' : StoresState)
    (sm : CryptoGames.LibsignalSession.SignalMessage) (addrs : Option (List (BitVec 8))) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hser_lt : sm.serialized.length + 1 < 2 ^ 30)
    (hPhys : optAllocPhysCost (1 + sm.serialized.length) ≤ pa)
    (hSlots : optAllocSlotsCost (1 + sm.serialized.length) ≤ sa)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToUninit (ab 0 + 5968#64) 248 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', 2#8 :: sm.serialized)) ∗
        ptsToUninit storesPtr 320 ∗
        m.Heap (pa - optAllocPhysCost (1 + sm.serialized.length))
          (sa - optAllocSlotsCost (1 + sm.serialized.length)) ∗ F) ⊢ retPost []) :
    (CiphertextMessageOwn m.Block (ab 0 + 5968#64) .full (.signal sm addrs) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 41
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hpl_p : LibsignalBinary.Proofs.Cli.ParseDefs.CliParsePlacement pl := hpl.parse
  have hpl_hrm : CliHrmPlacement pl := hpl.hrm
  have hctx_p : ctx ⊢ LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx pl :=
    cliAllLoadedCtx_to_parse hctx
  have hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_parse hctx) (by unfold LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  unfold CiphertextMessageOwn SignalMessageOwn
  refine sepExists_l fun tail120 => pure_l fun ⟨_, htail120⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (∃ₛ pad, ⌜(ab 0 + 5968#64 + 8#64).toNat + 120 ≤ 2 ^ 64 ∧ pad.length = 7⌝ ∗
      RustVecU8Own m.Block (ab 0 + 5968#64 + 8#64) .full sm.pqRatchet ∗
      RustBoxSliceOwn m.Block (ab 0 + 5968#64 + 8#64 + 0x18#64) .full sm.ciphertext ∗
      RustBoxSliceOwn m.Block (ab 0 + 5968#64 + 8#64 + 0x28#64) .full sm.serialized ∗
      PublicKeyAt (ab 0 + 5968#64 + 8#64 + 0x38#64) .full sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (ab 0 + 5968#64 + 8#64 + 0x58#64) .full addrs ∗
      ptsToU32 (ab 0 + 5968#64 + 8#64 + 0x68#64) .full sm.counter ∗
      ptsToU32 (ab 0 + 5968#64 + 8#64 + 0x6c#64) .full sm.previousCounter ∗
      ptsToU8 (ab 0 + 5968#64 + 8#64 + 0x70#64) .full sm.messageVersion ∗
      ptsTo (ab 0 + 5968#64 + 8#64 + 0x71#64) .full pad) ∗ _) ?_
  refine sepExists_l fun pad7 => pure_l fun ⟨_, hpad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Open `sm.serialized` (`6016`), keeping bytes live for `concat2`.
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn m.Block (ab 0 + 6016#64) .full sm.serialized ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustBoxSliceOwn_open_live m.Block _ _)) ?_
  refine sepExists_l fun sPtr => pure_l fun ⟨_, hs63, hsNe, hsBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Enter B41 so `ElimBupd` is available.
  dsimp only [runWpBlock]; prog_enter
  -- Open `sm.ciphertext` (`6000`) and `sm.pqRatchet` (`5976`) to `RawHeapBuf`.
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn m.Block (ab 0 + 6000#64) .full sm.ciphertext ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_open_boxSlice_raw m.Block _ _)) (bupd_elim_l ?_)
  refine sepExists_l fun cPtr => pure_l fun ⟨_, hc63, _, _⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ RustVecU8Own m.Block (ab 0 + 5976#64) .full sm.pqRatchet ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (bupd_open_vec_raw m.Block _ _)) (bupd_elim_l ?_)
  refine sepExists_l fun pqCap => sepExists_l fun pqPtr => pure_l fun ⟨_, _, hpq63, _, _⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Split `ab 0 + 1232#64` (`344` B) into `8 + 8 + 8 + 8 + 312`.
  have h1232 : ptsToUninit (ab 0 + 1232#64) 344 ⊢
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 312 := by
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 336) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1240#64) (m := 8) (n := 328) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 1248#64) (m := 8) (n := 320) (by decide)
    have h4 := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 312) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 344 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ h1232) ?_
  -- Step B41 up to `call 25 8` (`cli_slice_concat2_atom_ok`).
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  have hOk25 := cli_slice_concat2_atom_ok (onExit := onExit) (pl := pl) (ctx := ctx) m
    (ab 0 + 520#64) (ab 0 + 1232#64) (ab 0 + 672#64) sPtr .full .full .full
    [2#8] sm.serialized pa sa hpl_p hctx_p hrt hm
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
    (ab := ab) (xs := [ab 0 + 520#64, ab 0 + 1232#64, 2#64])
    25 8 3 (by dsimp [cliSliceConcat2Spec]; omega) hOk25 (runSymAddr_25 pl) (by decide)
    rfl rfl
    (fun rb => by
      dsimp only [cliSliceConcat2Spec, cliSliceConcat2ExactSpec, runRegsOfGprs,
        ProofLib.Arm64.V5.aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [cliSliceConcat2Spec, cliSliceConcat2ExactSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have h672bnd : (ab 0 + 672#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  have h520bnd : (ab 0 + 520#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h1232bnd : (ab 0 + 1232#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  dsimp only [List.length_singleton, List.cons_append, List.nil_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 520#64) 24 ∗
      ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 672#64) ∗
      ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 1248#64) .full sPtr ∗
      ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
      ptsTo (ab 0 + 672#64) .full [2#8] ∗ ptsTo sPtr .full sm.serialized ∗
      m.Heap pa sa) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨trivial, trivial, trivial, h520bnd, h1232bnd, h672bnd, hsBnd,
      by simp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega, hPhys, hSlots⟩ Entails.rfl) ?_
  refine AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_
  -- Forget `ab 0 + 1232..1264` (`32` B) and `ab 0 + 672` (`1` B) right after `call 25 8`!
  dsimp only [runWpOps]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 672#64) ∗
        ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 1248#64) .full sPtr ∗
        ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        ptsTo (ab 0 + 672#64) .full [2#8]) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _)
        (bupd_forget_bytes _ [2#8] rfl)))))) ?_
  refine bupd_elim_5 ?_
  have hJoin344 :
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 312) ⊢ ptsToUninit (ab 0 + 1232#64) 344 := by
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 336) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1240#64) (m := 8) (n := 328) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 1248#64) (m := 8) (n := 320) (by decide)
    have h4 := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 312) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 312) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hJoin344) ?_
  -- Also forget the static fields of `ab 0 + 5968..6216` that are never read again:
  -- `+5968` (8), `+5992` (8), `+6016` (8), `+6024` (8), `+6032` (32), `+6080..6216` (136)!
  -- Keep only `+5976` (pqCap), `+5984` (pqPtr), `+6000` (cPtr), `+6008` (cLen), `+6064..6080` (addrs).
  have hForgetStatic :
      (ptsToU64 (ab 0 + 5968#64) .full speTagBaseWord ∗
        ptsToU64 (ab 0 + 5992#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
        ptsToU64 (ab 0 + 6016#64) .full sPtr ∗
        ptsToU64 (ab 0 + 6024#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        PublicKeyAt (ab 0 + 6032#64) .full sm.senderRatchetKey ∗
        ptsToU32 (ab 0 + 6080#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 6084#64) .full sm.previousCounter ∗
        ptsToU8 (ab 0 + 6088#64) .full sm.messageVersion ∗
        ptsTo (ab 0 + 6089#64) .full pad7 ∗
        ptsTo (ab 0 + 6096#64) .full tail120) ⊢
      |==> (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5992#64) 8 ∗
        ptsToUninit (ab 0 + 6016#64) 48 ∗ ptsToUninit (ab 0 + 6080#64) 136) := by
    unfold PublicKeyAt
    have hPk : (⌜(ab 0 + 6032#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsTo (ab 0 + 6032#64) .full sm.senderRatchetKey.bytes.toList) ⊢
        |==> ptsToUninit (ab 0 + 6032#64) 32 :=
      pure_sepConj_elim_left fun _ => bupd_forget_bytes _ _ (by simp)
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _)
        (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono hPk
          (sepConj_mono (bupd_forget_u32 _ _) (sepConj_mono (bupd_forget_u32 _ _)
            (sepConj_mono (bupd_forget_u8 _ _) (sepConj_mono (bupd_forget_bytes _ _ hpad7)
              (bupd_forget_bytes _ _ htail120)))))))))) ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (|==> ptsToUninit (ab 0 + 5968#64) 8 ∗
          |==> ptsToUninit (ab 0 + 5992#64) 8 ∗
          |==> ptsToUninit (ab 0 + 6016#64) 8 ∗
          |==> ptsToUninit (ab 0 + 6024#64) 8 ∗
          |==> ptsToUninit (ab 0 + 6032#64) 32) ∗
        (|==> ptsToUninit (ab 0 + 6080#64) 4 ∗
          |==> ptsToUninit (ab 0 + 6084#64) 4 ∗
          |==> ptsToUninit (ab 0 + 6088#64) 1 ∗
          |==> ptsToUninit (ab 0 + 6089#64) 7 ∗
          |==> ptsToUninit (ab 0 + 6096#64) 120)) ?_
    refine bupd_elim_5 ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (|==> ptsToUninit (ab 0 + 6080#64) 4 ∗
          |==> ptsToUninit (ab 0 + 6084#64) 4 ∗
          |==> ptsToUninit (ab 0 + 6088#64) 1 ∗
          |==> ptsToUninit (ab 0 + 6089#64) 7 ∗
          |==> ptsToUninit (ab 0 + 6096#64) 120) ∗
        (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5992#64) 8 ∗
          ptsToUninit (ab 0 + 6016#64) 8 ∗ ptsToUninit (ab 0 + 6024#64) 8 ∗
          ptsToUninit (ab 0 + 6032#64) 32)) (bupd_elim_5 ?_)
    refine Entails.trans ?_ (bupd_intro _)
    have s : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
        (ptsToUninit (ab 0 + BitVec.ofNat 64 k) m ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 (k + m)) n) =
        ptsToUninit (ab 0 + BitVec.ofNat 64 k) (m + n) := fun k m n h => by
      symm
      rw [ptsToUninit_add (addr := ab 0 + BitVec.ofNat 64 k) (m := m) (n := n) h,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    have hA : (ptsToUninit (ab 0 + 6016#64) 8 ∗ ptsToUninit (ab 0 + 6024#64) 8 ∗
        ptsToUninit (ab 0 + 6032#64) 32) = ptsToUninit (ab 0 + 6016#64) 48 := by
      rw [s 6024 8 32 (by decide), s 6016 8 40 (by decide)]
    have hB : (ptsToUninit (ab 0 + 6080#64) 4 ∗ ptsToUninit (ab 0 + 6084#64) 4 ∗
        ptsToUninit (ab 0 + 6088#64) 1 ∗ ptsToUninit (ab 0 + 6089#64) 7 ∗
        ptsToUninit (ab 0 + 6096#64) 120) = ptsToUninit (ab 0 + 6080#64) 136 := by
      rw [s 6089 7 120 (by decide), s 6088 1 127 (by decide),
        s 6084 4 128 (by decide), s 6080 4 132 (by decide)]
    refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5992#64) 8 ∗
        (ptsToUninit (ab 0 + 6016#64) 8 ∗ ptsToUninit (ab 0 + 6024#64) 8 ∗
          ptsToUninit (ab 0 + 6032#64) 32) ∗
        (ptsToUninit (ab 0 + 6080#64) 4 ∗ ptsToUninit (ab 0 + 6084#64) 4 ∗
          ptsToUninit (ab 0 + 6088#64) 1 ∗ ptsToUninit (ab 0 + 6089#64) 7 ∗
          ptsToUninit (ab 0 + 6096#64) 120)) ?_
    rw [hA, hB]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full speTagBaseWord ∗
        ptsToU64 (ab 0 + 5992#64) .full (BitVec.ofNat 64 sm.pqRatchet.length) ∗
        ptsToU64 (ab 0 + 6016#64) .full sPtr ∗
        ptsToU64 (ab 0 + 6024#64) .full (BitVec.ofNat 64 sm.serialized.length) ∗
        PublicKeyAt (ab 0 + 6032#64) .full sm.senderRatchetKey ∗
        ptsToU32 (ab 0 + 6080#64) .full sm.counter ∗
        ptsToU32 (ab 0 + 6084#64) .full sm.previousCounter ∗
        ptsToU8 (ab 0 + 6088#64) .full sm.messageVersion ∗
        ptsTo (ab 0 + 6089#64) .full pad7 ∗
        ptsTo (ab 0 + 6096#64) .full tail120) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hForgetStatic) (bupd_elim_l ?_)
  -- Set up the continuation chain: B45 (addrs) -> B48, B43 (pqRatchet) -> B45, B41/B42 (ciphertext) -> B43!
  set pa1 := pa - optAllocPhysCost (1 + sm.serialized.length)
  set sa1 := sa - optAllocSlotsCost (1 + sm.serialized.length)
  have hB45 :
      (OptBoxSliceOwn m.Block (ab 0 + 6064#64) .full addrs ∗
        ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
        ptsToUninit (ab 0 + 5992#64) 8 ∗ ptsToUninit (ab 0 + 6000#64) 16 ∗
        ptsToUninit (ab 0 + 6016#64) 48 ∗ ptsToUninit (ab 0 + 6080#64) 136 ∗
        ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsTo sPtr .full sm.serialized ∗
        (if sm.serialized.length ≠ 0 then m.Block sPtr sm.serialized.length else emp) ∗
        RustVecU8Own m.Block (ab 0 + 520#64) .full (2#8 :: sm.serialized) ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
        RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa1 sa1 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 45
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 sm.serialized.length), Val.int .w64 lPtr] := by
    have hJoin5968 :
        (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
          ptsToUninit (ab 0 + 5992#64) 8 ∗ ptsToUninit (ab 0 + 6000#64) 16 ∗
          ptsToUninit (ab 0 + 6016#64) 48 ∗ ptsToUninit (ab 0 + 6064#64) 16 ∗
          ptsToUninit (ab 0 + 6080#64) 136) ⊢ ptsToUninit (ab 0 + 5968#64) 248 := by
      have s : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
          (ptsToUninit (ab 0 + BitVec.ofNat 64 k) m ∗
           ptsToUninit (ab 0 + BitVec.ofNat 64 (k + m)) n) =
          ptsToUninit (ab 0 + BitVec.ofNat 64 k) (m + n) := fun k m n h => by
        symm
        rw [ptsToUninit_add (addr := ab 0 + BitVec.ofNat 64 k) (m := m) (n := n) h,
          BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [s 6064 16 136 (by decide), s 6016 48 152 (by decide), s 6000 16 200 (by decide),
        s 5992 8 216 (by decide), s 5976 16 224 (by decide), s 5968 8 240 (by decide)]
      exact Entails.rfl
    have hCall48 :
        (ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
          ptsTo sPtr .full sm.serialized ∗
          (if sm.serialized.length ≠ 0 then m.Block sPtr sm.serialized.length else emp) ∗
          RustVecU8Own m.Block (ab 0 + 520#64) .full (2#8 :: sm.serialized) ∗
          ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
          RawHeapBuf m.Block lCap lPtr ∗
          ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
          ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
          StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa1 sa1 ∗ F) ⊢
        runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 48
          [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
            Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 sm.serialized.length), Val.int .w64 lPtr] :=
      Entails.trans (by sep_perm)
        (run_b48_ok m sretPtr storesPtr lPtr rPtr sPtr lCap rCap pa1 sa1 st' sm.serialized
          (ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗ F)
          hpl_hrm hpl_d hctx_mc hrt hm hAbBnd hsret hstores (by omega) hl63 hr63 hs63 hsNe
          (Entails.trans (by sep_perm) hRet))
    dsimp only [runWpBlock]; prog_enter
    cases addrs with
    | none =>
      unfold OptBoxSliceOwn
      refine sepExists_l fun tail8 => pure_l fun ⟨_, ht8⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
        (bid := 48) (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 6064#64) .full 0#64 ∗ ptsTo (ab 0 + 6072#64) .full tail8) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes _ _ ht8))) ?_
      refine bupd_elim_2 ?_
      have h16 := ptsToUninit_add (addr := ab 0 + 6064#64) (m := 8) (n := 8) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
          ptsToUninit (ab 0 + 5992#64) 8 ∗ ptsToUninit (ab 0 + 6000#64) 16 ∗
          ptsToUninit (ab 0 + 6016#64) 48 ∗
          (ptsToUninit (ab 0 + 6064#64) 8 ∗ ptsToUninit (ab 0 + 6072#64) 8) ∗
          ptsToUninit (ab 0 + 6080#64) 136) ∗ _) ?_
      rw [← h16]
      exact Entails.trans (sepConj_mono_left _ hJoin5968) (Entails.trans (by sep_perm) hCall48)
    | some aBs =>
      unfold OptBoxSliceOwn
      refine Entails.trans (sepConj_mono_left _ (bupd_open_boxSlice_raw m.Block _ _)) (bupd_elim_l ?_)
      refine sepExists_l fun aPtr => pure_l fun ⟨_, ha63, haNe, _⟩ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      have hBeqNe : (aPtr == 0#64) = false := beq_false_of_ne haNe
      dsimp only [wpOps]; prog_term
      simp only [hBeqNe, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      dsimp only [wpOps]; prog_term
      have h16 := ptsToUninit_add (addr := ab 0 + 6064#64) (m := 8) (n := 8) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16
      by_cases hAZ : BitVec.ofNat 64 aBs.length = 0#64
      · have hABeqT : (BitVec.ofNat 64 aBs.length == 0#64) = true := beq_iff_eq.mpr hAZ
        simp only [hABeqT, ↓reduceIte]
        have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
          (bid := 48) (by decide)
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 6064#64) .full aPtr ∗
              ptsToU64 (ab 0 + 6072#64) .full (BitVec.ofNat 64 aBs.length)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
        refine bupd_elim_2 ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
            ptsToUninit (ab 0 + 5992#64) 8 ∗ ptsToUninit (ab 0 + 6000#64) 16 ∗
            ptsToUninit (ab 0 + 6016#64) 48 ∗
            (ptsToUninit (ab 0 + 6064#64) 8 ∗ ptsToUninit (ab 0 + 6072#64) 8) ∗
            ptsToUninit (ab 0 + 6080#64) 136) ∗ _) ?_
        rw [← h16]
        refine Entails.trans (sepConj_mono_left _ hJoin5968) ?_
        rw [rawHeapBuf_eq_emp_of_zero m.Block aBs.length aPtr hAZ ha63]
        exact Entails.trans (by sep_perm) hCall48
      · have hABeq : (BitVec.ofNat 64 aBs.length == 0#64) = false := beq_false_of_ne hAZ
        simp only [hABeq, Bool.false_eq_true, ↓reduceIte]
        have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
          (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
          (bid := 47) (by decide)
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 (ab 0 + 6064#64) .full aPtr ∗
              ptsToU64 (ab 0 + 6072#64) .full (BitVec.ofNat 64 aBs.length)) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _
          (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
        refine bupd_elim_2 ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5976#64) 16 ∗
            ptsToUninit (ab 0 + 5992#64) 8 ∗ ptsToUninit (ab 0 + 6000#64) 16 ∗
            ptsToUninit (ab 0 + 6016#64) 48 ∗
            (ptsToUninit (ab 0 + 6064#64) 8 ∗ ptsToUninit (ab 0 + 6072#64) 8) ∗
            ptsToUninit (ab 0 + 6080#64) 136) ∗ _) ?_
        rw [← h16]
        refine Entails.trans (sepConj_mono_left _ hJoin5968) ?_
        prog_enter; v5_ipm_do (repeat prog_pure)
        refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block aBs.length aPtr ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block _ _ hAZ ha63)) ?_
        refine pure_l fun ⟨_, hANe⟩ => ?_
        refine Entails.trans (by sep_perm)
          (run_call_dealloc m aPtr aBs.length pa1 sa1 _ hpl_d hrt hm (by omega) hANe rfl ?_)
        dsimp only [runWpOps, wpOps]; prog_term
        exact Entails.trans (by sep_perm) hCall48
  -- Build B43 (drops `sm.pqRatchet` at `5976/5984`, forgets `5976..5992`, then `hB45`).
  have hB43 :
      (ptsToU64 (ab 0 + 5976#64) .full (BitVec.ofNat 64 pqCap) ∗
        ptsToU64 (ab 0 + 5984#64) .full pqPtr ∗ RawHeapBuf m.Block pqCap pqPtr ∗
        OptBoxSliceOwn m.Block (ab 0 + 6064#64) .full addrs ∗
        ptsToUninit (ab 0 + 5968#64) 8 ∗ ptsToUninit (ab 0 + 5992#64) 8 ∗
        ptsToUninit (ab 0 + 6000#64) 16 ∗ ptsToUninit (ab 0 + 6016#64) 48 ∗
        ptsToUninit (ab 0 + 6080#64) 136 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsTo sPtr .full sm.serialized ∗
        (if sm.serialized.length ≠ 0 then m.Block sPtr sm.serialized.length else emp) ∗
        RustVecU8Own m.Block (ab 0 + 520#64) .full (2#8 :: sm.serialized) ∗
        ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
        RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa1 sa1 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 43
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 sPtr, Val.int .w64 (BitVec.ofNat 64 sm.serialized.length), Val.int .w64 lPtr] := by
    have h16 := ptsToUninit_add (addr := ab 0 + 5976#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16
    dsimp only [runWpBlock]; prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    by_cases hPZ : BitVec.ofNat 64 pqCap = 0#64
    · dsimp only [wpOps]; prog_term
      have hPBeqT : (BitVec.ofNat 64 pqCap == 0#64) = true := beq_iff_eq.mpr hPZ
      simp only [hPBeqT, ↓reduceIte]
      have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
        (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
        (bid := 45) (by decide)
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5976#64) .full (BitVec.ofNat 64 pqCap) ∗
            ptsToU64 (ab 0 + 5984#64) .full pqPtr) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_2 ?_
      rw [rawHeapBuf_eq_emp_of_zero m.Block pqCap pqPtr hPZ hpq63]
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 5976#64) 8 ∗ ptsToUninit (ab 0 + 5984#64) 8) ∗ _) ?_
      rw [← h16]; exact Entails.trans (by sep_perm) hB45
    · have hPBeq : (BitVec.ofNat 64 pqCap == 0#64) = false := beq_false_of_ne hPZ
      dsimp only [wpOps]; prog_term
      simp only [hPBeq, Bool.false_eq_true, ↓reduceIte]
      prog_enter
      v5_ipm_do (repeat (first | prog_pure | prog_load))
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 5976#64) .full (BitVec.ofNat 64 pqCap) ∗
            ptsToU64 (ab 0 + 5984#64) .full pqPtr) ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _
        (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
      refine bupd_elim_2 ?_
      refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block pqCap pqPtr ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block pqCap pqPtr hPZ hpq63)) ?_
      refine pure_l fun ⟨_, hPNe⟩ => ?_
      refine Entails.trans (by sep_perm)
        (run_call_dealloc m pqPtr pqCap pa1 sa1 _ hpl_d hrt hm (by omega) hPNe rfl ?_)
      dsimp only [runWpOps, wpOps]; prog_term
      refine Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 5976#64) 8 ∗ ptsToUninit (ab 0 + 5984#64) 8) ∗ _) ?_
      rw [← h16]; exact Entails.trans (by sep_perm) hB45
  -- Now finish B41's tail (loads `cLen` at `6008`, branches to B43 | B42)!
  v5_ipm_do (repeat (first | prog_pure | prog_load))
  have h16c := ptsToUninit_add (addr := ab 0 + 6000#64) (m := 8) (n := 8) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h16c
  by_cases hCZ : BitVec.ofNat 64 sm.ciphertext.length = 0#64
  · dsimp only [wpOps]; prog_term
    have hCBeqT : (BitVec.ofNat 64 sm.ciphertext.length == 0#64) = true := beq_iff_eq.mpr hCZ
    simp only [hCBeqT, ↓reduceIte]
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
      (bid := 43) (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 6000#64) .full cPtr ∗
          ptsToU64 (ab 0 + 6008#64) .full (BitVec.ofNat 64 sm.ciphertext.length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
    refine bupd_elim_2 ?_
    rw [rawHeapBuf_eq_emp_of_zero m.Block sm.ciphertext.length cPtr hCZ hc63]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 6000#64) 8 ∗ ptsToUninit (ab 0 + 6008#64) 8) ∗ _) ?_
    rw [← h16c]; exact Entails.trans (by sep_perm) hB43
  · have hCBeq : (BitVec.ofNat 64 sm.ciphertext.length == 0#64) = false := beq_false_of_ne hCZ
    dsimp only [wpOps]; prog_term
    simp only [hCBeq, Bool.false_eq_true, ↓reduceIte]
    prog_enter
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 6000#64) .full cPtr ∗
          ptsToU64 (ab 0 + 6008#64) .full (BitVec.ofNat 64 sm.ciphertext.length)) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))) ?_
    refine bupd_elim_2 ?_
    refine Entails.trans (by sep_perm : _ ⊢ RawHeapBuf m.Block sm.ciphertext.length cPtr ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (bupd_rawHeapBuf_to_uninit m.Block _ _ hCZ hc63)) ?_
    refine pure_l fun ⟨_, hCNe⟩ => ?_
    refine Entails.trans (by sep_perm)
      (run_call_dealloc m cPtr sm.ciphertext.length pa1 sa1 _ hpl_d hrt hm (by omega) hCNe rfl ?_)
    dsimp only [runWpOps, wpOps]; prog_term
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 6000#64) 8 ∗ ptsToUninit (ab 0 + 6008#64) 8) ∗ _) ?_
    rw [← h16c]; exact Entails.trans (by sep_perm) hB43

/-- `B117 -> B121 -> B308`: concatenates `[3#8]` with `pm.serialized`, calls `drop_glue<PKSM>`,
    then runs `B121` to finish `Ok((st', 3#8 :: pm.serialized))`. -/
private theorem run_b117_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st' : StoresState)
    (pm : CryptoGames.LibsignalSessionApi.PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8))) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hser_lt : pm.serialized.length + 1 < 2 ^ 30)
    (hPhys : optAllocPhysCost (1 + pm.serialized.length) ≤ pa)
    (hSlots : optAllocSlotsCost (1 + pm.serialized.length) ≤ sa)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToUninit (ab 0 + 5968#64) 248 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', 3#8 :: pm.serialized)) ∗
        ptsToUninit storesPtr 320 ∗
        m.Heap (pa - optAllocPhysCost (1 + pm.serialized.length))
          (sa - optAllocSlotsCost (1 + pm.serialized.length)) ∗ F) ⊢ retPost []) :
    (CiphertextMessageOwn m.Block (ab 0 + 5968#64) .full (.preKey pm innerAddrs) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
      ptsToUninit (ab 0 + 1232#64) 344 ∗ ptsToUninit sretPtr 344 ∗
      RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 117
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hpl_p : LibsignalBinary.Proofs.Cli.ParseDefs.CliParsePlacement pl := hpl.parse
  have hpl_hrm : CliHrmPlacement pl := hpl.hrm
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl :=
    cliAllLoadedCtx_to_storesDrop hctx
  have hctx_p : ctx ⊢ LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx pl :=
    cliAllLoadedCtx_to_parse hctx
  have hctx_mc : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_parse hctx) (by unfold LibsignalBinary.Proofs.Cli.ParseDefs.CliParseLoadedCtx; sep_cancel)
  -- Peek `pm.serialized : Box<[u8]>` at `ab 0 + 5968 + 0x80 = ab 0 + 6096`.
  unfold CiphertextMessageOwn PreKeySignalMessageOwn
  refine sepExists_l fun pad7 => pure_l fun ⟨hpm248, hpad7⟩ => ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ RustBoxSliceOwn m.Block (ab 0 + 5968#64 + 0x80#64) .full pm.serialized ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (rustBoxSliceOwn_open_live m.Block _ _)) ?_
  refine sepExists_l fun sPtr => pure_l fun ⟨hs16, hs63, hsNe, hsBnd⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs16 ⊢
  -- Split `ab 0 + 1232#64` (`344` B) into `8 + 8 + 8 + 8 + 312`.
  have h1232 : ptsToUninit (ab 0 + 1232#64) 344 ⊢
      ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
      ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
      ptsToUninit (ab 0 + 1264#64) 312 := by
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 336) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1240#64) (m := 8) (n := 328) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 1248#64) (m := 8) (n := 320) (by decide)
    have h4 := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 312) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 1232#64) 344 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ h1232) ?_
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  -- Call `sym = 25, ccId = 8` (`cli_slice_concat2_atom_ok`).
  have hOk25 := cli_slice_concat2_atom_ok (onExit := onExit) (pl := pl) (ctx := ctx) m
    (ab 0 + 520#64) (ab 0 + 1232#64) (ab 0 + 672#64) sPtr .full .full .full
    [3#8] pm.serialized pa sa hpl_p hctx_p hrt hm
  refine Entails.trans ?_ (run_wp_abi_1 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
    (ab := ab) (xs := [ab 0 + 520#64, ab 0 + 1232#64, 2#64])
    25 8 3 (by dsimp [cliSliceConcat2Spec]; omega) hOk25 (runSymAddr_25 pl) (by decide)
    rfl rfl
    (fun rb => by
      dsimp only [cliSliceConcat2Spec, cliSliceConcat2ExactSpec, runRegsOfGprs,
        ProofLib.Arm64.V5.aapcs64GprVals, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [cliSliceConcat2Spec, cliSliceConcat2ExactSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have h672bnd : (ab 0 + 672#64).toNat + 1 ≤ 2 ^ 64 := by bv_omega
  have h520bnd : (ab 0 + 520#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h1232bnd : (ab 0 + 1232#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  dsimp only [List.length_singleton, List.cons_append, List.nil_append]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 520#64) 24 ∗
      ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 672#64) ∗
      ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗
      ptsToU64 (ab 0 + 1248#64) .full sPtr ∗
      ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
      ptsTo (ab 0 + 672#64) .full [3#8] ∗ ptsTo sPtr .full pm.serialized ∗
      m.Heap pa sa) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left
    ⟨trivial, trivial, trivial, h520bnd, h1232bnd, h672bnd, hsBnd,
      by simp [VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ]; omega, hPhys, hSlots⟩ Entails.rfl) ?_
  refine AtomSep.sepForall_intro fun _ => AtomSep.sepImp_intro ?_
  dsimp only [runWpOps]
  -- Step the 3 pure ops (`ab 0 + 4096 + 1872`), then call `sym = 37, ccId = 7` (`drop_glue<PKSM>`).
  v5_ipm_do (repeat prog_pure)
  -- Reassemble `PreKeySignalMessageOwn` at `ab 0 + 5968#64`.
  have hReasm :
      (ptsToU64 (ab 0 + 6096#64) .full sPtr ∗
        ptsToU64 (ab 0 + 6104#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
        ptsTo sPtr .full pm.serialized ∗
        (if pm.serialized.length ≠ 0 then m.Block sPtr pm.serialized.length else emp) ∗
        SignalMessageOwn m.Block (ab 0 + 5968#64) .full pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ab 0 + 6088#64) .full pm.preKeyId ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (ab 0 + 6112#64) .full pm.kyberPayload ∗
        PublicKeyAt (ab 0 + 6136#64) .full pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ab 0 + 6168#64) .full pm.identityKey ∗
        ptsToU32 (ab 0 + 6200#64) .full pm.registrationId ∗
        ptsToU32 (ab 0 + 6204#64) .full pm.signedPreKeyId ∗
        ptsToU8 (ab 0 + 6208#64) .full pm.messageVersion ∗
        ptsTo (ab 0 + 6209#64) .full pad7) ⊢
      PreKeySignalMessageOwn m.Block (ab 0 + 5968#64) .full pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine exists_intro_r pad7 (pure_sepConj_intro_left ⟨hpm248, hpad7⟩ ?_)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 6096#64) .full sPtr ∗
          ptsToU64 (ab 0 + 6104#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
          ptsTo sPtr .full pm.serialized ∗
          (if pm.serialized.length ≠ 0 then m.Block sPtr pm.serialized.length else emp)) ∗ _) ?_
    have hBox := rustBoxSliceOwn_close_live m.Block (hdrPtr := ab 0 + 6096#64) hs16 hs63 hsNe hsBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hBox
    refine Entails.trans (sepConj_mono_left _ hBox) ?_
    sep_perm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 6096#64) .full sPtr ∗
        ptsToU64 (ab 0 + 6104#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
        ptsTo sPtr .full pm.serialized ∗
        (if pm.serialized.length ≠ 0 then m.Block sPtr pm.serialized.length else emp) ∗
        SignalMessageOwn m.Block (ab 0 + 5968#64) .full pm.message innerAddrs ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptPreKeyIdAt (ab 0 + 6088#64) .full pm.preKeyId ∗
        LibsignalBinary.Proofs.Cli.ExtDepsTypes.OptKyberPayloadOwn m.Block (ab 0 + 6112#64) .full pm.kyberPayload ∗
        PublicKeyAt (ab 0 + 6136#64) .full pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (ab 0 + 6168#64) .full pm.identityKey ∗
        ptsToU32 (ab 0 + 6200#64) .full pm.registrationId ∗
        ptsToU32 (ab 0 + 6204#64) .full pm.signedPreKeyId ∗
        ptsToU8 (ab 0 + 6208#64) .full pm.messageVersion ∗
        ptsTo (ab 0 + 6209#64) .full pad7) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hReasm) ?_
  -- Call `drop_glue<PreKeySignalMessage>` (`sym = 37, ccId = 7`).
  set pa1 := pa - optAllocPhysCost (1 + pm.serialized.length)
  set sa1 := sa - optAllocSlotsCost (1 + pm.serialized.length)
  have hOk37 := cli_drop_glue_pre_key_signal_message_atom_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    m (ab 0 + 5968#64) pm innerAddrs pa1 sa1 hpl_d hctx_d hrt hm
  refine Entails.trans ?_ (run_wp_abi_0 (onExit := onExit) (pl := pl) (ctx := ctx) (maxCallee := maxCallee)
    (ab := ab) (xs := [ab 0 + 5968#64])
    37 7 1 (by dsimp [dropGluePreKeySignalMessageSpec]; omega) hOk37 (runSymAddr_37 pl) (by decide)
    rfl rfl
    (fun rb => by
      dsimp only [dropGluePreKeySignalMessageSpec, runRegsOfGprs, ProofLib.Arm64.V5.aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [dropGluePreKeySignalMessageSpec, runRegsOfGprs,
    List.getD, List.getElem?_cons_zero, Option.getD]
  refine Entails.trans (by sep_perm :
    _ ⊢ (PreKeySignalMessageOwn m.Block (ab 0 + 5968#64) .full pm innerAddrs ∗ m.Heap pa1 sa1) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) (AtomSep.sepImp_intro ?_)
  dsimp only [runWpOps, wpOps]; prog_term
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    (bid := 121) (by decide)
  -- Forget `ab 0 + 1232..1264` and `ab 0 + 672`, then call `run_b121_ok`!
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (ab 0 + 672#64) ∗
        ptsToU64 (ab 0 + 1240#64) .full 1#64 ∗
        ptsToU64 (ab 0 + 1248#64) .full sPtr ∗
        ptsToU64 (ab 0 + 1256#64) .full (BitVec.ofNat 64 pm.serialized.length) ∗
        ptsTo (ab 0 + 672#64) .full [3#8]) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _
    (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _)
      (sepConj_mono (bupd_forget_u64 _ _) (sepConj_mono (bupd_forget_u64 _ _)
        (bupd_forget_bytes _ [3#8] rfl)))))) ?_
  refine bupd_elim_5 ?_
  have hJoin344 :
      (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 312) ⊢ ptsToUninit (ab 0 + 1232#64) 344 := by
    have h1 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 336) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 1240#64) (m := 8) (n := 328) (by decide)
    have h3 := ptsToUninit_add (addr := ab 0 + 1248#64) (m := 8) (n := 320) (by decide)
    have h4 := ptsToUninit_add (addr := ab 0 + 1256#64) (m := 8) (n := 312) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; exact Entails.rfl
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 8 ∗
        ptsToUninit (ab 0 + 1248#64) 8 ∗ ptsToUninit (ab 0 + 1256#64) 8 ∗
        ptsToUninit (ab 0 + 1264#64) 312) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hJoin344) ?_
  have hForgetR16 :
      (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr) ⊢ |==> ptsToUninit (ab 0 + 800#64) 16 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u64 _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 8) (n := 8) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  exact Entails.trans (by sep_perm)
    (run_b121_ok m sretPtr storesPtr lPtr rPtr lCap rCap pa1 sa1 st' (3#8 :: pm.serialized)
      (ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗ F)
      hpl_hrm hpl_d hctx_mc hrt hm hAbBnd hsret hstores (by omega) hl63 hr63
      (Entails.trans (by sep_perm :
        _ ⊢ (ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
            ptsToU64 (ab 0 + 808#64) .full rPtr) ∗ _)
        (Entails.trans (sepConj_mono_left _ hForgetR16)
          (bupd_elim_l (Entails.trans (by sep_perm) hRet)))))

set_option maxHeartbeats 600000 in
/-- Abstract 248-byte copy step for `B39`: keeps `v5_ipm_do` fast (`< 1 s`) by hiding
    `word128OfBytesLE (readSlice ...)` expressions behind atomic `BitVec 128` variables and
    framing all unrelated resources into `F`. -/
private theorem run_b39_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    (w0 storesPtr sretPtr lCapW lPtr : BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128)
    (F : SepProp)
    (hTag : let tag := if w0.slt 0#64 = true then w0 ^^^ 9223372036854775808#64 else 1#64
      (!(tag - 1#64 == 0#64) && !((tag - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 tag 1#64)) = false)
    (hCont :
      let tag := if w0.slt 0#64 = true then w0 ^^^ 9223372036854775808#64 else 1#64
      (ptsToU64 (ab 0 + 5968#64) .full w0 ∗
        ptsToU128 (ab 0 + 5976#64) .full v0 ∗
        ptsToU128 (ab 0 + 5992#64) .full v1 ∗
        ptsToU128 (ab 0 + 6008#64) .full v2 ∗
        ptsToU128 (ab 0 + 6024#64) .full v3 ∗
        ptsToU128 (ab 0 + 6040#64) .full v4 ∗
        ptsToU128 (ab 0 + 6056#64) .full v5 ∗
        ptsToU128 (ab 0 + 6072#64) .full v6 ∗
        ptsToU128 (ab 0 + 6088#64) .full v7 ∗
        ptsToU128 (ab 0 + 6104#64) .full v8 ∗
        ptsToU128 (ab 0 + 6120#64) .full v9 ∗
        ptsToU128 (ab 0 + 6136#64) .full v10 ∗
        ptsToU128 (ab 0 + 6152#64) .full v11 ∗
        ptsToU128 (ab 0 + 6168#64) .full v12 ∗
        ptsToU128 (ab 0 + 6184#64) .full v13 ∗
        ptsToU128 (ab 0 + 6200#64) .full v14 ∗
        ptsToU128 (ab 0 + 1240#64) .full v0 ∗
        ptsToU128 (ab 0 + 1256#64) .full v1 ∗
        ptsToU128 (ab 0 + 1272#64) .full v2 ∗
        ptsToU128 (ab 0 + 1288#64) .full v3 ∗
        ptsToU128 (ab 0 + 1304#64) .full v4 ∗
        ptsToU128 (ab 0 + 1320#64) .full v5 ∗
        ptsToU128 (ab 0 + 1336#64) .full v6 ∗
        ptsToU128 (ab 0 + 1352#64) .full v7 ∗
        ptsToU128 (ab 0 + 1368#64) .full v8 ∗
        ptsToU128 (ab 0 + 1384#64) .full v9 ∗
        ptsToU128 (ab 0 + 1400#64) .full v10 ∗
        ptsToU128 (ab 0 + 1416#64) .full v11 ∗
        ptsToU128 (ab 0 + 1432#64) .full v12 ∗
        ptsToU128 (ab 0 + 1448#64) .full v13 ∗
        ptsToU128 (ab 0 + 1464#64) .full v14 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 40
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 lCapW,
          Val.int .w64 tag, Val.int .w64 lPtr]) :
    (ptsToU128 (ab 0 + 1240#64) .full v0 ∗
      ptsToU128 (ab 0 + 1256#64) .full v1 ∗
      ptsToU128 (ab 0 + 1272#64) .full v2 ∗
      ptsToU128 (ab 0 + 1288#64) .full v3 ∗
      ptsToU128 (ab 0 + 1304#64) .full v4 ∗
      ptsToU128 (ab 0 + 1320#64) .full v5 ∗
      ptsToU128 (ab 0 + 1336#64) .full v6 ∗
      ptsToU128 (ab 0 + 1352#64) .full v7 ∗
      ptsToU128 (ab 0 + 1368#64) .full v8 ∗
      ptsToU128 (ab 0 + 1384#64) .full v9 ∗
      ptsToU128 (ab 0 + 1400#64) .full v10 ∗
      ptsToU128 (ab 0 + 1416#64) .full v11 ∗
      ptsToU128 (ab 0 + 1432#64) .full v12 ∗
      ptsToU128 (ab 0 + 1448#64) .full v13 ∗
      ptsToU128 (ab 0 + 1464#64) .full v14 ∗
      ptsToUninit (ab 0 + 5968#64) 8 ∗
      ptsToUninit (ab 0 + 5976#64) 16 ∗ ptsToUninit (ab 0 + 5992#64) 16 ∗
      ptsToUninit (ab 0 + 6008#64) 16 ∗ ptsToUninit (ab 0 + 6024#64) 16 ∗
      ptsToUninit (ab 0 + 6040#64) 16 ∗ ptsToUninit (ab 0 + 6056#64) 16 ∗
      ptsToUninit (ab 0 + 6072#64) 16 ∗ ptsToUninit (ab 0 + 6088#64) 16 ∗
      ptsToUninit (ab 0 + 6104#64) 16 ∗ ptsToUninit (ab 0 + 6120#64) 16 ∗
      ptsToUninit (ab 0 + 6136#64) 16 ∗ ptsToUninit (ab 0 + 6152#64) 16 ∗
      ptsToUninit (ab 0 + 6168#64) 16 ∗ ptsToUninit (ab 0 + 6184#64) 16 ∗
      ptsToUninit (ab 0 + 6200#64) 16 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 39
        [Val.int .w64 w0, Val.int .w64 storesPtr, Val.int .w64 sretPtr,
          Val.int .w64 lCapW, Val.int .w64 (ab 0 + 1232#64),
          Val.int .w64 (ab 0 + 5968#64), Val.int .w64 lPtr, Val.int .w64 (ab 0 + 1232#64)] := by
  dsimp only [runWpBlock]; prog_enter
  prog_steps_block
  dsimp only at hTag hCont
  rw [hTag]; simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [ProofLib.V4.Val.encodeLE]
  exact Entails.trans (by sep_perm) hCont

/-- `B39 -> B40 -> B41 | B117`: copies 248-byte `CiphertextMessage` from `ab 0 + 1232` to `ab 0 + 5968`,
    forgets `ab 0 + 1232..1480`, and dispatches on the `CiphertextMessage` variant. -/
private theorem run_b39_reloc_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr storesPtr lPtr rPtr : BitVec 64)
    (lCap rCap pa sa : Nat) (st' : StoresState)
    (cm : CiphertextMessageVal) (bs248 : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64) (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hStack : 96 + m.mallocStackNeed + m.freeStackNeed ≤ maxCallee)
    (hl63 : lCap < 2 ^ 63) (hr63 : rCap < 2 ^ 63)
    (hcmLen : bs248.length = 248)
    (hcmTag : match (generalizing := false) cm with
      | .signal _ _ => word64OfBytesLE bs248 0 = speTagBaseWord
      | .preKey _ _ => ∃ cap : Nat, cap < 2 ^ 63 ∧ word64OfBytesLE bs248 0 = BitVec.ofNat 64 cap)
    (hser_lt : cmSerializedLen cm + 1 < 2 ^ 30)
    (hPhys : optAllocPhysCost (1 + cmSerializedLen cm) ≤ pa)
    (hSlots : optAllocSlotsCost (1 + cmSerializedLen cm) ≤ sa)
    (hRet : (ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
        ptsToUninit (ab 0 + 5968#64) 248 ∗
        CliRunResultOwn pl m.Block sretPtr (some (st', encodeSendWire cm)) ∗
        ptsToUninit storesPtr 320 ∗
        m.Heap (pa - optAllocPhysCost (1 + cmSerializedLen cm))
          (sa - optAllocSlotsCost (1 + cmSerializedLen cm)) ∗ F) ⊢ retPost []) :
    (ptsTo (ab 0 + 1232#64) .full bs248 ∗ CmDetached m.Block cm bs248 ∗
      ptsToUninit (ab 0 + 1480#64) 96 ∗
      ptsToUninit (ab 0 + 5968#64) 248 ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
      ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
      StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 39
        [Val.int .w64 (word64OfBytesLE bs248 0), Val.int .w64 storesPtr, Val.int .w64 sretPtr,
          Val.int .w64 (BitVec.ofNat 64 lCap), Val.int .w64 (ab 0 + 1232#64),
          Val.int .w64 (ab 0 + 5968#64), Val.int .w64 lPtr, Val.int .w64 (ab 0 + 1232#64)] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have h1232bnd : (ab 0 + 1232#64).toNat + 248 ≤ 2 ^ 64 := by bv_omega
  have h5968bnd : (ab 0 + 5968#64).toNat + 248 ≤ 2 ^ 64 := by bv_omega
  have hw0eq : word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0 = word64OfBytesLE bs248 0 :=
    word64_readSlice0_eq bs248 (by omega)
  have hTagVal :
      (if (word64OfBytesLE bs248 0).slt 0#64 = true
        then word64OfBytesLE bs248 0 ^^^ 9223372036854775808#64
        else 1#64) =
      (match cm with | .signal _ _ => 0#64 | .preKey _ _ => 1#64) := by
    cases cm with
    | signal _ _ => simp only [hcmTag]; decide
    | preKey _ _ =>
      rcases hcmTag with ⟨cap, hcap63, hcapEq⟩; simp only [hcapEq]
      have hSlt : (BitVec.ofNat 64 cap).slt 0#64 = false := by
        simp only [BitVec.slt_eq_decide]
        have : (BitVec.ofNat 64 cap).toInt = (cap : Int) := by
          rw [BitVec.toInt_eq_toNat_cond]
          simp only [BitVec.toNat_ofNat]
          have hlt : cap % 2 ^ 64 = cap := Nat.mod_eq_of_lt (by omega)
          rw [hlt]; split_ifs <;> omega
        simp only [BitVec.toInt_zero, this, decide_eq_false_iff_not]; omega
      simp [hSlt]
  have hTagCond :
      let tag := if (word64OfBytesLE bs248 0).slt 0#64 = true
        then word64OfBytesLE bs248 0 ^^^ 9223372036854775808#64 else 1#64
      (!(tag - 1#64 == 0#64) && !((tag - 1#64).slt 0#64 != ProofLib.V4.evalOvfPred .subS .w64 tag 1#64)) = false := by
    dsimp only
    generalize hT : (if (word64OfBytesLE bs248 0).slt 0#64 = true
      then word64OfBytesLE bs248 0 ^^^ 9223372036854775808#64 else 1#64) = t
    rw [hTagVal] at hT; subst hT; cases cm <;> dsimp only <;> decide
  -- Split `ptsTo (ab 0 + 1232) bs248` and `ptsToUninit (ab 0 + 5968) 248`, then run `run_b39_copy_ok`!
  refine Entails.trans (sepConj_mono_left _ (ptsTo_split_248 h1232bnd hcmLen)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 5968#64) 248 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsToUninit_split_248 (ab 0 + 5968#64))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Entails.trans (by sep_perm)
    (run_b39_copy_ok (word64OfBytesLE bs248 0) storesPtr sretPtr (BitVec.ofNat 64 lCap) lPtr
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0)
      (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0)
      (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
        CmDetached m.Block cm bs248 ∗ ptsToUninit (ab 0 + 1480#64) 96 ∗
        ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
        ptsToUninit sretPtr 344 ∗ RawHeapBuf m.Block lCap lPtr ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
        ptsToU64 (ab 0 + 808#64) .full rPtr ∗ RawHeapBuf m.Block rCap rPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa ∗ F)
      hTagCond ?_)
  -- `B40` satisfies `ElimBupd` via `elimBupd_runWpBlock_of_head_ok` (depth 2 -> B117/B41)!
  dsimp only
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    (bid := 40) (by decide)
  have hForgetSrc :
      (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
        ptsToU128 (ab 0 + 1240#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0) ∗
        ptsToU128 (ab 0 + 1256#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0) ∗
        ptsToU128 (ab 0 + 1272#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0) ∗
        ptsToU128 (ab 0 + 1288#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0) ∗
        ptsToU128 (ab 0 + 1304#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0) ∗
        ptsToU128 (ab 0 + 1320#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0) ∗
        ptsToU128 (ab 0 + 1336#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0) ∗
        ptsToU128 (ab 0 + 1352#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0) ∗
        ptsToU128 (ab 0 + 1368#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0) ∗
        ptsToU128 (ab 0 + 1384#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0) ∗
        ptsToU128 (ab 0 + 1400#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0) ∗
        ptsToU128 (ab 0 + 1416#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0) ∗
        ptsToU128 (ab 0 + 1432#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0) ∗
        ptsToU128 (ab 0 + 1448#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0) ∗
        ptsToU128 (ab 0 + 1464#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0)) ⊢
      |==> ptsToUninit (ab 0 + 1232#64) 248 := by
    have h := Entails.trans (ptsTo_join_248 h1232bnd hcmLen) (bupd_forget_bytes _ _ hcmLen)
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
        ptsToU128 (ab 0 + 1240#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0) ∗
        ptsToU128 (ab 0 + 1256#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0) ∗
        ptsToU128 (ab 0 + 1272#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0) ∗
        ptsToU128 (ab 0 + 1288#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0) ∗
        ptsToU128 (ab 0 + 1304#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0) ∗
        ptsToU128 (ab 0 + 1320#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0) ∗
        ptsToU128 (ab 0 + 1336#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0) ∗
        ptsToU128 (ab 0 + 1352#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0) ∗
        ptsToU128 (ab 0 + 1368#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0) ∗
        ptsToU128 (ab 0 + 1384#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0) ∗
        ptsToU128 (ab 0 + 1400#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0) ∗
        ptsToU128 (ab 0 + 1416#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0) ∗
        ptsToU128 (ab 0 + 1432#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0) ∗
        ptsToU128 (ab 0 + 1448#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0) ∗
        ptsToU128 (ab 0 + 1464#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0)) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hForgetSrc) (bupd_elim_l ?_)
  have hJoin344 : (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ⊢
      ptsToUninit (ab 0 + 1232#64) 344 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact Entails.of_eq h.symm
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hJoin344) ?_
  -- Rejoin destination `ab 0 + 5968#64` and reattach `CiphertextMessageOwn`.
  have hReattachDst :
      (ptsToU64 (ab 0 + 5968#64) .full (word64OfBytesLE bs248 0) ∗
        ptsToU128 (ab 0 + 5976#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0) ∗
        ptsToU128 (ab 0 + 5992#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0) ∗
        ptsToU128 (ab 0 + 6008#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0) ∗
        ptsToU128 (ab 0 + 6024#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0) ∗
        ptsToU128 (ab 0 + 6040#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0) ∗
        ptsToU128 (ab 0 + 6056#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0) ∗
        ptsToU128 (ab 0 + 6072#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0) ∗
        ptsToU128 (ab 0 + 6088#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0) ∗
        ptsToU128 (ab 0 + 6104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0) ∗
        ptsToU128 (ab 0 + 6120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0) ∗
        ptsToU128 (ab 0 + 6136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0) ∗
        ptsToU128 (ab 0 + 6152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0) ∗
        ptsToU128 (ab 0 + 6168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0) ∗
        ptsToU128 (ab 0 + 6184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0) ∗
        ptsToU128 (ab 0 + 6200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0) ∗
        CmDetached m.Block cm bs248) ⊢
      CiphertextMessageOwn m.Block (ab 0 + 5968#64) .full cm := by
    rw [← hw0eq]
    have hJoin := ptsTo_join_248 (dst := ab 0 + 5968#64) (bs := bs248) h5968bnd hcmLen
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hJoin
    exact Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (word64OfBytesLE (AtomSep.Pure.readSlice bs248 0 8) 0) ∗
          ptsToU128 (ab 0 + 5976#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0) ∗
          ptsToU128 (ab 0 + 5992#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0) ∗
          ptsToU128 (ab 0 + 6008#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0) ∗
          ptsToU128 (ab 0 + 6024#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0) ∗
          ptsToU128 (ab 0 + 6040#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0) ∗
          ptsToU128 (ab 0 + 6056#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0) ∗
          ptsToU128 (ab 0 + 6072#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0) ∗
          ptsToU128 (ab 0 + 6088#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0) ∗
          ptsToU128 (ab 0 + 6104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0) ∗
          ptsToU128 (ab 0 + 6120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0) ∗
          ptsToU128 (ab 0 + 6136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0) ∗
          ptsToU128 (ab 0 + 6152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0) ∗
          ptsToU128 (ab 0 + 6168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0) ∗
          ptsToU128 (ab 0 + 6184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0) ∗
          ptsToU128 (ab 0 + 6200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0)) ∗
        CmDetached m.Block cm bs248)
      (Entails.trans (sepConj_mono_left _ hJoin) (cmOwn_reattach m.Block h5968bnd))
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 5968#64) .full (word64OfBytesLE bs248 0) ∗
        ptsToU128 (ab 0 + 5976#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 8 16) 0) ∗
        ptsToU128 (ab 0 + 5992#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 24 16) 0) ∗
        ptsToU128 (ab 0 + 6008#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 40 16) 0) ∗
        ptsToU128 (ab 0 + 6024#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 56 16) 0) ∗
        ptsToU128 (ab 0 + 6040#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 72 16) 0) ∗
        ptsToU128 (ab 0 + 6056#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 88 16) 0) ∗
        ptsToU128 (ab 0 + 6072#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 104 16) 0) ∗
        ptsToU128 (ab 0 + 6088#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 120 16) 0) ∗
        ptsToU128 (ab 0 + 6104#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 136 16) 0) ∗
        ptsToU128 (ab 0 + 6120#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 152 16) 0) ∗
        ptsToU128 (ab 0 + 6136#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 168 16) 0) ∗
        ptsToU128 (ab 0 + 6152#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 184 16) 0) ∗
        ptsToU128 (ab 0 + 6168#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 200 16) 0) ∗
        ptsToU128 (ab 0 + 6184#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 216 16) 0) ∗
        ptsToU128 (ab 0 + 6200#64) .full (word128OfBytesLE (AtomSep.Pure.readSlice bs248 232 16) 0) ∗
        CmDetached m.Block cm bs248) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hReattachDst) ?_
  -- Step B40 -> B41 (`.signal`) or B117 (`.preKey`)!
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
  rw [hTagVal]
  cases cm with
  | signal sm addrs =>
    dsimp only [cmSerializedLen, encodeSendWire] at hser_lt hPhys hSlots hRet ⊢
    rw [show ((0#64 : BitVec 64) != 0#64) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Entails.trans (by sep_perm)
      (run_b41_signal_ok m sretPtr storesPtr lPtr rPtr lCap rCap pa sa st' sm addrs F
        hpl hctx hrt hm hAb hsret hstores hStack hl63 hr63 hser_lt hPhys hSlots hRet)
  | preKey pm innerAddrs =>
    dsimp only [cmSerializedLen, encodeSendWire] at hser_lt hPhys hSlots hRet ⊢
    rw [show ((1#64 : BitVec 64) != 0#64) = true by decide]
    simp only [↓reduceIte]
    exact Entails.trans (by sep_perm)
      (run_b117_prekey_ok m sretPtr storesPtr lPtr rPtr lCap rCap pa sa st' pm innerAddrs F
        hpl hctx hrt hm hAb hsret hstores hStack hl63 hr63 hser_lt hPhys hSlots hRet)

/-! ## 4. Public `B36` Entrypoints (`me = none` and `me = some`) -/

/-- `B36 -> B68 -> B84 -> B307 -> B308` (`Call::Send` when `me = none`, `lCap = vecNoneNicheWord`). -/
theorem run_b36_send_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (sretPtr callPtr storesPtr inPtr inLen lPtr : BitVec 64)
    (pa sa : Nat) (rName : List (BitVec 8)) (rDev : BitVec 8) (st : StoresState) (F : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hStack : 96 + m.freeStackNeed ≤ maxCallee)
    (hRet : (CliRunResultOwn pl m.Block sretPtr none ∗ m.Heap pa sa ∗
        ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
        ptsToUninit (ab 0 + 800#64) 32 ∗ F) ⊢ retPost []) :
    (CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit sretPtr 344 ∗
      StoresOwn pl m.Block storesPtr .full st ∗ m.Heap pa sa ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 36
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 vecNoneNicheWord,
          Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
          Val.int .w64 inPtr, Val.int .w64 inLen, Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun rPad7 =>
    pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, hrPad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hTailLen : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7).length = 16 := by
    simp [leBytes64, hrPad7]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 800#64) 32 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (uninit_split (p := ab 0 + 800#64) (m := 16) (n := 16) (by decide))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  -- Forget `callPtr + 8..40` and convert `rPtr` backing to `RawHeapBuf`, split `ab 0 + 800..816` into two `u64`s, forget `ab 0 + 816..832`.
  have hCallUninit :
      (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
        ptsTo (callPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ⊢
      |==> ptsToUninit (callPtr + 8#64) 32 := by
    refine Entails.trans (sepConj_mono
      (bupd_forget_bytes (callPtr + 8#64) _ (AtomSep.byteLen_leBytes128 _))
      (bupd_forget_bytes (callPtr + 24#64) _ hTailLen)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := callPtr + 8#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  have hSplit800 :
      ptsTo (ab 0 + 800#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ⊢
      ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 rCap) ∗
      ptsToU64 (ab 0 + 808#64) .full rPtr := by
    dsimp only [ProofLib.V4.Val.encodeLE]
    unfold ptsToU64
    rw [leBytes128_append64, ptsTo_append (by simp [leBytes64])]
    have h8 : (leBytes64 (BitVec.ofNat 64 rCap)).length = 8 := by simp [leBytes64]
    simp only [h8, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hForget816 :
      ptsTo (ab 0 + 800#64 + 16#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128
        (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0))) ⊢
      |==> ptsToUninit (ab 0 + 816#64) 16 := by
    dsimp only [ProofLib.V4.Val.encodeLE]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact bupd_forget_bytes _ _ (AtomSep.byteLen_leBytes128 _)
  dsimp only [wpOps]; prog_term
  rw [show ((vecNoneNicheWord + 1#64) == 0#64) = true by decide]
  simp only [↓reduceIte]
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    (bid := 68) (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ ((ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
          ptsTo (callPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ∗
        (ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗
        ptsTo (ab 0 + 800#64 + 16#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128
          (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7) 0)))) ∗
        ptsTo (ab 0 + 800#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ∗ _) ?_
  refine Entails.trans (sepConj_mono
    (sepConj_mono hCallUninit (sepConj_mono (bupd_vecTail_to_raw m.Block rCap rPtr rName hrLe hrNe) hForget816))
    (sepConj_mono hSplit800 Entails.rfl)) ?_
  refine bupd_elim_3 ?_
  have hJoin800 : (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ⊢
      ptsToUninit (ab 0 + 800#64) 32 := by
    have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  exact Entails.trans (by sep_perm)
    (run_b68_ok m sretPtr storesPtr rPtr rCap pa sa st
      (ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit (ab 0 + 816#64) 16 ∗ F)
      hpl_d hctx_d hrt hm hsret hStack hr63
      (Entails.trans (by sep_perm :
        _ ⊢ (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ∗ _)
        (Entails.trans (sepConj_mono_left _ hJoin800) (Entails.trans (by sep_perm) hRet))))

set_option maxHeartbeats 800000 in
/-- `B36 -> B37 (ratchet::encrypt) -> B38 -> (B81..B84 | B39..B49/B117 -> B121 -> B126 -> B308)`
    (`Call::Send` when `me = some (lName, lDev)`). Parametrized directly on `henc` so
    `cli_run_send_ok` does not require full `CliHrmContracts`. -/
theorem run_b36_send_some_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortEnv : SepProp} [SepPersistent ctx] {maxCallee : Nat} {ab : AllocaId → BitVec 64}
    {retPost tailPost : List Val → SepProp}
    [hRetBupd : AtomSep.IPM.ElimBupd (retPost [])]
    (m : MallocngIface onExit pl) (hops : CliHrmModelOps)
    (henc : ∀ sr pp rp lp sp ip np dp dr dl df dt dsp tr pt rn rd ln ld c1 c2 c3 tp pa sa,
      AbiCallOk onExit (pl.symAddr ratchetEncryptSym) ctx
        (ratchetEncryptSpec m hops abortEnv sr pp rp lp sp ip np dp dr dl df dt dsp tr pt rn rd ln ld c1 c2 c3 tp pa sa))
    (sretPtr callPtr storesPtr inPtr nextPtr lPtr : BitVec 64)
    (lCap paCur saCur : Nat) (padMe7 : List (BitVec 8))
    (dqIn dqFs dqTape : Dfrac) (tree : FsTree)
    (rName : List (BitVec 8)) (rDev : BitVec 8)
    (lName : List (BitVec 8)) (lDev : BitVec 8)
    (st : StoresState) (input tape : List (BitVec 8)) (F : SepProp)
    (hpl : CliAllPlacement pl) (hctx : ctx ⊢ CliAllLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hAb : RunAbOk maxCallee ab)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstores_nz : storesPtr ≠ 0#64) (hstores_al : storesPtr.toNat % 8 = 0)
    (hstores : storesPtr.toNat + 320 ≤ 2 ^ 64)
    (hin_bnd : inPtr.toNat + input.length ≤ 2 ^ 64) (hin_lt : input.length + 65537 < 2 ^ 30)
    (hlLe : lName.length ≤ lCap) (hl63 : lCap < 2 ^ 63) (hlNe : lPtr ≠ 0#64)
    (hlBnd : lPtr.toNat + lCap ≤ 2 ^ 64) (hpadMe7 : padMe7.length = 7)
    (hStack : 96 + m.mallocStackNeed + m.freeStackNeed + hops.hrmStack ≤ maxCallee)
    (hEncDom : hops.encDom tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape)
    (hPanicFs : (hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full)
    (hEncLen : ∀ cm c1 c2 c3,
      hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape = .ok (cm, c1, c2, c3) →
      cmSerializedLen cm ≤ input.length + 65536)
    (hPhys : 1200000 + input.length + 65537 + hops.hrmPhys input.length ≤ paCur)
    (hSlots : 32 + hops.hrmSlots input.length ≤ saCur)
    (hRet :
      let res := hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape
      match res with
      | .panic => True
      | .err =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (1200000 + input.length + 65537 + hops.hrmPhys input.length) ≤ pa' →
          saCur - (32 + hops.hrmSlots input.length) ≤ sa' →
          (CliRunResultOwn pl m.Block sretPtr none ∗
            ptsTo inPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 12 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
            ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗ F) ⊢ retPost []
      | .ok (cm, c1, c2, c3) =>
        ∀ (pa' sa' : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
          paCur - (1200000 + input.length + 65537 + hops.hrmPhys input.length) ≤ pa' →
          saCur - (32 + hops.hrmSlots input.length) ≤ sa' →
          let st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
          (CliRunResultOwn pl m.Block sretPtr (some (st', encodeSendWire cm)) ∗
            ptsTo inPtr dqIn input ∗
            CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
            openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap pa' sa' ∗
            ptsToUninit (callPtr + 8#64) 32 ∗ ptsToUninit storesPtr 320 ∗
            ptsToUninit (ab 0) 12 ∗
            ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
            ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
            ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
            ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗ F) ⊢ retPost []) :
    (CliAddressOwn m.Block (callPtr + 8#64) .full rName rDev ∗
      ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName ∗
      ptsTo inPtr dqIn input ∗
      StoresOwn pl m.Block storesPtr .full st ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic
        then abortEnv else emp) ∗
      ptsToUninit sretPtr 344 ∗
      ptsToUninit (ab 0) 12 ∗
      ptsTo (ab 0 + 464#64) .full (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
      ptsToUninit (ab 0 + 520#64) 24 ∗ ptsToUninit (ab 0 + 672#64) 1 ∗
      ptsToUninit (ab 0 + 800#64) 32 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗
      ptsToUninit (ab 0 + 5968#64) 248 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗ F) ⊢
      runWpBlock (onExit := onExit) pl ctx maxCallee ab retPost tailPost 36
        [Val.int .w64 storesPtr, Val.int .w64 sretPtr, Val.int .w64 (BitVec.ofNat 64 lCap),
          Val.int .w64 callPtr, Val.int .w64 (ab 0 + 1232#64), Val.int .w64 (ab 0 + 5968#64),
          Val.int .w64 inPtr, Val.int .w64 (BitVec.ofNat 64 input.length), Val.int .w64 lPtr] := by
  have hAbBnd : (ab 0).toNat + 10736 ≤ 2 ^ 64 := by have := hAb.2.2.2; omega
  have hAbAl : (ab 0).toNat % 16 = 0 := hAb.2.2.1
  have hpl_d : CliStoresDropPlacement pl := hpl.storesDrop
  have hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl :=
    cliAllLoadedCtx_to_storesDrop hctx
  -- Step 1: B36 relocates `remote` from `callPtr + 8` to `ab 0 + 800`.
  refine Entails.trans (sepConj_mono_left _ (cliAddressOwn_split_w128 m.Block (callPtr + 8#64) rName rDev)) ?_
  refine sepExists_l fun rCap => sepExists_l fun rPtr => sepExists_l fun rPad7 =>
    pure_l fun ⟨_, hrLe, hr63, hrNe, hrBnd, hrPad7⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hRTailLen : (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7).length = 16 := by
    simp [leBytes64, hrPad7]
  have hLTailLen : (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).length = 16 := by
    simp [leBytes64, hpadMe7]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 800#64) 32 ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (uninit_split (p := ab 0 + 800#64) (m := 16) (n := 16) (by decide))) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  dsimp only [runWpBlock]; prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  -- Forget `callPtr + 8..40` and reassemble `CliAddressOwn` for `remote` at `ab 0 + 800#64`.
  have hCallUninit :
      (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
        ptsTo (callPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ⊢
      |==> ptsToUninit (callPtr + 8#64) 32 := by
    refine Entails.trans (sepConj_mono
      (bupd_forget_bytes (callPtr + 8#64) _ (AtomSep.byteLen_leBytes128 _))
      (bupd_forget_bytes (callPtr + 24#64) _ hRTailLen)) (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := callPtr + 8#64) (m := 16) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
    exact Entails.of_eq hEq.symm
  have hRemoteAt800 :
      (ptsTo (ab 0 + 800#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ∗
        ptsTo (ab 0 + 816#64) .full (ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
          (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7))) ∗
        ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ⊢
      CliAddressOwn m.Block (ab 0 + 800#64) .full rName rDev := by
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    simp only [List.drop_zero, ← hRTailLen, List.take_length]
    have h := cliAddressOwn_of_w128 m.Block (dst := ab 0 + 800#64) (name := rName) (dev := rDev)
      (by bv_omega) hrLe hr63 hrNe hrBnd hrPad7
    dsimp only [ptsToU128] at h
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h
  dsimp only [wpOps]; prog_term
  have hlCapAddNe : (BitVec.ofNat 64 lCap + 1#64 == 0#64) = false := by
    refine beq_false_of_ne ?_
    intro h
    have h2 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    omega
  simp only [hlCapAddNe, Bool.false_eq_true, ↓reduceIte]
  have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
    (bid := 37) (by decide)
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU128 (callPtr + 8#64) .full (rPtr ++ BitVec.ofNat 64 rCap) ∗
          ptsTo (callPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7)) ∗
        (ptsTo (ab 0 + 800#64) .full (ProofLib.V4.Val.encodeLE .w128 (Val.v128 (rPtr ++ BitVec.ofNat 64 rCap))) ∗
          ptsTo (ab 0 + 816#64) .full (ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
            (leBytes64 (BitVec.ofNat 64 rName.length) ++ [rDev] ++ rPad7))) ∗
          ptsTo rPtr .full rName ∗ VecU8Tail m.Block rCap rPtr .full rName) ∗ _) ?_
  refine Entails.trans (sepConj_mono hCallUninit (sepConj_mono hRemoteAt800 Entails.rfl)) (bupd_elim_l ?_)
  -- Step 2: B37 assembles `local` at `ab 0 + 9136`, stores `(0#64, 0#32)` at `ab 0 + 0..12`, calls `ratchet::encrypt`.
  have hSplit0 : ptsToUninit (ab 0) 12 ⊢ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 4 :=
    uninit_split (p := ab 0) (m := 8) (n := 4) (by decide)
  have hSplit9136 : ptsToUninit (ab 0 + 9136#64) 32 ⊢
      ptsToUninit (ab 0 + 9136#64) 8 ∗ ptsToUninit (ab 0 + 9144#64) 8 ∗ ptsToUninit (ab 0 + 9152#64) 16 := by
    have h1 := ptsToUninit_add (addr := ab 0 + 9136#64) (m := 8) (n := 24) (by decide)
    have h2 := ptsToUninit_add (addr := ab 0 + 9144#64) (m := 8) (n := 16) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2
    rw [h1, h2]; exact Entails.rfl
  have hSplit1232 : ptsToUninit (ab 0 + 1232#64) 344 ⊢
      ptsToUninit (ab 0 + 1232#64) 248 ∗ ptsToUninit (ab 0 + 1480#64) 96 := by
    have h := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 248) (n := 96) (by decide)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact Entails.of_eq h
  refine Entails.trans (by sep_perm :
    _ ⊢ ptsToUninit (ab 0) 12 ∗ ptsToUninit (ab 0 + 9136#64) 32 ∗ ptsToUninit (ab 0 + 1232#64) 344 ∗ _) ?_
  refine Entails.trans (sepConj_mono hSplit0 (sepConj_mono hSplit9136 (sepConj_mono hSplit1232 Entails.rfl))) ?_
  prog_enter
  v5_ipm_do (repeat (first | prog_pure | prog_load | prog_store))
  -- Borrow `local` at `ab 0 + 9136#64` with `dqHalf` so `(lCap, lPtr)` identity is preserved across `ratchet::encrypt`!
  have hLocalBorrow :
      (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 9144#64) .full lPtr ∗
        ptsTo (ab 0 + 9152#64) .full (ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
          (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7))) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ⊢
      CliAddressOwn m.Block (ab 0 + 9136#64) dqHalf lName lDev ∗
      (ptsToU64 (ab 0 + 9136#64) dqHalf (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 9136#64 + 8#64) dqHalf lPtr ∗
        ptsTo (ab 0 + 9136#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
        (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
        VecU8Tail m.Block lCap lPtr .full lName) := by
    dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.Val.decodeLE]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
    have hTake16 : ((leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7).drop 0).take 16 =
        leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7 := by
      rw [List.drop_zero]; exact List.take_of_length_le (by omega)
    rw [hTake16]
    have h9136bnd : (ab 0 + 9136#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    have h9136_16 : ab 0 + 9136#64 + 16#64 = ab 0 + 9152#64 := by bv_omega
    have h9136_8 : ab 0 + 9136#64 + 8#64 = ab 0 + 9144#64 := by bv_omega
    rw [← h9136_16, ← h9136_8]
    exact cliAddressOwn_borrow_half m.Block h9136bnd hlLe hl63 hlNe hlBnd hpadMe7
  -- Unfold `StoresOwn` to pass `idPtr`, `idPtr + 40`, `sessPtr` to `ratchetEncryptSpec`.
  refine Entails.trans (by sep_perm :
    _ ⊢ StoresOwn pl m.Block storesPtr .full st ∗ _) ?_
  unfold StoresOwn
  refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToU64 (ab 0 + 9136#64) .full (BitVec.ofNat 64 lCap) ∗
        ptsToU64 (ab 0 + 9144#64) .full lPtr ∗
        ptsTo (ab 0 + 9152#64) .full (ProofLib.V4.Val.encodeLE .w128 (ProofLib.V4.Val.decodeLE .w128
          (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7))) ∗
        ptsTo lPtr .full lName ∗ VecU8Tail m.Block lCap lPtr .full lName) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hLocalBorrow) ?_
  -- Call `sym = 24, ccId = 14` (`ratchetEncryptSpec`) via `run_wp_abi_sret_atSp`!
  have hSym22 := runSymAddr_22 pl
  have hSym23 := runSymAddr_23 pl
  have hOk24 := henc (ab 0 + 1232#64) inPtr (ab 0 + 800#64) (ab 0 + 9136#64)
    (storesPtr + 240#64) storesPtr nextPtr dqIn .full dqHalf dqFs dqTape .full
    tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape paCur saCur
  refine Entails.trans ?_ (run_wp_abi_sret_atSp (onExit := onExit) (pl := pl) (ctx := ctx)
    (maxCallee := maxCallee) (ab := ab)
    (sretPtr := ab 0 + 1232#64)
    (xs := [inPtr, BitVec.ofNat 64 input.length, ab 0 + 800#64, ab 0 + 9136#64,
      storesPtr + 240#64, pl.atomAddr sessionStoreVtAtom.id, storesPtr, pl.atomAddr identityStoreVtAtom.id])
    24 14 8 (by dsimp [ratchetEncryptSpec]; omega) hOk24 (runSymAddr_24 pl) (by decide)
    (by
      dsimp [ProofLib.V4.envGetList, ProofLib.V4.envGet, MainRun1a.runArch,
        ProofLib.Core.V5.midArch, ProofLib.Arm64.V4.arm64V4Arch, MainRun1a.runExtEnv]
      rw [hSym22, hSym23]; rfl)
    rfl
    (fun rb => by
      dsimp only [ratchetEncryptSpec, runRegsOfSretAtSp, ProofLib.Arm64.V5.aapcs64GprVals,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]; rfl)
    (fun _ _ => rfl))
  dsimp only [ratchetEncryptSpec, runRegsOfSretAtSp,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hEncPure :
      ab 0 + 1232#64 = ab 0 + 1232#64 ∧ inPtr = inPtr ∧
      BitVec.ofNat 64 input.length = BitVec.ofNat 64 input.length ∧
      ab 0 + 800#64 = ab 0 + 800#64 ∧ ab 0 + 9136#64 = ab 0 + 9136#64 ∧
      storesPtr + 240#64 = storesPtr + 240#64 ∧
      pl.atomAddr sessionStoreVtAtom.id = pl.atomAddr sessionStoreVtAtom.id ∧
      storesPtr = storesPtr ∧
      pl.atomAddr identityStoreVtAtom.id = pl.atomAddr identityStoreVtAtom.id ∧
      ab 0 + 1232#64 ≠ 0#64 ∧ (ab 0 + 1232#64).toNat % 8 = 0 ∧ (ab 0 + 1232#64).toNat + 248 ≤ 2 ^ 64 ∧
      ab 0 + 800#64 ≠ 0#64 ∧ (ab 0 + 800#64).toNat % 8 = 0 ∧
      ab 0 + 9136#64 ≠ 0#64 ∧ (ab 0 + 9136#64).toNat % 8 = 0 ∧
      storesPtr + 240#64 ≠ 0#64 ∧ (storesPtr + 240#64).toNat % 8 = 0 ∧
      storesPtr ≠ 0#64 ∧ storesPtr.toNat % 8 = 0 ∧ storesPtr.toNat + 80 ≤ 2 ^ 64 ∧
      inPtr.toNat + input.length ≤ 2 ^ 64 ∧ input.length < 2 ^ 30 ∧
      ((hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic = true → dqFs = .full) ∧
      hops.encDom tree input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape ∧
      hops.hrmPhys input.length ≤ paCur ∧ hops.hrmSlots input.length ≤ saCur := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      run_ab0_add_ne_zero hAb (by omega) 1232 (by decide), by have := hAb.2.2.1; bv_omega, by bv_omega,
      run_ab0_add_ne_zero hAb (by omega) 800 (by decide), by have := hAb.2.2.1; bv_omega,
      run_ab0_add_ne_zero hAb (by omega) 9136 (by decide), by have := hAb.2.2.1; bv_omega,
      by bv_omega, by bv_omega, hstores_nz, hstores_al, by omega,
      hin_bnd, by omega, hPanicFs, hEncDom, by omega, by omega⟩
  refine Entails.trans (by sep_perm :
    _ ⊢ (ptsToUninit (ab 0 + 1232#64) 248 ∗
      ptsToU64 (ab 0) .full 0#64 ∗ ptsToU32 (ab 0 + 8#64) .full 0#32 ∗
      ptsTo inPtr dqIn input ∗
      CliAddressOwn m.Block (ab 0 + 800#64) .full rName rDev ∗
      CliAddressOwn m.Block (ab 0 + 9136#64) dqHalf lName lDev ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full st.identityOwn ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
        (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full st.identityPeers ∗
      LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
        (pl.atomAddr cst8Atom.id) 8 .full st.sessions ∗
      CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗
      openatCap ∗ AtomSep.fsTreeOwn dqFs tree ∗ m.Heap paCur saCur ∗
      (if (hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape).isPanic
        then abortEnv else emp)) ∗ _) ?_
  refine sepConj_mono (pure_sepConj_intro_left hEncPure Entails.rfl) (AtomSep.sepImp_intro ?_)
  -- Helper: forget `ab 0 + 0..12` back to `ptsToUninit (ab 0) 12`.
  have hForget0 : (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU32 (ab 0 + 8#64) .full 0#32) ⊢
      |==> ptsToUninit (ab 0) 12 := by
    refine Entails.trans (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_u32 _ _))
      (Entails.trans (bupd_merge _ _) (bupd_mono ?_))
    have hEq := ptsToUninit_add (addr := ab 0) (m := 8) (n := 4) (by decide)
    exact Entails.of_eq hEq.symm
  -- Case split on `hops.encEval ...`!
  dsimp only [runWpOps]
  rw [AtomSep.sepConj_comm]
  cases hEv : hops.encEval tree.entries input rName rDev lName lDev st.identityOwn st.identityPeers st.sessions tape with
  | panic =>
    dsimp only
    exact pure_sepConj_elim_left fun hF => False.elim hF
  | err =>
    rw [hEv] at hRet; dsimp only at hRet ⊢
    refine sepExists_l fun pa' => sepExists_l fun sa' =>
      sepExists_l fun c1 => sepExists_l fun c2 => sepExists_l fun c3 =>
      sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa', hSa'⟩ => ?_
    set st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
    -- Reassemble `StoresOwn` for `st'`, forget `ab 0 + 0..12`, rejoin `local` (`9136`), open `remote` (`800`).
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0) .full 0#64 ∗ ptsToU32 (ab 0 + 8#64) .full 0#32) ∗
        (CliAddressOwn m.Block (ab 0 + 9136#64) dqHalf lName lDev ∗
          ptsToU64 (ab 0 + 9136#64) dqHalf (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 9136#64 + 8#64) dqHalf lPtr ∗
          ptsTo (ab 0 + 9136#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
          VecU8Tail m.Block lCap lPtr .full lName) ∗
        CliAddressOwn m.Block (ab 0 + 800#64) .full rName rDev) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (sepConj_mono hForget0
      (sepConj_mono (bupd_cliAddressOwn_rejoin_half m.Block hlLe hl63 hlNe hpadMe7)
        (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 800#64) rName rDev)))) ?_
    refine bupd_elim_3 ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ (cap : Nat) (bufPtr : BitVec 64), ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 800#64 + 8#64) .full bufPtr ∗
        RawHeapBuf m.Block cap bufPtr ∗ ptsToUninit (ab 0 + 800#64 + 16#64) 16) ∗ _) ?_
    refine sepExists_l fun rCap' => sepExists_l fun rPtr' => pure_l fun hr63' => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Unpack `PollReadyCiphertextResultOwn ... none` at `ab 0 + 1232#64`.
    unfold PollReadyCiphertextResultOwn; dsimp only
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ tail192, ⌜(ab 0 + 1232#64).toNat + 248 ≤ 2 ^ 64 ∧ tail192.length = 192⌝ ∗
        ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗
        SignalProtocolErrorAnyOwn m.Block (ab 0 + 1232#64 + 8#64) .full ∗
        ptsTo (ab 0 + 1232#64 + 0x38#64) .full tail192) ∗ _) ?_
    refine sepExists_l fun tail192 => pure_l fun ⟨_, htail192⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Step rest of B37 (loads `vecNoneNicheWord` from `1232`, checks `+2 == 0` -> false -> B38).
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    rw [show ((vecNoneNicheWord + 2#64) == 0#64) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    -- Forget `ab 0 + 1232` (8 B) and `ab 0 + 1288` (192 B) before entering B38!
    have := elimBupd_runWpBlock_of_head_ok (onExit := onExit) (pl := pl) (ctx := ctx)
      (maxCallee := maxCallee) (ab := ab) (retPost := retPost) (tailPost := tailPost)
      (bid := 38) (by decide)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full vecNoneNicheWord ∗ ptsTo (ab 0 + 1288#64) .full tail192) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _
      (sepConj_mono (bupd_forget_u64 _ _) (bupd_forget_bytes _ _ htail192))) ?_
    refine bupd_elim_2 ?_
    -- Step B38 (`vecNoneNicheWord + 1 == 0` -> true -> B81)!
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    rw [show ((vecNoneNicheWord + 1#64) == 0#64) = true by decide]
    simp only [↓reduceIte]
    -- Rebuild `StoresOwn` for `st'` and call `run_b81_ok`!
    have hStores' :
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' :=
      pure_sepConj_intro_left hstores Entails.rfl
    have hJoin1232 :
        (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 48 ∗
          ptsToUninit (ab 0 + 1288#64) 192 ∗ ptsToUninit (ab 0 + 1480#64) 96) ⊢
        ptsToUninit (ab 0 + 1232#64) 344 := by
      have h1 := ptsToUninit_add (addr := ab 0 + 1288#64) (m := 192) (n := 96) (by decide)
      have h2 := ptsToUninit_add (addr := ab 0 + 1240#64) (m := 48) (n := 288) (by decide)
      have h3 := ptsToUninit_add (addr := ab 0 + 1232#64) (m := 8) (n := 336) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 ⊢
      rw [h3, h2, h1]; exact Entails.rfl
    have hJoin800 : (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ⊢
        ptsToUninit (ab 0 + 800#64) 32 := by
      have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hStores') ?_
    refine Entails.trans (by sep_perm)
      (run_b81_ok m sretPtr storesPtr lPtr rPtr' lCap rCap' pa' sa' st' _
        hpl_d hctx_d hrt hm hsret (by omega) hl63 hr63' ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 1232#64) 8 ∗ ptsToUninit (ab 0 + 1240#64) 48 ∗
          ptsToUninit (ab 0 + 1288#64) 192 ∗ ptsToUninit (ab 0 + 1480#64) 96) ∗
        (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ∗ _) ?_
    exact Entails.trans (sepConj_mono hJoin1232 (sepConj_mono hJoin800 Entails.rfl))
      (Entails.trans (by sep_perm) (hRet pa' sa' np' tp' (by omega) (by omega)))
  | ok val =>
    rcases val with ⟨cm, c1, c2, c3⟩
    rw [hEv] at hRet; dsimp only at hRet ⊢
    refine sepExists_l fun pa' => sepExists_l fun sa' =>
      sepExists_l fun np' => sepExists_l fun tp' => pure_l fun ⟨hPa', hSa'⟩ => ?_
    set st' : StoresState := { st with identityOwn := c1, identityPeers := c2, sessions := c3 }
    have hCmLenBound := hEncLen cm c1 c2 c3 hEv
    have hSerLt : cmSerializedLen cm + 1 < 2 ^ 30 := by omega
    have hSerPhys : optAllocPhysCost (1 + cmSerializedLen cm) ≤ pa' := by
      have h1 := optAllocPhysCost_le_bound (req := 1 + cmSerializedLen cm) (bound := input.length + 65537) (by omega)
      omega
    have hSerSlots : optAllocSlotsCost (1 + cmSerializedLen cm) ≤ sa' := by
      have h1 := optAllocSlotsCost_le_32 (1 + cmSerializedLen cm)
      omega
    -- Forget `ab 0 + 0..12`, rejoin `local` (`9136`), open `remote` (`800`), detach `cm` (`1232`).
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 (ab 0) .full 0#64 ∗ ptsToU32 (ab 0 + 8#64) .full 0#32) ∗
        (CliAddressOwn m.Block (ab 0 + 9136#64) dqHalf lName lDev ∗
          ptsToU64 (ab 0 + 9136#64) dqHalf (BitVec.ofNat 64 lCap) ∗
          ptsToU64 (ab 0 + 9136#64 + 8#64) dqHalf lPtr ∗
          ptsTo (ab 0 + 9136#64 + 16#64) dqHalf (leBytes64 (BitVec.ofNat 64 lName.length) ++ [lDev] ++ padMe7) ∗
          (if lCap = 0 then emp else ptsTo lPtr dqHalf lName) ∗
          VecU8Tail m.Block lCap lPtr .full lName) ∗
        CliAddressOwn m.Block (ab 0 + 800#64) .full rName rDev) ∗
        PollReadyCiphertextResultOwn m.Block (ab 0 + 1232#64) (some cm) ∗ _) ?_
    refine Entails.trans (sepConj_mono
      (sepConj_mono hForget0
        (sepConj_mono (bupd_cliAddressOwn_rejoin_half m.Block hlLe hl63 hlNe hpadMe7)
          (bupd_cliAddressOwn_to_drop_hdr m.Block (ab 0 + 800#64) rName rDev)))
      Entails.rfl) ?_
    refine bupd_elim_3 ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ (∃ₛ (cap : Nat) (bufPtr : BitVec 64), ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 (ab 0 + 800#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 800#64 + 8#64) .full bufPtr ∗
        RawHeapBuf m.Block cap bufPtr ∗ ptsToUninit (ab 0 + 800#64 + 16#64) 16) ∗ _) ?_
    refine sepExists_l fun rCap' => sepExists_l fun rPtr' => pure_l fun hr63' => ?_
    refine Entails.trans (by sep_perm :
      _ ⊢ PollReadyCiphertextResultOwn m.Block (ab 0 + 1232#64) (some cm) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ (cmOwn_detach m.Block (ab 0 + 1232#64) cm)) ?_
    refine sepExists_l fun bs248 => pure_l fun ⟨_, hBsLen, hBsTag⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Peek `w0` at `ab 0 + 1232` via `ptsTo_split_at 8` so B37 loads `word64OfBytesLE bs248 0`!
    have hBsSplit8 : ptsTo (ab 0 + 1232#64) .full bs248 ⊢
        ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs248 0) ∗
        ptsTo (ab 0 + 1240#64) .full (bs248.drop 8) := by
      have h1 := AtomSep.ptsTo_split_at (addr := ab 0 + 1232#64) (dq := .full) (bs := bs248) (n := 8)
        (by omega) (by omega)
      have h2 := leBytes64_readSlice0 (bs := bs248) (off := 0) (by omega)
      rw [word64_readSlice0_eq bs248 (by omega)] at h2
      simp only [List.drop_zero] at h2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
      rw [h1, ← h2]; exact Entails.rfl
    have hBsJoin8 : (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs248 0) ∗
        ptsTo (ab 0 + 1240#64) .full (bs248.drop 8)) ⊢ ptsTo (ab 0 + 1232#64) .full bs248 := by
      have h1 := AtomSep.ptsTo_split_at (addr := ab 0 + 1232#64) (dq := .full) (bs := bs248) (n := 8)
        (by omega) (by omega)
      have h2 := leBytes64_readSlice0 (bs := bs248) (off := 0) (by omega)
      rw [word64_readSlice0_eq bs248 (by omega)] at h2
      simp only [List.drop_zero] at h2
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1
      rw [h1, ← h2]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 1232#64) .full bs248 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hBsSplit8) ?_
    -- Step rest of B37 (`load.w64 [1232]`, `w0 + 2 == 0` -> false -> B38)!
    v5_ipm_do (repeat (first | prog_pure | prog_load))
    dsimp only [wpOps]; prog_term
    have hw0NeM2 : ((word64OfBytesLE bs248 0 + 2#64) == 0#64) = false := by
      cases cm with
      | signal _ _ => rw [hBsTag]; decide
      | preKey _ _ =>
        rcases hBsTag with ⟨cap, hcap63, hcapEq⟩; rw [hcapEq]
        refine beq_false_of_ne ?_; intro h
        have h2 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
    have hw0NeM1 : ((word64OfBytesLE bs248 0 + 1#64) == 0#64) = false := by
      cases cm with
      | signal _ _ => rw [hBsTag]; decide
      | preKey _ _ =>
        rcases hBsTag with ⟨cap, hcap63, hcapEq⟩; rw [hcapEq]
        refine beq_false_of_ne ?_; intro h
        have h2 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
    simp only [hw0NeM2, Bool.false_eq_true, ↓reduceIte]
    -- Step B38 (`w0 + 1 == 0` -> false -> B39)!
    prog_enter; v5_ipm_do (repeat prog_pure); dsimp only [wpOps]; prog_term
    simp only [hw0NeM1, Bool.false_eq_true, ↓reduceIte]
    -- Rejoin `bs248` and `StoresOwn st'`, then call `run_b39_reloc_ok`!
    have hStores' :
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ⊢
        StoresOwn pl m.Block storesPtr .full st' :=
      pure_sepConj_intro_left hstores Entails.rfl
    have hJoin800 : (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ⊢
        ptsToUninit (ab 0 + 800#64) 32 := by
      have hEq := ptsToUninit_add (addr := ab 0 + 800#64) (m := 16) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hEq
      exact Entails.of_eq hEq.symm
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToU64 (ab 0 + 1232#64) .full (word64OfBytesLE bs248 0) ∗
          ptsTo (ab 0 + 1240#64) .full (bs248.drop 8)) ∗
        (LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block storesPtr 1#64 0 .full c1 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 80#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 .full st.signed ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 120#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full st.kyberOneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 160#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full st.kyberLastResort ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 200#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full st.oneTime ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 240#64)
            (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
          LibsignalBinary.Proofs.Cli.ExtDepsTypes.DirOwn m.Block (storesPtr + 280#64)
            (pl.atomAddr LibsignalBinary.Generated.Cli.lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6 .full st.pubDir) ∗ _) ?_
    refine Entails.trans (sepConj_mono hBsJoin8 (sepConj_mono hStores' Entails.rfl)) ?_
    refine Entails.trans (by sep_perm)
      (run_b39_reloc_ok m sretPtr storesPtr lPtr rPtr' lCap rCap' pa' sa' st' cm bs248 _
        hpl hctx hrt hm hAb hsret hstores (by omega) hl63 hr63' hBsLen hBsTag
        hSerLt hSerPhys hSerSlots ?_)
    refine Entails.trans (by sep_perm :
      _ ⊢ (ptsToUninit (ab 0 + 800#64) 16 ∗ ptsToUninit (ab 0 + 816#64) 16) ∗ _) ?_
    exact Entails.trans (sepConj_mono_left _ hJoin800)
      (Entails.trans (by sep_perm)
        (hRet (pa' - optAllocPhysCost (1 + cmSerializedLen cm))
          (sa' - optAllocSlotsCost (1 + cmSerializedLen cm)) np' tp'
          (by have := optAllocPhysCost_le_bound (req := 1 + cmSerializedLen cm) (bound := input.length + 65537) (by omega); omega)
          (by have := optAllocSlotsCost_le_32 (1 + cmSerializedLen cm); omega)))

end LibsignalBinary.Proofs.Cli.MainRunSend
