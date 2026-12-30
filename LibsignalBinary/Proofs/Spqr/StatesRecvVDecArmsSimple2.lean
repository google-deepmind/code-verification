/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5StatesRecvDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `States::recv` Simple Arms Part 2 (V5) (`StatesRecvVDecArmsSimple2`)

Proves `AbiCallOk` for:
- `Ct2Sampled` (`arm_ct2Sampled_ok`, Arm 10),
- `EkReceivedCt1Sampled` (`arm_ekReceivedCt1Sampled_ok` and `arm_ekReceivedCt1Sampled_ct1Ack_reaches`,
  Arm 8)
via ProofLib V5 (`GeneratedLean.VDec.SpqrV5StatesRecvDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow CalleeSavedPreserved
  pers_dup bupd_intro
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (AllocaId Val V4Fn)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch States Message StatesResult V1Recv MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrV5StatesRecvDecomp (
  spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 spqrStatesRecv_atom_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord AuthenticatorOwn MessageOwn PolyEncoderOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  relocatable_unchunkedKeysUnsampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ct2SampledRecvNextEpochSpec ekRecvCt1SampledRecvCt1AckSpec
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvPatchFn statesRecvEnvCtx statesRecvL2
  hab_4096_bnd hab_ab_bnd hab_ab_al8
  statesRecvResultOwn_err_epochOutOfRange
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  epilogue_174_elimUninit epilogue_174_elimBupd bupd_elim_blk174 epilogue_174_finish_ok
  wpOps_call_dropGlue ptsTo_split_out960_err val_decodeLE_w128_leBytes128
  ptsToCells ptsTo_split_cells_full
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64 ptsTo_join_u64 ptsTo_join_u128 slice_append_contig
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_v5_eval adrp_add_eq val_eq_64 val_eq_128
  join_b528_560 ptsToUninit_reclaim_self928 slice_cons_right
  statesRecvTailPost statesRecvIrPost StatesRecvReaches
  wpOps_call_v5_void_args wpOps_call_v5_1_args wpOps_call_v5_ct2next_args
  wpTerm_tailCall_v5_void_args wpTerm_switch_v5 wpTerm_ret_v5
  bupd_apply_before_store ptsTo_leBytes64_eq_u64 ptsTo_bupd_uninit_len ptsToU64_bupd_uninit
  ptsTo_discarded_subslice val_decodeLE_w64_slice val_decodeLE_w128_slice take_drop_selfPrefix
  epilogue174Args epilogue174Pre finish_epilogue_ok
  pack_epilogue_result_none logFilterOff_ule2 logFilterOff_repack
  relocatable_chunkedCt2Sampled_prefix relocatable_chunkedEkRecvCt1Sampled_prefix
  epilogueSliceBytes epilogueStateBytes_take64_direct epilogueStateBytes_take464_split
  epilogueStateBytes_take536_split
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  ptsTo_join_take_drop ptsTo_join_cells448_lo ptsTo_join_cells448_hi ptsTo_join_cells72_tail
  take_drop_selfEpoch reclaim_ab_probe_432 reclaim_self_unified reclaim_self_after_drop
)

attribute [local instance] epilogue_174_elimUninit epilogue_174_elimBupd

local macro "reclaim_from " base:term "," off:term : tactic =>
  `(tactic| (
    generalize hbase_p : ($base) + ($off) = _p
    have hbase_eq : ($base) = _p + (-($off)) := by rw [← hbase_p]; simp [BitVec.add_assoc]
    conv_lhs => rw [hbase_eq]; simp only [BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
    prog_alloca_reclaim))


private theorem ct2Sampled_pack_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr p1 p34 p35 w400 w480 : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (bs448 b432 b448 b496 b880 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs448_len : bs448.length = 448) (hb432 : b432.length = 16)
    (hb448 : b448.length = 32) (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn block q .full s) :
    (ptsTo outPtr .full
      (epilogueSliceBytes p1 12#64 p34 p35 w400 s.uc.epoch w480
        bs448 b448 b496 b880 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗ H448) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.ok { key := none, state := .ct2Sampled s }) := by
  let stBytes := epilogueSliceBytes p1 12#64 p34 p35 w400 s.uc.epoch w480
    bs448 b448 b496 b880 0
  have hst_len : stBytes.length = 928 := epilogueStateBytes_length hb448 hb496 hb880
  have hpref : stBytes.take 464 = leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch) := by
    have h0 := epilogueStateBytes_take464_split 12#64 p1 p34 p35 w400 s.uc.epoch w480
      bs448 b448 b496 b880 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega : bs448.length ≤ 448)] at h0
    simpa only [stBytes] using h0
  refine pack_epilogue_result_none block outPtr 12#64 456 (.ct2Sampled s) stBytes
    (bs448 ++ leBytes64 s.uc.epoch) b432 H448 p35 hout_bnd hst_len (by omega)
    (by simp [hbs448_len]) hb432 hpref fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464, ptsTo_append (by simp [hbs448_len])]
  have h448_bv : BitVec.ofNat 64 bs448.length = 448#64 := by rw [hbs448_len]
  rw [h448_bv]
  have hrec := hrec_ct2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
  sep_rw [hrec]; sep_cancel

private theorem envGetList_rev37 (xs : List Val) (h : xs.length = 37) :
    ProofLib.V4.envGetList xs
      [36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16,
       15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] = xs.reverse := by
  have hrev := ProofLib.Core.V5.envGetList_reverse_range xs.reverse 37 (by simp [h])
  rw [List.reverse_reverse] at hrev
  exact hrev

private theorem materialize_epilogue174_slots {Q : SepProp} [hQ : AtomSep.IPM.ElimUninit Q]
    (ab : AllocaId → BitVec 64) (R : SepProp)
    (hk : ∀ (w400 w480 : BitVec 64) (b432 b448 b496 b880 : List (BitVec 8)),
      b432.length = 16 → b448.length = 32 → b496.length = 376 → b880.length = 16 →
      (ptsToU64 (ab 0 + 432#64) .full w400 ∗
       ptsTo (ab 0 + 464#64) .full b432 ∗
       ptsTo (ab 0 + 480#64) .full b448 ∗
       ptsToU64 (ab 0 + 512#64) .full w480 ∗
       ptsToUninit (ab 0 + 520#64) 8 ∗
       ptsTo (ab 0 + 528#64) .full b496 ∗
       ptsToUninit (ab 0 + 904#64) 8 ∗
       ptsTo (ab 0 + 912#64) .full b880 ∗ R) ⊢ Q) :
    (ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 464 ∗ R) ⊢ Q := by
  have h1 := ptsToUninit_split2 (ab 0 + 464#64) 16 448 (by omega)
  have h2 := ptsToUninit_split2 (ab 0 + 480#64) 32 416 (by omega)
  have h3 := ptsToUninit_split2 (ab 0 + 512#64) 8 408 (by omega)
  have h4 := ptsToUninit_split2 (ab 0 + 520#64) 8 400 (by omega)
  have h5 := ptsToUninit_split2 (ab 0 + 528#64) 376 24 (by omega)
  have h6 := ptsToUninit_split2 (ab 0 + 904#64) 8 16 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, h6]
  have elim : ∀ (a : BitVec 64) (n : Nat) (F : SepProp),
      (∀ bs, bs.length = n → (ptsTo a .full bs ∗ F) ⊢ Q) → (ptsToUninit a n ∗ F) ⊢ Q :=
    fun a n F h => hQ.elim_uninit a n F h
  refine elim (ab 0 + 432#64) 8 _ fun b400 hb400 => ?_
  rw [ptsTo_bytes8_eq_u64 (ab 0 + 432#64) b400 hb400]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 464#64) 16 ∗ _)
    (elim (ab 0 + 464#64) 16 _ fun b432 hb432 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 480#64) 32 ∗ _)
    (elim (ab 0 + 480#64) 32 _ fun b448 hb448 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 512#64) 8 ∗ _)
    (elim (ab 0 + 512#64) 8 _ fun b480 hb480 => ?_)
  rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 528#64) 376 ∗ _)
    (elim (ab 0 + 528#64) 376 _ fun b496 hb496 => ?_)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 912#64) 16 ∗ _)
    (elim (ab 0 + 912#64) 16 _ fun b880 hb880 => ?_)
  exact Entails.trans (by sep_perm)
    (hk (word64OfBytesLE b400 0) (word64OfBytesLE b480 0) b432 b448 b496 b880 hb432 hb448 hb496 hb880)

private theorem statesRecvPatchFn_getElem?_eq_of_eq (k : Nat) (bOrig bPatched : ProofLib.V4.V4Block)
    (h0 : spqrStatesRecv_l1.blocks[k]? = some bOrig)
    (hp : LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvPatchBlock bOrig = bPatched) :
    (statesRecvPatchFn spqrStatesRecv_l1).blocks[k]? = some bPatched := by
  unfold statesRecvPatchFn
  rw [List.getElem?_map, h0, Option.map_some, hp]

private theorem statesRecvPatchFn_entry_getElem?_eq_of_eq (bOrig bPatched : ProofLib.V4.V4Block)
    (h0 : spqrStatesRecv_l1.blocks[spqrStatesRecv_l1.entry]? = some bOrig)
    (hp : LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvPatchBlock bOrig = bPatched) :
    (statesRecvPatchFn spqrStatesRecv_l1).blocks[(statesRecvPatchFn spqrStatesRecv_l1).entry]? =
      some bPatched := by
  unfold statesRecvPatchFn
  rw [List.getElem?_map, h0, Option.map_some, hp]

private meta def extractBlockAt? (blocksE : Lean.Expr) (idx : Nat) : Lean.MetaM (Option Lean.Expr) := do
  let optE ← Lean.Meta.mkAppM ``GetElem?.getElem? #[blocksE, Lean.mkNatLit idx]
  let w ← Lean.Meta.whnf optE
  if w.isAppOfArity ``Option.some 2 then return some w.appArg! else return none

private abbrev statesRecvL2HintsLocal : ProofLib.V4.L2.L2Hints := {}

private theorem statesRecvL2_entry_of_raise (b0 bOut : ProofLib.V4.V4Block)
    (hGet : (statesRecvPatchFn spqrStatesRecv_l1).blocks[(statesRecvPatchFn spqrStatesRecv_l1).entry]? = some b0)
    (hRaise : ProofLib.V4.L2.raiseBlock .erased {} b0 = bOut) :
    statesRecvL2.blocks[statesRecvL2.entry]? = some bOut :=
  ProofLib.V4.L2.raiseFn_entry_block_eq_of_raiseBlock .erased (statesRecvPatchFn spqrStatesRecv_l1) {}
    (Or.inl rfl) hGet hRaise

private meta def mkFastEntryBlockEq? (withPrf : Bool) : Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let l1Blocks := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks)
    (Lean.mkConst ``GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1)
  let some bOrig ← extractBlockAt? l1Blocks 0 | return none
  let bPatched ← Lean.Meta.whnf (Lean.mkApp (Lean.mkConst ``LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvPatchBlock) bOrig)
  let lmE := Lean.mkConst ``ProofLib.V4.LeakModel.erased
  let hintsE := Lean.mkConst ``statesRecvL2HintsLocal
  let some (bOut, hRaise) ← ProofLib.V4.Tactics.reduceL2BlockProof lmE hintsE bPatched | return none
  if !withPrf then
    return some (bOut, bOut)
  let optBlk := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``ProofLib.V4.V4Block)
  let someOrig := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``ProofLib.V4.V4Block) bOrig
  let h0 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optBlk someOrig
  let hp := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``ProofLib.V4.V4Block) bPatched
  let hGetFast := Lean.mkAppN (Lean.mkConst ``statesRecvPatchFn_entry_getElem?_eq_of_eq) #[bOrig, bPatched, h0, hp]
  let prf := Lean.mkAppN (Lean.mkConst ``statesRecvL2_entry_of_raise) #[bPatched, bOut, hGetFast, hRaise]
  return some (bOut, prf)

local elab "__statesRecvL2_blk0%" : term => do
  let some (bOut, _) ← mkFastEntryBlockEq? false | throwError "failed to build blk0"
  return bOut

local elab "__statesRecvL2_entry_eq_prf%" : term => do
  let some (_, prf) ← mkFastEntryBlockEq? true | throwError "failed to build entry eq"
  return prf

set_option maxRecDepth 20000 in
private def statesRecvL2_blk0 : ProofLib.V4.V4Block := __statesRecvL2_blk0%

set_option maxRecDepth 20000 in
private theorem statesRecvL2_entry_eq :
    statesRecvL2.blocks[statesRecvL2.entry]? = some statesRecvL2_blk0 :=
  __statesRecvL2_entry_eq_prf%

private meta partial def patchL2BlockGets
    (seen : Std.HashMap Lean.Expr Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM (Std.HashMap Lean.Expr Lean.Expr × Lean.Expr) := do
  if let some cached := seen[e]? then
    return (seen, cached)
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock && args.size == 9 then
    -- #[lm, fn1, hints, blkId, b0, bOut, hRo, hGet, hRaise]
    let blkIdE := args[3]!
    let b0E := args[4]!
    let hGet := args[7]!
    let mut newArgs := args
    if hGet.isAppOf ``Eq.refl then
      let idxW ← Lean.Meta.whnf blkIdE
      let idxOpt : Option Nat := match idxW.cleanupAnnotations with
        | .lit (.natVal n) => some n
        | .const ``Nat.zero _ => some 0
        | _ => none
      if let some k := idxOpt then
        let l1Blocks := Lean.mkApp (Lean.mkConst ``ProofLib.V4.V4Fn.blocks)
          (Lean.mkConst ``GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1)
        if let some bOrig ← extractBlockAt? l1Blocks k then
          let optBlk := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``ProofLib.V4.V4Block)
          let someOrig := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``ProofLib.V4.V4Block) bOrig
          let h0 := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optBlk someOrig
          let hp := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``ProofLib.V4.V4Block) b0E
          let hGetFast := Lean.mkAppN (Lean.mkConst ``statesRecvPatchFn_getElem?_eq_of_eq)
            #[blkIdE, bOrig, b0E, h0, hp]
          newArgs := newArgs.set! 7 hGetFast
    let e' := Lean.mkAppN fn newArgs
    return (seen.insert e e', e')
  else if fn.isConstOf ``ProofLib.V4.L2.raiseFn_entry_block_eq_of_raiseBlock && args.size == 8 then
    let e' := Lean.mkConst ``statesRecvL2_entry_eq
    return (seen.insert e e', e')
  match e with
  | .app f a =>
    let (s1, f') ← patchL2BlockGets seen f
    let (s2, a') ← patchL2BlockGets s1 a
    let e' := if f' == f && a' == a then e else .app f' a'
    return (s2.insert e e', e')
  | .lam n t b bi =>
    let (s1, b') ← patchL2BlockGets seen b
    let e' := if b' == b then e else .lam n t b' bi
    return (s1.insert e e', e')
  | .letE n t v b nd =>
    let (s1, v') ← patchL2BlockGets seen v
    let (s2, b') ← patchL2BlockGets s1 b
    let e' := if v' == v && b' == b then e else .letE n t v' b' nd
    return (s2.insert e e', e')
  | .mdata d b =>
    let (s1, b') ← patchL2BlockGets seen b
    let e' := if b' == b then e else .mdata d b'
    return (s1.insert e e', e')
  | _ => return (seen, e)

local elab "fast_prog_enter" : tactic => do
  let g0 ← Lean.Elab.Tactic.getMainGoal
  let gTmp ← g0.withContext do Lean.Meta.mkFreshExprMVar (← g0.getType)
  Lean.Elab.Tactic.replaceMainGoal [gTmp.mvarId!]
  Lean.Elab.Tactic.evalTactic (← `(tactic| prog_enter))
  let prf ← Lean.instantiateMVars gTmp
  let (_, prf') ← g0.withContext do patchL2BlockGets {} prf
  g0.assign prf'

local elab "fast_prog_steps_block" : tactic => do
  let g0 ← Lean.Elab.Tactic.getMainGoal
  let gTmp ← g0.withContext do Lean.Meta.mkFreshExprMVar (← g0.getType)
  Lean.Elab.Tactic.replaceMainGoal [gTmp.mvarId!]
  Lean.Elab.Tactic.evalTactic (← `(tactic| prog_steps_block))
  let prf ← Lean.instantiateMVars gTmp
  let (_, prf') ← g0.withContext do patchL2BlockGets {} prf
  g0.assign prf'

private theorem statesRecv_lift_local {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = statesRecvStackNeed deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v0 v1 v2 v3 : BitVec 128),
      StatesRecvAbOk ab →
      (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
        ptsToUninit (ab 0) 4096) ⊢
        ProofLib.V4.wpFnTerm ProofLib.Arm64.V4.arm64V4Arch .erased
          (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab)
          { tlsBase := 0#64 } statesRecvL2 ab
          (fun _ => |==> (ptsToUninit (ab 0) 4096 ∗ abiSpec.post {} {}))
          (fun _ => |==> abiSpec.post {} {})
          (fun o _ => onExit o)
          [.int .w64 x0, .int .w64 x1, .int .w64 x2, .v128 v0, .v128 v1, .v128 v2, .v128 v3]) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec :=
  LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecv_lift_abi
    deps contracts spqrStatesRecv_ccTable spqrStatesRecv_hints spqrStatesRecv_l1 statesRecvL2
    hctx hpl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
    spqrStatesRecv_atom_ok
    (by decide +kernel)
    rfl rfl
    (ProofLib.V4.L2.raiseFn_meta .erased (statesRecvPatchFn spqrStatesRecv_l1) {}).2.2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel)
    abiSpec hstack hpre_args hpost_indep hok

theorem arm_ct2Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct2Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct2Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct2Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct2Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_local deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only [statesRecvSpec]
  rw [AtomSep.sepConj_comm (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes),
    sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun
    ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
      hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
  sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail464, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail464.length = 464⌝ ∗
      ptsToU64 selfPtr .full 12#64 ∗
      (⌜(selfPtr + 8#64).toNat + 456 ≤ 2 ^ 64⌝ ∗
        PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct2 ∗
        (⌜(selfPtr + 8#64 + 0x190#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
          AuthenticatorOwn m.Block (selfPtr + 8#64 + 0x190#64) .full s.uc.auth ∗
          ptsToU64 (selfPtr + 8#64 + 0x190#64 + 0x30#64) .full s.uc.epoch)) ∗
      ptsTo (selfPtr + 0x1d0#64) .full tail464) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail464 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail464⟩ => ?_
  have hopen448 := relocatable_chunkedCt2Sampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 448) (by omega))
  dsimp only at hopen448
  sep_rw [hopen448]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs448 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H448 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs448_len, h448_rec⟩ => ?_
  have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
    refine pure_sepConj_intro_left hq ?_
    have h448 := h448_rec q (by omega)
    have h1c0 : q + 0x190#64 + 0x30#64 = q + 448#64 := by rw [BitVec.add_assoc]; congr 1
    rw [h1c0]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)) Entails.rfl))
    sep_rw [h448]; sep_cancel
  have hjt_entry : ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 20#64) .discarded [0x9c#8, 0x01#8] := by
    have h := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes
      20 2 (by rw [statesRecvJtAtom_bytes_len]) (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 20).take 2 = [0x9c#8, 0x01#8] := by decide +kernel
    rwa [heq] at h
  sep_rw [hjt_entry]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 3632]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  fast_prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 12#64 ∗ ptsTo (selfPtr + 8#64) .full bs448 ∗
        ptsToU64 (selfPtr + 456#64) .full s.uc.epoch) =
      ptsTo selfPtr .full (leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch)) := by
    have h1 := ptsTo_append (addr := selfPtr + 8#64) (dq := .full)
      (bs1 := bs448) (bs2 := leBytes64 s.uc.epoch) (by simp [hbs448_len])
    have h2 := ptsTo_append (addr := selfPtr) (dq := .full)
      (bs1 := leBytes64 12#64) (bs2 := bs448 ++ leBytes64 s.uc.epoch) (by simp [hbs448_len])
    simp only [hbs448_len, AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd] at h1 h2 ⊢
    rw [h2, h1]; rfl
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch)) = selfBs
  have hselfBs_len : selfBs.length = 464 := by rw [← hselfBs]; simp [hbs448_len]
  fast_prog_steps_block
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← hselfBs,
    take_drop_selfPrefix, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
  have habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432 :=
    reclaim_ab_probe_432 ab
  have hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch)) ∗
        ptsTo (selfPtr + 464#64) .full tail464) ⊢
        |==> ptsToUninit selfPtr 928 := by
    have h464 : (leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch)).length = 464 := by simp [hbs448_len]
    prog_alloca_reclaim
  by_cases hgt : s.uc.epoch.toNat < msg.epoch.toNat
  · have hcond_false :
        ((if BitVec.ule s.uc.epoch msg.epoch = true then
            if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
          else 4294967295#32) &&& 255#32 != 1#32) = false := by
      have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
      have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
      simp [h1, h2]
    prog_branch_false by exact hcond_false
    fast_prog_enter; prog_steps_block
    have hno_ovf : ¬ (s.uc.epoch + 1#64 = 0#64) := fun hovf => by
      have hsum : (s.uc.epoch + 1#64).toNat = s.uc.epoch.toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      have h0 : (s.uc.epoch + 1#64).toNat = 0 := by rw [hovf]; rfl
      omega
    prog_branch_false
    by_cases heq_next : msg.epoch = s.uc.epoch + 1#64
    · fast_prog_enter; prog_steps_block
      prog_branch_false
      have hgt_bv : msg.epoch > s.uc.epoch := BitVec.lt_def.mpr hgt
      have hbeq_next : (msg.epoch == s.uc.epoch + 1#64) = true := beq_iff_eq.mpr heq_next
      cases hne_res : s.recv_next_epoch msg.epoch with
      | error e =>
        exfalso
        unfold States.recv at hnp
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch] at hnp
        simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
          CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic] at hnp
        exact Bool.noConfusion hnp
      | ok res =>
        have hrecv : States.recv K (.ct2Sampled s) msg =
            .ok { key := none, state := .keysUnsampled res } := by
          unfold States.recv
          dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
          simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
            CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; rfl
        rw [hrecv]
        v5_open_log_filter pl, dqLog, logVal, hlog_le
        fast_prog_enter
        prog_steps_block
        have hle2 := logFilterOff_ule2 hlog_le
        prog_branch_true
        prog_alloca_split (ab 0 + 464#64) into [464, 56, 824, 456, 1832]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        prog_alloca_split (ab 0 + 1808#64) into
          [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
           16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        fast_prog_enter; prog_steps_block
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
          ptsTo_leBytes64_eq_u64]
        have hlo := ptsTo_join_cells448_lo (ab 0 + 1808#64) bs448 (by omega)
        have hhi := ptsTo_join_cells448_hi (ab 0 + 1808#64) bs448 (by omega)
        have hjn := ptsTo_join_take_drop (ab 0 + 1808#64) bs448 (n := 192) (m := 256) (by omega)
        rw [List.take_of_length_le (by omega : bs448.length ≤ 192 + 256)] at hjn
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi hjn
        sep_rw [hlo, hhi, hjn]
        have hpack_1808 := hrec_ct2 (ab 0 + 1808#64) (hab_ab_bnd hab 1808 456 (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1808
        sep_rw [hpack_1808]
        apply wpOps_call_v5_ct2next_args
          (abi := ct2SampledRecvNextEpochSpec F m.Heap m.Block (ab 0 + 928#64) (ab 0 + 1808#64)
            s msg.epoch res physAvail slotsAvail contracts.ct2NextSN)
          (x0 := ab 0 + 928#64) (x1 := ab 0 + 1808#64) (x2 := msg.epoch)
          (Q := ptsToUninit (ab 0 + 928#64) 0x38 ∗
            ChunkedCt2SampledOwn m.Block (ab 0 + 1808#64) .full s ∗
            m.Heap physAvail slotsAvail)
        · exact ⟨ab 0 + 928#64, ab 0 + 1808#64, s, msg.epoch, res, physAvail, slotsAvail, rfl⟩
        · rfl
        · dsimp only [ct2SampledRecvNextEpochSpec]
          exact pure_sepConj_intro_left
            ⟨rfl, rfl, rfl, hne_res,
             hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 0x38 (by omega),
             hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 0x1c8 (by omega)⟩
            Entails.rfl
        · sep_frame; exact Entails.rfl
        · intro _v0 _v1 _v2 _v3
          dsimp only [ct2SampledRecvNextEpochSpec]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa => ?_
          have hopen56 := relocatable_unchunkedKeysUnsampledOwn m.Block res.uc (ab 0 + 928#64)
            (hab_ab_bnd hab 928 56 (by omega))
          sep_rw [hopen56]
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs56 => ?_
          rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H56 => ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs56_len, h56_rec⟩ => ?_
          have hbs56_split := ptsTo_split_cells_full (ab 0 + 928#64) .full bs56 [8, 8, 8, 8, 16, 8]
            (by decide) (by simp [hbs56_len]) (by decide)
          simp only [ptsToCells, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at hbs56_split
          sep_rw [hbs56_split]
          prog_steps_block
          fast_prog_enter; prog_steps_block
          fast_prog_enter; prog_steps_block
          sep_rw [← hbs56_split]
          simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
          refine Entails.trans (by sep_perm : _ ⊢
            ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 464 ∗ _)
            (@materialize_epilogue174_slots _
              (epilogue_174_elimUninit deps contracts ab _ _ _) ab _
              fun w400 w480 b432 b448 b496 b880 hb432 hb448 hb496 hb880 => ?_)
          sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
          sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
          sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
          sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 20#64) [0x9c#8, 0x01#8]]
          repeat (first
            | (obtain ⟨_, rfl⟩ := val_eq_64 (by assumption); simp only at *)
            | (obtain ⟨_, rfl⟩ := val_eq_128 (by assumption); simp only at *))
          have habHi_reclaim :
              (ptsTo (ab 0 + 928#64) .full bs56 ∗ ptsToUninit (ab 0 + 984#64) 824 ∗
                ptsToUninit (ab 0 + 1808#64) 456 ∗ ptsToUninit (ab 0 + 2264#64) 1832) ⊢
                |==> ptsToUninit (ab 0 + 928#64) 3168 := by
            reclaim_from (ab 0), 928#64
          refine Entails.trans ?_
            (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (w400) (word64OfBytesLE bs448 72) s.uc.epoch
              (word64OfBytesLE bs56 8) (w480)
              b432 b448 b496 b880 _ _ _
              (.ct2Sampled s) (.ok { key := none, state := .keysUnsampled res })
              H56 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail physAfter slotsAvail hout_bnd hb432 hb448 hb496 hb880
              (Nat.le_trans (Nat.sub_le _ _) hpa) (Nat.sub_le _ _)
              habLo_reclaim habHi_reclaim hself_reclaim ?_)
          · sep_cancel
          · refine pack_epilogue_result_none m.Block outPtr 2#64 56 (.keysUnsampled res) _ bs56
              b432 H56 _ hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
              (by omega) hbs56_len hb432 ?_ fun tail htail => ?_
            · rw [epilogueStateBytes_take64_direct]
              simp (discharger := omega) only [List.append_assoc,
                leBytes64_word64OfBytesLE_eq_take_drop bs56,
                leBytes128_word128OfBytesLE_eq_readSlice bs56]
              repeat rw [slice_cons_right bs56 (by omega) (by omega)]
              rw [slice_append_contig bs56 (by omega) (by omega),
                List.drop_zero, List.take_of_length_le (by omega : bs56.length ≤ 56)]
            · dsimp only [StatesOwn]
              refine Entails.trans ?_ (sepExists_intro _ tail)
              refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
              have h64 : BitVec.ofNat 64 (8 + 56) = 64#64 := by decide
              rw [h64]
              sep_rw [h56_rec (outPtr + 8#64)
                (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))]
              sep_cancel
    · fast_prog_enter
      prog_alloca_split outPtr into [8, 1, 7, 8, 8, 928]
      prog_materialize (outPtr + 9#64)
      intro pad7 hpad7
      prog_materialize (outPtr + 24#64)
      intro pad8 hpad8
      prog_materialize (outPtr + 32#64)
      intro tail928 htail928
      prog_steps_block
      prog_branch_true
      have hrecv : States.recv K (.ct2Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
        have hgt_bv : s.uc.epoch < msg.epoch := BitVec.lt_def.mpr hgt
        simp [hgt_bv, heq_next]
      rw [hrecv]
      sep_rw [← hself_join]
      have hpack_self := hrec_ct2 (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      sep_rw [hpack_self]
      fast_prog_enter
      prog_steps 1
      have hab_all :
          (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424 ∗
            ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs448 72) ∗
            ptsToU64 (ab 0 + 448#64) .full s.uc.epoch ∗
            ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs448 8) ∗
            ptsToUninit (ab 0 + 464#64) 3632) ⊢ |==> ptsToUninit (ab 0) 4096 := by
        prog_alloca_reclaim
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424 ∗
          ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs448 72) ∗
          ptsToU64 (ab 0 + 448#64) .full s.uc.epoch ∗
          ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs448 8) ∗
          ptsToUninit (ab 0 + 464#64) 3632) ∗ _)
        (bupd_apply_before_store hab_all ?_)
      prog_steps_block
      apply wpTerm_tailCall_v5_void_args (nArgs := 1)
        (abi := dropGlueSpec m.Heap (selfPtr + 8#64) 0x1c8
          (ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s)
          physAvail slotsAvail deps.dropCt2SampledSN)
        (xs := [selfPtr + 8#64])
        (Q := ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗ m.Heap physAvail slotsAvail)
        hab
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · rfl
      · rfl
      · dsimp only [dropGlueSpec, LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
          List.getD_cons_zero]
        exact pure_sepConj_intro_left
          ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega)⟩ Entails.rfl
      · sep_frame; exact Entails.rfl
      · dsimp only [dropGlueSpec, statesRecvTailPost]
        rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hpa => ?_
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
          ptsTo_leBytes64_eq_u64]
        have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
          pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
        sep_rw [herr_pack, messageOwn_of_split msgPtr dqMsg msg hmsg_bnd,
          ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes,
          ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 20#64) [0x9c#8, 0x01#8]]
        have hself_err :
            (ptsToU64 selfPtr .full 12#64 ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗
              ptsTo (selfPtr + 464#64) .full tail464) ⊢ |==> ptsToUninit selfPtr 928 :=
          reclaim_self_after_drop selfPtr 12#64 456 464 tail464 htail464 rfl
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfPtr .full 12#64 ∗ ptsToUninit (selfPtr + 8#64) 0x1c8 ∗
            ptsTo (selfPtr + 464#64) .full tail464) ∗ _) ?_
        refine Entails.trans (sepConj_mono_left _ hself_err)
          (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
        sep_cancel
  · have hle : msg.epoch.toNat ≤ s.uc.epoch.toNat := by omega
    have hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .ct2Sampled s } := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt' => by simp only [BitVec.lt_def] at hgt'; omega
    have hcond_true :
        ((if BitVec.ule s.uc.epoch msg.epoch = true then
            if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
          else 4294967295#32) &&& 255#32 != 1#32) = true := by
      by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      · have heq : msg.epoch = s.uc.epoch := BitVec.eq_of_toNat_eq (by omega)
        rw [heq]; simp [BitVec.ule]
    prog_branch_true by exact hcond_true
    fast_prog_enter; prog_steps 2
    fast_prog_enter
    dsimp only [ProofLib.V4.wpOps, ProofLib.V4.wpTerm]
    rw [envGetList_rev37 _ rfl]
    dsimp only [List.reverse, List.reverseAux]
    have hsplit464 := ptsToUninit_split2 (ab 0 + 464#64) 464 3168 (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit464
    sep_rw [hsplit464]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0 + 432#64) 8 ∗ ptsToUninit (ab 0 + 464#64) 464 ∗ _)
      (@materialize_epilogue174_slots _
        (epilogue_174_elimUninit deps contracts ab _ _ _) ab _
        fun w400 w480 b432 b448 b496 b880 hb432 hb448 hb496 hb880 => ?_)
    sep_rw [messageOwn_of_split msgPtr dqMsg msg hmsg_bnd]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes]
    sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 20#64) [0x9c#8, 0x01#8]]
    rw [hrecv]
    refine Entails.trans ?_
      (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        w400 (word64OfBytesLE bs448 72) s.uc.epoch
        (word64OfBytesLE bs448 8) w480
        b432 b448 b496 b880 _ _ _
        (.ct2Sampled s) (.ok { key := none, state := .ct2Sampled s })
        H448 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
        (Nat.sub_le _ _) (Nat.sub_le _ _)
        habLo_reclaim (bupd_intro _) hself_reclaim ?_)
    · sep_cancel
    · simpa only [epilogueSliceBytes, Nat.zero_add] using
        ct2Sampled_pack_result m.Block outPtr msgPtr (selfPtr + 264#64)
          (ab 0 + 1192#64) w400 w480 s
          bs448 b432 b448 b496 b880 H448 hout_bnd hbs448_len hb432 hb448 hb496 hb880 hrec_ct2

/-! ## 2. Arm 8 (`EkReceivedCt1Sampled`): `arm_ekReceivedCt1Sampled_ok` & `ct1Ack_reaches` -/

/-- `MessageOwn` specialized to `.ct1Ack b` with its single-byte payload exposed at `+0x09`
(`1#8` for `true`, `0#8` for `false`, `38` B trailing padding at `+0x0a..+0x30`). -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  (⌜tail38.length = 38⌝ ∗
    ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
    ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
    ptsTo (msgPtr + 0x0a#64) dqMsg tail38)

/-- Shared postcondition body for `States::recv` with an arbitrary `msgFull` predicate. -/
@[expose] def RecvPostOut {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgFull extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : SepProp :=
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    StatesRecvResultOwn (F := F) block outPtr .full res ∗
    ptsToUninit selfPtr 0x3a0 ∗
    msgFull ∗
    heap physAfter slotsAfter ∗
    extraPost

private theorem ekRecv_pack_ignore {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (bs520 b432 b448 b520 : List (BitVec 8)) (H520 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs520_len : bs520.length = 520) (hb432 : b432.length = 16)
    (hb448 : b448.length = 32) (hb520 : b520.length = 352)
    (hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn block q .full s) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs520 496) 10#64
        (word64OfBytesLE bs520 464) (word64OfBytesLE bs520 472)
        (word64OfBytesLE bs520 456) (word64OfBytesLE bs520 448) w480
        bs520 b448 (leBytes128 (word128OfBytesLE bs520 504) ++ (leBytes64 s.uc.epoch ++ b520))
        (leBytes128 (word128OfBytesLE bs520 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 (word64OfBytesLE bs520 472) ++ b432)) ∗ H520) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ekReceivedCt1Sampled s }) := by
  have hb496_len :
      (leBytes128 (word128OfBytesLE bs520 504) ++ (leBytes64 s.uc.epoch ++ b520)).length = 376 := by
    simp [hb520]
  have hpref := epilogueStateBytes_take536_split 10#64 s.uc.epoch w480
    bs520 b448 b520 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs520.length ≤ 520)] at hpref
  refine pack_epilogue_result_none block outPtr 10#64 528 (.ekReceivedCt1Sampled s) _
    (bs520 ++ leBytes64 s.uc.epoch) b432 H520 (word64OfBytesLE bs520 472) hout_bnd
    (epilogueStateBytes_length hb448 hb496_len (by simp))
    (by omega) (by simp [hbs520_len]) hb432
    (by simpa only [Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536, ptsTo_append (by simp [hbs520_len])]
  have h520_bv : BitVec.ofNat 64 bs520.length = 520#64 := by rw [hbs520_len]
  rw [h520_bv]
  sep_rw [hrec_ek (outPtr + 8#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))]
  sep_cancel

private theorem ekRecv_finish_ignore {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay H520 : SepProp)
    (physAvail slotsAvail : Nat)
    (bs520 tail392 outBs : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hbs520_len : bs520.length = 520)
    (houtBs : outBs.length = 960)
    (hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s)
    (habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432)
    (habHi_ignore_reclaim :
      (ptsToUninit (ab 0 + 928#64) 1776 ∗
        ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
        ptsToUninit (ab 0 + 2720#64) 1088 ∗
        ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
        ptsToUninit (ab 0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168)
    (hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) ∗
        ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 536#64) .full tail392) ⊢ |==> ptsToUninit selfPtr 928)
    (hrecv_eq : States.recv K (.ekReceivedCt1Sampled s) msg =
      .ok { key := none, state := .ekReceivedCt1Sampled s }) :
    (ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
      ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs520 448) ∗
      ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
      ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs520 72) ∗
      ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs520 456) ∗
      ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs520 8) ∗
      ptsTo outPtr .full outBs ∗
      ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) ∗
      ptsToU64 (ab 0) .full 0#64 ∗
      ptsToUninit (ab 0 + 8#64) 424 ∗
      ptsToUninit (ab 0 + 464#64) 2240 ∗
      ptsToUninit (ab 0 + 2720#64) 1088 ∗
      ptsToUninit (ab 0 + 3824#64) 272 ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 16#64) .discarded [55#8, 2#8] ∗
      H520 ∗
      ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
      ptsTo (selfPtr + 536#64) .full tail392 ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
      ptsToU64 msgPtr dqMsg msg.epoch ∗
      msgPay ∗
      m.Heap physAvail slotsAvail ∗
      LogFilterOff pl dqLog logVal) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) { }
        statesRecvL2 ab
        (fun _ => |==> (ptsToUninit (ab 0) 4096 ∗
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))))
        (fun _ => |==> RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)))
        (fun o _ => onExit o) 117
        [Val.int .w64 selfPtr, Val.int .w64 (word64OfBytesLE bs520 496),
          Val.v128 (word128OfBytesLE bs520 400), Val.v128 (word128OfBytesLE bs520 432),
          Val.int .w64 (outPtr + 264#64), Val.int .w64 outPtr,
          Val.int .w64 (word64OfBytesLE bs520 120), Val.int .w64 (word64OfBytesLE bs520 464),
          Val.int .w64 (word64OfBytesLE bs520 472), Val.int .w64 (word64OfBytesLE bs520 0),
          Val.int .w64 (word64OfBytesLE bs520 48), Val.int .w64 (word64OfBytesLE bs520 24),
          Val.int .w64 (word64OfBytesLE bs520 16), Val.int .w64 (word64OfBytesLE bs520 96),
          Val.v128 (word128OfBytesLE bs520 176), Val.v128 (word128OfBytesLE bs520 32),
          Val.v128 (word128OfBytesLE bs520 56), Val.v128 (word128OfBytesLE bs520 80),
          Val.v128 (word128OfBytesLE bs520 104), Val.v128 (word128OfBytesLE bs520 128),
          Val.v128 (word128OfBytesLE bs520 144), Val.v128 (word128OfBytesLE bs520 160),
          Val.v128 (word128OfBytesLE bs520 272), Val.v128 (word128OfBytesLE bs520 304),
          Val.v128 (word128OfBytesLE bs520 336), Val.v128 (word128OfBytesLE bs520 368),
          Val.v128 (word128OfBytesLE bs520 192), Val.v128 (word128OfBytesLE bs520 208),
          Val.v128 (word128OfBytesLE bs520 224), Val.v128 (word128OfBytesLE bs520 240),
          Val.v128 (word128OfBytesLE bs520 256), Val.v128 (word128OfBytesLE bs520 288),
          Val.v128 (word128OfBytesLE bs520 320), Val.v128 (word128OfBytesLE bs520 352),
          Val.v128 (word128OfBytesLE bs520 384), Val.v128 (word128OfBytesLE bs520 416)] := by
  prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 16, 8, 352, 8, 16, 1776]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  generalize hselfBs : (leBytes64 10#64 ++ bs520) = selfBs
  have hselfBs_len : selfBs.length = 528 := by rw [← hselfBs]; simp [hbs520_len]
  fast_prog_enter; prog_steps_block
  have htake_drop_520' : ∀ (k n : Nat), 8 ≤ k → k - 8 + n ≤ bs520.length →
      List.take n (List.drop k (leBytes64 10#64 ++ bs520)) = List.take n (List.drop (k - 8) bs520) := by
    intro k n hk hle
    rw [List.drop_append, AtomSep.Pure.leBytes64_length,
        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← hselfBs,
    htake_drop_520', val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  prog_materialize (ab 0 + 464#64); intro b432 hb432
  prog_materialize (ab 0 + 480#64); intro b448 hb448
  prog_materialize (ab 0 + 512#64); intro b480 hb480
  prog_materialize (ab 0 + 552#64); intro b520 hb520
  sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
  sep_rw [join_b528_560 (ab 0) (word128OfBytesLE bs520 504) s.uc.epoch b520 hb520]
  sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 16#64) [0x37#8, 0x02#8]]
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo outPtr .full _ ∗ _)
    (Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit_len (addr := outPtr) houtBs))
      (Entails.trans (AtomSep.bupd_frame_r _ _)
        (Entails.trans (AtomSep.bupd_mono ?_)
          (bupd_elim_blk174 deps contracts ab _ _ _))))
  have hb496_len :
      (leBytes128 (word128OfBytesLE bs520 504) ++ (leBytes64 s.uc.epoch ++ b520)).length = 376 := by
    simp [hb520]
  rw [hrecv_eq]
  refine Entails.trans ?_
    (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (word64OfBytesLE bs520 456) (word64OfBytesLE bs520 72)
      (word64OfBytesLE bs520 448) (word64OfBytesLE bs520 8) (word64OfBytesLE b480 0)
      b432 b448 (leBytes128 (word128OfBytesLE bs520 504) ++ (leBytes64 s.uc.epoch ++ b520))
      (leBytes128 (word128OfBytesLE bs520 480)) _ _ _
      (.ekReceivedCt1Sampled s) (.ok { key := none, state := .ekReceivedCt1Sampled s })
      H520 (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAvail slotsAvail
      hout_bnd hb432 hb448 hb496_len (by simp)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
      habLo_reclaim habHi_ignore_reclaim hself_reclaim ?_)
  · refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_left _
              (pure_sepConj_intro_left hmsg_bnd Entails.rfl))))))))))))))))))
    sep_cancel
  · simpa only [epilogueSliceBytes, Nat.zero_add] using
      ekRecv_pack_ignore m.Block outPtr (word64OfBytesLE b480 0) s
        bs520 b432 b448 b520 H520 hout_bnd hbs520_len hb432 hb448 hb520 hrec_ek

private theorem ekRecv_finish_ack {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay H520 : SepProp)
    (physAvail slotsAvail : Nat)
    (bs520 tail392 outBs : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hnp : !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic = true)
    (hphys : statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (hbs520_len : bs520.length = 520)
    (houtBs : outBs.length = 960)
    (hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s)
    (habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432)
    (hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) ∗
        ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 536#64) .full tail392) ⊢ |==> ptsToUninit selfPtr 928)
    (heq : msg.epoch = s.uc.epoch)
    (hisAck : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true) :
    (ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
      ptsToU64 (ab 0 + 448#64) .full (word64OfBytesLE bs520 448) ∗
      ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
      ptsToU64 (ab 0 + 440#64) .full (word64OfBytesLE bs520 72) ∗
      ptsToU64 (ab 0 + 432#64) .full (word64OfBytesLE bs520 456) ∗
      ptsToU64 (ab 0 + 456#64) .full (word64OfBytesLE bs520 8) ∗
      ptsTo outPtr .full outBs ∗
      ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) ∗
      ptsToU64 (ab 0) .full 0#64 ∗
      ptsToUninit (ab 0 + 8#64) 424 ∗
      ptsToUninit (ab 0 + 464#64) 2240 ∗
      ptsToUninit (ab 0 + 2720#64) 1088 ∗
      ptsToUninit (ab 0 + 3824#64) 272 ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 16#64) .discarded [55#8, 2#8] ∗
      H520 ∗
      ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
      ptsTo (selfPtr + 536#64) .full tail392 ∗
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
      ptsToU64 msgPtr dqMsg msg.epoch ∗
      msgPay ∗
      m.Heap physAvail slotsAvail ∗
      LogFilterOff pl dqLog logVal) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts spqrStatesRecv_ccTable ab) { }
        statesRecvL2 ab
        (fun _ => |==> (ptsToUninit (ab 0) 4096 ∗
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))))
        (fun _ => |==> RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 48 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)))
        (fun o _ => onExit o) 113
        [Val.int .w64 (word64OfBytesLE bs520 496), Val.v128 (word128OfBytesLE bs520 400),
          Val.v128 (word128OfBytesLE bs520 432), Val.int .w64 outPtr, Val.int .w64 s.uc.epoch,
          Val.int .w64 msgPtr, Val.int .w64 (word64OfBytesLE bs520 120),
          Val.int .w64 (word64OfBytesLE bs520 464), Val.int .w64 (ab 0 + 1808#64),
          Val.int .w64 (ab 0 + 928#64), Val.int .w64 (word64OfBytesLE bs520 472),
          Val.int .w64 msg.epoch, Val.int .w64 (word64OfBytesLE bs520 0),
          Val.int .w64 (word64OfBytesLE bs520 48), Val.int .w64 (word64OfBytesLE bs520 24),
          Val.int .w64 (word64OfBytesLE bs520 16), Val.int .w64 (word64OfBytesLE bs520 96),
          Val.v128 (word128OfBytesLE bs520 176), Val.v128 (word128OfBytesLE bs520 32),
          Val.v128 (word128OfBytesLE bs520 56), Val.v128 (word128OfBytesLE bs520 80),
          Val.v128 (word128OfBytesLE bs520 104), Val.v128 (word128OfBytesLE bs520 128),
          Val.v128 (word128OfBytesLE bs520 144), Val.v128 (word128OfBytesLE bs520 160),
          Val.v128 (word128OfBytesLE bs520 272), Val.v128 (word128OfBytesLE bs520 304),
          Val.v128 (word128OfBytesLE bs520 336), Val.v128 (word128OfBytesLE bs520 368),
          Val.v128 (word128OfBytesLE bs520 192), Val.v128 (word128OfBytesLE bs520 208),
          Val.v128 (word128OfBytesLE bs520 224), Val.v128 (word128OfBytesLE bs520 240),
          Val.v128 (word128OfBytesLE bs520 256), Val.v128 (word128OfBytesLE bs520 288),
          Val.v128 (word128OfBytesLE bs520 320), Val.v128 (word128OfBytesLE bs520 352),
          Val.v128 (word128OfBytesLE bs520 384), Val.v128 (word128OfBytesLE bs520 416)] := by
  have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hrecv_unfold : States.recv K (.ekReceivedCt1Sampled s) msg =
      (do let s' ← StatesResult.ofPanic (s.recv_ct1_ack K msg.epoch)
          .ok { key := none, state := .ct2Sampled s' }) := by
    cases hpay : msg.payload with
    | ct1Ack b =>
      cases b
      · rw [hpay] at hisAck; exact Bool.noConfusion hisAck
      · simp only [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
          hgt_f, hlt_f, hpay, ↓reduceIte]
    | ekCt1Ack _ =>
      simp only [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
        hgt_f, hlt_f, hpay, ↓reduceIte]
    | none | hdr _ | ek _ | ct1 _ | ct2 _ =>
      rw [hpay] at hisAck; exact Bool.noConfusion hisAck
  rw [hrecv_unfold] at hnp ⊢
  cases hres : s.recv_ct1_ack K msg.epoch with
  | error err =>
    simp [hres, StatesResult.ofPanic, StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
  | ok res =>
    simp only [StatesResult.ofPanic, Bind.bind, Except.bind]
    v5_open_log_filter pl, dqLog, logVal, hlog_le
    fast_prog_enter; prog_steps_block
    prog_branch_true by exact logFilterOff_ule2 hlog_le
    prog_alloca_split (ab 0 + 464#64) into [464, 456, 424, 528, 368]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_alloca_split (ab 0 + 1808#64) into
      [8, 8, 8, 8, 16, 8, 16, 8, 16, 8, 16, 8,
       16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
       8, 8, 8, 8, 16, 8, 16, 8]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    fast_prog_enter; prog_steps_block
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
      ptsTo_leBytes64_eq_u64]
    have hlo := ptsTo_join_cells448_lo (ab 0 + 1808#64) bs520 (by omega)
    have hhi := ptsTo_join_cells448_hi (ab 0 + 1808#64) bs520 (by omega)
    have h72 := ptsTo_join_cells72_tail (ab 0 + 1808#64) bs520 (by omega)
    have hjn1 := ptsTo_join_take_drop (ab 0 + 1808#64) bs520 (n := 192) (m := 256) (by omega)
    have hjn2 := ptsTo_join_take_drop (ab 0 + 1808#64) bs520 (n := 448) (m := 72) (by omega)
    rw [List.take_of_length_le (by omega : bs520.length ≤ 448 + 72)] at hjn2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h72 hjn1 hjn2
    sep_rw [hlo, hhi, hjn1, h72, hjn2]
    have hpack_1808 := hrec_ek (ab 0 + 1808#64) (hab_ab_bnd hab 1808 528 (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1808
    sep_rw [hpack_1808]
    sep_rw [logFilterOff_repack pl dqLog logVal hlog_le]
    apply wpOps_call_v5_void_args (nArgs := 3)
      (abi := ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block
        (ab 0 + 928#64) (ab 0 + 1808#64) s msg.epoch res (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail (contracts.ekRecvAckPN s.uc.ct1.length)
        contracts.ekRecvAckSlN contracts.ekRecvAckSN)
      (xs := [ab 0 + 928#64, ab 0 + 1808#64, msg.epoch])
      (Q := ptsToUninit (ab 0 + 928#64) 456 ∗
        ChunkedEkReceivedCt1SampledOwn m.Block (ab 0 + 1808#64) .full s ∗
        m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
    · exact ⟨ab 0 + 928#64, ab 0 + 1808#64, s, msg.epoch, res, dqLog, logVal,
        physAvail, slotsAvail, rfl⟩
    · rfl
    · rfl
    · dsimp only [ekRecvCt1SampledRecvCt1AckSpec,
        LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
        List.getD_cons_zero, List.getD_cons_succ]
      simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
      exact pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, hres,
          hab_ab_al8 hab 928 (by decide) (by omega), hab_ab_bnd hab 928 456 (by omega),
          hab_ab_al8 hab 1808 (by decide) (by omega), hab_ab_bnd hab 1808 528 (by omega),
          by omega, by omega⟩ Entails.rfl
    · sep_frame; exact Entails.rfl
    · dsimp only [ekRecvCt1SampledRecvCt1AckSpec]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun slotsAfter => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hpa, hsa⟩ => ?_
      dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
      have hopen448 := relocatable_chunkedCt2Sampled_prefix m.Block res (ab 0 + 928#64)
        (hab_ab_bnd hab 928 448 (by omega))
      dsimp only at hopen448
      sep_rw [hopen448]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs448 => ?_
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H448 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs448_len', h448_rec⟩ => ?_
      have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
          (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full res.uc.epoch ∗ H448) ⊢
            ChunkedCt2SampledOwn m.Block q .full res := fun q hq => by
        dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
        refine pure_sepConj_intro_left hq ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)) Entails.rfl))
        have h448p := h448_rec q (by omega)
        have hq_ep : q + 0x190#64 + 0x30#64 = q + 448#64 := by
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [hq_ep]; sep_rw [h448p]; sep_perm
      have h928_ep_addr : ab 0 + 928#64 + 0x190#64 + 0x30#64 = ab 0 + 1376#64 := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h928_ep_addr]
      have h448_lo := ptsTo_join_cells448_lo (ab 0 + 928#64) bs448 (by omega)
      have h448_hi := ptsTo_join_cells448_hi (ab 0 + 928#64) bs448 (by omega)
      have h448_jn := ptsTo_join_take_drop (ab 0 + 928#64) bs448 (n := 192) (m := 256) (by omega)
      rw [List.take_of_length_le (by omega : bs448.length ≤ 192 + 256)] at h448_jn
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h448_lo h448_hi h448_jn
      sep_rw [← h448_jn, ← h448_lo, ← h448_hi]
      prog_steps_block
      fast_prog_enter; prog_steps_block
      sep_rw [h448_lo, h448_hi, h448_jn]
      simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ptsTo_leBytes64_eq_u64]
      rename_i v_undef hv_undef
      obtain ⟨x_u, hx_u⟩ := val_eq_64 hv_undef
      rw [hx_u]
      prog_alloca_split (ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      prog_materialize (ab 0 + 464#64); intro b432 hb432
      prog_materialize (ab 0 + 480#64); intro b448 hb448
      prog_materialize (ab 0 + 512#64); intro b480 hb480
      prog_materialize (ab 0 + 528#64); intro b496 hb496
      prog_materialize (ab 0 + 912#64); intro b880 hb880
      sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 512#64) b480 hb480]
      sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 16#64) [0x37#8, 0x02#8]]
      refine Entails.trans (by sep_perm : _ ⊢ ptsTo outPtr .full _ ∗ _)
        (Entails.trans (sepConj_mono_left _ (ptsTo_bupd_uninit_len (addr := outPtr) houtBs))
          (Entails.trans (AtomSep.bupd_frame_r _ _)
            (Entails.trans (AtomSep.bupd_mono ?_)
              (bupd_elim_blk174 deps contracts ab _ _ _))))
      have habHi_ack_reclaim :
          (ptsTo (ab 0 + 928#64) .full bs448 ∗
            ptsToU64 (ab 0 + 1376#64) .full res.uc.epoch ∗
            ptsToUninit (ab 0 + 1384#64) 424 ∗ ptsToUninit (ab 0 + 1808#64) 528 ∗
            ptsToUninit (ab 0 + 2336#64) 368 ∗
            ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
            ptsToUninit (ab 0 + 2720#64) 1088 ∗
            ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
            ptsToUninit (ab 0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
        reclaim_from (ab 0), 928#64
      refine Entails.trans ?_
        (epilogue_174_finish_ok deps contracts ab hab outPtr selfPtr
          _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          (word64OfBytesLE bs520 456) (word64OfBytesLE bs448 72) res.uc.epoch
          (word64OfBytesLE bs448 8) (word64OfBytesLE b480 0)
          b432 b448 b496 b880 _ _ _
          (.ekReceivedCt1Sampled s) (.ok { key := none, state := .ct2Sampled res })
          H448 (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
          (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAfter slotsAfter
          hout_bnd hb432 hb448 hb496 hb880
          (by simp only [statesRecvPhysNeed]; omega) (by simp only [statesRecvSlotsNeed]; omega)
          habLo_reclaim habHi_ack_reclaim hself_reclaim ?_)
      · refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_left _
                  (pure_sepConj_intro_left hmsg_bnd Entails.rfl))))))))))))))))))
        sep_cancel
      · simpa only [epilogueSliceBytes, Nat.zero_add] using
          ct2Sampled_pack_result m.Block outPtr _ _ _
            (word64OfBytesLE bs520 456) (word64OfBytesLE b480 0) res
            bs448 b432 b448 b496 b880 H448 hout_bnd hbs448_len' hb432 hb448 hb496 hb880 hrec_ct2

set_option maxHeartbeats 600000 in
private theorem arm_ekReceivedCt1Sampled_core {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay : SepProp)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hpay_split :
      msg.epoch = s.uc.epoch →
        ((∃ c, msg.payload = .ekCt1Ack c) ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R) ∨
        ((match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = false ∧
          ∃ tag : BitVec 8, tag ≠ 3#8 ∧ tag ≠ 4#8 ∧
            msgPay ⊢ ∃ₛ R : SepProp,
              ⌜ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢ msgPay⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R) ∨
        (∃ b : Bool, msg.payload = .ct1Ack b ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
              ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
              ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 0x3c0 ∗
          StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay) ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) } := by
  refine statesRecv_lift_local deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v0 v1 v2 v3 hab
  dsimp only
  rw [sepConj_assoc, AtomSep.sepConj_left_comm]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd,
    hself_nn, hself_al, hself_bnd, hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩ => ?_
  subst x0 x1 x2
  dsimp only [StatesOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (∃ₛ tail392, ⌜selfPtr.toNat + 928 ≤ 2 ^ 64 ∧ tail392.length = 392⌝ ∗
      ptsToU64 selfPtr .full 10#64 ∗
      ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
      ptsTo (selfPtr + 0x218#64) .full tail392) ∗ _) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun tail392 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, htail392⟩ => ?_
  dsimp only [ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
  have hopen520 := relocatable_chunkedEkRecvCt1Sampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 520) (by omega))
  dsimp only at hopen520
  have hnorm1 : selfPtr + 8#64 + 0x190#64 + 0x30#64 = selfPtr + 8#64 + 448#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hnorm2 : selfPtr + 8#64 + 0x190#64 + 0x48#64 = selfPtr + 8#64 + 472#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hnorm3 : selfPtr + 8#64 + 0x190#64 + 0x60#64 = selfPtr + 8#64 + 496#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hnorm1, hnorm2, hnorm3]
  sep_rw [hopen520]
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs520 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H520 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs520_len, h520_rec⟩ => ?_
  have hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x80) (by omega)) Entails.rfl))
    have h520p := h520_rec q (by omega)
    have hq1 : q + 0x190#64 + 0x30#64 = q + 448#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq2 : q + 0x190#64 + 0x48#64 = q + 472#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq3 : q + 0x190#64 + 0x60#64 = q + 496#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hq_ep : q + 0x190#64 + 0x78#64 = q + 520#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [hq1, hq2, hq3, hq_ep]; sep_rw [h520p]; sep_perm
  have hjt_slice :
      ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ⊢
      ptsTo (pl.atomAddr statesRecvJtAtom.id + 16#64) .discarded [0x37#8, 0x02#8] := by
    have hsub := ptsTo_discarded_subslice (pl.atomAddr statesRecvJtAtom.id)
      statesRecvJtAtom.bytes 16 2
      (by rw [statesRecvJtAtom_bytes_len]; omega)
      (by rw [statesRecvJtAtom_bytes_len]; omega)
    have heq : (statesRecvJtAtom.bytes.drop 16).take 2 = [0x37#8, 0x02#8] := by decide +kernel
    simpa only [heq] using hsub
  sep_rw [hjt_slice]
  sep_rw [ptsToUninit_split2 (ab 0) 8 4088 (by omega)]
  prog_alloca_split (ab 0 + 8#64) into [424, 8, 8, 8, 8, 2240, 16, 1088, 16, 272]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  fast_prog_enter
  prog_steps 7
  refine ProofLib.V4.Tactics.wpOps_assert_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ ?_
  · simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool, ProofLib.V4.evalCorePureOp,
      ProofLib.V4.evalCmpPred, ProofLib.V4.evalBinOp, ProofLib.V4.Val.decodeLE, BitVec.add_assoc]
    decide
  prog_steps_block
  have hself_join :
      (ptsToU64 selfPtr .full 10#64 ∗ ptsTo (selfPtr + 8#64) .full bs520) =
      ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) := by
    rw [ptsTo_append (by simp [hbs520_len])]
    have h8 : BitVec.ofNat 64 (leBytes64 10#64).length = 8#64 := by simp
    rw [h8]; simp only [ptsTo_leBytes64_eq_u64]
  sep_rw [hself_join]
  generalize hselfBs : (leBytes64 10#64 ++ bs520) = selfBs
  have hselfBs_len : selfBs.length = 528 := by rw [← hselfBs]; simp [hbs520_len]
  prog_materialize outPtr; intro outBs houtBs
  fast_prog_steps_block
  have htake_drop_520 : ∀ (k n : Nat), 8 ≤ k → k - 8 + n ≤ bs520.length →
      List.take n (List.drop k (leBytes64 10#64 ++ bs520)) = List.take n (List.drop (k - 8) bs520) := by
    intro k n hk hle
    rw [List.drop_append, AtomSep.Pure.leBytes64_length,
        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
  simp (discharger := omega) only [ProofLib.V4.MemW.bytes, ← hselfBs,
    htake_drop_520, val_decodeLE_w64_slice, val_decodeLE_w128_slice,
    Nat.reduceSub, ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
    ptsTo_leBytes64_eq_u64]
  have habLo_reclaim :
      (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢ |==> ptsToUninit (ab 0) 432 :=
    reclaim_ab_probe_432 ab
  have hself_reclaim :
      (ptsTo selfPtr .full (leBytes64 10#64 ++ bs520) ∗
        ptsToU64 (selfPtr + 528#64) .full s.uc.epoch ∗
        ptsTo (selfPtr + 536#64) .full tail392) ⊢ |==> ptsToUninit selfPtr 928 := by
    have h528 : (leBytes64 10#64 ++ bs520).length = 528 := by simp [hbs520_len]
    prog_alloca_reclaim
  have habHi_ignore_reclaim :
      (ptsToUninit (ab 0 + 928#64) 1776 ∗
        ptsTo (ab 0 + 2704#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
        ptsToUninit (ab 0 + 2720#64) 1088 ∗
        ptsTo (ab 0 + 3808#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
        ptsToUninit (ab 0 + 3824#64) 272) ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168 := by
    reclaim_from (ab 0), 928#64
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcond_eq :
        ((if BitVec.ule s.uc.epoch msg.epoch = true then
            if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
          else 4294967295#32) &&& 255#32 == 0#32) = true := by
      rw [heq]; simp [BitVec.ule]
    prog_branch_true by exact hcond_eq
    rcases hpay_split heq with ⟨⟨c, hpay_c⟩, hopen⟩ | ⟨hnot_ack, tag, hne3, hne4, hopen⟩ |
        ⟨b, hpay_b, hopen⟩
    · sep_rw [hopen]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun R => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hclose => ?_
      fast_prog_enter; prog_steps_block
      sep_rw [hclose]
      have hisAck : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true := by
        simp [hpay_c]
      exact Entails.trans (by sep_cancel)
        (ekRecv_finish_ack deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
          H520 physAvail slotsAvail bs520 tail392 outBs hout_bnd hmsg_bnd hnp hphys hslots hbs520_len
          houtBs hrec_ek habLo_reclaim hself_reclaim heq hisAck)
    · sep_rw [hopen]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun R => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hclose => ?_
      fast_prog_enter; prog_steps_block
      have hne3_bv : (BitVec.zeroExtend 32 tag == 3#32) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h; apply hne3
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_false by exact hne3_bv
      fast_prog_enter; prog_steps_block
      have hne4_bv : (BitVec.truncate 32 (BitVec.zeroExtend 64 tag) != 4#32) = true := by
        simp only [bne_iff_ne]
        intro h; apply hne4
        have h1 := congrArg BitVec.toNat h
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
      prog_branch_true by exact hne4_bv
      sep_rw [hclose]
      have hrecv_eq : States.recv K (.ekReceivedCt1Sampled s) msg =
          .ok { key := none, state := .ekReceivedCt1Sampled s } := by
        have hgt_f : ¬ (s.uc.epoch < msg.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases hpay : msg.payload with
        | ct1Ack b =>
          cases b
          · simp [States.recv,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
              hgt_f, hlt_f, hpay]
          · rw [hpay] at hnot_ack; exact Bool.noConfusion hnot_ack
        | ekCt1Ack _ => rw [hpay] at hnot_ack; exact Bool.noConfusion hnot_ack
        | none | hdr _ | ek _ | ct1 _ | ct2 _ =>
          simp [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
            hgt_f, hlt_f, hpay]
      exact Entails.trans (by sep_cancel)
        (ekRecv_finish_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
          H520 physAvail slotsAvail bs520 tail392 outBs hout_bnd hmsg_bnd hbs520_len houtBs hrec_ek
          habLo_reclaim habHi_ignore_reclaim hself_reclaim hrecv_eq)
    · sep_rw [hopen]
      rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun R => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hclose => ?_
      fast_prog_enter; prog_steps_block
      fast_prog_enter; prog_steps_block
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hclose ⊢
        fast_prog_enter; prog_steps_block
        sep_rw [hclose]
        have hrecv_eq : States.recv K (.ekReceivedCt1Sampled s) msg =
            .ok { key := none, state := .ekReceivedCt1Sampled s } := by
          have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
          have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
          simp [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
            hgt_f, hlt_f, hpay_b]
        exact Entails.trans (by sep_cancel)
          (ekRecv_finish_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
            H520 physAvail slotsAvail bs520 tail392 outBs hout_bnd hmsg_bnd hbs520_len houtBs hrec_ek
            habLo_reclaim habHi_ignore_reclaim hself_reclaim hrecv_eq)
      | true =>
        simp only [↓reduceIte] at hclose ⊢
        fast_prog_enter; prog_steps_block
        sep_rw [hclose]
        have hisAck : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true := by
          simp [hpay_b]
        exact Entails.trans (by sep_cancel)
          (ekRecv_finish_ack deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
            H520 physAvail slotsAvail bs520 tail392 outBs hout_bnd hmsg_bnd hnp hphys hslots hbs520_len
            houtBs hrec_ek habLo_reclaim hself_reclaim heq hisAck)
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      have hcond_ne :
          ((if BitVec.ule s.uc.epoch msg.epoch = true then
              if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
            else 4294967295#32) &&& 255#32 == 0#32) = false := by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      prog_branch_false by exact hcond_ne
      fast_prog_enter; prog_steps_block
      prog_branch_true by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = false := by simp [BitVec.ule]; omega
        simp [h1]
      have hrecv_eq : States.recv K (.ekReceivedCt1Sampled s) msg =
          .ok { key := none, state := .ekReceivedCt1Sampled s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, hgt_f, hlt]
      exact Entails.trans (by sep_cancel)
        (ekRecv_finish_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
          H520 physAvail slotsAvail bs520 tail392 outBs hout_bnd hmsg_bnd hbs520_len houtBs hrec_ek
          habLo_reclaim habHi_ignore_reclaim hself_reclaim hrecv_eq)
    · have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hgt_n : s.uc.epoch.toNat < msg.epoch.toNat := by simpa [GT.gt, BitVec.lt_def] using hgt
      have hcond_ne :
          ((if BitVec.ule s.uc.epoch msg.epoch = true then
              if BitVec.ule msg.epoch s.uc.epoch = true then 0#32 else 1#32
            else 4294967295#32) &&& 255#32 == 0#32) = false := by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      prog_branch_false by exact hcond_ne
      fast_prog_enter; prog_steps_block
      prog_branch_false by
        have h1 : BitVec.ule s.uc.epoch msg.epoch = true := by simp [BitVec.ule]; omega
        have h2 : BitVec.ule msg.epoch s.uc.epoch = false := by simp [BitVec.ule]; omega
        simp [h1, h2]
      have hrecv_err : States.recv K (.ekReceivedCt1Sampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, hgt]
      rw [hrecv_err]
      sep_rw [← hself_join]
      have hpack_self := hrec_ek (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      sep_rw [hpack_self]
      sep_rw [ptsTo_split_out960_err outPtr outBs houtBs]
      have htake8_len : (outBs.take 8).length = 8 := by simp [houtBs]
      have htake1_len : ((outBs.drop 8).take 1).length = 1 := by simp [houtBs]
      have htake16_len : ((outBs.drop 16).take 8).length = 8 := by simp [houtBs]
      have hpad7 : ((outBs.drop 9).take 7).length = 7 := by simp [houtBs]
      have hpad8 : ((outBs.drop 24).take 8).length = 8 := by simp [houtBs]
      have htail928 : (outBs.drop 32).length = 928 := by simp [houtBs]
      fast_prog_enter
      prog_steps_block
      apply wpOps_call_dropGlue
        (Own := ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s)
        (selfPtr + 8#64) 528 physAvail slotsAvail deps.dropEkRecvCt1SampledSN
      · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
      · exact add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)
      · rfl
      · sep_frame; exact Entails.rfl
      · intro physAfter hpa
        prog_steps_block
        dsimp only [statesRecvIrPost, statesRecvTailPost, RecvPostOut,
          ProofLib.V4.envGetList, ProofLib.V4.envGet]
        simp only [ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w8,
          ptsTo_leBytes64_eq_u64]
        sep_rw [ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id + 16#64) [0x37#8, 0x02#8]]
        have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
          ((outBs.drop 9).take 7) ((outBs.drop 24).take 8) (outBs.drop 32)
          hout_bnd hpad7 hpad8 htail928
        sep_rw [herr]
        have hself_err :
            (ptsToU64 selfPtr .full 10#64 ∗ ptsToUninit (selfPtr + 8#64) 528 ∗
              ptsTo (selfPtr + 536#64) .full tail392) ⊢ |==> ptsToUninit selfPtr 928 :=
          reclaim_self_after_drop selfPtr 10#64 528 392 tail392 htail392 rfl
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 selfPtr .full 10#64 ∗ ptsToUninit (selfPtr + 8#64) 528 ∗
            ptsTo (selfPtr + 536#64) .full tail392) ∗ _) ?_
        refine AtomSep.goal_bupd_trans _ _ _
          (Entails.trans (sepConj_mono_left _ hself_err) (AtomSep.bupd_frame_r _ _)) ?_
        prog_alloca_reclaim
        refine Entails.trans ?_ (sepExists_intro _ physAfter)
        refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
        refine pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (pure_sepConj_intro_left hmsg_bnd Entails.rfl))))
        sep_cancel

/-- Arm 8 (`EkReceivedCt1Sampled`): `States::recv` on `MessageOwn` when `msg.payload ≠ .ct1Ack b`. -/
theorem arm_ekReceivedCt1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s))
    (hno_ack : ∀ b, msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        (.ekReceivedCt1Sampled s) msg (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s msg (MessagePayloadOwn msgPtr dqMsg msg.payload) physAvail slotsAvail hctx hpl ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) ?_ ?_ hcore
    · intro rb; dsimp only [statesRecvSpec]; rw [messageOwn_eq_split]; exact Entails.rfl
    · intro _ _; dsimp only [statesRecvSpec, RecvPostOut]; rw [messageOwn_eq_split]; exact Entails.rfl
  · intro _
    have hchunk : ∀ (t : BitVec 8) (c : CryptoVerification.LibsignalSpqrV1.Chunk),
        (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        ∃ₛ R : SepProp,
          ⌜ptsToU8 (msgPtr + 8#64) dqMsg t ∗ R ⊢
            (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
              LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
              ptsTo (msgPtr + 0x2c#64) dqMsg p1)⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ R := fun t c => by
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _
        (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    cases hp : msg.payload with
    | ekCt1Ack c => left; exact ⟨⟨c, rfl⟩, hchunk 3#8 c⟩
    | ct1Ack b => exact False.elim (hno_ack b hp)
    | none =>
      right; left; refine ⟨rfl, 0#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun pad => ?_
      refine Entails.trans ?_
        (sepExists_intro _ (⌜pad.length = 39⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg pad))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      exact Entails.trans (by sep_perm) (sepExists_intro _ pad)
    | hdr c => right; left; exact ⟨rfl, 1#8, by decide, by decide, hchunk 1#8 c⟩
    | ek c => right; left; exact ⟨rfl, 2#8, by decide, by decide, hchunk 2#8 c⟩
    | ct1 c => right; left; exact ⟨rfl, 5#8, by decide, by decide, hchunk 5#8 c⟩
    | ct2 c => right; left; exact ⟨rfl, 6#8, by decide, by decide, hchunk 6#8 c⟩

/-- Arm 8 (`EkReceivedCt1Sampled`) on `SplitCt1AckMsgOwn` (`.ct1Ack b` with single-byte flag). -/
theorem arm_ekReceivedCt1Sampled_ct1Ack_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s)) :
    ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 →
      statesRecvStackNeed deps contracts ≤ cap →
      Reaches onExit (pl.atomAddr statesRecvAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b }).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b })
            (SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s { epoch := ep, payload := .ct1Ack b }
    (⌜tail38.length = 38⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
      ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x0a#64) dqMsg tail38)
    physAvail slotsAvail hctx hpl ?_
  · intro rb cap hsp hneed
    have hfr := Reaches.frame (R := ctx) (hcore rb cap hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfr)
    · refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      dsimp only [SplitCt1AckMsgOwn]; sep_perm
    · intro _
      dsimp only [SplitCt1AckMsgOwn]
      rw [sepConj_assoc]
      refine sepConj_mono_right _ ?_
      rw [AtomSep.sepExists_sepConj_left]
      exact sepExists_mono fun _ => by sep_perm
  · intro _
    right; right
    refine ⟨b, rfl, ?_⟩
    refine Entails.trans ?_
      (sepExists_intro _ (⌜tail38.length = 38⌝ ∗ ptsTo (msgPtr + 0x0a#64) dqMsg tail38))
    exact pure_sepConj_intro_left (by sep_perm) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2
