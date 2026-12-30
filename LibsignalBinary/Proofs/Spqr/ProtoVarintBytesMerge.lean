/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
import ProofLib.Arm64.V5
import GeneratedLean.VDec.SpqrV5BytesMergeDecomp
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintDec
import LibsignalBinary.Proofs.Common.FastSep

/-!
# SPQR v1.6.0 `prost::encoding::bytes::merge` Contract (`ProtoVarintBytesMerge`)

Clean-room ProofLib V5 (`v0.92.0`) verification of `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`
(`rINvNtNtCslxaXlBbp2xk_5prost8encoding5bytes5mergeINtNtCshlmZ2E5RoO1_5alloc3vec3VechEQRShECs9vWyNfiRYgx_4spqrAtom`)
via `GeneratedLean.VDec.SpqrV5BytesMergeDecomp` (`Tier 0 MidProg`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit StackBelow Reaches
  sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open ProofLib.V4 (
  Val Op Term V4Block V4Fn V4CallSpec AllocaId CallConv CallConvTable CallConvId SymId
  wpOps wpTerm wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomBlockHint Arm64AtomCalleeDesc Arm64IndCallDesc
  FrameChunksAbLayout AtomLiveVeneersLoaded isLiveAtomOffset arm64V4Arch allocaRes
  aapcs64CallConv aapcs64Sret
  checkArm64Atom fnUsesTlsBase
  atomLiveVeneersLoaded_of_relocs
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  Arm64AbiLowerSoundTermNoTpidrWith
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidFn wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCall arm64ExtSound_withCall_abiCallOk_gpr
  arm64ExtSound_withCallFam arm64ExtSound_withCallFam_abiCallOk_gpr arm64ExtSound_withCallFam_sret
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr
  mkV4SretSpec aapcs64GprVals matchGprList
  ptsToU64_to_uninit
)
open GeneratedLean.VDec.SpqrV5BytesMergeDecomp (
  spqrBytesMerge_cc spqrBytesMerge_ccTable spqrBytesMerge_hints spqrBytesMerge_l1
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec
  rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req rawVecGrowCapGen_pos
  rawVecGrowCapGen_le_of_bounds doReserveFreshSpec doReserveGrowSpec
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType decodeVarint mergeBytes
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec reclaim_vec_prefix_gen)
open LibsignalBinary.Proofs.Wire.Prost (ProstDecodeErrorInnerOwn prostDecodeErrorFromSpec)
open LibsignalBinary.Proofs.Spqr.Defs (
  extProstDecodeErrorFromSym extBytesFromVecSym SpqrByteVecOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstKindNonOwning ProstDecodeErrOwn
  prostDecodeVarintSpec prostBytesMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  decodeVarintAtom bytesMergeAtom bytesMergeOffs veneersNone ProtoEncodePlacement ProtoVarintCodeCtx
  veneer_none_of_all prostDecodeErrOwn_of_inner_zero ptsTo_append_at
  reserveStepPhys mallocPhysCost_le_reserveStepPhys mallocSlotsCost_le_32
  reallocPhysCost_le_reserveStepPhys reallocSlotsCost_le_36
  SpqrBytesFromVecDeps spqrBytesFromVecEmptySpec spqrBytesFromVecEvenSpec spqrBytesDropEmptySpec
)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom reaches_pure_4th)
open LibsignalBinary.Proofs.Spqr.ProtoVarintEncBase (spqrVecU8ReserveSpec spqr_vec_u8_reserve_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDecBase (
  prostKindNonOwning_of_word ptsToU64_pair_eq decodeVarintAux_ok_drop
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintDec (prost_decode_varint_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMergeBase (
  ctx_code_bytes_merge mergeBytes_of_wt_ne mergeBytes_of_decode_err
  mergeBytes_of_underflow mergeBytes_of_ok wmask_ff_eq_two_iff
  BytesFromVecCodeDeps BytesFromVecCodeDepsU
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  MaybeZeroCapByteVecOwn maybeZeroCapByteVec_to_spqrByteVecOwn maybeZeroCapByteVec_open
  SpqrBytesFromVecDepsU spqrVecU8ReserveUnifiedSpec spqrBytesDropEvenUnifiedSpec
  prostBytesMergeUnifiedSpec
)

/-! ## 1. Pure Helpers & Dead-Block Certificate Transfer -/

private theorem drop_offset_of_decodeVarint_ok {bs rest : List (BitVec 8)} {len : BitVec 64}
    (hok : decodeVarint bs = .ok (len, rest)) :
    bs.length - rest.length ≤ bs.length ∧ rest = bs.drop (bs.length - rest.length) := by
  dsimp only [decodeVarint] at hok
  obtain ⟨k, _, hk_le, hrest_eq⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hok
  have hr_len : rest.length = bs.length - k := by rw [hrest_eq, List.length_drop]
  have hk_eq : bs.length - rest.length = k := by omega
  rw [hk_eq]
  exact ⟨hk_le, hrest_eq⟩

private theorem reserve_empty_tail_eq (block : BitVec 64 → Nat → SepProp)
    (oldPtr : BitVec 64) (oldCap : Nat) :
    (if oldCap = 0 then emp
     else ptsTo oldPtr .full [] ∗
       (ptsToUninit (oldPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
         (oldCap - ([] : List (BitVec 8)).length) ∗ block oldPtr oldCap)) =
    (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
  split
  · rfl
  · simp [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]

private def deadMergeOffs : List Nat :=
  [0xa0, 0x138, 0x284, 0x290, 0x2c8, 0x2f4, 0x314, 0x348, 0x354, 0x360, 0x36c, 0x378, 0x384]

private def markDeadHint (offs : List Nat) (bh : Arm64AtomBlockHint) : Arm64AtomBlockHint :=
  if offs.contains bh.off then { bh with dead := true } else bh

private def markDeadBlk (offs : List Nat) (bh : Arm64AtomBlockHint) (blk : V4Block) : V4Block :=
  if offs.contains bh.off then { params := blk.params, ops := [], term := .unreachable } else blk

private def spqrBytesMergeLive_hints : Arm64AtomHints :=
  { spqrBytesMerge_hints with blocks := spqrBytesMerge_hints.blocks.map (markDeadHint deadMergeOffs) }

private def spqrBytesMergeLive_l1 : V4Fn :=
  { spqrBytesMerge_l1 with
    blocks := (spqrBytesMerge_hints.blocks.zip spqrBytesMerge_l1.blocks).map
      (fun p => markDeadBlk deadMergeOffs p.1 p.2) }

private def spqrBytesMergeLive_l2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased spqrBytesMergeLive_l1 ProofLib.V4.L2.L2Hints.default

private theorem spqrBytesMergeLive_atom_ok :
    checkArm64Atom bytesMergeAtom spqrBytesMerge_ccTable
      spqrBytesMergeLive_hints spqrBytesMergeLive_l1 = true := by
  decide +kernel

private theorem spqrBytesMergeLive_no_tls :
    fnUsesTlsBase spqrBytesMergeLive_l1 = false := by
  decide +kernel

private theorem liveVeneers_relocs_covered :
    bytesMergeAtom.relocs.all (fun r =>
      if r.kind == .call26 || r.kind == .jump26 then
        if spqrBytesMergeLive_hints.blocks.any (fun b =>
            !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) then
          bytesMergeOffs.contains r.offset
        else true
      else true) = true := by
  decide +kernel

private theorem liveVeneers_of_veneersNone {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true) :
    ctx ⊢ AtomLiveVeneersLoaded bytesMergeAtom spqrBytesMergeLive_hints pl := by
  have hEmp : emp ⊢ AtomLiveVeneersLoaded bytesMergeAtom spqrBytesMergeLive_hints pl :=
    atomLiveVeneersLoaded_of_relocs fun r hMem hKind hLive => by
      have hall := List.all_eq_true.mp liveVeneers_relocs_covered r hMem
      have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
        rcases hKind with h | h <;> simp [h]
      rcases hLive with ⟨b, hbMem, hbDead, hlo, hhi⟩
      have hany : (spqrBytesMergeLive_hints.blocks.any (fun b =>
          !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true :=
        List.any_eq_true.mpr ⟨b, hbMem, by simp [hbDead, hlo, hhi]⟩
      simp only [hk, hany, ↓reduceIte] at hall
      exact veneer_none_of_all hven (List.contains_iff_mem.mp hall)
  exact Entails.trans (Entails.of_eq (AtomSep.sepConj_emp ctx).symm)
    (Entails.trans (sepConj_mono_right ctx hEmp) (AtomSep.sepConj_elim_right ctx _))

/-! ## 2. V5 External Environment & Unified `bytes::merge` Proof -/

private def bytesMergeSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 100 => pl.atomAddr bytesMergeAtom.id
  | 0 => pl.atomAddr decodeVarintAtom.id
  | 1 => pl.symAddr extProstDecodeErrorFromSym
  | 3 => pl.symAddr rustNoAllocShimSym
  | 4 => pl.symAddr rustAllocSym
  | 6 => pl.symAddr "memcpy"
  | 8 => pl.symAddr extBytesFromVecSym
  | 10 => pl.atomAddr spqrDoReserveAtom.id
  | s =>
      match spqrBytesMerge_hints.callees.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none =>
          match spqrBytesMerge_hints.syms.find? (fun d => d.sym == s) with
          | some d => pl.resolveTarget d.target d.addend
          | none => 0#64

private noncomputable def bytesMergeStackOf
    (canErr : Prop) (fromStackNeed decStackNeed allocStackNeed resStackNeed subStack : Nat) :
    SymId → Nat
  | 100 => 224 + subStack
  | 0 => decStackNeed
  | 1 => @ite _ canErr (Classical.propDecidable canErr) (32 + allocStackNeed) 0
  | 3 => 0
  | 4 => allocStackNeed
  | 6 => 0
  | 8 => fromStackNeed
  | 10 => resStackNeed
  | _ => 0

private def bytesMergeProg : MidProg :=
  MidProg.add MidProg.empty 100
    { fn := spqrBytesMergeLive_l2
      cc := 0
      abPred := FrameChunksAbLayout spqrBytesMergeLive_hints.frameSize spqrBytesMergeLive_hints.chunks }

/-- Post-reserve positive-length tail of `prost::encoding::bytes::merge` starting at block 33
(`memcpy` into `vecPtr` buffer, store `len`, reclaim temp `Vec`, indirect `Bytes` drop, `ret 0`). -/
private theorem bytes_merge_pos_blk33 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeRefund : Nat → Nat)
    (vtEven fnDropEven : BitVec 64)
    (vecPtr tmpPtr len tag curPtr : BitVec 64)
    (payload : List (BitVec 8))
    (curCap curPa curSa physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (curBuf curFrame : SepProp)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hCall_memcpy : ext.calls 6 7 (mkV4GprSpec 7 3 1
      (fun
        | [x0, x1, x2] => ⌜payload.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 x2.toNat ∗ ptsTo x1 .full payload
        | _ => ⌜False⌝)
      (fun
        | [x0, x1, _], [r0] => ptsTo x0 .full payload ∗ ptsTo x1 .full payload ∗ ⌜r0 = x0⌝
        | _, _ => ⌜False⌝)))
    (hInd_even : ∀ (bp : BitVec 64) (cap pa sa : Nat), ext.callsInd fnDropEven 9 (mkV4GprSpec 9 3 0
      (fun
        | [x0, x1, x2] => ⌜x0 = (bp ||| 1#64) ∧ x1 = bp + BitVec.ofNat 64 cap ∧ x2 = 0#64 ∧
            bp.getLsbD 0 = false ∧ bp ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToUninit bp cap ∗ block bp cap ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa + freeRefund cap) sa)))
    (hCurBuf : curBuf ⊢ |==> (ptsToUninit curPtr curCap ∗ block curPtr curCap))
    (hVecBnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hCurGe : len.toNat ≤ curCap)
    (hCurLt63 : curCap < 2 ^ 63)
    (hCurNe0 : curPtr ≠ 0#64)
    (hCurBnd : curPtr.toNat + curCap ≤ 2 ^ 64)
    (hTmpNe0 : tmpPtr ≠ 0#64)
    (hTmpEven : tmpPtr.getLsbD 0 = false)
    (hTmpBnd : tmpPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hlen0 : len ≠ 0#64)
    (hLenPos : 1 ≤ len.toNat)
    (hLenLt63 : len.toNat < 2 ^ 63)
    (hPayloadLen : payload.length = len.toNat)
    (hTagUshr5 : tag >>> 5 = 0#64)
    (hCurPa : physAvail - physNeed ≤ curPa)
    (hCurSa : slotsAvail - slotsNeed ≤ curSa)
    (retPost : List Val → SepProp)
    (hRetPost :
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full payload ∗ curFrame ∗ heap physAfter slotsAfter) ⊢
      retPost [Val.int .w64 0#64]) :
    (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 56 ∗
      ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
      ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
      ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
      ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
      ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
      ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
      ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
      ptsToU64 (vecPtr + 8#64) .full curPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      curBuf ∗ ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗
      heap curPa curSa ∗ curFrame) ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch ProofLib.V4.LeakModel.erased bytesMergeProg ext {} fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext {} spqrBytesMergeLive_l2 ab
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun o _ => onExit o) 33
      [Val.int .w64 vecPtr, Val.int .w64 (len - tag >>> 5), Val.int .w64 vtEven,
        Val.int .w64 (tmpPtr ||| 1#64), Val.int .w64 (tmpPtr + tag >>> 5), Val.int .w64 0#64] := by
  prog_enter; prog_steps_block  -- blk 33
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by rw [hTagUshr5, BitVec.sub_zero]; simp [beq_iff_eq, hlen0])).symm)
  prog_enter; prog_steps_block  -- blk 34 up to Op.call 6 7 (memcpy #2)
  -- Reclaim curBuf into ptsToUninit curPtr curCap ∗ block curPtr curCap
  refine Entails.trans (by sep_perm :
    _ ⊢ curBuf ∗
        (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
          ptsToUninit (ab 0) 56 ∗
          ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
          ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
          ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
          ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
          ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
          ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
          ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
          ptsToU64 (vecPtr + 8#64) .full curPtr ∗
          ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
          ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗
          heap curPa curSa ∗ curFrame)) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ hCurBuf) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono ?_)
    (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
  -- Split ptsToUninit curPtr curCap into len prefix + (curCap - len) tail
  have hSplitCur :
      (ptsToUninit curPtr curCap ∗ block curPtr curCap) ⊢
      (ptsToUninit curPtr len.toNat ∗
       ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗
       block curPtr curCap) := by
    have hUn : ptsToUninit curPtr curCap =
        (ptsToUninit curPtr len.toNat ∗ ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat)) := by
      have hEq : curCap = len.toNat + (curCap - len.toNat) := by omega
      conv_lhs => rw [hEq]
      exact AtomSep.ptsToUninit_split curPtr len.toNat (curCap - len.toNat) (by omega)
    rw [hUn]; sep_perm
  refine Entails.trans (AtomSep.sepConj_mono_left _ hSplitCur) ?_
  -- Call memcpy #2
  prog_ext_call hCall_memcpy with
    (ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗ block curPtr curCap ∗
      ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 56 ∗
      ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
      ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
      ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
      ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
      ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
      ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
      ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
      ptsToU64 (vecPtr + 8#64) .full curPtr ∗
      ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
      block tmpPtr len.toNat ∗ heap curPa curSa ∗ curFrame)
  · dsimp only [mkV4GprSpec, matchGprList]
    rw [hTagUshr5, BitVec.add_zero, BitVec.sub_zero]
    refine Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨hPayloadLen, by omega, hTmpBnd⟩ (Entails.refl _)))
  · intro rets
    dsimp only [mkV4GprSpec, matchGprList]
    cases (show (∃ mcRet2 : BitVec 64, rets = [Val.int .w64 mcRet2]) ∨
        (matchGprList 1 rets fun rs =>
          match [curPtr, tmpPtr + tag >>> 5, len - tag >>> 5], rs with
          | [x0, x1, _], [r0] => ptsTo x0 .full payload ∗ ptsTo x1 .full payload ∗ ⌜r0 = x0⌝
          | _, _ => ⌜False⌝) = ⌜False⌝ by
      cases rets with
      | nil => right; rfl
      | cons r0 restR =>
        cases r0 with
        | v128 _ | bool _ => right; rfl
        | int w mcRet2 =>
          cases w with
          | w8 | w16 | w32 => right; rfl
          | w64 =>
            cases restR with
            | cons _ _ => right; rfl
            | nil => left; exact ⟨mcRet2, rfl⟩) with
    | inr hFalse =>
        rw [hFalse]; exact AtomSep.pure_sepConj_elim_left False.elim
    | inl h =>
        rcases h with ⟨mcRet2, rfl⟩
        dsimp only [matchGprList]
        prog_steps_block  -- store len @ vecPtr+16, Term.br 35
        -- Project ctx → persistent vtEven + 32 slot before entering block 35
        refine Entails.trans (by sep_perm :
          _ ⊢ ctx ∗
              (ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) ∗
               ptsTo curPtr .full payload ∗ ptsTo (tmpPtr + tag >>> 5) .full payload ∗ ⌜mcRet2 = curPtr⌝ ∗
               ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗ block curPtr curCap ∗
               ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
               ptsToUninit (ab 0) 56 ∗
               ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
               ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
               ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
               ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
               ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
               ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
               ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
               ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
               ptsToU64 (vecPtr + 8#64) .full curPtr ∗
               block tmpPtr len.toNat ∗ heap curPa curSa ∗ curFrame)) ?_
        refine Entails.trans (AtomSep.sepConj_mono_left _ hvt_even) ?_
        prog_enter; prog_steps_block  -- blk 35 up to Op.callInd 7 9 (dropEven)
        -- Reclaim ptsTo (tmpPtr + tag >>> 5) .full payload into ptsToUninit tmpPtr len.toNat
        have hReclaimTmp :
            ptsTo (tmpPtr + tag >>> 5) .full payload ⊢ |==> ptsToUninit tmpPtr len.toNat := by
          rw [hTagUshr5, BitVec.add_zero, ← hPayloadLen]
          exact AtomSep.IPM.ptsTo_to_uninit tmpPtr payload
        refine Entails.trans (by sep_perm :
          _ ⊢ ptsTo (tmpPtr + tag >>> 5) .full payload ∗
              (ptsToU64 (vtEven + 32#64) .discarded fnDropEven ∗
               ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) ∗
               ptsTo curPtr .full payload ∗ ⌜mcRet2 = curPtr⌝ ∗
               ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗ block curPtr curCap ∗
               ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
               ptsToUninit (ab 0) 56 ∗
               ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
               ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
               ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
               ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
               ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
               ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
               ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
               ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
               ptsToU64 (vecPtr + 8#64) .full curPtr ∗
               block tmpPtr len.toNat ∗ heap curPa curSa ∗ curFrame)) ?_
        refine Entails.trans (AtomSep.sepConj_mono_left _ hReclaimTmp) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
        refine Entails.trans (AtomSep.bupd_mono ?_)
          (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCallInd _ _ _ _ _ _ _ _ _ _ _).elim_bupd
        -- Call dropEven indirectly
        prog_ind_call (hInd_even tmpPtr len.toNat curPa curSa) with
          (ptsToU64 (vtEven + 32#64) .discarded fnDropEven ∗
           ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) ∗
           ptsTo curPtr .full payload ∗ ⌜mcRet2 = curPtr⌝ ∗
           ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗ block curPtr curCap ∗
           ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
           ptsToUninit (ab 0) 56 ∗
           ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
           ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
           ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
           ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
           ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
           ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
           ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
           ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
           ptsToU64 (vecPtr + 8#64) .full curPtr ∗ curFrame)
        · dsimp only [mkV4GprSpec, matchGprList]
          refine Entails.trans (by sep_perm)
            (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)))
          refine ⟨rfl, ?_, rfl, hTmpEven, hTmpNe0, hLenPos, hLenLt63, hTmpBnd⟩
          rw [hTagUshr5, BitVec.add_zero, BitVec.sub_zero, BitVec.ofNat_toNat]
          rfl
        · intro retsDrop
          dsimp only [mkV4GprSpec, matchGprList]
          cases retsDrop with
          | cons _ _ =>
              exact Entails.trans (AtomSep.sepConj_mono_left _ (Entails.refl _))
                (AtomSep.pure_sepConj_elim_left False.elim)
          | nil =>
              dsimp only [matchGprList, List.reverse_nil, List.nil_append]
              prog_steps_block  -- Term.ret [0#64]
              prog_reclaim
              have hPackVec :
                  (ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
                   ptsToU64 (vecPtr + 8#64) .full curPtr ∗
                   ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) ∗
                   ptsTo curPtr .full payload ∗
                   ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗
                   block curPtr curCap) ⊢
                  SpqrByteVecOwn block vecPtr .full payload := by
                have hLenEq : (len - tag >>> 5) = BitVec.ofNat 64 payload.length := by
                  rw [hTagUshr5, BitVec.sub_zero, hPayloadLen, BitVec.ofNat_toNat]
                  rfl
                have hSlot16 :
                    ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) =
                    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 payload.length) := by
                  rw [hLenEq]; rfl
                rw [hSlot16, ← hPayloadLen]
                dsimp only [SpqrByteVecOwn]
                refine Entails.trans ?_ (AtomSep.sepExists_intro _ curCap)
                refine Entails.trans ?_ (AtomSep.sepExists_intro _ curPtr)
                have hCurNeZero : curCap ≠ 0 := by omega
                simp only [hCurNeZero, ↓reduceIte]
                refine AtomSep.pure_sepConj_intro_left ⟨hVecBnd, by omega, hCurLt63, hCurNe0, hCurBnd⟩ ?_
                sep_perm
              refine Entails.trans ?_ hRetPost
              refine Entails.trans ?_ (AtomSep.sepExists_intro _ (curPa + freeRefund len.toNat))
              refine Entails.trans ?_ (AtomSep.sepExists_intro _ curSa)
              refine Entails.trans (by sep_perm :
                _ ⊢ (ptsToU64 vecPtr .full (BitVec.ofNat 64 curCap) ∗
                     ptsToU64 (vecPtr + 8#64) .full curPtr ∗
                     ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (len - tag >>> 5))) ∗
                     ptsTo curPtr .full payload ∗
                     ptsToUninit (curPtr + BitVec.ofNat 64 len.toNat) (curCap - len.toNat) ∗
                     block curPtr curCap) ∗
                    (curFrame ∗ heap (curPa + freeRefund len.toNat) curSa) ∗
                    (ptsToU64 (vtEven + 32#64) .discarded fnDropEven ∗ ⌜mcRet2 = curPtr⌝)) ?_
              refine Entails.trans (AtomSep.sepConj_mono hPackVec (AtomSep.sepConj_elim_left _ _)) ?_
              exact AtomSep.pure_sepConj_intro_left ⟨by omega, hCurSa⟩ (by sep_perm)

/-- Post-copy positive-length continuation of `prost::encoding::bytes::merge` starting at block 25
(`Bytes::from<Vec<u8>>` even, optional `RawVec::reserve`, `memcpy` into `vecPtr`, drop `Bytes`). -/
private theorem bytes_merge_pos_blk25 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocPhys allocSlots freeRefund : Nat → Nat)
    (vtEven fnDropEven : BitVec 64)
    (vecPtr tmpPtr len lenSum tag oldPtr : BitVec 64)
    (dummyVal : Val)
    (oldBs payload : List (BitVec 8))
    (oldCap physAvail slotsAvail resPhys resSlots physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (curFrame : SepProp)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hCall_memcpy : ext.calls 6 7 (mkV4GprSpec 7 3 1
      (fun
        | [x0, x1, x2] => ⌜payload.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 x2.toNat ∗ ptsTo x1 .full payload
        | _ => ⌜False⌝)
      (fun
        | [x0, x1, _], [r0] => ptsTo x0 .full payload ∗ ptsTo x1 .full payload ∗ ⌜r0 = x0⌝
        | _, _ => ⌜False⌝)))
    (hCall_fromEven : ∀ x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64, ext.calls 8 8 (mkV4SretSpec 8 1
      (fun sret => fun
        | [x0] => ⌜x0 = x.1 ∧ sret = x.2.2.1 ∧ x.2.2.2 ≠ 0#64 ∧ x.2.1.getLsbD 0 = false ∧
            x.1.toNat + 24 ≤ 2 ^ 64 ∧ x.2.2.1.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToU64 x.1 .full x.2.2.2 ∗ ptsToU64 (x.1 + 8#64) .full x.2.1 ∗
            ptsToU64 (x.1 + 16#64) .full x.2.2.2 ∗ ptsToUninit x.2.2.1 32
        | _ => ⌜False⌝)
      (fun _ => fun
        | [_] => ptsToU64 x.1 .full x.2.2.2 ∗ ptsToU64 (x.1 + 8#64) .full x.2.1 ∗
            ptsToU64 (x.1 + 16#64) .full x.2.2.2 ∗ ptsToU64 x.2.2.1 .full vtEven ∗
            ptsToU64 (x.2.2.1 + 8#64) .full x.2.1 ∗ ptsToU64 (x.2.2.1 + 16#64) .full x.2.2.2 ∗
            ptsToU64 (x.2.2.1 + 24#64) .full (x.2.1 ||| 1#64)
        | _ => ⌜False⌝)))
    (hCall_res : oldCap < len.toNat → ext.calls 10 10 (mkV4GprSpec 10 5 0
      (fun
        | [x0, x1, x2, x3, x4] =>
            ⌜x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧ x2 = BitVec.ofNat 64 len.toNat ∧
              x3 = 1#64 ∧ x4 = 1#64 ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ oldCap < len.toNat ∧
              resPhys ≤ physAvail - allocPhys len.toNat ∧ resSlots ≤ slotsAvail - allocSlots len.toNat⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
            heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
        | _ => ⌜False⌝)
      (fun
        | [_, _, _, _, _], [] =>
            ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
              ⌜len.toNat ≤ newCap ∧ newCap < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64 ∧
                (physAvail - allocPhys len.toNat) - resPhys ≤ pa' ∧
                (slotsAvail - allocSlots len.toNat) - resSlots ≤ sa'⌝ ∗
              ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
              ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap pa' sa'
        | _, _ => ⌜False⌝)))
    (hInd_even : ∀ (bp : BitVec 64) (cap pa sa : Nat), ext.callsInd fnDropEven 9 (mkV4GprSpec 9 3 0
      (fun
        | [x0, x1, x2] => ⌜x0 = (bp ||| 1#64) ∧ x1 = bp + BitVec.ofNat 64 cap ∧ x2 = 0#64 ∧
            bp.getLsbD 0 = false ∧ bp ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToUninit bp cap ∗ block bp cap ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa + freeRefund cap) sa)))
    (hAbBnd : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hVecBnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hOldLenLe : oldBs.length ≤ oldCap)
    (hOldCapLt : oldCap < 2 ^ 63)
    (hOldPtrNe0 : oldPtr ≠ 0#64)
    (hOldBufBnd : oldPtr.toNat + oldCap ≤ 2 ^ 64)
    (hTmpNe0 : tmpPtr ≠ 0#64)
    (hTmpEven : tmpPtr.getLsbD 0 = false)
    (hTmpBnd : tmpPtr.toNat + len.toNat ≤ 2 ^ 64)
    (hlen0 : len ≠ 0#64)
    (hLenSum : lenSum = len)
    (hLenPos : 1 ≤ len.toNat)
    (hLenLt63 : len.toNat < 2 ^ 63)
    (hPayloadLen : payload.length = len.toNat)
    (hTagAnd1 : tag &&& 1#64 = 1#64)
    (hTagUshr5 : tag >>> 5 = 0#64)
    (hphys_le : physNeed ≤ physAvail)
    (hslots_le : slotsNeed ≤ slotsAvail)
    (hAllocResPhys : allocPhys len.toNat + resPhys ≤ physNeed)
    (hAllocResSlots : allocSlots len.toNat + resSlots ≤ slotsNeed)
    (retPost : List Val → SepProp)
    (hRetPost :
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full payload ∗ curFrame ∗ heap physAfter slotsAfter) ⊢
      retPost [Val.int .w64 0#64]) :
    (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 56 ∗
      ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
      ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
      ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 32 ∗
      ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full oldBs ∗
         ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
         block oldPtr oldCap) ∗
      ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗
      heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat) ∗
      curFrame) ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch ProofLib.V4.LeakModel.erased bytesMergeProg ext {} fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext {} spqrBytesMergeLive_l2 ab
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun o _ => onExit o) 25
      [Val.int .w64 len, dummyVal, Val.int .w64 (ab 0 + 160#64), Val.int .w64 vecPtr,
        Val.int .w64 lenSum, Val.int .w64 tag, Val.int .w64 tmpPtr] := by
  subst lenSum
  have hOvf0 : ∀ x : BitVec 64,
      ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 0#64 x = false := by
    intro x
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.zero_add, decide_eq_false_iff_not]
    have := x.isLt; omega
  prog_enter; prog_steps_block  -- blk 25
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_left (by rw [hTagAnd1]; decide)).symm)
  prog_enter; prog_steps_block  -- blk 27
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by rw [hTagUshr5, hOvf0]; decide)).symm)
  prog_enter; prog_steps_block  -- blk 28
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by rw [hTagUshr5, hOvf0]; decide)).symm)
  prog_enter; prog_steps_block  -- blk 29 up to Op.call 8 8 (Bytes::from<Vec<u8>> even)
  have h96 : (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 := by rw [BitVec.add_assoc]; rfl
  have h104 : (ab 0 + 88#64) + 16#64 = ab 0 + 104#64 := by rw [BitVec.add_assoc]; rfl
  have hFix3 :
      ((ptsTo (ab 0 + 96#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (tmpPtr - tag >>> 5))) ∗
        ptsTo (ab 0 + 88#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (tag >>> 5 + len)))) ∗
       ptsTo (ab 0 + 104#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (tag >>> 5 + len)))) ⊢
      (ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 ((ab 0 + 88#64) + 8#64) .full tmpPtr ∗
       ptsToU64 ((ab 0 + 88#64) + 16#64) .full len) := by
    rw [hTagUshr5, BitVec.sub_zero, BitVec.zero_add, h96, h104]
    change ((ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 88#64) .full len) ∗
      ptsToU64 (ab 0 + 104#64) .full len) ⊢ _
    sep_perm
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm) ?_
  refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm) ?_
  refine Entails.trans (AtomSep.sepConj_mono_left _ hFix3) ?_
  prog_ext_call (hCall_fromEven (ab 0 + 88#64, tmpPtr, ab 0 + 112#64, len)) with
    (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 56 ∗
      ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
      ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
      ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full oldBs ∗
         ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
         block oldPtr oldCap) ∗
      ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗
      heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat) ∗
      curFrame)
  · dsimp only [mkV4SretSpec, mkV4GprSpec, matchGprList]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    refine Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)))
    refine ⟨trivial, trivial, hlen0, hTmpEven, ?_, ?_⟩ <;> (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · intro rets
    dsimp only [mkV4SretSpec, mkV4GprSpec, matchGprList, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    cases rets with
    | cons _ _ =>
        exact Entails.trans (AtomSep.sepConj_mono_left _ (Entails.refl _))
          (AtomSep.pure_sepConj_elim_left False.elim)
    | nil =>
        have h120 : (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 := by rw [BitVec.add_assoc]; rfl
        have h128 : (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
        have h136 : (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 := by rw [BitVec.add_assoc]; rfl
        have hNormPost :
            (ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 ((ab 0 + 88#64) + 8#64) .full tmpPtr ∗
             ptsToU64 ((ab 0 + 88#64) + 16#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
             ptsToU64 ((ab 0 + 112#64) + 8#64) .full tmpPtr ∗
             ptsToU64 ((ab 0 + 112#64) + 16#64) .full len ∗
             ptsToU64 ((ab 0 + 112#64) + 24#64) .full (tmpPtr ||| 1#64)) ⊢
            (ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
             ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
             ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
             ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64)) := by
          rw [h96, h104, h120, h128, h136]; exact Entails.refl _
        refine Entails.trans (AtomSep.sepConj_mono_left _ hNormPost) ?_
        dsimp only [List.reverse_nil, List.nil_append]
        prog_steps_block
        refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by rw [hTagUshr5]; simp [BitVec.ult])).symm)
        prog_enter; prog_steps_block  -- blk 30 → 31
        prog_enter; prog_steps_block  -- blk 31 (oldCap < len check)
        have hSlot144 :
            ptsTo (ab 0 + 144#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 (tag >>> 5))) =
            ptsToU64 (ab 0 + 144#64) .full 0#64 := by
          rw [hTagUshr5]; rfl
        have hSlotV16 :
            ptsTo (vecPtr + 16#64) .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 0#64)) =
            ptsToU64 (vecPtr + 16#64) .full 0#64 := rfl
        by_cases hCapLt : oldCap < len.toNat
        · refine Entails.trans ?_ (Entails.of_eq (ite_eq_left (by
            rw [hTagUshr5, BitVec.sub_zero]
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), decide_eq_true_eq]
            exact hCapLt)).symm)
          prog_enter; prog_steps_block  -- blk 38 up to Op.call 10 10 (reserve)
          have hReclaimOld :
              (if oldCap = 0 then emp
               else ptsTo oldPtr .full oldBs ∗
                 ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                 block oldPtr oldCap) ⊢
              |==> (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
            by_cases hc0 : oldCap = 0
            · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
            · simp only [hc0, ↓reduceIte]
              exact reclaim_vec_prefix_gen block hOldLenLe (by omega)
          refine Entails.trans (by
            rw [hSlot144, hSlotV16]
            sep_perm :
            _ ⊢ (if oldCap = 0 then emp
                 else ptsTo oldPtr .full oldBs ∗
                   ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                   block oldPtr oldCap) ∗
                (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
                  ptsToUninit (ab 0) 56 ∗
                  ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
                  ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
                  ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
                  ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
                  ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
                  ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
                  ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
                  ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
                  ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                  ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
                  ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗
                  heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat) ∗
                  curFrame)) ?_
          refine Entails.trans (AtomSep.sepConj_mono_left _ hReclaimOld) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
          refine Entails.trans (AtomSep.bupd_mono ?_)
            (ProofLib.Arm64.V5.instElimBupdArm64WpOpsProgCall _ _ _ _ _ _ _ _ _ _ _).elim_bupd
          prog_ext_call (hCall_res hCapLt) with
            (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
              ptsToUninit (ab 0) 56 ∗
              ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
              ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full tag ∗
              ptsToU64 (ab 0 + 88#64) .full len ∗ ptsToU64 (ab 0 + 96#64) .full tmpPtr ∗
              ptsToU64 (ab 0 + 104#64) .full len ∗ ptsToU64 (ab 0 + 112#64) .full vtEven ∗
              ptsToU64 (ab 0 + 120#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 128#64) .full len ∗
              ptsToU64 (ab 0 + 136#64) .full (tmpPtr ||| 1#64) ∗
              ptsToU64 (ab 0 + 144#64) .full 0#64 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
              ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
              ptsTo tmpPtr .full payload ∗ block tmpPtr len.toNat ∗ curFrame)
          · dsimp only [mkV4GprSpec, matchGprList]
            refine Entails.trans (by sep_perm)
              (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)))
            refine ⟨rfl, by omega, rfl, ?_, rfl, rfl, hOldCapLt, hOldPtrNe0, hCapLt, by omega, by omega⟩
            rw [hTagUshr5, BitVec.sub_zero, BitVec.ofNat_toNat]
            rfl
          · intro retsRes
            dsimp only [mkV4GprSpec, matchGprList]
            cases retsRes with
            | cons _ _ =>
                exact AtomSep.pure_sepConj_elim_left False.elim
            | nil =>
                dsimp only [List.reverse_nil, List.nil_append]
                refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _))
                  (AtomSep.sepExists_elim fun newCap => ?_)
                refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _))
                  (AtomSep.sepExists_elim fun newPtr => ?_)
                refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _))
                  (AtomSep.sepExists_elim fun pa' => ?_)
                refine Entails.trans (Entails.of_eq (AtomSep.sepExists_sepConj_left _ _))
                  (AtomSep.sepExists_elim fun sa' => ?_)
                refine Entails.trans (Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
                  (AtomSep.pure_sepConj_elim_left fun ⟨hNewGe, hNewLt63, hNewNe0, hNewBnd, hPa', hSa'⟩ => ?_)
                prog_steps_block  -- loads 0 and newCap, condBr (len ≤ newCap - 0) 33 39
                refine Entails.trans ?_ (Entails.of_eq (ite_eq_left (by
                  rw [hTagUshr5, BitVec.sub_zero]
                  simp only [BitVec.ule, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : newCap < 2 ^ 64), decide_eq_true_eq]
                  exact hNewGe)).symm)
                refine Entails.trans (by sep_perm)
                  (bytes_merge_pos_blk33 ext heap block freeRefund vtEven fnDropEven
                    vecPtr tmpPtr len tag newPtr payload newCap pa' sa' physAvail slotsAvail physNeed slotsNeed
                    ab (ptsToUninit newPtr newCap ∗ block newPtr newCap) curFrame
                    hvt_even hCall_memcpy hInd_even (AtomSep.bupd_intro _)
                    hVecBnd hNewGe hNewLt63 hNewNe0 hNewBnd hTmpNe0 hTmpEven hTmpBnd
                    hlen0 hLenPos hLenLt63 hPayloadLen hTagUshr5 (by omega) (by omega) retPost hRetPost)
        · refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
            rw [hTagUshr5, BitVec.sub_zero]
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), decide_eq_true_eq]
            exact hCapLt)).symm)
          prog_enter; prog_steps_block  -- blk 32
          refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
            rw [hTagUshr5, BitVec.sub_zero]
            simp only [BitVec.ult, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : oldCap < 2 ^ 64), decide_eq_true_eq]
            exact hCapLt)).symm)
          refine Entails.trans (by rw [hSlot144, hSlotV16]; sep_perm)
            (bytes_merge_pos_blk33 ext heap block freeRefund vtEven fnDropEven
              vecPtr tmpPtr len tag oldPtr payload oldCap
              (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
              physAvail slotsAvail physNeed slotsNeed ab
              (if oldCap = 0 then emp
               else ptsTo oldPtr .full oldBs ∗
                 ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                 block oldPtr oldCap)
              curFrame hvt_even hCall_memcpy hInd_even
              (by rw [ite_eq_right (by omega : ¬ oldCap = 0)]; exact reclaim_vec_prefix_gen block hOldLenLe (by omega))
              hVecBnd (by omega) hOldCapLt hOldPtrNe0 hOldBufBnd hTmpNe0 hTmpEven hTmpBnd
              hlen0 hLenPos hLenLt63 hPayloadLen hTagUshr5 (by omega) (by omega) retPost hRetPost)

/-- Positive-length (`len ≠ 0`) path of `prost::encoding::bytes::merge` starting at block 11. -/
private theorem bytes_merge_pos_blk11 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (ext : Arm64EnvCtx)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat)
    (vtEven fnDropEven : BitVec 64)
    (vecPtr bufPtrPtr slicePtr dataPtr restPtr len oldPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs rest : List (BitVec 8))
    (oldCap physAvail slotsAvail resPhys resSlots physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64)
    (hvt_even : ctx ⊢ ptsToU64 (vtEven + 32#64) .discarded fnDropEven)
    (hCall_shim : ext.calls 3 4 (mkV4GprSpec 4 0 0 (fun _ => emp) (fun _ _ => emp)))
    (hCall_alloc : ext.calls 4 5 (mkV4GprSpec 5 2 1
      (fun
        | [x0, x1] => ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ maxReq ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
            allocPhys x0.toNat ≤ physAvail ∧ allocSlots x0.toNat ≤ slotsAvail⌝ ∗ heap physAvail slotsAvail
        | _ => ⌜False⌝)
      (fun
        | [x0, _], [r0] => ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧
            r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit r0 x0.toNat ∗ block r0 x0.toNat ∗
            heap (physAvail - allocPhys x0.toNat) (slotsAvail - allocSlots x0.toNat)
        | _, _ => ⌜False⌝)))
    (hCall_memcpy : ∀ x : Dfrac × List (BitVec 8), ext.calls 6 7 (mkV4GprSpec 7 3 1
      (fun
        | [x0, x1, x2] => ⌜x.2.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit x0 x2.toNat ∗ ptsTo x1 x.1 x.2
        | _ => ⌜False⌝)
      (fun
        | [x0, x1, _], [r0] => ptsTo x0 .full x.2 ∗ ptsTo x1 x.1 x.2 ∗ ⌜r0 = x0⌝
        | _, _ => ⌜False⌝)))
    (hCall_fromEven : ∀ x : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64, ext.calls 8 8 (mkV4SretSpec 8 1
      (fun sret => fun
        | [x0] => ⌜x0 = x.1 ∧ sret = x.2.2.1 ∧ x.2.2.2 ≠ 0#64 ∧ x.2.1.getLsbD 0 = false ∧
            x.1.toNat + 24 ≤ 2 ^ 64 ∧ x.2.2.1.toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToU64 x.1 .full x.2.2.2 ∗ ptsToU64 (x.1 + 8#64) .full x.2.1 ∗
            ptsToU64 (x.1 + 16#64) .full x.2.2.2 ∗ ptsToUninit x.2.2.1 32
        | _ => ⌜False⌝)
      (fun _ => fun
        | [_] => ptsToU64 x.1 .full x.2.2.2 ∗ ptsToU64 (x.1 + 8#64) .full x.2.1 ∗
            ptsToU64 (x.1 + 16#64) .full x.2.2.2 ∗ ptsToU64 x.2.2.1 .full vtEven ∗
            ptsToU64 (x.2.2.1 + 8#64) .full x.2.1 ∗ ptsToU64 (x.2.2.1 + 16#64) .full x.2.2.2 ∗
            ptsToU64 (x.2.2.1 + 24#64) .full (x.2.1 ||| 1#64)
        | _ => ⌜False⌝)))
    (hCall_res : oldCap < len.toNat → ext.calls 10 10 (mkV4GprSpec 10 5 0
      (fun
        | [x0, x1, x2, x3, x4] =>
            ⌜x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧ x2 = BitVec.ofNat 64 len.toNat ∧
              x3 = 1#64 ∧ x4 = 1#64 ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ oldCap < len.toNat ∧
              resPhys ≤ physAvail - allocPhys len.toNat ∧ resSlots ≤ slotsAvail - allocSlots len.toNat⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
            heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
        | _ => ⌜False⌝)
      (fun
        | [_, _, _, _, _], [] =>
            ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
              ⌜len.toNat ≤ newCap ∧ newCap < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64 ∧
                (physAvail - allocPhys len.toNat) - resPhys ≤ pa' ∧
                (slotsAvail - allocSlots len.toNat) - resSlots ≤ sa'⌝ ∗
              ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
              ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap pa' sa'
        | _, _ => ⌜False⌝)))
    (hInd_even : ∀ (bp : BitVec 64) (cap pa sa : Nat), ext.callsInd fnDropEven 9 (mkV4GprSpec 9 3 0
      (fun
        | [x0, x1, x2] => ⌜x0 = (bp ||| 1#64) ∧ x1 = bp + BitVec.ofNat 64 cap ∧ x2 = 0#64 ∧
            bp.getLsbD 0 = false ∧ bp ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToUninit bp cap ∗ block bp cap ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa + freeRefund cap) sa)))
    (hAbBnd : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hVecBnd : vecPtr.toNat + 24 ≤ 2 ^ 64)
    (hOldLenLe : oldBs.length ≤ oldCap)
    (hOldCapLt : oldCap < 2 ^ 63)
    (hOldPtrNe0 : oldPtr ≠ 0#64)
    (hOldBufBnd : oldPtr.toNat + oldCap ≤ 2 ^ 64)
    (hbuf_bnd : bufPtrPtr.toNat + 8 ≤ 2 ^ 64)
    (hslice_bnd : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hrest_bnd : restPtr.toNat + rest.length ≤ 2 ^ 64)
    (hrest_ptr : restPtr = dataPtr + BitVec.ofNat 64 (bs.length - rest.length))
    (hrest_drop : bs.drop (bs.length - rest.length) = rest)
    (hrest_len_le : rest.length ≤ bs.length)
    (hbs_lt : bs.length < 2 ^ 62)
    (hlen0 : len ≠ 0#64)
    (hle : len.toNat ≤ rest.length)
    (hLenMax : len.toNat ≤ maxReq)
    (hphys_le : physNeed ≤ physAvail)
    (hslots_le : slotsNeed ≤ slotsAvail)
    (hAllocResPhys : allocPhys len.toNat + resPhys ≤ physNeed)
    (hAllocResSlots : allocSlots len.toNat + resSlots ≤ slotsNeed)
    (retPost : List Val → SepProp)
    (hRetPost :
      (∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
        SpqrByteVecOwn block vecPtr .full (rest.take len.toNat) ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) ∗
        ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter) ⊢
      retPost [Val.int .w64 0#64]) :
    (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 56 ∗
      ptsToUninit (ab 0 + 56#64) 8 ∗ ptsToUninit (ab 0 + 64#64) 8 ∗
      ptsToUninit (ab 0 + 72#64) 8 ∗ ptsToUninit (ab 0 + 80#64) 8 ∗
      ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
      ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 32 ∗
      ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
      ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
      (if oldCap = 0 then emp
       else ptsTo oldPtr .full oldBs ∗
         ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
         block oldPtr oldCap) ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full restPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
      ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
    wpBlockTerm
      (ProofLib.Core.V5.progArch arm64V4Arch ProofLib.V4.LeakModel.erased bytesMergeProg ext {} fun o _ => onExit o)
      ProofLib.V4.LeakModel.erased ext {} spqrBytesMergeLive_l2 ab
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun rets =>
        |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
          retPost rets))
      (fun o _ => onExit o) 11
      [Val.int .w64 len, Val.int .w64 (ab 0 + 160#64), Val.int .w64 vecPtr,
        Val.int .w64 slicePtr] := by
  have hLenPos : 1 ≤ len.toNat := by
    by_contra h
    apply hlen0
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  have hMinLen : (if len.ult (BitVec.ofNat 64 rest.length) = true then len
      else BitVec.ofNat 64 rest.length) = len := by
    split
    · rfl
    · rename_i hnu
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64), decide_eq_true_eq] at hnu
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64)]
      omega
  prog_enter; prog_steps_block  -- blk 11 up to Op.call 3 4 (rust_no_alloc_shim)
  prog_ext_call! hCall_shim => _
  prog_steps_block              -- up to Op.call 4 5 (__rust_alloc)
  prog_ext_call! hCall_alloc => tmpPtr
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64)]
    exact ⟨hLenPos, hLenMax, by omega, hLenPos, by omega, by omega⟩
  rw [AtomSep.sepConj_assoc]
  refine AtomSep.pure_sepConj_elim_left fun ⟨hTmpNe0, hTmpMod16, _, hTmpBnd⟩ => ?_
  prog_steps_block              -- condBr (tmpPtr == 0) 9 12
  prog_branch_false by simp [hTmpNe0]
  prog_enter; prog_steps_block  -- blk 12 → 14
  prog_enter; prog_steps_block  -- blk 14
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by rw [hMinLen]; simp [hlen0])).symm)
  prog_enter; prog_steps_block  -- blk 15 → 16
  prog_enter; prog_steps_block  -- blk 16
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by simp [BitVec.ult])).symm)
  prog_enter; prog_steps_block  -- blk 17
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_left (by rw [hMinLen]; simp [BitVec.ule])).symm)
  prog_enter; prog_steps_block  -- blk 19 up to Op.call 6 7 (memcpy #1)
  have hSplitBs :
      ptsTo dataPtr dq bs =
      (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
       ptsTo restPtr dq (rest.take len.toNat) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - rest.length + len.toNat)) dq
         (bs.drop (bs.length - rest.length + len.toNat))) := by
    have h := AtomSep.ptsTo_split_three_eq (base := dataPtr) (dq := dq) (bs := bs)
      (off := bs.length - rest.length) (len := len.toNat) (by omega) (by omega)
    rw [hrest_drop, ← hrest_ptr] at h
    exact h
  have hUninitTmp :
      ptsToUninit tmpPtr len.toNat =
      ptsToUninit tmpPtr (if len.ult (BitVec.ofNat 64 rest.length) = true then len
        else BitVec.ofNat 64 rest.length).toNat := by
    rw [hMinLen]
  conv_lhs => rw [hSplitBs, hUninitTmp]
  prog_ext_call! (hCall_memcpy (dq, rest.take len.toNat)) => mcRet1
  · rw [hMinLen]
    exact ⟨by simp [hle], hTmpBnd, by omega⟩
  prog_steps_block              -- Term.br 49 → blk 49 condBr
  have hDecVal0 : Val.decodeLE ProofLib.V4.MemW.w64 (List.take 8 (List.drop 0 (leBytes64 0#64))) =
      Val.int ProofLib.V4.W.w64 0#64 := by decide +kernel
  have hOvf0 : ∀ x : BitVec 64,
      ProofLib.V4.evalOvfPred ProofLib.V4.OvfPred.addU ProofLib.V4.W.w64 0#64 x = false := by
    intro x
    simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, BitVec.toNat_ofNat, Nat.zero_mod,
      Nat.zero_add, decide_eq_false_iff_not]
    have := x.isLt; omega
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
    rw [hDecVal0]; simp [BitVec.ult])).symm)
  prog_enter; prog_steps_block  -- blk 20
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
    rw [hDecVal0, hMinLen]; simp [BitVec.ult])).symm)
  prog_enter; prog_steps_block  -- blk 21
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
    rw [hDecVal0, hMinLen]; simp [hOvf0])).symm)
  prog_enter; prog_steps_block  -- blk 22
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
    rw [hMinLen]; simp only [BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64), decide_eq_true_eq]; omega)).symm)
  prog_enter; prog_steps_block  -- blk 23 (updates slicePtr & exits copy loop → blk 24)
  refine Entails.trans ?_ (Entails.of_eq (ite_eq_right (by
    rw [hMinLen, BitVec.sub_self]
    split
    · decide
    · rename_i hnu
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at hnu
      have h0 : (BitVec.ofNat 64 rest.length - len) = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
      simp [h0])).symm)
  prog_enter; prog_steps_block  -- blk 24 → 25
  let kShift : BitVec 64 :=
    if (64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (len >>> 10))).ult 7#64 = true then
      64#64 - BitVec.ofNat 64 (ProofLib.V4.bvClz (len >>> 10))
    else 7#64
  have hkShiftLe7 : kShift.toNat ≤ 7 := by
    dsimp only [kShift]; split
    · rename_i hlt; simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt; omega
    · decide
  have hTagAnd1 : (1#64 ||| kShift <<< 2) &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    have h1 : ∀ j (hj : j < 64), (1#64 : BitVec 64)[j] = decide (j = 0) := by decide
    simp only [BitVec.getElem_and, BitVec.getElem_or, h1 i hi]
    by_cases h0 : i = 0 <;> simp [h0]
  have hTagUshr5 : (1#64 ||| kShift <<< 2) >>> 5 = 0#64 := by
    rw [BitVec.ushiftRight_or_distrib]
    have h1 : (1#64 : BitVec 64) >>> 5 = 0#64 := rfl
    have h2 : (kShift <<< 2) >>> 5 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.zero_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    rw [h1, h2, BitVec.zero_or]
  have hTmpEven : tmpPtr.getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]
    omega
  have hDropLen : (rest.drop len.toNat).length = rest.length - len.toNat := List.length_drop
  have hNewRestPtr :
      restPtr + len = dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length) := by
    rw [hrest_ptr, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hDropLen,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hNewRestLen :
      BitVec.ofNat 64 rest.length - len = BitVec.ofNat 64 (rest.drop len.toNat).length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hDropLen]
    omega
  have hNewRestBnd :
      (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)).toNat +
        (rest.drop len.toNat).length ≤ 2 ^ 64 := by
    by_cases hWrap : restPtr.toNat + len.toNat < 2 ^ 64
    · rw [← hNewRestPtr, BitVec.toNat_add, hDropLen, Nat.mod_eq_of_lt hWrap]
      omega
    · have hEq : (rest.drop len.toNat).length = 0 := by rw [hDropLen]; omega
      rw [hEq]
      have := (dataPtr + BitVec.ofNat 64 (bs.length - 0)).isLt
      omega
  have hPackCur :
      (ptsToU64 bufPtrPtr .full slicePtr ∗
       ptsTo slicePtr .full (leBytes64 (restPtr + len)) ∗
       ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rest.length - len))) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) := by
    have hP1 : ptsTo slicePtr .full (leBytes64 (restPtr + len)) =
        ptsToU64 slicePtr .full (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) := by
      rw [hNewRestPtr]; rfl
    have hP2 : ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rest.length - len)) =
        ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.drop len.toNat).length) := by
      rw [hNewRestLen]; rfl
    rw [hP1, hP2]
    dsimp only [ProstBufCursorOwn]
    exact AtomSep.pure_sepConj_intro_left ⟨hbuf_bnd, hslice_bnd, hNewRestBnd⟩ (Entails.refl _)
  have hJoinBs :
      (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
       ptsTo restPtr dq (rest.take len.toNat) ∗
       ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - rest.length + len.toNat)) dq
         (bs.drop (bs.length - rest.length + len.toNat))) ⊢
      ptsTo dataPtr dq bs :=
    Entails.of_eq hSplitBs.symm
  have hToLe : ∀ p v, ptsTo p .full (leBytes64 v) = ptsToU64 p .full v := fun _ _ => rfl
  conv_lhs => simp only [hDecVal0, hMinLen, ↓reduceDIte, BitVec.zero_add]
  refine Entails.trans ?_
    (bytes_merge_pos_blk25 ext heap block allocPhys allocSlots freeRefund
      vtEven fnDropEven vecPtr tmpPtr len _ (1#64 ||| kShift <<< 2) oldPtr _
      oldBs (rest.take len.toNat) oldCap physAvail slotsAvail resPhys resSlots physNeed slotsNeed ab
      (ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) ∗
       ptsTo dataPtr dq bs)
      hvt_even (hCall_memcpy (.full, rest.take len.toNat)) hCall_fromEven hCall_res hInd_even
      hAbBnd hVecBnd hOldLenLe hOldCapLt hOldPtrNe0 hOldBufBnd
      hTmpNe0 hTmpEven hTmpBnd hlen0 (by rw [hDecVal0, hMinLen]; simp) hLenPos (by omega)
      (by simp [hle]) hTagAnd1 hTagUshr5
      hphys_le hslots_le hAllocResPhys hAllocResSlots retPost
      (Entails.trans (AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => by sep_perm) hRetPost))
  have hPreRearr :
      ((ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsTo slicePtr .full (leBytes64 (restPtr + len)) ∗
        ptsTo (slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 rest.length - len))) ∗
       (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
        ptsTo restPtr dq (rest.take len.toNat) ∗
        ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - rest.length + len.toNat)) dq
          (bs.drop (bs.length - rest.length + len.toNat)))) ⊢
      (ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (bs.length - (rest.drop len.toNat).length)) (rest.drop len.toNat) ∗
       ptsTo dataPtr dq bs) :=
    AtomSep.sepConj_mono hPackCur hJoinBs
  refine Entails.trans (by
    simp only [hToLe]
    refine Entails.trans (by sep_perm :
      _ ⊢ ((ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full (restPtr + len) ∗
            ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length - len)) ∗
           (ptsTo dataPtr dq (bs.take (bs.length - rest.length)) ∗
            ptsTo restPtr dq (rest.take len.toNat) ∗
            ptsTo (dataPtr + BitVec.ofNat 64 (bs.length - rest.length + len.toNat)) dq
              (bs.drop (bs.length - rest.length + len.toNat)))) ∗
          (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
            ptsToUninit (ab 0) 56 ∗
            ptsToU64 (ab 0 + 56#64) .full tmpPtr ∗ ptsToU64 (ab 0 + 64#64) .full len ∗
            ptsToU64 (ab 0 + 72#64) .full len ∗ ptsToU64 (ab 0 + 80#64) .full (1#64 ||| kShift <<< 2) ∗
            ptsToUninit (ab 0 + 88#64) 8 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToUninit (ab 0 + 104#64) 8 ∗ ptsToUninit (ab 0 + 112#64) 32 ∗
            ptsToUninit (ab 0 + 144#64) 8 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
            (if oldCap = 0 then emp
             else ptsTo oldPtr .full oldBs ∗
               ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
               block oldPtr oldCap) ∗
            ptsTo tmpPtr .full (rest.take len.toNat) ∗ block tmpPtr len.toNat ∗
            heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)) ∗
          (⌜mcRet1 = tmpPtr⌝ ∗ emp)) ?_
    refine Entails.trans (AtomSep.sepConj_mono hPreRearr (AtomSep.sepConj_elim_left _ _)) ?_
    sep_perm) (Entails.refl _)

/-- Unified `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`, shared
between worst-case `MallocngIface` (`fresh = false, canErr = True`) and pooled `DeserHeap0`
(`fresh = true, canErr = False`). -/
theorem prost_bytes_merge_unified_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat)
    (fresh : Bool) (canErr : Prop)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack : Nat)
    (deps : BytesFromVecCodeDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed : Nat)
    (hsub_dec : decStackNeed ≤ subStack) (hsub_from : fromStackNeed ≤ subStack)
    (hsub_drop : dropStackNeed ≤ subStack) (hsub_alloc : allocStackNeed ≤ subStack)
    (hsub_res : resStackNeed ≤ subStack) (hsub_err : canErr → 32 + allocStackNeed ≤ subStack)
    (hnoerr : ¬ canErr → wt = .lengthDelimited ∧
      ∃ len rest, decodeVarint bs = .ok (len, rest) ∧ len.toNat ≤ rest.length)
    (hdec_budget : decPhys ≤ physNeed ∧ decSlots ≤ slotsNeed)
    (herr_budget : canErr → mallocPhysCost 72 ≤ physNeed ∧ mallocSlotsCost 72 ≤ slotsNeed)
    (hpos_budget : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length →
      len.toNat ≤ maxReq ∧ allocPhys len.toNat + resPhys ≤ physNeed ∧
        allocSlots len.toNat + resSlots ≤ slotsNeed)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hdec_call : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail decPhys decSlots decStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed))
    (hreserve : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length → ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
          resPhys resSlots resStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : canErr → ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail physNeed slotsNeed (224 + subStack)) := by
  let stackOf := bytesMergeStackOf canErr fromStackNeed decStackNeed allocStackNeed resStackNeed subStack
  let decPre : List (BitVec 64) → SepProp := fun
    | [x0] => ⌜x0 = bufPtrPtr ∧ decPhys ≤ physAvail ∧ decSlots ≤ slotsAvail⌝ ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let decPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun
    | [_], [r0, r1] =>
        match decodeVarint bs with
        | .ok (val, bs') =>
            ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
            ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
            ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
        | .error _ =>
            ∃ₛ physAfter slotsAfter : Nat,
              ⌜r0 = 1#64 ∧ physAvail - decPhys ≤ physAfter ∧ slotsAvail - decSlots ≤ slotsAfter⌝ ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter
    | _, _ => ⌜False⌝
  let errPre : (Σ' (_ : canErr), BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → SepProp :=
    fun ⟨_, kp, kb, pa0, sa0⟩ => fun
      | [x0] => ⌜x0 = kp ∧ kp.toNat + 48 ≤ 2 ^ 64 ∧ kb.length = 48 ∧
          mallocPhysCost 72 ≤ pa0 ∧ mallocSlotsCost 72 ≤ sa0⌝ ∗ ptsTo kp .full kb ∗ heap pa0 sa0
      | _ => ⌜False⌝
  let errPost : (Σ' (_ : canErr), BitVec 64 × List (BitVec 8) × Nat × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨_, kp, kb, pa0, sa0⟩ => fun
      | [_], [r0] => ptsTo kp .full kb ∗ ProstDecodeErrorInnerOwn block r0 kb 0 [] ∗
          heap (pa0 - mallocPhysCost 72) (sa0 - mallocSlotsCost 72)
      | _, _ => ⌜False⌝
  let allocPre : List (BitVec 64) → SepProp := fun
    | [x0, x1] => ⌜1 ≤ x0.toNat ∧ x0.toNat ≤ maxReq ∧ x1.toNat ≤ 16 ∧ x1.toNat ≤ x0.toNat ∧
        allocPhys x0.toNat ≤ physAvail ∧ allocSlots x0.toNat ≤ slotsAvail⌝ ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let allocPost : List (BitVec 64) → List (BitVec 64) → SepProp := fun
    | [x0, _], [r0] => ⌜r0 ≠ 0#64 ∧ r0.toNat % 16 = 0 ∧ r0.toNat + x0.toNat ≤ USER_VA_LIMIT ∧
        r0.toNat + x0.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit r0 x0.toNat ∗ block r0 x0.toNat ∗
        heap (physAvail - allocPhys x0.toNat) (slotsAvail - allocSlots x0.toNat)
    | _, _ => ⌜False⌝
  let memcpyPre : (Dfrac × List (BitVec 8)) → List (BitVec 64) → SepProp := fun (dqS, srcBs) => fun
    | [x0, x1, x2] => ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit x0 x2.toNat ∗ ptsTo x1 dqS srcBs
    | _ => ⌜False⌝
  let memcpyPost : (Dfrac × List (BitVec 8)) → List (BitVec 64) → List (BitVec 64) → SepProp := fun (dqS, srcBs) => fun
    | [x0, x1, _], [r0] => ptsTo x0 .full srcBs ∗ ptsTo x1 dqS srcBs ∗ ⌜r0 = x0⌝
    | _, _ => ⌜False⌝
  let fromEmptyPre : (BitVec 64 × BitVec 64 × BitVec 64) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun (vh, bp, sp) sret => fun
      | [x0] => ⌜x0 = vh ∧ sret = sp ∧ vh.toNat + 24 ≤ 2 ^ 64 ∧ sp.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vh .full 0#64 ∗ ptsToU64 (vh + 8#64) .full bp ∗
          ptsToU64 (vh + 16#64) .full 0#64 ∗ ptsToUninit sp 32
      | _ => ⌜False⌝
  let fromEmptyPost : (BitVec 64 × BitVec 64 × BitVec 64) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun (vh, bp, sp) _ => fun
      | [_] => ptsToU64 vh .full 0#64 ∗ ptsToU64 (vh + 8#64) .full bp ∗
          ptsToU64 (vh + 16#64) .full 0#64 ∗ ptsToU64 sp .full vtEmpty ∗
          ptsToU64 (sp + 8#64) .full 1#64 ∗ ptsToU64 (sp + 16#64) .full 0#64 ∗
          ptsToU64 (sp + 24#64) .full 0#64
      | _ => ⌜False⌝
  let fromEvenPre : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun (vh, bp, sp, ln) sret => fun
      | [x0] => ⌜x0 = vh ∧ sret = sp ∧ ln ≠ 0#64 ∧ bp.getLsbD 0 = false ∧
          vh.toNat + 24 ≤ 2 ^ 64 ∧ sp.toNat + 32 ≤ 2 ^ 64⌝ ∗
          ptsToU64 vh .full ln ∗ ptsToU64 (vh + 8#64) .full bp ∗
          ptsToU64 (vh + 16#64) .full ln ∗ ptsToUninit sp 32
      | _ => ⌜False⌝
  let fromEvenPost : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → BitVec 64 → List (BitVec 64) → SepProp :=
    fun (vh, bp, sp, ln) _ => fun
      | [_] => ptsToU64 vh .full ln ∗ ptsToU64 (vh + 8#64) .full bp ∗
          ptsToU64 (vh + 16#64) .full ln ∗ ptsToU64 sp .full vtEven ∗
          ptsToU64 (sp + 8#64) .full bp ∗ ptsToU64 (sp + 16#64) .full ln ∗
          ptsToU64 (sp + 24#64) .full (bp ||| 1#64)
      | _ => ⌜False⌝
  let ResIdx := Σ' (len : BitVec 64) (rest : List (BitVec 8))
    (_ : decodeVarint bs = .ok (len, rest)) (_ : len ≠ 0#64) (_ : len.toNat ≤ rest.length)
    (oldPtr : BitVec 64) (oldCap : Nat) (_ : fresh = true → oldCap = 0) (_ : oldCap < len.toNat), Unit
  let resPre : ResIdx → List (BitVec 64) → SepProp := fun ⟨len, _, _, _, _, oldPtr, oldCap, _, _, _⟩ => fun
    | [x0, x1, x2, x3, x4] =>
        ⌜x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧ x2 = BitVec.ofNat 64 len.toNat ∧
          x3 = 1#64 ∧ x4 = 1#64 ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ oldCap < len.toNat ∧
          resPhys ≤ physAvail - allocPhys len.toNat ∧ resSlots ≤ slotsAvail - allocSlots len.toNat⌝ ∗
        ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
        (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) ∗
        heap (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
    | _ => ⌜False⌝
  let resPost : ResIdx → List (BitVec 64) → List (BitVec 64) → SepProp :=
    fun ⟨len, _, _, _, _, _, _, _, _, _⟩ => fun
      | [_, _, _, _, _], [] =>
          ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
            ⌜len.toNat ≤ newCap ∧ newCap < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat + newCap ≤ 2 ^ 64 ∧
              (physAvail - allocPhys len.toNat) - resPhys ≤ pa' ∧
              (slotsAvail - allocSlots len.toNat) - resSlots ≤ sa'⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (vecPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heap pa' sa'
      | _, _ => ⌜False⌝
  let dropEmptySpec : V4CallSpec SepProp := mkV4GprSpec 9 3 0
    (fun | [x0, x1, x2] => ⌜x0 = 0#64 ∧ x1 = 1#64 ∧ x2 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ _ => emp)
  let dropEvenSpec : BitVec 64 → Nat → Nat → Nat → V4CallSpec SepProp := fun bp cap pa sa =>
    mkV4GprSpec 9 3 0
      (fun
        | [x0, x1, x2] => ⌜x0 = (bp ||| 1#64) ∧ x1 = bp + BitVec.ofNat 64 cap ∧ x2 = 0#64 ∧
            bp.getLsbD 0 = false ∧ bp ≠ 0#64 ∧ 1 ≤ cap ∧ cap < 2 ^ 63 ∧ bp.toNat + cap ≤ 2 ^ 64⌝ ∗
            ptsToUninit bp cap ∗ block bp cap ∗ heap pa sa
        | _ => ⌜False⌝)
      (fun _ _ => heap (pa + freeRefund cap) sa)
  let baseExt : Arm64EnvCtx :=
    { (Arm64EnvCtx.empty (bytesMergeSymAddr pl) spqrBytesMerge_ccTable) with
      callsInd := fun tgt cc sp =>
        (tgt = fnDropEmpty ∧ cc = 9 ∧ sp = dropEmptySpec) ∨
        (tgt = fnDropEven ∧ cc = 9 ∧ ∃ bp cap pa sa, sp = dropEvenSpec bp cap pa sa) }
  let ext : Arm64EnvCtx :=
    ((((((((baseExt
      |>.withCall 0 1 (mkV4GprSpec 1 1 2 decPre decPost))
      |>.withCallFam 1 2 (fun x => mkV4GprSpec 2 1 1 (errPre x) (errPost x)))
      |>.withCall 3 4 (mkV4GprSpec 4 0 0 (fun _ => emp) (fun _ _ => emp)))
      |>.withCall 4 5 (mkV4GprSpec 5 2 1 allocPre allocPost))
      |>.withCallFam 6 7 (fun x => mkV4GprSpec 7 3 1 (memcpyPre x) (memcpyPost x)))
      |>.withCallFam 8 8 (fun x => mkV4SretSpec 8 1 (fromEmptyPre x) (fromEmptyPost x)))
      |>.withCallFam 8 8 (fun x => mkV4SretSpec 8 1 (fromEvenPre x) (fromEvenPost x)))
      |>.withCallFam 10 10 (fun x => mkV4GprSpec 10 5 0 (resPre x) (resPost x)))
  have hBaseExt : Arm64ExtSound onExit ctx baseExt stackOf .sysv := fun _ _ _ _ _ h => False.elim h
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    refine arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨len, _, _, _, _, oldPtr, oldCap, _, _, _⟩ =>
        spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat) resPhys resSlots resStackNeed)
      (arm64ExtSound_withCallFam_sret
        (abiSpec := fun (vh, bp, sp, ln) => spqrBytesFromVecEvenSpec vtEven vh bp sp ln fromStackNeed)
        (arm64ExtSound_withCallFam_sret
          (abiSpec := fun (vh, bp, sp) => spqrBytesFromVecEmptySpec vtEmpty vh bp sp fromStackNeed)
          (arm64ExtSound_withCallFam_abiCallOk_gpr
            (abiSpec := fun (dqS, srcBs) => memcpyUninitSpec dqS srcBs)
            (arm64ExtSound_withCall_abiCallOk_gpr
              (abiSpec := unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed)
              (arm64ExtSound_withCall_abiCallOk_gpr
                (abiSpec := rustNoAllocShimSpec)
                (arm64ExtSound_withCallFam_abiCallOk_gpr
                  (abiSpec := fun ⟨_, kp, kb, pa0, sa0⟩ => prostDecodeErrorFromSpec heap block kp .full kb pa0 sa0 allocStackNeed)
                  (arm64ExtSound_withCall_abiCallOk_gpr
                    (abiSpec := prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
                      physAvail slotsAvail decPhys decSlots decStackNeed)
                    hBaseExt rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hdec_call)
                  rfl (fun ⟨hcan, _⟩ => by dsimp only [prostDecodeErrorFromSpec, stackOf, bytesMergeStackOf]; simp [hcan])
                  (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
                  (fun ⟨hcan, kp, kb, pa0, sa0⟩ => herr_from hcan kp kb pa0 sa0))
                rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hshim)
              rfl (Nat.le_refl _) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) halloc)
            rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
            (fun (dqS, srcBs) => hmemcpy dqS srcBs))
          rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
          (fun (vh, bp, sp) => deps.from_empty_ok vh bp sp))
        rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
        (fun (vh, bp, sp, ln) => deps.from_even_ok vh bp sp ln))
      rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.refl _) (fun _ _ _ => Entails.refl _)
      (fun ⟨len, rest, hdec, hlen0, hle, oldPtr, oldCap, hfr, hlt, _⟩ =>
        hreserve len rest hdec hlen0 hle oldPtr oldCap hfr hlt)
  have hLinked : Arm64ProgLinked onExit ctx bytesMergeProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) rfl fun envCtx hSym hInd hCc hCalls => ?_
    refine Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnHi := spqrBytesMergeLive_l2)
      (fnLo := spqrBytesMergeLive_l1) rfl (Entails.refl ctx)
      (ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased ctx ‹_› spqrBytesMergeLive_l1
        ProofLib.V4.L2.L2Hints.default
        (ProofLib.V4.L2.rodataCtxOk_nil arm64V4Arch ctx)
        (ProofLib.V4.L2.rawTableConsistent_empty arm64V4Arch)) ?_
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit bytesMergeAtom pl ctx
      spqrBytesMerge_ccTable spqrBytesMerge_cc spqrBytesMergeLive_hints spqrBytesMergeLive_l1
      envCtx subStack (fun d => stackOf d.sym)
      rfl (fun _ h => h) spqrBytesMergeLive_no_tls hcode (liveVeneers_of_veneersNone hven)
      spqrBytesMergeLive_atom_ok ?_ ?_ (hIndCalls := ?_) (hSyms := ?_)
    · intro d hd
      simp only [spqrBytesMergeLive_hints, spqrBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals dsimp only [stackOf, bytesMergeStackOf]
      all_goals try exact hsub_dec
      all_goals try exact hsub_alloc
      all_goals try exact hsub_from
      all_goals try exact hsub_res
      all_goals try exact Nat.zero_le _
      · by_cases hcan : canErr
        · simp [hcan, hsub_err hcan]
        · simp [hcan]
    · intro desc calleeCc sig spec hMem hLk hSig hCall
      simp only [spqrBytesMergeLive_hints, spqrBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals refine ⟨rfl, ?_⟩
      all_goals
        have hFn := hCalls _ _ calleeCc sig spec hLk hSig hCall
        dsimp only [ext, baseExt, Arm64EnvCtx.withCall_symAddr, Arm64EnvCtx.withCallFam_symAddr,
          Arm64EnvCtx.empty] at hFn
        first
        | exact hFn
        | (rw [LinkPlacement.resolveTarget_atom_zero]; exact hFn)
        | (rw [LinkPlacement.resolveTarget_sym_zero]; exact hFn)
    · intro desc calleeCc targetPc spec hMem hLk hIndCall
      simp only [spqrBytesMergeLive_hints, spqrBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl
      have hCc9 : calleeCc = aapcs64CallConv 3 0 0 0 false := by
        have h9 : spqrBytesMerge_ccTable.lookup 9 = some (aapcs64CallConv 3 0 0 0 false) := rfl
        rw [h9] at hLk; exact Option.some.inj hLk.symm
      subst hCc9
      refine ⟨dropStackNeed, CallSig.c 3 0 dropStackNeed .sysv, hsub_drop, rfl, ?_⟩
      rw [hInd] at hIndCall
      simp only [ext, baseExt, Arm64EnvCtx.withCall_callsInd, Arm64EnvCtx.withCallFam_callsInd] at hIndCall
      rcases hIndCall with ⟨rfl, _, rfl⟩ | ⟨rfl, _, bp, cap, pa, sa, rfl⟩
      · exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.refl _)
          (fun _ _ => Entails.refl _) deps.drop_empty_ok
      · exact fnSpecAt_of_abiCallOk_gpr (Nat.le_refl _) (fun _ => Entails.refl _)
          (fun _ _ => Entails.refl _) (deps.drop_even_ok bp cap pa sa)
    · intro desc hMem
      rw [hSym]
      simp only [spqrBytesMergeLive_hints, spqrBytesMerge_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
  let preFn : List (BitVec 64) → SepProp := fun
    | [x0, x1, x2] =>
        ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
          bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
        ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : List (BitVec 64) → List (BitVec 64) → SepProp := fun
    | [_, _, _], [r0] =>
        match mergeBytes wt bs with
        | .ok (newBs, bs') =>
            ∃ₛ physAfter slotsAfter : Nat,
              ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
              SpqrByteVecOwn block vecPtr .full newBs ∗
              ProstBufCursorOwn bufPtrPtr slicePtr
                (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
              ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
        | .error _ =>
            ∃ₛ physAfter slotsAfter : Nat,
              ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
              SpqrByteVecOwn block vecPtr .full oldBs ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap physAfter slotsAfter
    | _, _ => ⌜False⌝
  refine abiCallOk_of_wpProgCall_gpr (sym := 100) (ccId := 0) (nArgs := 3) (nRets := 1) (tp := 0#64)
    hLinked rfl (Nat.le_refl _) preFn postFn
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) fun xs hLen => ?_
  clear hLinked hExt hBaseExt hcode hven hdec_call hshim halloc hreserve hmemcpy herr_from
    hsub_dec hsub_from hsub_drop hsub_alloc hsub_res hsub_err
  match xs with
  | [x0, x1, x2] =>
      have hCall_dec : ext.calls 0 1 (mkV4GprSpec 1 1 2 decPre decPost) := by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))))
      dsimp only [decPre, decPost] at hCall_dec
      have hCall_err : ∀ x, ext.calls 1 2 (mkV4GprSpec 2 1 1 (errPre x) (errPost x)) := fun x => by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, x, rfl⟩))))))
      dsimp only [errPre, errPost] at hCall_err
      have hCall_shim : ext.calls 3 4 (mkV4GprSpec 4 0 0 (fun _ => emp) (fun _ _ => emp)) := by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))))
      have hCall_alloc : ext.calls 4 5 (mkV4GprSpec 5 2 1 allocPre allocPost) := by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      dsimp only [allocPre, allocPost] at hCall_alloc
      have hCall_memcpy : ∀ x, ext.calls 6 7 (mkV4GprSpec 7 3 1 (memcpyPre x) (memcpyPost x)) := fun x => by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, x, rfl⟩)))
      dsimp only [memcpyPre, memcpyPost] at hCall_memcpy
      have hCall_fromEmpty : ∀ x, ext.calls 8 8 (mkV4SretSpec 8 1 (fromEmptyPre x) (fromEmptyPost x)) := fun x => by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, x, rfl⟩))
      dsimp only [fromEmptyPre, fromEmptyPost] at hCall_fromEmpty
      have hCall_fromEven : ∀ x, ext.calls 8 8 (mkV4SretSpec 8 1 (fromEvenPre x) (fromEvenPost x)) := fun x => by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr (Or.inl ⟨rfl, rfl, x, rfl⟩)
      dsimp only [fromEvenPre, fromEvenPost] at hCall_fromEven
      have hCall_res : ∀ x, ext.calls 10 10 (mkV4GprSpec 10 5 0 (resPre x) (resPost x)) := fun x => by
        dsimp only [ext, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inl ⟨rfl, rfl, x, rfl⟩
      dsimp only [resPre, resPost] at hCall_res
      have hInd_empty : ext.callsInd fnDropEmpty 9 dropEmptySpec := by
        dsimp only [ext, baseExt, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      dsimp only [dropEmptySpec] at hInd_empty
      have hInd_even : ∀ bp cap pa sa, ext.callsInd fnDropEven 9 (dropEvenSpec bp cap pa sa) := fun bp cap pa sa => by
        dsimp only [ext, baseExt, Arm64EnvCtx.withCall, Arm64EnvCtx.withCallFam]
        exact Or.inr ⟨rfl, rfl, bp, cap, pa, sa, rfl⟩
      dsimp only [dropEvenSpec] at hInd_even
      dsimp only [preFn, postFn]
      refine Entails.trans (by sep_perm :
        ctx ∗ (⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
          bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
        ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
          bs.length < 2 ^ 62 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        (ctx ∗ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
      refine AtomSep.pure_sepConj_elim_left fun ⟨hwt0, hx1, hx2, hbs_lt, hphys_le, hslots_le⟩ => ?_
      clear hLen
      subst x1; subst x2
      have hMask255 : (x0.truncate 32 &&& 255#32) = (wt.toU32.truncate 8).zeroExtend 32 := by
        rw [← hwt0]
        apply BitVec.eq_of_getElem_eq
        intro i hi
        have h255 : ∀ j (hj : j < 32), (255#32 : BitVec 32)[j] = decide (j < 8) := by decide
        simp [BitVec.getElem_and, BitVec.getElem_setWidth, h255 i hi]
        by_cases h8 : i < 8 <;> simp [h8]
      prog_inline
      intro ab hAb
      let bctx : ProofLib.Core.V5.MidBlockCtx arm64V4Arch ProofLib.V4.LeakModel.erased :=
        { prog := bytesMergeProg, ext := ext, cfg := {}, onExit := fun o _ => onExit o,
          fn := spqrBytesMergeLive_l2, ab := ab,
          post := fun rets =>
            |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
            matchGprList 1 rets fun x =>
              match [x0, vecPtr, bufPtrPtr], x with
              | [_, _, _], [r0] =>
                match mergeBytes wt bs with
                | .ok (newBs, bs') =>
                  ∃ₛ physAfter slotsAfter : Nat,
                    ⌜r0 = 0#64 ∧ physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
                    SpqrByteVecOwn block vecPtr .full newBs ∗
                    ProstBufCursorOwn bufPtrPtr slicePtr
                      (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
                    ptsTo dataPtr dq bs ∗ heap physAfter slotsAfter
                | .error _ =>
                  ∃ₛ physAfter slotsAfter : Nat,
                    ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
                    SpqrByteVecOwn block vecPtr .full oldBs ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 0 ∗ heap physAfter slotsAfter
              | _, _ => ⌜False⌝) }
      have hBlk5 : ∀ (prefixBs : List (BitVec 8)) (padLen : Nat) (curPtr curLen : BitVec 64)
          (e : CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr),
          (ab 0).toNat + 160 ≤ 2 ^ 64 →
          prefixBs.length + padLen = 48 →
          (∀ padBs, padBs.length = padLen → ProstKindNonOwning (prefixBs ++ padBs)) →
          canErr → mergeBytes wt bs = .error e →
          (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
            ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full prefixBs ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (8 + prefixBs.length)) padLen ∗
            ptsToUninit (ab 0 + 56#64) 104 ∗
            MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
            ptsToU64 bufPtrPtr .full slicePtr ∗
            ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLen ∗
            ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ⊢
          bctx.wpBlk 5 [] := by
        intro prefixBs padLen curPtr curLen e hAbBnd hSum hKindAll hcan hmb
        prog_enter
        prog_steps_block
        prog_materialize (ab 0 + BitVec.ofNat 64 (8 + prefixBs.length))
        intro padBs hpadBs
        have hLen48 : (prefixBs ++ padBs).length = 48 := by simp [hpadBs, hSum]
        have hJoin48 :
            (ptsTo (ab 0 + 8#64) .full prefixBs ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (8 + prefixBs.length)) .full padBs) ⊢
            ptsTo (ab 0 + 8#64) .full (prefixBs ++ padBs) := by
          have hAddr : (ab 0 + 8#64) + BitVec.ofNat 64 prefixBs.length =
              ab 0 + BitVec.ofNat 64 (8 + prefixBs.length) := by bv_omega
          rw [← hAddr, ← AtomSep.ptsTo_append (by omega : prefixBs.length + padBs.length ≤ 2 ^ 64)]
          exact Entails.refl _
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (ab 0 + 8#64) .full prefixBs ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (8 + prefixBs.length)) .full padBs) ∗
              (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
               ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗
               MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
               ptsToU64 bufPtrPtr .full slicePtr ∗
               ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLen ∗
               ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
        refine Entails.trans (AtomSep.sepConj_mono_left _ hJoin48) ?_
        prog_ext_call! (hCall_err ⟨hcan, ab 0 + 8#64, prefixBs ++ padBs, physAvail, slotsAvail⟩) => errPtr
        · exact ⟨rfl, by bv_omega, hLen48, Nat.le_trans (herr_budget hcan).1 hphys_le,
            Nat.le_trans (herr_budget hcan).2 hslots_le⟩
        prog_steps_block
        dsimp only [bctx]
        have hSlice16 :
            (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLen) ⊢
            |==> ptsToUninit slicePtr 16 := by
          refine Entails.trans (AtomSep.sepConj_mono (ptsToU64_to_uninit slicePtr curPtr)
            (ptsToU64_to_uninit (slicePtr + 8#64) curLen)) ?_
          refine Entails.trans (AtomSep.bupd_sepConj _ _) ?_
          refine AtomSep.bupd_mono ?_
          rw [← AtomSep.ptsToUninit_split slicePtr 8 8 (by omega)]
          exact Entails.refl _
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsToU64 slicePtr .full curPtr ∗ ptsToU64 (slicePtr + 8#64) .full curLen) ∗
              (ctx ∗ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
               ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full (prefixBs ++ padBs) ∗
               ptsToUninit (ab 0 + 56#64) 104 ∗
               MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
               ProstDecodeErrorInnerOwn block errPtr (prefixBs ++ padBs) 0 [] ∗
               ptsToU64 bufPtrPtr .full slicePtr ∗
               ptsTo dataPtr dq bs ∗
               heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72))) ?_
        refine Entails.trans (AtomSep.sepConj_mono_left _ hSlice16) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
        conv_rhs => rw [← AtomSep.bupd_trans]
        refine AtomSep.bupd_mono ?_
        prog_reclaim
        dsimp only [bctx, matchGprList]
        rw [hmb]
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ (physAvail - mallocPhysCost 72))
        refine Entails.trans ?_ (AtomSep.sepExists_intro _ (slotsAvail - mallocSlotsCost 72))
        have hpa : physAvail - physNeed ≤ physAvail - mallocPhysCost 72 := by
          have := (herr_budget hcan).1; omega
        have hsa : slotsAvail - slotsNeed ≤ slotsAvail - mallocSlotsCost 72 := by
          have := (herr_budget hcan).2; omega
        refine Entails.trans (by sep_perm :
          _ ⊢ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
              ProstDecodeErrorInnerOwn block errPtr (prefixBs ++ padBs) 0 [] ∗
              (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
               ptsTo dataPtr dq bs ∗
               heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ∗ ctx) ?_
        refine Entails.trans (AtomSep.sepConj_mono (maybeZeroCapByteVec_to_spqrByteVecOwn fresh block vecPtr oldBs)
          (AtomSep.sepConj_mono_left _ (prostDecodeErrOwn_of_inner_zero block errPtr _ (hKindAll padBs hpadBs)))) ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (SpqrByteVecOwn block vecPtr .full oldBs ∗
               ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
               ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block errPtr 0 ∗
               heap (physAvail - mallocPhysCost 72) (slotsAvail - mallocSlotsCost 72)) ∗ ctx) ?_
        refine Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
        exact AtomSep.pure_sepConj_intro_left ⟨hpa, hsa⟩ (Entails.refl _)
      prog_steps_block
      by_cases hwt_eq : wt = .lengthDelimited
      · -- wt = .lengthDelimited (block 1)
        subst hwt_eq
        prog_branch_false by rw [hMask255]; decide
        prog_enter
        prog_steps_block
        prog_ext_call! hCall_dec => (r0, r1)
        · exact ⟨rfl, Nat.le_trans hdec_budget.1 hphys_le, Nat.le_trans hdec_budget.2 hslots_le⟩
        cases hdec_res : decodeVarint bs with
        | error e =>
            dsimp only []
            refine Entails.trans (by sep_perm :
              _ ⊢ (∃ₛ physAfter slotsAfter : Nat,
                    ⌜r0 = 1#64 ∧ physAvail - decPhys ≤ physAfter ∧ slotsAvail - decSlots ≤ slotsAfter⌝ ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter) ∗
                  (ctx ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs)) ?_
            rw [AtomSep.sepExists_sepConj_left]
            refine AtomSep.sepExists_elim fun physAfter => ?_
            rw [AtomSep.sepExists_sepConj_left]
            refine AtomSep.sepExists_elim fun slotsAfter => ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ ⌜r0 = 1#64 ∧ physAvail - decPhys ≤ physAfter ∧ slotsAvail - decSlots ≤ slotsAfter⌝ ∗
                  (ctx ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter)) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hr0, hpa_dec, hsa_dec⟩ => ?_
            subst hr0
            -- Path 2: r0 = 1#64 → block 6 → ret [r1]
            prog_steps_block
            prog_enter
            prog_steps_block
            rw [mergeBytes_of_decode_err hdec_res]
            dsimp only [matchGprList]
            refine Entails.trans ?_ (AtomSep.bupd_intro _)
            refine Entails.trans (by sep_perm :
              _ ⊢ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                  (MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
                   ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                   ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter ∗ ctx)) ?_
            refine AtomSep.sepConj_mono_right _ ?_
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ physAfter)
            refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsAfter)
            refine Entails.trans (AtomSep.sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fresh block vecPtr oldBs)) ?_
            refine Entails.trans (by sep_perm :
              _ ⊢ (SpqrByteVecOwn block vecPtr .full oldBs ∗
                   ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                   ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r1 0 ∗ heap physAfter slotsAfter) ∗ ctx) ?_
            refine Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
            exact AtomSep.pure_sepConj_intro_left ⟨by have := hdec_budget.1; omega, by have := hdec_budget.2; omega⟩ (Entails.refl _)
        | ok pair =>
            rcases pair with ⟨len, rest⟩
            dsimp only []
            refine Entails.trans (by sep_perm :
              _ ⊢ ⌜r0 = 0#64 ∧ r1 = len⌝ ∗
                  (ctx ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
                    ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
                    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
            subst hr0; subst r1
            have ⟨k_dec, hk_pos, hk_le, hrest_eq⟩ := decodeVarintAux_ok_drop 10 0 0#64 bs hdec_res
            have hrest_len_le : rest.length ≤ bs.length := by rw [hrest_eq]; simp
            have hrest_lt : rest.length < 2 ^ 62 := by omega
            set restPtr : BitVec 64 := dataPtr + BitVec.ofNat 64 (bs.length - rest.length)
            have hCurUnfold : ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest =
                (⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                  restPtr.toNat + rest.length ≤ 2 ^ 64⌝ ∗
                 ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
                 ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) := rfl
            rw [hCurUnfold]
            refine Entails.trans (by sep_perm :
              _ ⊢ ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                  restPtr.toNat + rest.length ≤ 2 ^ 64⌝ ∗
                  (ctx ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                    MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
                    ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
                    ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
            refine AtomSep.pure_sepConj_elim_left fun ⟨hbuf_bnd, hslice_bnd, hrest_bnd⟩ => ?_
            -- Step rest of block 1 (r0 = 0#64 → block 2) and block 2
            prog_steps_block
            prog_enter
            prog_steps_block
            by_cases hle : len.toNat ≤ rest.length
            · -- Path 4: len.toNat ≤ rest.length (block 7)
              prog_branch_true by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64), decide_eq_true_eq]
                omega
              -- Unpack MaybeZeroCapByteVecOwn once for all of Path 4
              have hUnpackVec : MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ⊢
                  ∃ₛ oldCap : Nat, ∃ₛ oldPtr : BitVec 64,
                    ⌜(fresh = true → oldCap = 0) ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
                      oldBs.length ≤ oldCap ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧
                      oldPtr.toNat + oldCap ≤ 2 ^ 64⌝ ∗
                    ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
                    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 oldBs.length) ∗
                    (if oldCap = 0 then emp
                     else ptsTo oldPtr .full oldBs ∗
                       ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                       block oldPtr oldCap) := by
                cases fresh
                · dsimp only [MaybeZeroCapByteVecOwn, SpqrByteVecOwn]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun ptr => ?_
                  refine AtomSep.pure_sepConj_elim_left fun ⟨hvb, hle0, hlt63, hne0, hpb⟩ => ?_
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ cap)
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ ptr)
                  refine AtomSep.pure_sepConj_intro_left ⟨fun h => False.elim h, hvb, hle0, hlt63, hne0, hpb⟩ ?_
                  exact Entails.refl _
                · dsimp only [MaybeZeroCapByteVecOwn, AutoArm64W1S3Base.ZeroCapByteVecOwn]
                  simp only [↓reduceIte]
                  refine AtomSep.pure_sepConj_elim_left fun hNil => ?_
                  subst hNil
                  refine AtomSep.sepExists_elim fun ptr => ?_
                  refine AtomSep.pure_sepConj_elim_left fun ⟨hvb, hne0⟩ => ?_
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ ptr)
                  have hpb0 : ptr.toNat + 0 ≤ 2 ^ 64 := by have := ptr.isLt; omega
                  refine AtomSep.pure_sepConj_intro_left ⟨fun _ => rfl, hvb, by simp, by decide, hne0, hpb0⟩ ?_
                  simp only [List.length_nil, ↓reduceIte, AtomSep.sepConj_emp]
                  exact Entails.refl _
              refine Entails.trans (by sep_perm :
                _ ⊢ MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
                    (ctx ∗ ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep spqrBytesMergeLive_l2.allocas ab ∗
                     ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
                     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
                     ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
              refine Entails.trans (AtomSep.sepConj_mono_left _ hUnpackVec) ?_
              rw [AtomSep.sepExists_sepConj_left]
              refine AtomSep.sepExists_elim fun oldCap => ?_
              rw [AtomSep.sepExists_sepConj_left]
              refine AtomSep.sepExists_elim fun oldPtr => ?_
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜(fresh = true → oldCap = 0) ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
                      oldBs.length ≤ oldCap ∧ oldCap < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧
                      oldPtr.toNat + oldCap ≤ 2 ^ 64⌝ ∗ _) ?_
              refine AtomSep.pure_sepConj_elim_left fun ⟨hFreshCap, hVecBnd, hOldLenLe, hOldCapLt, hOldPtrNe0, hOldBufBnd⟩ => ?_
              prog_alloca_split (ab 0) into [56, 8, 8, 8, 8, 8, 8, 8, 32, 8, 8]
              dsimp only [ProofLib.V4.AllocaSlot.size]
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ _) ?_
              refine AtomSep.pure_sepConj_elim_left fun hAbBnd => ?_
              refine Entails.trans (AtomSep.pure_sepConj_intro_left hAbBnd (Entails.refl _)) ?_
              -- Block 7: check (len &&& 2^63) == 0
              prog_enter
              prog_steps_block
              have hLenMsb0 : (len &&& 9223372036854775808#64) = 0#64 := by
                have hLenLt63 : len.toNat < 2 ^ 63 := by omega
                apply BitVec.eq_of_getElem_eq
                intro i hi
                have hMask : ∀ j (hj : j < 64), (9223372036854775808#64 : BitVec 64)[j] = decide (j = 63) := by decide
                simp [BitVec.getElem_and, hMask i hi]
                by_cases h63 : i = 63
                · subst h63
                  simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hLenLt63]
                · simp [h63]
              prog_branch_true by simp [hLenMsb0]
              -- Block 10: branch on len == 0#64
              prog_enter
              prog_steps_block
              by_cases hlen0 : len = 0#64
              · -- Subpath 4a: len = 0#64 (blk 13 → 14 → 25 → 27 → 28 → 29 → 30 → 31 → 32 → 33 → 35)
                subst hlen0
                prog_branch_true by decide
                prog_enter; prog_steps_block  -- blk 13 → 14
                prog_enter; prog_steps_block  -- blk 14 (stores + ground branch to 25)
                prog_branch_true by
                  split
                  · rfl
                  · rename_i hNotUlt
                    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.zero_mod,
                      Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64), decide_eq_true_eq] at hNotUlt
                    have hr0 : rest.length = 0 := by omega
                    simp [hr0]
                prog_enter; prog_steps_block  -- blk 25
                prog_branch_true by decide
                prog_enter; prog_steps_block  -- blk 27
                prog_branch_false by decide
                prog_enter; prog_steps_block  -- blk 28
                prog_branch_false by decide
                prog_enter; prog_steps_block  -- blk 29 up to Op.call 8 8
                have hToU64 : ∀ p v, ptsTo p .full (ProofLib.V4.Val.encodeLE .w64 (Val.int .w64 v)) =
                    ptsToU64 p .full v := fun _ _ => rfl
                have hZ1 : (((1#64 ||| 0#64 <<< 2) >>> 5 : BitVec 64)) = 0#64 := rfl
                simp only [hToU64, hZ1, BitVec.sub_zero]
                have hCallFE := hCall_fromEmpty (ab 0 + 88#64, 1#64, ab 0 + 112#64)
                have h96 : (ab 0 + 88#64) + 8#64 = ab 0 + 96#64 := by rw [BitVec.add_assoc]; rfl
                have h104 : (ab 0 + 88#64) + 16#64 = ab 0 + 104#64 := by rw [BitVec.add_assoc]; rfl
                have h120 : (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 := by rw [BitVec.add_assoc]; rfl
                have h128 : (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 := by rw [BitVec.add_assoc]; rfl
                have h136 : (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 := by rw [BitVec.add_assoc]; rfl
                rw [h96, h104, h120, h128, h136] at hCallFE
                prog_ext_call! hCallFE => _
                · refine ⟨rfl, rfl, ?_, ?_⟩ <;> (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
                prog_steps_block              -- rest of blk 29 → blk 30
                prog_enter; prog_steps_block  -- blk 30 → 31
                prog_enter; prog_steps_block  -- blk 31 (load oldCap, store 0 @ vecPtr+16)
                prog_branch_false by simp [BitVec.ult]
                prog_enter; prog_steps_block  -- blk 32
                prog_branch_false by simp [BitVec.ult]
                prog_enter; prog_steps_block  -- blk 33 → 35
                -- Project ctx → persistent vtEmpty + 32 slot before block 35
                refine Entails.trans (by sep_perm : _ ⊢ ctx ∗ _) ?_
                refine Entails.trans (AtomSep.sepConj_mono_left _ deps.vt_empty_slot) ?_
                prog_enter; prog_steps_block  -- blk 35 up to Op.callInd 7 9
                prog_ind_call! hInd_empty => _
                prog_steps_block              -- Term.ret [0#64]
                -- Reclaim oldBs (if oldCap ≠ 0) into ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap
                have hReclaimOld :
                    (if oldCap = 0 then emp
                     else ptsTo oldPtr .full oldBs ∗
                       ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                       block oldPtr oldCap) ⊢
                    |==> (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap) := by
                  by_cases hc0 : oldCap = 0
                  · simp only [hc0, ↓reduceIte]; exact AtomSep.bupd_intro _
                  · simp only [hc0, ↓reduceIte]
                    exact reclaim_vec_prefix_gen block hOldLenLe (by omega)
                refine Entails.trans (by sep_perm :
                  _ ⊢ (if oldCap = 0 then emp
                       else ptsTo oldPtr .full oldBs ∗
                         ptsToUninit (oldPtr + BitVec.ofNat 64 oldBs.length) (oldCap - oldBs.length) ∗
                         block oldPtr oldCap) ∗ _) ?_
                refine Entails.trans (AtomSep.sepConj_mono_left _ hReclaimOld) ?_
                refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
                conv_rhs => rw [← AtomSep.bupd_trans]
                refine AtomSep.bupd_mono ?_
                prog_reclaim
                dsimp only [matchGprList]
                rw [mergeBytes_of_ok hdec_res hle]
                simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, List.drop_zero]
                refine Entails.trans ?_ (AtomSep.sepExists_intro _ physAvail)
                refine Entails.trans ?_ (AtomSep.sepExists_intro _ slotsAvail)
                have hPackVec0 :
                    (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
                     ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
                     (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ⊢
                    SpqrByteVecOwn block vecPtr .full [] := by
                  dsimp only [SpqrByteVecOwn]
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ oldCap)
                  refine Entails.trans ?_ (AtomSep.sepExists_intro _ oldPtr)
                  refine AtomSep.pure_sepConj_intro_left ⟨hVecBnd, by simp, hOldCapLt, hOldPtrNe0, hOldBufBnd⟩ ?_
                  by_cases hc0 : oldCap = 0
                  · simp only [hc0, ↓reduceIte, List.length_nil, AtomSep.sepConj_emp]
                    exact Entails.refl _
                  · simp only [hc0, ↓reduceIte, List.length_nil, BitVec.add_zero, Nat.sub_zero,
                      AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
                    exact Entails.refl _
                have hPackCur0 :
                    (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
                     ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
                    ProstBufCursorOwn bufPtrPtr slicePtr restPtr rest := by
                  dsimp only [ProstBufCursorOwn]
                  exact AtomSep.pure_sepConj_intro_left ⟨hbuf_bnd, hslice_bnd, hrest_bnd⟩ (Entails.refl _)
                refine Entails.trans (by sep_perm :
                  _ ⊢ (ptsToU64 vecPtr .full (BitVec.ofNat 64 oldCap) ∗
                       ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                       ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
                       (if oldCap = 0 then emp else ptsToUninit oldPtr oldCap ∗ block oldPtr oldCap)) ∗
                      (ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToU64 slicePtr .full restPtr ∗
                       ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 rest.length)) ∗
                      (ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail) ∗
                      ptsToU64 (vtEmpty + 32#64) .discarded fnDropEmpty) ?_
                refine Entails.trans (AtomSep.sepConj_mono hPackVec0
                  (AtomSep.sepConj_mono hPackCur0 (AtomSep.sepConj_elim_left _ _))) ?_
                exact AtomSep.pure_sepConj_intro_left ⟨trivial, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by sep_perm)
              · -- Subpath 4b: len ≠ 0#64
                have ⟨hLenMax, hAllocResPhys, hAllocResSlots⟩ := hpos_budget len rest hdec_res hlen0 hle
                prog_branch_false by simp [hlen0]
                refine Entails.trans (by sep_perm)
                  (bytes_merge_pos_blk11 ext heap block maxReq allocPhys allocSlots freeRefund
                    vtEven fnDropEven vecPtr bufPtrPtr slicePtr dataPtr restPtr len oldPtr
                    dq oldBs bs rest oldCap physAvail slotsAvail resPhys resSlots physNeed slotsNeed ab
                    deps.vt_even_slot hCall_shim hCall_alloc hCall_memcpy hCall_fromEven
                    (fun hlt => hCall_res ⟨len, rest, hdec_res, hlen0, hle, oldPtr, oldCap, hFreshCap, hlt, ()⟩)
                    hInd_even
                    hAbBnd hVecBnd hOldLenLe hOldCapLt hOldPtrNe0 hOldBufBnd
                    hbuf_bnd hslice_bnd hrest_bnd rfl (drop_offset_of_decodeVarint_ok hdec_res).2.symm
                    hrest_len_le hbs_lt hlen0 hle hLenMax hphys_le hslots_le hAllocResPhys hAllocResSlots _
                    (by
                      dsimp only [matchGprList]
                      rw [mergeBytes_of_ok hdec_res hle]
                      refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
                      refine AtomSep.pure_sepConj_elim_left fun ⟨hp, hs⟩ =>
                        AtomSep.pure_sepConj_intro_left ⟨rfl, hp, hs⟩ (Entails.refl _)))
            · -- Path 3: rest.length < len.toNat (block 3 → 5 → 6)
              have hlt : rest.length < len.toNat := by omega
              prog_branch_false by
                simp only [BitVec.ule, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rest.length < 2 ^ 64), decide_eq_false_iff_not]
                omega
              have hcan : canErr := by
                refine Classical.byContradiction fun hnc => ?_
                rcases (hnoerr hnc).2 with ⟨len', rest', hdec', hle'⟩
                rw [hdec_res] at hdec'
                injection hdec' with hpair
                injection hpair with h1 h2
                subst h1; subst h2; omega
              prog_alloca_split (ab 0) into [8, 8, 40, 104]
              prog_enter
              prog_steps_block
              dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.AllocaSlot.size]
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ _) ?_
              refine AtomSep.pure_sepConj_elim_left fun hAbBnd => ?_
              refine Entails.trans (AtomSep.pure_sepConj_intro_left hAbBnd (Entails.refl _)) ?_
              refine Entails.trans (by sep_perm)
                (hBlk5 (leBytes64 9223372036854775815#64) 40 restPtr (BitVec.ofNat 64 rest.length) _ hAbBnd
                  (by simp)
                  (fun padBs _ => prostKindNonOwning_of_word (k := 7) padBs (by omega) (by decide))
                  hcan (mergeBytes_of_underflow hdec_res hlt))
      · -- Path 1: wt ≠ .lengthDelimited (block 4 → 5 → 6)
        prog_branch_true by
          rw [hMask255]
          cases wt <;> first | exact False.elim (hwt_eq rfl) | decide
        have hcan : canErr := Classical.byContradiction fun hnc => hwt_eq (hnoerr hnc).1
        prog_alloca_split (ab 0) into [8, 8, 2, 38, 104]
        prog_enter
        prog_steps_block
        dsimp only [ProofLib.V4.Val.encodeLE, ProofLib.V4.AllocaSlot.size]
        set w16Val : BitVec 16 :=
          ProofLib.V4.bvInsertBits 8 8 (BitVec.zeroExtend 16 (BitVec.truncate 8 x0)) 2#16
        have hLen16 : (AsmCore.leBytes16 w16Val).length = 2 := by
          simp [AsmCore.leBytes16]
        have hJoin10 :
            (ptsTo (ab 0 + 8#64) .full (leBytes64 9223372036854775814#64) ∗
             ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes16 w16Val)) ⊢
            ptsTo (ab 0 + 8#64) .full (leBytes64 9223372036854775814#64 ++ AsmCore.leBytes16 w16Val) := by
          have hA : (ab 0 + 8#64) + BitVec.ofNat 64 (leBytes64 9223372036854775814#64).length =
              ab 0 + 16#64 := by simp [BitVec.add_assoc]
          rw [AtomSep.ptsTo_append (by simp [hLen16]), hA]
          exact Entails.refl _
        dsimp only [ProstBufCursorOwn]
        refine Entails.trans (by sep_perm :
          _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗
              ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
                dataPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ _) ?_
        refine AtomSep.pure_sepConj_elim_left fun hAbBnd => ?_
        refine AtomSep.pure_sepConj_elim_left fun _ => ?_
        refine Entails.trans (by sep_perm :
          _ ⊢ (ptsTo (ab 0 + 8#64) .full (leBytes64 9223372036854775814#64) ∗
               ptsTo (ab 0 + 16#64) .full (AsmCore.leBytes16 w16Val)) ∗
              (ctx ∗ ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 18#64) 38 ∗ ptsToUninit (ab 0 + 56#64) 104 ∗
               MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
               ptsToU64 bufPtrPtr .full slicePtr ∗
               ptsToU64 slicePtr .full dataPtr ∗ ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
               ptsTo dataPtr dq bs ∗ heap physAvail slotsAvail)) ?_
        refine Entails.trans (AtomSep.sepConj_mono_left _ hJoin10) ?_
        refine Entails.trans (AtomSep.pure_sepConj_intro_left hAbBnd (Entails.refl _)) ?_
        have hOff18 : ab 0 + BitVec.ofNat 64 (8 + (leBytes64 9223372036854775814#64 ++ AsmCore.leBytes16 w16Val).length) =
            ab 0 + 18#64 := by simp [hLen16]
        have hCall5 := hBlk5 (leBytes64 9223372036854775814#64 ++ AsmCore.leBytes16 w16Val) 38
            dataPtr (BitVec.ofNat 64 bs.length) _ hAbBnd
            (by simp [hLen16])
            (fun padBs _ => by
              rw [List.append_assoc]
              exact prostKindNonOwning_of_word (k := 6) _ (by omega) (by decide))
            hcan (mergeBytes_of_wt_ne bs hwt_eq)
        rw [hOff18] at hCall5
        exact Entails.trans (by sep_perm) hCall5

/-- Unified `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`. -/
theorem prost_bytes_merge_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq : Nat) (allocPhys allocSlots freeRefund : Nat → Nat)
    (fresh : Bool) (canErr : Prop)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack : Nat)
    (deps : SpqrBytesFromVecDepsU onExit pl ctx heap block freeRefund
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed : Nat)
    (hsub_dec : decStackNeed ≤ subStack) (hsub_from : fromStackNeed ≤ subStack)
    (hsub_drop : dropStackNeed ≤ subStack) (hsub_alloc : allocStackNeed ≤ subStack)
    (hsub_res : resStackNeed ≤ subStack) (hsub_err : canErr → 32 + allocStackNeed ≤ subStack)
    (hnoerr : ¬ canErr → wt = .lengthDelimited ∧
      ∃ len rest, decodeVarint bs = .ok (len, rest) ∧ len.toNat ≤ rest.length)
    (hdec_budget : decPhys ≤ physNeed ∧ decSlots ≤ slotsNeed)
    (herr_budget : canErr → mallocPhysCost 72 ≤ physNeed ∧ mallocSlotsCost 72 ≤ slotsNeed)
    (hpos_budget : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length →
      len.toNat ≤ maxReq ∧ allocPhys len.toNat + resPhys ≤ physNeed ∧
        allocSlots len.toNat + resSlots ≤ slotsNeed)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hdec_call : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec heap block bufPtrPtr slicePtr dataPtr dq bs
        physAvail slotsAvail decPhys decSlots decStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec heap block maxReq allocPhys allocSlots physAvail slotsAvail allocStackNeed))
    (hreserve : ∀ len rest, decodeVarint bs = .ok (len, rest) → len ≠ 0#64 →
      len.toNat ≤ rest.length → ∀ (oldPtr : BitVec 64) (oldCap : Nat),
      (fresh = true → oldCap = 0) → oldCap < len.toNat →
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (spqrVecU8ReserveUnifiedSpec heap block vecPtr oldPtr oldCap len.toNat
          (physAvail - allocPhys len.toNat) (slotsAvail - allocSlots len.toNat)
          resPhys resSlots resStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : canErr → ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec heap block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail physNeed slotsNeed (224 + subStack)) :=
  prost_bytes_merge_unified_of_code heap block maxReq allocPhys allocSlots freeRefund fresh canErr
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed decStackNeed allocStackNeed resStackNeed subStack
    (BytesFromVecCodeDepsU.ofSpqrU deps) wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail decPhys decSlots resPhys resSlots physNeed slotsNeed
    hsub_dec hsub_from hsub_drop hsub_alloc hsub_res hsub_err hnoerr hdec_budget herr_budget hpos_budget
    (ctx_code_bytes_merge hctx) hpl.ven_bytes_merge
    hdec_call hshim halloc hreserve hmemcpy herr_from

private theorem vec_u8_reserve_of_fresh_grow {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap addLen maxReq physAvail slotsAvail extStackNeed : Nat)
    (hfresh : AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveFreshSpec m.Heap m.Block selfPtr oldPtr 1 1 physAvail slotsAvail extStackNeed))
    (hgrow : AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (doReserveGrowSpec m.Heap m.Block selfPtr oldPtr 1 1 oldCap [] physAvail slotsAvail extStackNeed)) :
    AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
      (spqrVecU8ReserveSpec m.Heap m.Block selfPtr oldPtr oldCap 0 addLen maxReq []
        physAvail slotsAvail extStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [spqrVecU8ReserveSpec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx1, hx2, hx3, hx4, _, hold63, holdNe,
      hadd, h2cap, h8, hmax, hpa, hsa⟩ => ?_
  have hmax63 : maxReq < 2 ^ 63 := by
    have hlt : MAX_MALLOC_REQ < 2 ^ 63 := by decide +kernel
    omega
  have hx12 : rb.x1.toNat + rb.x2.toNat = addLen := by
    rw [hx1, hx2, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : addLen < 2 ^ 64)]; omega
  let newCap := rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnc_le : newCap ≤ maxReq :=
    rawVecGrowCapGen_le_of_bounds (by omega) (by omega) (show rawVecMinNonZeroCap 1 ≤ maxReq by
      change 8 ≤ maxReq; omega)
  have hnc_ge : addLen ≤ newCap := by
    have h := rawVecGrowCapGen_ge_req 1 oldCap (rb.x1.toNat + rb.x2.toNat); omega
  have hnc_pos : 1 ≤ newCap := rawVecGrowCapGen_pos 1 oldCap _
  by_cases hcap0 : oldCap = 0
  · subst hcap0
    have hrun := hfresh rb (112 + extStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hrun
    · dsimp only [doReserveFreshSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 * newCap ≤ MAX_MALLOC_REQ ∧
          mallocPhysCost (1 * newCap) ≤ physAvail ∧ mallocSlotsCost (1 * newCap) ≤ slotsAvail := by
        rw [Nat.one_mul]
        exact ⟨hx0, hself16, hx3, hx4, Nat.le_refl _, by omega, Nat.le_refl _,
          Nat.le_trans hnc_le hmax,
          Nat.le_trans (mallocPhysCost_le_reserveStepPhys hnc_le) hpa,
          Nat.le_trans (mallocSlotsCost_le_32 newCap) (by omega)⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      simp only [↓reduceIte]; sep_perm
    · intro pc'; dsimp only [doReserveFreshSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
      simp only [Nat.one_mul] at hbd ⊢
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (physAvail - mallocPhysCost newCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - mallocSlotsCost newCap))
      have hpc : mallocPhysCost newCap ≤ reserveStepPhys maxReq :=
        mallocPhysCost_le_reserveStepPhys hnc_le
      have hsc : mallocSlotsCost newCap ≤ 32 := mallocSlotsCost_le_32 newCap
      refine pure_sepConj_intro_left ⟨by omega, hnc_pos, by omega, hne, hbd, by omega, by omega⟩ ?_
      rw [AtomSep.ptsTo_nil newPtr .full]
      simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      sep_perm
  · have hcap_pos : 1 ≤ oldCap := by omega
    have hrun := hgrow rb (112 + extStackNeed) hsp (Nat.le_refl _)
    refine Reaches.conseq ?_ ?_ hrun
    · dsimp only [doReserveGrowSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          rb.x3 = BitVec.ofNat 64 1 ∧ rb.x4 = BitVec.ofNat 64 1 ∧
          1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
          ([] : List (BitVec 8)).length ≤ 1 * oldCap ∧ 1 * newCap ≤ MAX_MALLOC_REQ ∧
          reallocPhysCost (1 * newCap) ≤ physAvail ∧ reallocSlotsCost (1 * newCap) ≤ slotsAvail := by
        simp only [Nat.one_mul]
        exact ⟨hx0, hself16, hx3, hx4, Nat.le_refl _, by omega, Nat.le_refl _,
          hcap_pos, holdNe, Nat.zero_le _, Nat.le_trans hnc_le hmax,
          Nat.le_trans (reallocPhysCost_le_reserveStepPhys hnc_le) hpa,
          Nat.le_trans (reallocSlotsCost_le_36 newCap) hsa⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      simp only [hcap0, ↓reduceIte, Nat.one_mul]; sep_perm
    · intro pc'; dsimp only [doReserveGrowSpec]
      refine sepConj_mono_right _ (sepExists_mono fun rb' =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hne, _, _, hbd⟩ => ?_
      simp only [Nat.one_mul] at hbd ⊢
      refine Entails.trans ?_ (sepExists_intro _ newCap)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_
        (sepExists_intro _ (physAvail - reallocPhysCost newCap + freePhysRefund oldCap))
      refine Entails.trans ?_ (sepExists_intro _ (slotsAvail - reallocSlotsCost newCap))
      have hpc : reallocPhysCost newCap ≤ reserveStepPhys maxReq :=
        reallocPhysCost_le_reserveStepPhys hnc_le
      have hsc : reallocSlotsCost newCap ≤ 36 := reallocSlotsCost_le_36 newCap
      refine pure_sepConj_intro_left ⟨by omega, hnc_pos, by omega, hne, hbd, by omega, by omega⟩ ?_
      sep_perm

/-- Single-atom `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`,
taking only `bytesMergeAtom`'s `CodeAtomLoaded`, its veneer checks, and direct `AbiCallOk` contracts
for its callees (`decode_varint`, `do_reserve_and_handle`, `Bytes::from`, allocator, `memcpy`,
`DecodeError::from`). -/
theorem prost_bytes_merge_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed : Nat)
    (deps : BytesFromVecCodeDeps onExit pl ctx m.Heap m.Block
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hmax : max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded bytesMergeAtom pl)
    (hven : veneersNone pl bytesMergeAtom.id bytesMergeOffs = true)
    (hdec_varint : bs.length < 2 ^ 64 →
      AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
        (prostDecodeVarintSpec m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
          physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72) (160 + allocStackNeed)))
    (hreserve_fresh : ∀ (oldP : BitVec 64) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (doReserveFreshSpec m.Heap m.Block vecPtr oldP 1 1 pa0 sa0 allocStackNeed))
    (hreserve_grow : ∀ (oldP : BitVec 64) (oldCap pa0 sa0 : Nat),
      AbiCallOk onExit (pl.atomAddr spqrDoReserveAtom.id) ctx
        (doReserveGrowSpec m.Heap m.Block vecPtr oldP 1 1 oldCap [] pa0 sa0 allocStackNeed))
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa0 sa0 : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa0 sa0 allocStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec m.Heap m.Block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail
        (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
        (224 + max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))) := by
  have hm72_p : mallocPhysCost 72 ≤ reserveStepPhys (max 72 (2 * bs.length)) :=
    mallocPhysCost_le_reserveStepPhys (Nat.le_max_left _ _)
  have hm72_s : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  have hbs64 : bs.length < 2 ^ 64 := by
    have : 2 * bs.length ≤ MAX_MALLOC_REQ := Nat.le_trans (Nat.le_max_right _ _) hmax
    unfold MAX_MALLOC_REQ at this; omega
  refine prost_bytes_merge_unified_of_code m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost freePhysRefund false True
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed (160 + allocStackNeed) allocStackNeed (112 + allocStackNeed)
    (max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))
    deps.toU wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
    (reserveStepPhys (max 72 (2 * bs.length))) 36
    (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (by omega : allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (Nat.le_trans (by omega : 112 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun _ => Nat.le_trans (by omega : 32 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun h => absurd trivial h)
    ⟨by omega, by omega⟩ (fun _ => ⟨by omega, by omega⟩)
    (fun len rest hdec _ hle => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      have hmp := mallocPhysCost_le_reserveStepPhys (req := len.toNat) (maxReq := max 72 (2 * bs.length)) (by omega)
      have hms := mallocSlotsCost_le_32 len.toNat
      exact ⟨by omega, by omega, by omega⟩)
    hcode hven (hdec_varint hbs64) hshim (halloc physAvail slotsAvail)
    (fun len rest hdec _ hle oldPtr oldCap _ hold_lt => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      let pa1 := physAvail - mallocPhysCost len.toNat
      let sa1 := slotsAvail - mallocSlotsCost len.toNat
      refine AbiCallOk.conseq
        (spec := spqrVecU8ReserveSpec m.Heap m.Block vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed)
        (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
        (vec_u8_reserve_of_fresh_grow m vecPtr oldPtr oldCap len.toNat
          (max 72 (2 * bs.length)) pa1 sa1 allocStackNeed
          (hreserve_fresh oldPtr pa1 sa1) (hreserve_grow oldPtr oldCap pa1 sa1))
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        rw [reserve_empty_tail_eq m.Block oldPtr oldCap]
        refine pure_sepConj_elim_left fun ⟨hx0, hv16, hx1, hx2, hx3, hx4, h63, hne, hlt, hp, hs⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hv16, hx1, hx2, hx3, hx4, Nat.zero_le _, h63, hne,
          by omega, by omega, by omega, hmax, hp, hs⟩ Entails.rfl
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        refine AtomSep.sepExists_elim fun newCap => AtomSep.sepExists_elim fun newPtr =>
          AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
            pure_sepConj_elim_left fun ⟨hge, _, h63, hne, hbd, hp, hs⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        refine pure_sepConj_intro_left ⟨by omega, h63, hne, hbd, hp, hs⟩ ?_
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
        sep_perm)
    hmemcpy (fun _ => herr_from)

/-- Top-level `AbiCallOk` contract for `prost::encoding::bytes::merge<Vec<u8>, &[u8]>`. -/
theorem prost_bytes_merge_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (vtEmpty fnDropEmpty vtEven fnDropEven : BitVec 64)
    (fromStackNeed dropStackNeed allocStackNeed : Nat)
    (deps : SpqrBytesFromVecDeps onExit pl ctx m.Heap m.Block
      vtEmpty fnDropEmpty vtEven fnDropEven fromStackNeed dropStackNeed)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hmax : max 72 (2 * bs.length) ≤ MAX_MALLOC_REQ)
    (hpl : ProtoEncodePlacement pl) (hctx : ctx ⊢ ProtoVarintCodeCtx pl)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc : ∀ pa0 sa0 : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block pa0 sa0 allocStackNeed))
    (hrealloc : ∀ (oldP : BitVec 64) (curB : List (BitVec 8)) (oldReq pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
        (rdlReallocGrowSpec m.Heap m.Block oldP curB oldReq pa0 sa0 allocStackNeed))
    (hmemcpy : ∀ (dqSrc : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqSrc srcBs))
    (herr_from : ∀ (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa0 sa0 : Nat),
      AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
        (prostDecodeErrorFromSpec m.Heap m.Block kindPtr .full kindBytes pa0 sa0 allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeSpec m.Heap m.Block wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        physAvail slotsAvail
        (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
        (224 + max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))) := by
  have hm72_p : mallocPhysCost 72 ≤ reserveStepPhys (max 72 (2 * bs.length)) :=
    mallocPhysCost_le_reserveStepPhys (Nat.le_max_left _ _)
  have hm72_s : mallocSlotsCost 72 ≤ 32 := mallocSlotsCost_le_32 72
  have hbs64 : bs.length < 2 ^ 64 := by
    have : 2 * bs.length ≤ MAX_MALLOC_REQ := Nat.le_trans (Nat.le_max_right _ _) hmax
    unfold MAX_MALLOC_REQ at this; omega
  refine prost_bytes_merge_unified_atom_ok m.Heap m.Block MAX_MALLOC_REQ
    mallocPhysCost mallocSlotsCost freePhysRefund false True
    vtEmpty fnDropEmpty vtEven fnDropEven
    fromStackNeed dropStackNeed (160 + allocStackNeed) allocStackNeed (112 + allocStackNeed)
    (max (160 + allocStackNeed) (max fromStackNeed dropStackNeed))
    (AutoArm64W1S3Base.SpqrBytesFromVecDeps.toU deps) wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
    physAvail slotsAvail (mallocPhysCost 72) (mallocSlotsCost 72)
    (reserveStepPhys (max 72 (2 * bs.length))) 36
    (2 * reserveStepPhys (max 72 (2 * bs.length))) 72
    (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (by omega : allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (Nat.le_trans (by omega : 112 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun _ => Nat.le_trans (by omega : 32 + allocStackNeed ≤ 160 + allocStackNeed) (Nat.le_max_left _ _))
    (fun h => absurd trivial h)
    ⟨by omega, by omega⟩ (fun _ => ⟨by omega, by omega⟩)
    (fun len rest hdec _ hle => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      have hmp := mallocPhysCost_le_reserveStepPhys (req := len.toNat) (maxReq := max 72 (2 * bs.length)) (by omega)
      have hms := mallocSlotsCost_le_32 len.toNat
      exact ⟨by omega, by omega, by omega⟩)
    hpl hctx
    (prost_decode_varint_atom_ok m.Heap m.Block bufPtrPtr slicePtr dataPtr dq bs
      physAvail slotsAvail allocStackNeed hbs64 hpl hctx herr_from)
    hshim (halloc physAvail slotsAvail)
    (fun len rest hdec _ hle oldPtr oldCap _ hold_lt => by
      obtain ⟨_, hr⟩ := drop_offset_of_decodeVarint_ok hdec
      have hr_le : rest.length ≤ bs.length := by rw [hr, List.length_drop]; omega
      let pa1 := physAvail - mallocPhysCost len.toNat
      let sa1 := slotsAvail - mallocSlotsCost len.toNat
      refine AbiCallOk.conseq
        (spec := spqrVecU8ReserveSpec m.Heap m.Block vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed)
        (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
        (spqr_vec_u8_reserve_atom_ok m vecPtr oldPtr oldCap 0 len.toNat
          (max 72 (2 * bs.length)) [] pa1 sa1 allocStackNeed
          hpl hctx hshim (halloc pa1 sa1) (fun oldReq => hrealloc oldPtr [] oldReq pa1 sa1))
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        rw [reserve_empty_tail_eq m.Block oldPtr oldCap]
        refine pure_sepConj_elim_left fun ⟨hx0, hv16, hx1, hx2, hx3, hx4, h63, hne, hlt, hp, hs⟩ => ?_
        exact pure_sepConj_intro_left ⟨hx0, hv16, hx1, hx2, hx3, hx4, Nat.zero_le _, h63, hne,
          by omega, by omega, by omega, hmax, hp, hs⟩ Entails.rfl
      · dsimp only [spqrVecU8ReserveUnifiedSpec, spqrVecU8ReserveSpec, pa1, sa1]
        refine AtomSep.sepExists_elim fun newCap => AtomSep.sepExists_elim fun newPtr =>
          AtomSep.sepExists_elim fun pa' => AtomSep.sepExists_elim fun sa' =>
            pure_sepConj_elim_left fun ⟨hge, _, h63, hne, hbd, hp, hs⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ newCap)
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _ pa')
        refine Entails.trans ?_ (sepExists_intro _ sa')
        refine pure_sepConj_intro_left ⟨by omega, h63, hne, hbd, hp, hs⟩ ?_
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero, AtomSep.ptsTo_nil]
        sep_perm)
    hmemcpy (fun _ => herr_from)

end LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge
